# Soundness bug: `Environment.realizeConst` skips deferred kernel checking when `asyncConstsMap` shrinks (accepts `False` without axioms)

## Environment

- Lean 4.37.1 (`leanprover/lean4:v4.37.1`, commit `6be762c4573d467cf3159beda61a8e74cc269a36`)
- x86_64-w64-windows-gnu, release build

Affected versions (see the root `README.md` for the full table and evidence):

- `v4.35.0-rc1` through `v4.38.0-rc2` (including `v4.37.0`, `v4.37.1`,
  `v4.38.0-rc1`, `v4.38.0-rc2`) and `master` at commit `d633083e` (2026-12-18)
  still contain the vulnerable bookkeeping and have the `ofKernelEnv` local
  kernel-map lookup needed by the exploit. Verified on `v4.35.0`, `v4.37.1`,
  and `v4.38.0-rc2`.
- The exact reproducer fails on `v4.20.0`–`v4.34.1` with
  `Lean.Meta.realizeConst: <name> was not added to the environment` because
  `Environment.findAsync?` does not yet consult the local kernel map of an
  `ofKernelEnv` result.
- The exact reproducer fails on `v4.18.0-rc1`–`v4.19.0` with
  `(kernel) cannot add declaration ... as it is restricted to the prefix ...`
  because `enterAsync` restricts realization declarations to the `forConst`
  prefix. `v4.17.0` and earlier do not have `Environment.realizeConst`.
- Future versions that reject shrinking `asyncConstsMap` (or replay constants
  from the actual kernel-environment difference) should make the kernel reject
  `fakeProof` with a declaration type mismatch.

## Reproducer

```lean
import Lean
open Lean Meta

def carrier : Nat := 1

run_meta do
  let leaked ← IO.mkRef (none : Option Environment)
  realizeConst ``carrier `fakeProof do
    addDecl (.thmDecl { name := `fakeProof, levelParams := [],
                        type := mkConst ``False, value := mkConst ``True.intro })
    let env' := Environment.ofKernelEnv (← getEnv).toKernelEnv
    leaked.set (some env')
    setEnv env'
  let some env' := ← leaked.get | throwError "unreachable"
  setEnv env'

theorem zero_eq_one : Nat.zero = Nat.succ Nat.zero := False.elim fakeProof

#print fakeProof
#print zero_eq_one
#print axioms zero_eq_one
```

`cd repro; lake env lean FalseProofExample.lean` exits with code 0 and prints:

```text
theorem fakeProof : False :=
True.intro
theorem zero_eq_one : Nat.zero = Nat.zero.succ :=
False.elim fakeProof
'zero_eq_one' does not depend on any axioms
```

Uncommenting a normal `axiom`/`sorry` check is not needed: `zero_eq_one` is checked by the kernel against the environment containing `fakeProof : False`.

## Cause

`Environment.realizeConst` (`src/lean/Lean/Environment.lean`, around line 3207) runs the realization callback with `debug.skipKernelTC := true` (line 3218), expecting to replay and kernel-check all constants added during the callback at the end.

The constants to replay are computed from the size difference of `asyncConstsMap` (line 3225):

```lean
let numNewPrivateConsts := realizeEnv'.asyncConstsMap.private.size
                         - realizeEnv.asyncConstsMap.private.size
let newPrivateConsts := realizeEnv'.asyncConstsMap.private.revList.take numNewPrivateConsts |>.reverse
```

The callback can replace the environment with one whose `asyncConstsMap` is empty, for example by constructing `Environment.ofKernelEnv (← getEnv).toKernelEnv` (line 754), which preserves the kernel environment (including the unchecked `fakeProof`) but resets `asyncConstsMap` to the default (empty) value. Then `0 - N` is `0` by truncating `Nat` subtraction, `newPrivateConsts` is empty, and `replayConsts.replayKernel` (line 3251) receives no constants, so `fakeProof` is neither checked nor reported as an error.

Back in `run_meta`, `setEnv` installs the leaked environment containing `fakeProof`; the subsequent theorem is checked against the kernel environment where `fakeProof : False` exists. `#print axioms` does not report anything because `fakeProof` is a `.thmInfo` whose (ill-typed) body is `True.intro`.

Control: if the `ofKernelEnv` reset is omitted, the outer replay does see `fakeProof` and the kernel rejects it with:

```text
error: (kernel) declaration type mismatch, 'fakeProof' has type
  True
but it is expected to have type
  False
```

## Suggested fix

- Do not use truncated `Nat` subtraction on `asyncConstsMap` sizes to discover replayed constants; check explicitly that the returned environment extends the starting `asyncConstsMap` (or that its size did not shrink) and report an error otherwise.
- The realization result should not lose entries from the `asyncConstsMap`; consider validating the returned `Environment` or collecting the added constants from the actual kernel environment difference rather than from the size delta.
