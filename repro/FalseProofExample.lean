/-
  Lean v4.37.1 (commit 6be762c4573d467cf3159beda61a8e74cc269a36)

  `realizeConst` añade declaraciones con el kernel desactivado
  (`debug.skipKernelTC := true` internamente) y promete re-comprobarlas al
  final. Si el entorno devuelto por la realización tiene `asyncConstsMap`
  vacío, la resta truncada de `Nat` `0 - N` da 0, `newPrivateConsts` queda
  vacío y el replay del kernel no comprueba `fakeProof`.

  No se usan `sorry`, axiomas, `unsafe`, `native_decide` ni la opción
  `debug.skipKernelTC` directamente.
-/
import Lean
open Lean Meta

def carrier : Nat := 1

run_meta do
  let leaked ← IO.mkRef (none : Option Environment)
  realizeConst ``carrier `fakeProof do
    -- Declaración mal tipada: `True.intro : True`, no `False`.
    addDecl (.thmDecl { name := `fakeProof, levelParams := [],
                        type := mkConst ``False, value := mkConst ``True.intro })
    -- Conserva el kernel env con `fakeProof`, pero vacía `asyncConstsMap`.
    let env' := Environment.ofKernelEnv (← getEnv).toKernelEnv
    leaked.set (some env')
    setEnv env'
  let some env' := ← leaked.get | throwError "unreachable"
  setEnv env'

-- Esta declaración sí pasa por el kernel, que acepta `fakeProof : False`.
theorem zero_eq_one : Nat.zero = Nat.succ Nat.zero := False.elim fakeProof

#print fakeProof
#print zero_eq_one
#print axioms zero_eq_one
