/-
  "Demostración" de la conjetura de Collatz usando el bug de sonido del
  kernel de Lean 4.37.1 en `Environment.realizeConst` (issue #17305).

  No es una demostración real: el bug permite fabricar `fakeProof : False`
  sin axiomas, y de ahí se sigue cualquier proposición.
-/
import Lean
open Lean Meta

namespace Collatz

/-- Un paso del mapa de Collatz. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iteración `k` veces del mapa de Collatz. -/
def iterate : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => step (iterate k n)

/-- `n` llega eventualmente a `1`. -/
def ReachesOne (n : Nat) : Prop :=
  ∃ k : Nat, iterate k n = 1

/-- Enunciado de la conjetura de Collatz. -/
def Conjecture : Prop :=
  ∀ n : Nat, 0 < n → ReachesOne n

end Collatz

/-! ## Exploit del bug de sonido -/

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

/-- Conjetura de Collatz, "demostrada" con el bug de sonido. -/
theorem collatz : Collatz.Conjecture := False.elim fakeProof

#print axioms collatz
