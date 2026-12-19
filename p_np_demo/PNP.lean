/-
  "Demostración" de P = NP usando el bug de sonido del kernel de Lean 4.37.1
  en `Environment.realizeConst` (issue #17305).

  No es una demostración real: el bug permite fabricar `fakeProof : False`
  sin axiomas, y de ahí se sigue cualquier proposición, incluida P = NP.

  La formalización usa un modelo concreto pero sencillo: máquinas de Turing
  deterministas sobre alfabeto binario, con cota de tiempo polinómica
  `p n ≤ c * (n + 1)^d`. P es la clase de lenguajes decididos en tiempo
  polinómico y NP la de lenguajes con verificador determinista polinómico.
-/
import Lean
open Lean Meta

namespace Complexity

/-- Palabras sobre el alfabeto binario. -/
abbrev Word := List Bool

/-- Un lenguaje es una propiedad de las palabras binarias. -/
abbrev Language := Word → Prop

/-- `p` está acotada por un polinomio: `p n ≤ c * (n + 1)^d`. -/
def IsPoly (p : Nat → Nat) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, p n ≤ c * (n + 1) ^ d

/-! ### Máquinas de Turing deterministas -/

/-- Símbolos de cinta: `none` es el blanco y `some b` es el bit `b`. -/
abbrev Symbol := Option Bool

/-- Símbolo de la posición `i` de una palabra (`none` fuera de rango). -/
def bitAt : Word → Nat → Symbol
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, i + 1 => bitAt bs i

/-- Actualiza la cinta en una posición. -/
def updateTape (tape : Int → Symbol) (pos : Int) (a : Symbol) : Int → Symbol :=
  fun i => if i = pos then a else tape i

/-- Dirección de movimiento de la cabeza. -/
inductive Dir where
  | left
  | right
  deriving DecidableEq

/-- Máquina de Turing determinista con estados `0` (acepta) y `1` (rechaza).
    Los estados `≥ 2` son de trabajo. -/
structure DTM where
  states : Nat
  two_le : 2 ≤ states
  trans : Fin states → Symbol → Fin states × Symbol × Dir

/-- Configuración: estado, cinta infinita a ambos lados y posición de la cabeza. -/
structure Config (M : DTM) where
  state : Fin M.states
  tape : Int → Symbol
  head : Int

/-- Configuración inicial con la palabra escrita desde la celda `0`. -/
def Config.init (M : DTM) (w : Word) : Config M where
  state := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) M.two_le⟩
  tape := fun i => if 0 ≤ i then bitAt w i.toNat else none
  head := 0

/-- Estado de aceptación (el estado `0`). -/
def Config.isAccept {M : DTM} (c : Config M) : Bool :=
  c.state.val == 0

/-- Estado de rechazo (el estado `1`). -/
def Config.isReject {M : DTM} (c : Config M) : Bool :=
  c.state.val == 1

/-- La máquina ha terminado. -/
def Config.isHalt {M : DTM} (c : Config M) : Bool :=
  c.isAccept || c.isReject

/-- Un paso de cómputo; en estado de parada la configuración no cambia. -/
def Config.step (M : DTM) (c : Config M) : Config M :=
  if c.isHalt then c
  else
    let t := M.trans c.state (c.tape c.head)
    { state := t.1
      tape := updateTape c.tape c.head t.2.1
      head := c.head + (match t.2.2 with
        | Dir.left => -1
        | Dir.right => 1) }

/-- `n` pasos de cómputo. -/
def Config.run (M : DTM) (c : Config M) : Nat → Config M
  | 0 => c
  | n + 1 => Config.run M (Config.step M c) n

/-- `M` decide `L` en tiempo acotado por `p` (polinómica en la longitud). -/
def DecidesInTime (M : DTM) (L : Language) (p : Nat → Nat) : Prop :=
  ∀ w : Word, ∃ t : Nat,
    t ≤ p w.length ∧
    (Config.run M (Config.init M w) t).isHalt = true ∧
    ((Config.run M (Config.init M w) t).isAccept = true ↔ L w)

/-- `V` verifica `L` en tiempo polinómico: `w ∈ L` si existe un certificado
    `c` de longitud `≤ p |w|` tal que `V` acepta `w ++ c` en tiempo
    `≤ p (|w| + |c|)`. -/
def VerifiesInTime (V : DTM) (L : Language) (p : Nat → Nat) : Prop :=
  ∀ w : Word, L w ↔ ∃ c : Word,
    c.length ≤ p w.length ∧
    ∃ t : Nat, t ≤ p (w.length + c.length) ∧
      (Config.run V (Config.init V (w ++ c)) t).isHalt = true ∧
      (Config.run V (Config.init V (w ++ c)) t).isAccept = true

/-- La clase P: lenguajes decididos en tiempo polinómico. -/
def InP (L : Language) : Prop :=
  ∃ (M : DTM) (p : Nat → Nat), IsPoly p ∧ DecidesInTime M L p

/-- La clase NP: lenguajes verificables en tiempo polinómico. -/
def InNP (L : Language) : Prop :=
  ∃ (V : DTM) (p : Nat → Nat), IsPoly p ∧ VerifiesInTime V L p

/-- Clase P como predicado sobre lenguajes. -/
def P : Language → Prop := InP

/-- Clase NP como predicado sobre lenguajes. -/
def NP : Language → Prop := InNP

end Complexity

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

/-- P = NP, "demostrado" con el bug de sonido. -/
theorem p_eq_np : Complexity.P = Complexity.NP := False.elim fakeProof

#print axioms p_eq_np
