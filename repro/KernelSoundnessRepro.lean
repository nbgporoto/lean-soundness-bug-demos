/-
  Reproducción mínima de una inconsistencia en Lean 4 v4.37.1
  (commit 6be762c4573d467cf3159beda61a8e74cc269a36).

  No se usan axiomas, `sorry`, `unsafe`, `native_decide` ni la opción
  `debug.skipKernelTC` directamente. El agujero está en `realizeConst`:
  dentro de una realización el elaborador añade declaraciones con el kernel
  desactivado (`debug.skipKernelTC := true` internamente) y confía en
  re-comprobarlas al final; pero si el entorno devuelto por la realización
  tiene un `asyncConstsMap` más pequeño (aquí, vacío), la resta truncada de
  `Nat` `size' - size` satura en 0, `newPrivateConsts` queda vacío y el
  replay del kernel jamás comprueba la constante añadida.
-/

import Lean
open Lean Meta

-- Una declaración local cualquiera: el elaborador habilita realizaciones
-- para ella y su entorno de realización contiene `carrier` en
-- `asyncConstsMap` (tamaño ≥ 1).
def carrier : Nat := 1

run_meta do
  let leaked ← IO.mkRef (none : Option Environment)
  realizeConst ``carrier `bad do
    -- Dentro de la realización se permite añadir declaraciones sin
    -- comprobación; la comprobación se difiere al final de `realizeConst`.
    -- `bad` está mal tipada a propósito: `True.intro : True`, no `False`.
    addDecl (.thmDecl { name := `bad, levelParams := [],
                        type := mkConst ``False, value := mkConst ``True.intro })

    -- `toKernelEnv` conserva el entorno del kernel con `bad` ya insertado
    -- (sin comprobar), pero `Environment.ofKernelEnv` reinicia
    -- `asyncConstsMap` a vacío (tamaño 0).
    let env' := Environment.ofKernelEnv (← getEnv).toKernelEnv
    leaked.set (some env')
    setEnv env'
  -- Al terminar la realización, `realizeEnv'.asyncConstsMap.size = 0` y
  -- `realizeEnv.asyncConstsMap.size ≥ 1`; en Nat, `0 - size = 0` (resta
  -- truncada). Por tanto `numNewPrivateConsts = 0`, `newPrivateConsts = []`
  -- y `replayKernel` no comprueba `bad` ni emite ningún error.
  let some env' := ← leaked.get | throwError "unreachable"
  setEnv env'

-- El kernel comprueba esta declaración con normalidad: `bad` ya está en el
-- entorno del kernel con tipo `False`, así que `bad : False` pasa el checking.
theorem contradiction : False := bad

#print bad
#print contradiction
#print axioms contradiction
