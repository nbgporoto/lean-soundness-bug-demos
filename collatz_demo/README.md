# Collatz "demostrado" con el bug de sonido de Lean 4.37.1

Este directorio contiene una demostración de la conjetura de Collatz que
aprovecha el bug de sonido del kernel reportado en
[leanprover/lean4#17305](https://github.com/leanprover/lean4/issues/17305).

**No es una demostración matemática real.** El bug permite que el kernel
acepte `fakeProof : False` sin axiomas; a partir de `False` se prueba cualquier
proposición, incluida la conjetura de Collatz.

## Contenido

- `Collatz.lean`: definiciones de `Collatz.step`, `Collatz.iterate`,
  `Collatz.ReachesOne` y `Collatz.Conjecture`, el exploit de
  `Environment.realizeConst`, y el teorema `collatz : Collatz.Conjecture`.

## Ejecutar

```powershell
lake build
# o bien
lake env lean Collatz.lean
```

La salida de `#print axioms collatz` debe ser:

```text
'collatz' does not depend on any axioms
```

## Versiones de Lean

Probado con `v4.37.1` (fijado en `lean-toolchain`) y `v4.38.0-rc2`. El exploit
tal cual pasa en Lean `v4.35.0-rc1`–`v4.38.0-rc2` (y en `master` al
2026-12-19); falla en versiones anteriores por cambios en `Environment`
(ver la tabla completa en el [README principal](../README.md)).
