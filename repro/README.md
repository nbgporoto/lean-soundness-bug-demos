# Reproductor mínimo del bug de sonido

- `KernelSoundnessRepro.lean`: fabrica `bad : False` sin axiomas y deriva
  `contradiction : False`.
- `FalseProofExample.lean`: versión del reproducer de `ISSUE.md` que demuestra
  `Nat.zero = Nat.succ Nat.zero`.

```powershell
lake env lean KernelSoundnessRepro.lean
```

Solo pasa en las versiones de Lean afectadas por el bug de
`Environment.realizeConst` (ver la tabla en el [README principal](../README.md)).
