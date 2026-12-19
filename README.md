# P = NP y Collatz "demostrados" con el bug de sonido de Lean 4

Este repositorio contiene dos "demostraciones" que explotan el bug de sonido del
kernel de Lean 4 reportado en
[leanprover/lean4#17305](https://github.com/leanprover/lean4/issues/17305):

| Demostración | Archivo | Teorema |
| --- | --- | --- |
| Conjetura de Collatz | [collatz_demo/Collatz.lean](collatz_demo/Collatz.lean) | `collatz : Collatz.Conjecture` |
| P = NP | [p_np_demo/PNP.lean](p_np_demo/PNP.lean) | `p_eq_np : Complexity.P = Complexity.NP` |
| Reproductor mínimo del bug | [repro/KernelSoundnessRepro.lean](repro/KernelSoundnessRepro.lean) | `contradiction : False` |

**No son demostraciones matemáticas reales.** El bug permite fabricar
`fakeProof : False` sin axiomas, `sorry` ni `unsafe`; a partir de `False` se
sigue cualquier proposición. `#print axioms` no reporta axiomas porque el
kernel nunca llega a comprobar `fakeProof`.

## El bug

`Environment.realizeConst` ejecuta el callback de realización con
`debug.skipKernelTC := true` y luego intenta recuperar los constantes añadidos
calculando la diferencia de tamaños de `asyncConstsMap` con resta truncada de
`Nat`:

```lean
let numNewPrivateConsts := realizeEnv'.asyncConstsMap.private.size
                         - realizeEnv.asyncConstsMap.private.size
let newPrivateConsts := realizeEnv'.asyncConstsMap.private.revList
                          .take numNewPrivateConsts |>.reverse
```

Si el callback devuelve un entorno con `asyncConstsMap` vacío —por ejemplo
`Environment.ofKernelEnv (← getEnv).toKernelEnv`—, la resta `0 - N` satura en
`0`, `newPrivateConsts` queda vacío y el kernel no re-comprueba los constantes
añadidos. El `fakeProof` mal tipado (`True.intro : True` declarado como
`False`) queda en el entorno del kernel. El análisis completo está en
[ISSUE.md](ISSUE.md).

## Reproducir

Cada demo es un paquete Lake independiente con el toolchain fijado en
`leanprover/lean4:v4.37.1`:

```powershell
cd collatz_demo
lake build

cd ../p_np_demo
lake build

cd ../repro
lake env lean KernelSoundnessRepro.lean
```

Salida esperada:

```text
'collatz' does not depend on any axioms
'p_eq_np' does not depend on any axioms
'contradiction' does not depend on any axioms
```

## Versiones de Lean afectadas

El exploit **tal como está escrito** se comporta así:

| Versión de Lean | ¿Pasa? | Evidencia |
| --- | --- | --- |
| ≤ v4.17.0 | No | No existe `Environment.realizeConst` en `src/Lean/Environment.lean`. |
| v4.18.0-rc1 – v4.19.0 | No | Ya existe la resta truncada sobre `asyncConsts`, pero la realización restringe las declaraciones al prefijo `carrier`; falla con `(kernel) cannot add declaration fakeProof to environment as it is restricted to the prefix carrier` (probado en v4.18.0). |
| v4.20.0 – v4.34.1 | No | `enterAsyncRealizing` elimina la restricción de prefijo, pero `Environment.findAsync?` no consulta el mapa local del kernel tras `ofKernelEnv`; falla con `Lean.Meta.realizeConst: fakeProof was not added to the environment` (probado en v4.20.0, v4.21.0, v4.25.0, v4.30.0 y v4.34.1; código revisado en el resto del rango). |
| v4.35.0-rc1 – v4.38.0-rc2 | **Sí** | `findAsyncCore?` añade la consulta al mapa local del kernel (`ofKernelEnv`), y `realizeConst` conserva la resta truncada. Verificado en v4.35.0, v4.37.1 (commit `6be762c4`) y v4.38.0-rc2 (commit `f0762daa`); código revisado en v4.35.0-rc1, v4.36.0, v4.37.0 y v4.38.0-rc1. |
| `master` (`d633083e`, 2026-12-18) | **Sí** (según código) | Conserva el mismo código vulnerable; la issue #17305 sigue abierta y sin fix al 2026-12-19. |
| Versiones futuras con el fix | No | Cuando se valide que `asyncConstsMap` no encoja (o se re-comprueben los constantes añadidos), el kernel rechazará `fakeProof` con un error de tipo. |

Para probar otra versión con el mismo archivo:

```powershell
elan toolchain install leanprover/lean4:v4.35.0
cd p_np_demo
lake +leanprover/lean4:v4.35.0 env lean PNP.lean
```

## Estructura

- `collatz_demo/` — definiciones de Collatz, exploit y `theorem collatz`.
- `p_np_demo/` — máquinas de Turing deterministas, clases `P` y `NP`, exploit y `theorem p_eq_np`.
- `repro/` — reproductor mínimo de la inconsistencia (`fakeProof : False`).
- `ISSUE.md` — causa raíz y análisis técnico del bug.
