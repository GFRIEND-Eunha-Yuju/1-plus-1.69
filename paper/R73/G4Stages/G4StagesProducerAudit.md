# G4Stages producer audit

## Target

`FinalBinders.G4Stages` is the target

```lean
StageInputsPZA4Even (fun _ => 233 / 384)
  g4EulerScale I0Real G4FreeWitness.rank7Rounded
```

## Assembly routes checked

`StageRefInputsPZA4Even.lean` proves exact sample-free equivalences. It converts the selector-indexed obligations into one reference stage-zero upper estimate and four reference lower estimates. It supplies the selector transport and the identities. It does not supply either analytic estimate.

`TreeStage5R2FLPZA4.lean` supplies `stageInputsPZA4Even_of_R2FL_main`. Its inputs include `h03` for every legal selector and `hmain` for every legal selector. The theorem is an assembly consumer.

`TreeStage5R2FLBox.lean`, `TreeStage5HboxInf.lean`, `TreeStage5HboxTent.lean`, `TreeStage5Mass8PZA4.lean`, `TreeStage5NoG8.lean`, and `TreeStage5R2PZA4.lean` were checked as alternative assemblies. Each still consumes `h03` or `H03`. The box and tent routes add a box, integral, or tent-family certificate.

`G4NoG8Stage5.lean` and `G4NoG8Stage5Eventually.lean` produce only the fifth-stage lower estimate from a stage-zero upper estimate. They do not produce stage zero or the first four increments.

`ActiveRankThreeCorrection.lean` produces the stage-zero reference bound from `hActive`. The required `hActive` estimate for the physical signed rank-three correction has no producer in the inspected sidecars.

`UpstreamStageRank6.lean` proves an exact identity for the k=2 increment. It gives no `EvLowerEven` lower bound. The compact rank-six route `G4K2_of_compact` consumes `G4RankSixCompactBound`, and `K2Obstruction` shows that the empty compact table fails the required gross score.

## Producer search result

No inspected source gives a theorem whose conclusion is the target reference `EvUpperEven` stage-zero estimate or all four target `EvLowerEven` reference estimates without an analytic hypothesis. The occurrences named `h03`, `hmain`, `hActive`, `hbox`, `hJ`, and `hΦ` are inputs to assembly theorems.

## Credit mismatch

R73 `G4ProducerABI` records the reference assembly credit

```lean
[31489324427750, 22151785559228, 7498788642322, 880630758098, -1] / 10^15
```

The final binder uses `G4FreeWitness.rank7Rounded`. At `k = 3` the values are

```text
R73 g4StageCredit       = 880630758098 / 10^15
Final rank7Rounded      = 44 / 10000
Final minus R73         = 3519369241902 / 10^15
```

`G4StagesMismatchAudit.lean` proves these equalities and the strict inequality in Lean. Its fresh build log records only `propext`, `Classical.choice`, and `Quot.sound`, followed by `PASS_G4STAGE_MISMATCH_AUDIT`.

## Conclusion

The selector assembly was not the missing piece. The remaining G4 obligation is a genuine analytic producer problem, with an additional credit mismatch between the R73 audit ABI and `FinalBinders.G4Stages`. The current files do not close `G4Stages`.
