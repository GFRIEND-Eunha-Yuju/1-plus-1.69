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

## Direct source scan of the current main tree

A source-only scan of the current main tree found exactly four references to rank7Rounded. They are its definition, creditGate_rank7Rounded, the FinalBinders.G4Stages declaration, and the RootFinalCond consumer. No producer theorem refers to rank7Rounded.

H03 occurs only at its definition and at the two Hbox consumer binders. The selector-indexed h03 binder occurs in the R2-FL, Hbox, Mass8, No-G8, and R2-PZA4 assembly theorems. The exact target assembly theorem stageInputsPZA4Even_of_R2FL_main receives h03 and hmain as inputs and returns StageInputsPZA4Even.

The nine direct StageInputsPZA4Even assembly conclusions in the source are stageInputsPZA4Even_of_R2FL_main, stageInputsPZA4Even_of_R2FL_inf, stageInputsPZA4Even_of_R2FL_box, stageInputsPZA4Even_of_R2FL_Phi, stageInputsPZA4Even_of_R2FL_wts, stageInputsPZA4Even_of_R2FL_tent, stageInputsPZA4Even_of_R2_main, stageInputsPZA4Even_of_R2FL_noG8, and stageInputsPZA4Even_of_R2. Each has an analytic or certificate input for stage zero and the first four increments. None directly supplies the final G4FreeWitness.rank7Rounded function.
