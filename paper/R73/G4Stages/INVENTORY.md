# G4 stage inputs, .3, integration c126ab8a8

All seven requested source sidecars were inspected without edits. Paths below are under `/data1/home/zhuty/results/`; Lean source paths inside them start at `src/GoldbachBelowTwo/`.

| Sidecar | What it supplies | What it does not supply |
| --- | --- | --- |
| `gb170-stage-exact.ky4Yfa90` | `Upper170/TreeStagePZA4Exact.lean:151,163`: exact sample/ref equivalence and signed equality in `InRange` | Analytic limits |
| `gb170-stage-ref-root.KhtGAdKn` | `Upper170/StageRefInputsPZA4Even.lean:60,80`: reference iff stage zero and first four; root is a consumer | Proofs of the reference bounds |
| `gb170-stage0-rank3.GIarqqTP` | `Upper170/Stage0Rank3Reference.lean:55`: signed rank-three correction identity | Upper bound for that signed sum |
| `gb170-pza4-euler-limit.B0NWWsRu` | `Upper170/PZA4EulerLimit.lean:61`: limit of the unpruned Euler product | Pruned signed density limits |
| `gb170-member-g4-stage-close.gNxuLMIt` | `Upper170/G4NoG8Stage5.lean:31`: fifth-stage bound `-1/10^15` from `MertensRSPremise` and actual stage zero; `G4NoG8Credit.lean:108`: exact strict credit test | Stage zero, stages 1–4, positive G8 credit |
| `gb170-stage5-eventual.LAMawEpK` | `Upper170/G4NoG8Stage5Eventually.lean:33`: same fifth-stage bound via eventual Mertens; companion lower-condition and R2FL estimates | Stage zero or first four |
| `gb170-stage5-eventual-mass.uHQIwhOD` | `Upper170/TreeStage5PZA4EventualMass.lean:135,183,237`: mass and error bounds; same source as in eventual bundle | Positive G8 main term or earlier stages |

## Exact blockers

`StageAssembly.lean` gives the precise Lean propositions for the two missing producers, with `g4StageTheta = fun _ ↦ 233 / 384`, the shared `g4EulerScale`, and the physical reference density:

```lean
EvUpperEven (fun N ↦ pza4RefStageDensity g4StageTheta N 0) I0Real g4EulerScale

∀ k < 4, EvLowerEven (fun N ↦ pza4RefStageDensity g4StageTheta N k -
  pza4RefStageDensity g4StageTheta N (k + 1)) (g4StageCredit k) g4EulerScale
```

1. **Stage zero.** The strongest local reduction located is `gb170-active-rank3.iZdNu7Y3/src/GoldbachBelowTwo/Upper170/ActiveRankThreeCorrection.lean:64`. It still needs the following bound at the limiting scale:

   ```lean
   EvUpperEven (fun N ↦ ∑ T ∈ activeStage0Triples N (233 / 384),
     physicalRankThreeDelta N (233 / 384) T)
     (I1Zhu.I1Real + I3c.I3cReal + I3c.I3tBound + 2 * (KPrice170.uZhu : ℝ) + 1 / 500)
     (fun _ ↦ leafEulerLimitScale)
   ```

   `gb170-physical-middle.ByB8PqN2/src/GoldbachBelowTwo/Upper170/PhysicalMiddleWindow.lean:62` bounds the discarded part by `leafEulerLimitScale/1000000` but leaves the middle signed sum. The scale transport, if using this route, is via `gb170-ordinary-actual-theta.k2jj78Tg/src/GoldbachBelowTwo/Upper170/LeafEulerScale.lean:27,163`: the moving scale is definitionally the same. `TreeStage0RealCert.lean:24` only proves a numerical inequality for the integral expression `I0Real`; it is not a theorem on the physical stage density.
2. **First four.** Specialize the second statement at `k = 0, 1, 2, 3` with the respective numerators below. Source interface: `StageRefInputsPZA4Even.lean:80`; the ledger and rank labels come from pinned `TreeStagePiecesD.lean:38,60` and `ExcludedStageRS.lean:37`. `TreeStage1Slices.lean:59` still asks for slice bounds; `gb170-upstream-g4-rank6.QmPtfMg5/src/GoldbachBelowTwo/Upper170/UpstreamStageRank6.lean:226` proves a signed identity for `k = 2` but no lower limit. A receipt is not a proof of any of the four bounds.
3. **Band route.** `TreeStageRefPruned.lean:222` would need `EvUpper bandMassPZA4 0 g4EulerScale`, in addition to all-N bounds. The exact `InRange` identities bypass this obligation for `StageInputsPZA4Even`; they do not bypass 1 or 2.

## Credit

For the no-G8 assembly the proposed numerators of `I 0` through `I 4` are `[31489324427750, 22151785559228, 7498788642322, 880630758098, -1]`, with denominator `10^15`. The first four are the RS subtotals grouped by actual stage, **conditional on the bounds being proved**. The exact sum is `62020529387397 / 10^15`, versus `Bad170D.creditsRS.sum / 10^15 = 62023080454886 / 10^15`: a deficit of `2551067489 / 10^15`. At c3500 this makes the strict test equivalent to `3502551067489 / 10^15 < IL`. Even the gross prefix receipt `3500000813023 / 10^15` is below this by `2550254466 / 10^15`. This comparison concerns the booking justified by that receipt, not an upper bound on the actual leaf drop. No leaf bound is claimed here.
