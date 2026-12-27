# G4Stages producer audit

This directory records the exact producer boundary for the G4 stage-input binder.

## Verified Lean boundary

The following file was freshly compiled with Lean 4.36.0, commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, through the guarded integration
closure used by the G4 source package.

- G4ProducerABI.lean
- G4ProducerABI.log

The replay reports only the standard kernel axioms
propext, Classical.choice, and Quot.sound.

The checked definition is

    G4ReferenceProducer :=
      G4StageZeroBound and G4FirstFourBounds

where the two obligations are exactly

    EvUpperEven
      (fun N => pza4RefStageDensity g4StageTheta N 0)
      I0Real g4EulerScale

and

    forall k < 4,
      EvLowerEven
        (fun N => pza4RefStageDensity g4StageTheta N k -
          pza4RefStageDensity g4StageTheta N (k + 1))
        (g4StageCredit k) g4EulerScale

The checked theorem reference_producer_iff_stage_inputs proves that this
sample-free pair is equivalent to the full selector-indexed
StageInputsPZA4Even, once the existing no-G8 fifth-stage theorem is used.
The theorem selector_inputs_of_reference_producer produces every selector
EvUpperEven stage-zero input and every selector EvLowerEven first-four
input from the pair.

## What is an actual producer

StageAssembly.lean is the real conditional assembly. It consumes
hZero : G4StageZeroBound and hFirstFour : G4FirstFourBounds, then uses the
exact reference identities and stage5_evLower_pza4_noG8_of_stage0 to build
all selector inputs.

The following are genuine consumers or arithmetic certificates.

- stage0UpperPZA4Even_iff_ref
- firstFourStageInputsPZA4Even_iff_ref
- stage5_evLower_pza4_noG8_of_stage0
- G4FreeWitness.creditGate_rank7Rounded

The numeric creditGate theorem proves an arithmetic inequality only. It does
not produce either reference analytic bound.

## Remaining open producer obligations

No checked source sidecar in this audit contains a theorem whose conclusion is
G4ReferenceProducer. The unresolved analytic producers are

1. the stage-zero upper bound at I0Real
2. the four first-four lower bounds at g4StageCredit 0, 1, 2, and 3

The historical G4FirstFourStatement.lean makes the four missing statements
explicit as G4RankFourBound, G4RankFiveBound, G4RankSixBound, and
G4RankSevenBound. These are proposition declarations with no producer
attached. AggREG.lean proves a conditional aggregation theorem for rank six,
but still requires a selected family, a same-tree inequality, and a gross
lower estimate.

The stage credit arithmetic has deficit

    2551067489 / 10^15

between the RS total and the proposed five stage credits. In particular, the
zero-leaf strict credit gate fails by exact rational arithmetic. A nominal
c3500 prefix certificate therefore cannot be promoted to the missing analytic
producer.

## Audit classification

This directory is a producer-boundary audit and a compiled conditional bridge.
It does not claim G4Stages is closed, and it does not claim the final
1+1.699998 theorem is closed. No unreviewed external theorem was added.

## Rank-six minimum obstruction

The k=2 first-four bound has a conditional bridge in G4K2.lean named
G4K2_of_compact. It reduces the target to the compact rank-six table
certificate. K2Obstruction.lean proves that the empty table fails the exact
gross score and that the advertised exterior allowance still fails. The
missing certificate must provide a disjoint admitted rank-six box table,
local admission, kernel minorants, integral enclosures, and gross score at
least

    7498788642322 / 10^15 + 1 / 10^60 + 5 / 10^55.

This is a concrete producer obligation, rather than a selector wrapper.

## R2 route distinction

The generic theorem stageInputsPZA4Even_of_R2_main has h03 and hmain as
explicit arguments. The companion bounds hmass8_PZA4 and hbad_PZA4_3000 are
real producers for the mass8 and badLoss8 arguments. No source theorem found
in the audited sidecars produces the R2 h03 reference pair or the R2 mainR2
lower bound. The public G4 assembly uses the no-G8 route instead, so its
fifth-stage input is supplied by stage5_evLower_pza4_noG8_of_stage0 and the
same five analytic reference obligations remain.
