import StageAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GoldbachBelowTwo.Upper170.TrackG

open Finset TreeMass.Sample TreeMass.Stage5

def G4ReferenceProducer : Prop :=
  And G4StageZeroBound G4FirstFourBounds

theorem selector_inputs_of_reference_producer
    (hBase : I0Real <= 7) (hRef : G4ReferenceProducer) :
    StageInputsPZA4Even g4StageTheta g4EulerScale I0Real g4StageCredit :=
  g4_stage_inputs_of_reference_bounds hBase hRef.1 hRef.2

theorem reference_producer_iff_stage_inputs
    (hBase : I0Real <= 7) :
    Iff (StageInputsPZA4Even g4StageTheta g4EulerScale I0Real g4StageCredit)
      G4ReferenceProducer := by
  constructor
  · intro h
    refine And.intro ?_ ?_
    · apply (stage0UpperPZA4Even_iff_ref g4StageTheta g4EulerScale I0Real).1
      intro sel hs
      exact (h sel hs).1
    · apply (firstFourStageInputsPZA4Even_iff_ref g4StageTheta
        g4EulerScale g4StageCredit).1
      intro sel hs k hk
      exact (h sel hs).2 k (by omega)
  · intro h
    exact selector_inputs_of_reference_producer hBase h

#print axioms selector_inputs_of_reference_producer
#print axioms reference_producer_iff_stage_inputs

end GoldbachBelowTwo.Upper170.TrackG
