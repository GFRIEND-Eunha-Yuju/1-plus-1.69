import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Lemma17
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- The frame alone gives automorphy, even after restricting the spectral integral. -/
theorem residual_auto {q : ℕ} [NeZero q] (A : Frame q true)
    (hj : A.J = FixedR33.incident q) {X : ℍ → ℂ} (hx : Space23.Good q X)
    (o : Bool) (N : ℕ) :
    Space23.invariant q (SpectrumR25.series A (BisectR25.left A.C X) N
      (BisectR25.reflected A.J X) (WavesR38.box N ∩ SpectrumR25.side o)) := by
  intro γ hγ z
  have hd : SpectrumR25.disc A.C (BisectR25.left A.C X) N (γ • z) =
      SpectrumR25.disc A.C (BisectR25.left A.C X) N z := by
    unfold SpectrumR25.disc
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(Part07.disc_reg A i).2 γ hγ z]
  have he : ∀ᵐ t : ℝ, ∀ j : A.J.ι,
      A.J.E j (γ • z) (spectral t) = A.J.E j z (spectral t) := by
    rw [ae_all_iff]
    intro j
    filter_upwards [Part06.eis_reg A j] with t ht
    exact ht.2 γ hγ z
  unfold SpectrumR25.series SpectrumR25.wave
  rw [hd]
  apply congrArg (fun v : ℂ => SpectrumR25.disc A.C (BisectR25.left A.C X) N z +
    (SpectrumR25.factor : ℂ) * v)
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [he] with t ht
  unfold SpectrumR25.mode
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht j]

#print axioms residual_auto

/-- The canonical incident family is jointly continuous, giving measurable coefficients
and a measurable integral on the chosen half of the box. -/
theorem residual_meas {q : ℕ} [NeZero q] (A : Frame q true)
    (hj : A.J = FixedR33.incident q) {X : ℍ → ℂ} (hx : Space23.Good q X)
    (o : Bool) (N : ℕ) :
    Measurable (SpectrumR25.series A (BisectR25.left A.C X) N
      (BisectR25.reflected A.J X) (WavesR38.box N ∩ SpectrumR25.side o)) := by
  have hd : Measurable (SpectrumR25.disc A.C (BisectR25.left A.C X) N) := by
    unfold SpectrumR25.disc
    refine Finset.measurable_fun_sum (Finset.range N) fun i _ => ?_
    exact measurable_const.mul (Part07.disc_reg A i).1.measurable
  have hE := (FixedR33.properties q).2
  have he (j : (FixedR33.incident q).ι) :
      Measurable (fun t => Columns23.e (FixedR33.incident q) X t j) := by
    have hX : Measurable (fun p : ℝ × ℍ => conj (X p.2)) :=
      Complex.continuous_conj.measurable.comp (hx.meas.comp measurable_snd)
    have h := ((hE j).measurable.comp measurable_swap).mul hX
    exact (h.stronglyMeasurable.integral_prod_right' (ν := areaAt q)).measurable
  have hm : Measurable (fun p : ℍ × ℝ =>
      SpectrumR25.mode A.J (BisectR25.reflected A.J X) p.2 p.1) := by
    rw [hj]
    unfold SpectrumR25.mode BisectR25.reflected
    refine Finset.measurable_fun_sum Finset.univ fun j _ => ?_
    exact (Complex.continuous_conj.measurable.comp ((he j).comp measurable_snd)).mul
      (hE j).measurable
  have hi := (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (WavesR38.box N ∩ SpectrumR25.side o))).measurable
  have hf : Measurable (fun _ : ℍ => (SpectrumR25.factor : ℂ)) := measurable_const
  exact hd.add (hf.mul hi)

#print axioms residual_meas

end Lemma17
end R40
end GoldbachBelowTwo.Hydra051.Independent
