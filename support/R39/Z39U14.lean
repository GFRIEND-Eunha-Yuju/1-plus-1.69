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
namespace R39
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
namespace Lemma14
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem wave_ortho {q : ℕ} [NeZero q] (A : Frame q true) {X : ℍ → ℂ}
    (hx : Space23.Good q X) (ho : ∀ o, SpectrumR25.Orthogonal A o) (N : ℕ) :
    let W := fun z =>
      (SpectrumR25.wave A.J (BisectR25.reflected A.J X)
          (Icc (-(N : ℝ)) N ∩ SpectrumR25.side true) z +
        SpectrumR25.wave A.J (BisectR25.reflected A.J X)
          (Icc (-(N : ℝ)) N ∩ SpectrumR25.side false) z) / 2
    MemLp W 2 (areaAt q) ∧ ∀ i, (∫ z, A.C.form i z * conj (W z) ∂areaAt q) = 0 := by
  let B := Icc (-(N : ℝ)) N
  let b := BisectR25.reflected A.J X
  let w (o : Bool) := SpectrumR25.wave A.J b (B ∩ SpectrumR25.side o)
  have hb : SpectrumR25.Sq B b :=
    fun j ↦ ((UpperR25.upper A hx ho).2.1 j).star.restrict B
  have hp (o : Bool) := (ho o).packet b (B ∩ SpectrumR25.side o)
    ⟨measurableSet_Icc.inter (SpectrumR25.side_meas o), N, inter_subset_left⟩
    inter_subset_right (SpectrumR25.sq_sub hb inter_subset_left)
  have hw (o : Bool) : MemLp (w o) 2 (areaAt q) := (hp o).2.1
  constructor
  · simp only [div_eq_mul_inv]
    exact ((hw true).add (hw false)).mul_const (2 : ℂ)⁻¹
  · intro i
    have hi (o : Bool) : Integrable (fun z ↦ A.C.form i z * conj (w o z)) (areaAt q) :=
      (R25.Lemma07.cusp_L2 A.C i).integrable_mul (hw o).star
    have hz (o : Bool) : (∫ z, A.C.form i z * conj (w o z) ∂areaAt q) = 0 :=
      (hp o).2.2.2 i
    change (∫ z, A.C.form i z * conj ((w true z + w false z) / 2) ∂areaAt q) = 0
    simp only [map_div₀, map_add, ← mul_div_assoc, mul_add]
    rw [integral_div, integral_add (hi true) (hi false), hz true, hz false, add_zero, zero_div]

#print axioms wave_ortho

end Lemma14
end R39
end GoldbachBelowTwo.Hydra051.Independent
