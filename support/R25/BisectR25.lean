import SpectrumR25
import CuspPatch24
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
namespace R25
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
namespace BisectR25
open SpectrumR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {ι : Type} [Fintype ι] {S T : Set ℝ}

def reflected (J : Incident q) (X : ℍ → ℂ) (t : ℝ) (j : J.ι) := conj (e J X t j)
def left (C : Spatial.CuspBasis q) (X : ℍ → ℂ) (i : ℕ) := conj (d C X i)
def W (A : Frame q true) (hx : Space23.Good q X) (N : ℕ) := Trunc24.window A hx N

theorem seg (A : Frame q true) (hx : Space23.Good q X) (N : ℕ) :
    SpectrumR25.segment (W A hx N) :=
  ⟨(Trunc24.cover A hx).measurableSet N,N,inter_subset_left⟩

theorem integrable_energy {b : ℝ → ι → ℂ} (hb : SpectrumR25.Sq S b) :
    IntegrableOn (SpectrumR25.energy b) S :=
  integrable_finsetSum _ (f := fun j t => ‖b t j‖^2)
    (fun j _ => (hb j).integrable_norm_pow (by norm_num))

theorem pair_regular (A : Frame q true) (hx : Space23.Good q X) :
    ∀ᵐ t : ℝ, ∀ j, Space23.dual q (fun z => A.J.E j z (spectral t)) X := by
  rw [ae_all_iff]
  intro j
  filter_upwards [Part06.eis_reg A j] with t h
  exact hx.test _ h.1 h.2

theorem split_integral (K : ℝ → ℂ) (hK : IntegrableOn K S) (hT : MeasurableSet T) :
    (∫ t in S ∩ T, K t) + (∫ t in S ∩ Tᶜ, K t) = ∫ t in S, K t := by
  have t := integral_add_compl (μ := volume.restrict S) hT hK
  rw [Measure.restrict_restrict hT, Measure.restrict_restrict hT.compl,
    inter_comm T, inter_comm Tᶜ] at t
  exact t

theorem phase (A : Frame q true) (hx : Space23.Good q X) (N : ℕ)
    (h : ∀ o, SpectrumR25.Orthogonal A o) (hb : SpectrumR25.Sq (W A hx N) (reflected A.J X)) :
    ∀ᵐ z ∂areaAt q,
      Adapt24.partialSum A.C A.J X (W A hx) N z =
        (SpectrumR25.series A (left A.C X) N (reflected A.J X) (W A hx N ∩ SpectrumR25.side true) z +
        SpectrumR25.series A (left A.C X) N (reflected A.J X) (W A hx N ∩ SpectrumR25.side false) z) / 2 := by
  let B := W A hx N
  let b := reflected A.J X
  have ht (o : Bool) := ((h o).packet b (B ∩ SpectrumR25.side o)
    (sub_segment (seg A hx N) ((seg A hx N).1.inter (side_meas o)) inter_subset_left)
    inter_subset_right (sq_sub hb inter_subset_left)).1
  filter_upwards [ht true,ht false] with z u v
  have hi : IntegrableOn (fun t => SpectrumR25.mode A.J b t z) B := by
    simpa [SpectrumR25.side,← inter_union_distrib_left] using (integrableOn_union.mpr ⟨u,v⟩)
  have eq := split_integral _ hi (side_meas true)
  have h0 : SpectrumR25.side false = (SpectrumR25.side true)ᶜ := rfl
  have div : (1 / (4 * Real.pi) : ℂ) = (SpectrumR25.factor : ℂ)/2 := by
    exact_mod_cast scale.symm
  unfold SpectrumR25.series SpectrumR25.wave
  rw [h0]
  change Packet24.D A.C X N z +
    (1 / (4 * Real.pi) : ℂ) * (∫ t in B, SpectrumR25.mode A.J b t z) = _
  rw [div, ← eq]
  change SpectrumR25.disc A.C (left A.C X) N z +
    (↑SpectrumR25.factor / 2 : ℂ) * _ = _
  dsimp only [B,b]
  ring

#print axioms seg
#print axioms integrable_energy
#print axioms pair_regular
#print axioms split_integral
#print axioms phase
end BisectR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
