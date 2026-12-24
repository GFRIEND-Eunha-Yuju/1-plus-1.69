import ExtendR26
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
namespace R26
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
namespace MixR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26
variable (J : Incident q)
def mask (S : Set ℝ) (b : ℝ → ι → ℂ) (t : ℝ) (j : ι) := S.indicator (fun x => b x j) t
def Global (b : ℝ → ι → ℂ) := ∀ j, MemLp (fun t => b t j) 2 volume

theorem union (s : Band S) (t : Band T) : Band (S ∪ T) := by
  obtain ⟨N,hn⟩ := s.seg.2
  obtain ⟨M,hm⟩ := t.seg.2
  obtain ⟨u,hu,h1⟩ := s.sep
  obtain ⟨v,hv,h2⟩ := t.sep
  refine ⟨⟨s.seg.1.union t.seg.1,N+M,union_subset ?_ ?_⟩,min u v, lt_min hu hv,union_subset
    (h1.trans (Ici_subset_Ici.mpr (min_le_left _ _))) (h2.trans (Ici_subset_Ici.mpr (min_le_right _ _)))⟩
  · exact hn.trans (Icc_subset_Icc (by push_cast; linarith) (by push_cast; linarith))
  · exact hm.trans (Icc_subset_Icc (by push_cast; linarith) (by push_cast; linarith))
theorem maskMode (b : ℝ → J.ι → ℂ) (z : ℍ) (t : ℝ) :
    SpectrumR25.mode J (mask S b) t z = S.indicator (fun x => SpectrumR25.mode J b x z) t := by
  by_cases h : t ∈ S <;> simp [SpectrumR25.mode,mask,h]

theorem shift (b : ℝ → J.ι → ℂ) (hs : Band S) (ht : S ⊆ T) :
    SpectrumR25.wave J (mask S b) T = SpectrumR25.wave J b S := by
  funext z
  simp_rw [SpectrumR25.wave,maskMode,setIntegral_indicator hs.seg.1, inter_eq_self_of_subset_right ht]

theorem mode_add (b d : ℝ → J.ι → ℂ) (z : ℍ) (t : ℝ) :
    SpectrumR25.mode J (b + d) t z = SpectrumR25.mode J b t z + SpectrumR25.mode J d t z := by
  simp [SpectrumR25.mode,add_mul,Finset.sum_add_distrib]

theorem scale (b : ℝ → J.ι → ℂ) (S : Set ℝ) (a : ℂ) :
    SpectrumR25.wave J (a • b) S = a • SpectrumR25.wave J b S := by
  have eq (z : ℍ) (t : ℝ) : SpectrumR25.mode J (a • b) t z = a * SpectrumR25.mode J b t z := by
    simp [SpectrumR25.mode, Finset.mul_sum, mul_assoc]
  funext z
  simp only [SpectrumR25.wave, eq, integral_const_mul, Pi.smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

#print axioms union
#print axioms shift
#print axioms mode_add
#print axioms scale
end MixR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
