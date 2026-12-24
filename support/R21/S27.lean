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
namespace R21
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

namespace Cell27

/-- The integer values of z satisfying |u + z| ≤ r. -/
def rowInterval (u r : ℝ) : Finset ℤ :=
  Finset.Icc ⌈-r - u⌉ ⌊r - u⌋

lemma mem_rowInterval {u r : ℝ} {z : ℤ} (h : |u + (z : ℝ)| ≤ r) :
    z ∈ rowInterval u r := by
  rw [rowInterval, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  rcases abs_le.mp h with ⟨hl, hu⟩
  constructor <;> linarith only [hl, hu]

/-- Translating a row does not increase the uniform length bound. -/
lemma card_rowInterval (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((rowInterval u r).card : ℝ) ≤ 1 + 2 * r := by
  have h : ⌈-r - u⌉ ≤ ⌊r - u⌋ + 1 :=
    (Int.ceil_mono (show -r - u ≤ r - u by linarith only [hr])).trans
      (Int.ceil_le_floor_add_one _)
  have he := congrArg (fun n : ℤ ↦ (n : ℝ)) (Int.card_Icc_of_le _ _ h)
  push_cast at he
  unfold rowInterval
  linarith only [he, Int.le_ceil (-r - u), Int.floor_le (r - u)]

/-- Count indices by their distinct integer rows, with a translated interval for each c. -/
theorem row_count {ι : Type*} {S : Set ι} {c d : ι → ℤ} {x L R : ℝ}
    (hinj : Set.InjOn (fun i ↦ (c i, d i)) S) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hc : ∀ i ∈ S, |(c i : ℝ)| ≤ R)
    (hd : ∀ i ∈ S, |(c i : ℝ) * x + (d i : ℝ)| ≤ L) :
    ∃ s : Finset ι, (↑s : Set ι) = S ∧ (s.card : ℝ) ≤ (1 + 2 * R) * (1 + 2 * L) := by
  let C := rowInterval 0 R
  let D : ℤ → Finset ℤ := fun z ↦ rowInterval ((z : ℝ) * x) L
  let T : Finset (Σ _ : ℤ, ℤ) := C.sigma D
  let f : ι → (Σ _ : ℤ, ℤ) := fun i ↦ ⟨c i, d i⟩
  have hf : Set.InjOn f S := by
    intro i hi k hk he
    exact hinj hi hk (congrArg (fun p : (Σ _ : ℤ, ℤ) ↦ (p.1, p.2)) he)
  have hm : Set.MapsTo f S (↑T : Set (Σ _ : ℤ, ℤ)) := by
    intro i hi
    change f i ∈ T
    refine Finset.mem_sigma.mpr ⟨?_, mem_rowInterval (hd i hi)⟩
    exact mem_rowInterval (u := 0) (z := c i) (by simpa only [zero_add] using hc i hi)
  have hs : S.Finite := Set.Finite.of_injOn hm hf T.finite_toSet
  refine ⟨hs.toFinset, hs.coe_toFinset, ?_⟩
  have hcard : hs.toFinset.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · rw [hs.coe_toFinset]
      exact hm
    · rw [hs.coe_toFinset]
      exact hf
  calc
    (hs.toFinset.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
    _ = ∑ z ∈ C, ((D z).card : ℝ) := by rw [show T = C.sigma D from rfl,
      Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _z ∈ C, (1 + 2 * L) :=
      Finset.sum_le_sum fun z _ ↦ card_rowInterval ((z : ℝ) * x) hL
    _ = (C.card : ℝ) * (1 + 2 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + 2 * R) * (1 + 2 * L) :=
      mul_le_mul_of_nonneg_right (card_rowInterval 0 hR) (by linarith only [hL])

#print axioms mem_rowInterval
#print axioms card_rowInterval
#print axioms row_count

end Cell27
end R21
end GoldbachBelowTwo.Hydra051.Independent
