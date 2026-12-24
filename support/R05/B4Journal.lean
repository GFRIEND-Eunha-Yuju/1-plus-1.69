import Page151
import B4Tail
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

namespace B4
open GoldbachBelowTwo.Hydra051 Article4
variable {q m : ℕ} {T ε : ℝ}

/-- A restricted citation on the paper's own basis, at integer radii only.
The indexing, level and Fourier normalization have no dependence on Selected39. -/
def JournalTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ Y : ℕ, 1 ≤ Y →
    ∀ m : ℕ, 1 ≤ m → (q:ℝ) * (Y:ℝ)^2 < (m:ℝ)^(25/32:ℝ) →
    ∃ F : Review207.Budget.Fold.Journal.Family, PeterssonONB q F ∧
      ∀ S : Finset ℕ, (∀ i, i ∈ S ↔ ‖spec (F.ev i)‖ ≤ (Y:ℝ)) →
      moment F.ev F.form S m ≤
        C * ((q:ℝ) * Y * m)^ε * (Y:ℝ)^2 * (m:ℝ)^(2*(7/64):ℝ)

theorem restrict215 (h : Printed215) : JournalTail := by
  intro d hd
  obtain ⟨C,hC⟩ := h d hd
  exact ⟨C, fun q hq Y hY m hm _ ↦ hC q hq Y (by exact_mod_cast hY) m hm⟩

theorem monotone_window {A : Book} (a : AtM A q 1) {U : ℝ}
    (hT : 1 ≤ T) (le : T ≤ U) (m : ℕ) :
    moment A.ev A.form (mc17 a.basis.discrete T) m ≤
    moment A.ev A.form (mc17 a.basis.discrete U) m := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact (mc17_iff a.basis.discrete (a.basis.pos i) (hT.trans le)).mpr
      (((mc17_iff a.basis.discrete (a.basis.pos i) hT).mp hi).trans le)
  · intro i _ _
    rw [(cosh_weight (a.basis.pos i)).1]
    exact div_nonneg (by positivity) (inv_pos.mpr (weight_pos_of_pos (a.basis.pos i))).le

theorem finite_of_journal (s : P39.Selected39) (src : JournalTail) : Finite215 s := by
  intro d hd
  obtain ⟨M,hM,sp⟩ := spike_bound s hd
  obtain ⟨C,hC⟩ := src d hd
  let D := max C (2*M)
  have hD : 0 ≤ D := le_trans (by positivity : 0 ≤ 2*M) (le_max_right _ _)
  refine ⟨D * (2:ℝ)^d * 4, ?_⟩
  intro q hq T hT m hm
  let Y := ⌈T⌉₊
  have ty : T ≤ (Y:ℝ) := Nat.le_ceil _
  have hy := hT.trans ty
  have ht : 0 < T := zero_lt_one.trans_le hT
  have yt : (Y:ℝ) ≤ 2*T := by
    have hy' : (Y:ℝ) < T + 1 := Nat.ceil_lt_add_one ht.le
    linarith
  refine (monotone_window (refAt s q) hT ty m).trans ?_
  calc
    _ ≤ D * ((q:ℝ)*Y*m)^d * (Y:ℝ)^2 * (m:ℝ)^(2*(7/64):ℝ) := by
      rcases lt_or_ge ((q:ℝ)*(Y:ℝ)^2) ((m:ℝ)^(25/32:ℝ)) with hi|lo
      · obtain ⟨F,h,bd⟩ := hC q (NeZero.pos q) Y (by exact_mod_cast hy) m hm hi
        obtain ⟨S,hs,e⟩ := transport s h hy hm
        exact (e.trans_le (bd S hs)).trans (by gcongr; exact le_max_left _ _)
      · refine (sp q Y hy m hm).trans ((mul_le_mul_of_nonneg_left
          (absorb (NeZero.pos q) hy hm hd lo) hM.le).trans ?_)
        calc
          _ = (2*M) * ((q:ℝ)*Y*m)^d * (Y:ℝ)^2 * (m:ℝ)^(2*(7/64):ℝ) := by ring
          _ ≤ _ := by gcongr; exact le_max_right _ _
    _ ≤ D * ((q:ℝ)*(2*T)*m)^d * (2*T)^2 * (m:ℝ)^(2*(7/64):ℝ) := by gcongr
    _ = _ := by
      rw [show (q:ℝ)*(2*T)*m = 2*((q:ℝ)*T*m) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      ring

theorem ens215_of_journal (s : P39.Selected39) (src : JournalTail) : MichelA13.ENS215 :=
  ens215_of_finite s (finite_of_journal s src)

#print axioms restrict215
#print axioms monotone_window
#print axioms ens215_of_journal
end B4
end GoldbachBelowTwo.Hydra051.Independent
