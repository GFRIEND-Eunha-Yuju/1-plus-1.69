import Page151
import B5Range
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
namespace B5
open WitnessMove Paper39
variable {q k m T : ℕ} {H G : HolData}
open P39
/-- On this range the Petersson large sieve alone suffices. -/
theorem short215 (s : Selected39) (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ hq : 0 < q, ∀ T : ℕ, 2 ≤ T →
      ∀ m : ℕ, 0 < m → m ≤ 2*q*T^2 →
        qMoment (basis s q hq) T m ≤ C * (m:ℝ)^d * (T:ℝ)^2 := by
  obtain ⟨C,hC,w⟩ := singleton_bound s d hd
  refine ⟨2*C, by positivity, fun q hq T ht m hm h => ?_⟩
  exact (w q hq T ht m hm).trans ((mul_le_mul_of_nonneg_left
    (short_arithmetic hq ht hm h hd) hC).trans_eq (by ring))

/-- The only residual coefficient estimate: dyadic cutoffs, long indices. -/
def Tail215 (s : Selected39) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C : ℝ, ∀ q : ℕ, ∀ hq : 0 < q, ∀ n : ℕ,
    let T : ℕ := 2^(n+1)
    ∀ m : ℕ, 2*q*T^2 < m →
      qMoment (basis s q hq) T m ≤ C * (m:ℝ)^d * (T:ℝ)^2

theorem window_mono (H : HolData) (m : ℕ) : Monotone (fun T => qMoment H T m) := by
  intro T U h
  unfold qMoment
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hk
    obtain ⟨hl,ht⟩ := Finset.mem_Icc.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,ht.trans h⟩,he⟩
  · intro k _ _
    positivity

theorem power_window (ht : 2 ≤ T) : ∃ n : ℕ, T ≤ 2^(n+1) ∧ 2^(n+1) ≤ 2*T := by
  have hT : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hT (by norm_num : (1:ℝ) < 2)
  refine ⟨n,by exact_mod_cast hn'.le,?_⟩
  have he : 2^n ≤ T := by exact_mod_cast hn
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ he

/-- Recover every window and all indices using s only in the short range.
No level or window factor in the epsilon power is needed. -/
theorem uniform215 (s : Selected39) (tail : Tail215 s) (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ hq : 0 < q, ∀ T : ℕ, 2 ≤ T →
      ∀ m : ℕ, 0 < m → qMoment (basis s q hq) T m ≤ C * (m:ℝ)^d * (T:ℝ)^2 := by
  obtain ⟨A,hA,u⟩ := short215 s d hd
  obtain ⟨B,v⟩ := tail d hd
  have hc := hA.trans (le_max_left A B)
  refine ⟨4*max A B, by positivity, fun q hq T ht m hm => ?_⟩
  obtain ⟨n,hn,hb⟩ := power_window ht
  let U : ℕ := 2^(n+1)
  have hU : 2 ≤ U := ht.trans hn
  have hz : (U:ℝ) ≤ 2*(T:ℝ) := by exact_mod_cast hb
  refine (window_mono (basis s q hq) m hn).trans ?_
  calc
    _ ≤ max A B * (m:ℝ)^d * (U:ℝ)^2 := by
      rcases le_or_gt m (2*q*U^2) with h|h
      · exact (u q hq U hU m hm h).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
      · exact (v q hq n m h).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
    _ ≤ max A B * (m:ℝ)^d * (2*(T:ℝ))^2 := by gcongr
    _ = _ := by ring

theorem upper_of_tail (s : Selected39) (tail : Tail215 s) : Upper215 := by
  apply upper_of_bare s
  intro d hd
  obtain ⟨C,hC,w⟩ := uniform215 s tail d hd
  refine ⟨C,fun q hq T ht m hm => (w q hq T ht m hm).trans ?_⟩
  have hqt : (1:ℝ) ≤ (q:ℝ)*T := by
    exact_mod_cast (show 1 ≤ q*T from Nat.mul_pos hq (by omega))
  have hx : (m:ℝ) ≤ (q:ℝ)*T*m := le_mul_of_one_le_left (by positivity) hqt
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hx hd.le) hC) (by positivity)

theorem tail_of_bare (s : Selected39) (h : Bare215 s) : Tail215 s := by
  intro d hd
  obtain ⟨C,w⟩ := h (d/2) (by positivity)
  refine ⟨max C 0,fun q hq n => ?_⟩
  intro T
  have ht : 2 ≤ T := by
    unfold T
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  intro m hlong
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hlong
  have hqt : q*T ≤ m := by
    refine le_trans ?_ hlong.le
    change q*T ≤ 2*q*T^2
    have hT : T ≤ T^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.mul_le_mul (by omega) hT
  have hr : (q:ℝ)*T*m ≤ (m:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqt) (by positivity)
  have hp := Real.rpow_le_rpow (by positivity) hr (show 0 ≤ d/2 by positivity)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg m),
      show ((2:ℕ):ℝ)*(d/2) = d by push_cast; ring] at hp
  exact (w q hq T ht m hm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_left _ _) hp (by positivity) (le_max_right _ _)) (by positivity))

theorem tail_iff (s : Selected39) : Tail215 s ↔ Upper215 :=
  ⟨upper_of_tail s, fun h => tail_of_bare s (bare_of_upper s h)⟩

end B5
end GoldbachBelowTwo.Hydra051.Independent
