import Page151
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
namespace B3
open Paper39 WitnessMove
open Review207.Budget.Fold.Print (root)

/-- The common bound at infinity after taking the trivial character. -/
def majorant (q n : ℕ) (T d : ℝ) : ℝ :=
  T^2 + ((q:ℝ)*n*T)^d * Real.sqrt (q.gcd n) * Real.sqrt n / q

/-- Only a finite cover of the *open* Maaß window is needed. The column
    identity is required only inside that open window. -/
def T17Window (q n N : ℕ) (d M H : ℝ) : Prop :=
  ∃ (F : Maa) (K : HolData) (S : Finset ℕ),
    (table F K).BasisAt q ∧ Petersson (areaAt q) q K ∧
    (∀ i, ‖spec (F.ev i)‖ < (N:ℝ) → i ∈ S) ∧
    (∀ i, ‖spec (F.ev i)‖ < (N:ℝ) → ∀ w : ℍ,
      Z216.Fold.Print.T17.mode (lineAt (F.form i) w) n =
        F.rhoW i 1 n * (2 * (Real.sqrt n : ℂ)) * Z216.Fold.Print.T17.radial (spec (F.ev i)) n w) ∧
    (∑ i ∈ S, (n:ℝ) * ‖F.rhoW i 1 n‖^2 / (Complex.cosh (Real.pi * spec (F.ev i))).re) ≤
      M * majorant q n N d ∧
    (∑ i ∈ hc17 (table F K) N, ((i.1.val-1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2)) /
          holoScale i.1.val n‖^2 * n) ≤ H * majorant q n N d

/-- Only the two discrete estimates of T17, p.153, for sufficiently large
    natural windows. Constants and threshold are uniform in level and mode. -/
def T17Nat : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (M H : ℝ) (A : ℕ), ∀ q : ℕ, 1 ≤ q →
    ∀ N : ℕ, A < N → ∀ n : ℕ, 0 < n → T17Window q n N d M H

def T17Dyadic : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (M H : ℝ) (A : ℕ), ∀ q : ℕ, 1 ≤ q →
    ∀ k : ℕ, A < 2^k → ∀ n : ℕ, 0 < n → T17Window q n (2^k) d M H

theorem dyadic_of_nat (h : T17Nat) : T17Dyadic := by
  intro d hd
  obtain ⟨M,H,A,e⟩ := h d hd
  exact ⟨M,H,A,fun q hq k hk ↦ e q hq (2^k) hk⟩

/-- Strictly overshoot even dyadic endpoints, also for T=1. -/
theorem choose_window (A : ℕ) {T : ℝ} (ht : 1 ≤ T) :
    ∃ k : ℕ, A < 2^k ∧ T < ((2^k:ℕ):ℝ) ∧ ((2^k:ℕ):ℝ) ≤ (2*((A:ℝ)+1))*T := by
  let X := ((A:ℝ)+1)*T
  have ha : (A:ℝ)+1 ≤ X := le_mul_of_one_le_right (by positivity) ht
  have hx : T ≤ X := le_mul_of_one_le_left (one_pos.trans_le ht).le (by simp)
  have h := pow_unbounded_of_one_lt X (show (1:ℝ) < 2 by norm_num)
  let k := Nat.find h
  have hk : X < (2:ℝ)^k := Nat.find_spec h
  have h0 : k ≠ 0 := by
    intro he
    rw [he, pow_zero] at hk
    exact (ht.trans hx).not_gt hk
  have hm : (2:ℝ)^(k-1) ≤ X := le_of_not_gt (Nat.find_min h (show k-1 < k by omega))
  refine ⟨k, ?_, ?_, ?_⟩
  · have hl : (A:ℝ) < (2:ℝ)^k := (lt_add_one _).trans_le ha |>.trans hk
    exact_mod_cast hl
  · push_cast
    exact hx.trans_lt hk
  · push_cast
    calc
      (2:ℝ)^k = 2 * 2^(k-1) := by
        conv => lhs; arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ k by omega)]
        rw [pow_succ, mul_comm]
      _ ≤ 2 * X := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm

theorem cost {U T L d : ℝ} (q n : ℕ) (C : ℝ) (hd : 0 < d)
    (ht : 0 < T) (hl : 0 < L) (hu : 0 ≤ U) (hu' : U ≤ L*T) :
    C * majorant q n U d ≤ (|C| * (L^2 + L^d)) * majorant q n T d := by
  have hp := Real.rpow_le_rpow (show 0 ≤ (q:ℝ)*n*U by positivity)
    (mul_le_mul_of_nonneg_left hu' (show 0 ≤ (q:ℝ)*n by positivity)) hd.le
  rw [show (q:ℝ)*n*(L*T) = L*((q:ℝ)*n*T) by ring,
    Real.mul_rpow hl.le (by positivity)] at hp
  have he := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (q.gcd n)))
      (Real.sqrt_nonneg (n:ℝ))) (Nat.cast_nonneg (α:=ℝ) q)
  unfold majorant
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ hu hu' 2) he)
    (abs_nonneg C)).trans ?_
  apply le_of_sub_nonneg
  ring_nf
  positivity

theorem denominator_pos {a : ℝ} (ha : 0 < a) :
    0 < (Complex.cosh (Real.pi * spec a)).re := by
  have e := congrArg (fun u : ℂ ↦ (u⁻¹).re) (Audit236.spectral_weight a)
  have eq : (Complex.cosh (Real.pi * spec a)).re = (mWeight a)⁻¹ := by
    simpa only [← Complex.ofReal_inv, Complex.ofReal_re, inv_inv] using e.symm
  exact eq.symm ▸ inv_pos.mpr (Audit236.weight_pos_of_pos ha)

theorem printed27_of_dyadic (h : T17Dyadic) : Transfer38.Printed27 := by
  intro d hd
  obtain ⟨M,H,A,e⟩ := h d hd
  let L : ℝ := 2*((A:ℝ)+1)
  have hl : 0 < L := by unfold L; positivity
  refine ⟨|M| * (L^2 + L^d), |H| * (L^2 + L^d), ?_⟩
  intro q hq T ht n hn
  obtain ⟨k,hk,hu,hv⟩ := choose_window A ht
  let N : ℕ := 2^k
  obtain ⟨F,K,S,b,p,cover,readF,hm,hh⟩ := e q hq k hk n hn
  let D := S.filter (fun i ↦ ‖spec (F.ev i)‖ ≤ T)
  have cut (i : ℕ) : i ∈ D ↔ ‖spec (F.ev i)‖ ≤ T :=
    Finset.mem_filter.trans ⟨And.right, fun hi ↦ ⟨cover i (hi.trans_lt hu),hi⟩⟩
  have sub : hc17 (table F K) T ⊆ hc17 (table F K) N :=
    fun i hi ↦ (hc17_iff i).mpr (((hc17_iff i).mp hi).trans hu.le)
  have c := fun C ↦ cost q n C hd (one_pos.trans_le ht) hl (Nat.cast_nonneg N) hv
  refine ⟨F,K,D,b,p,cut,fun i hi ↦ readF i (((cut i).mp hi).trans_lt hu),?_,?_⟩
  · refine le_trans ?_ (hm.trans (c M))
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) ?_
    intro i _ _
    exact div_nonneg (by positivity) (denominator_pos (show 0 < F.ev i from b.pos i)).le
  · refine le_trans ?_ (hh.trans (c H))
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ by positivity)

theorem printed27_of_nat (h : T17Nat) : Transfer38.Printed27 :=
  printed27_of_dyadic (dyadic_of_nat h)

theorem lemma38_of_nat (mix : Concrete23) (h : T17Nat) : Projection.Lemma38 :=
  Transfer38.lemma38_of_printed27 mix (printed27_of_nat h)

end B3
end GoldbachBelowTwo.Hydra051.Independent
