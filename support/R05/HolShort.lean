import B5Q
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

variable {q : ℕ} [NeZero q]


namespace HolShort
open B5
variable {T m : ℕ}

theorem qmoment_fixed (s : P39.Selected39) (r : Transfer38.Printed27) (d : ℝ) (hd : 0 < d) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (q : ℕ) (hq : 0 < q) (T : ℕ), 1 ≤ T →
    ∀ m : ℕ, 0 < m →
      qMoment (basis s q hq) T m ≤ H * ((T:ℝ)^2 + ((q:ℝ)*m*T)^d *
          Real.sqrt (q.gcd m) * Real.sqrt m / q) := by
  obtain ⟨M,H,h⟩ := r d hd
  refine ⟨4*Real.pi*|H|,by positivity,?_⟩
  intro q hq T ht m hm
  obtain ⟨F,K,S,_,p,_,_,_,v⟩ := h q hq T (by exact_mod_cast ht) m hm
  have e : qMoment (basis s q hq) T m = 4 * Real.pi *
      (∑ i ∈ hc17 (table F K) (T:ℝ), ((i.1.val-1).factorial : ℝ) *
        ‖PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2)) /
          holoScale i.1.val m‖^2 * m) := by
    rw [B5.invariant hq (basis_ok s hq) p T hm,← B5.sum_eq hq p T hm,
      bhmPoint72 F K, Audit236.point]
    apply congrArg ((4 * Real.pi) * ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : slashH 1 i.1.val (K.form i.1.val i.2) = K.form i.1.val i.2 := by
      funext z
      simp [slashH,ent]
    simp only [rh17,wh17,table,psiQ,Int.toNat_natCast,hs]
  rw [e,mul_assoc (4*Real.pi) |H|]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact v.trans (mul_le_mul_of_nonneg_right (le_abs_self H) (by positivity))

omit [NeZero q] in
/-- Exact range supplied by the gcd term of the fixed-frequency estimate. -/
theorem pay (hq : 0 < q) (_ht : 1 ≤ T) (hm : 0 < m) (hqt : q*T ≤ m)
    (hc : (q.gcd m)*m ≤ (q*T^2)^2) {d : ℝ} (hd : 0 < d) :
    (T:ℝ)^2 + ((q:ℝ)*m*T)^(d/2) * Real.sqrt (q.gcd m) * Real.sqrt m / q ≤
      2 * (m:ℝ)^d * (T:ℝ)^2 := by
  have hr : (q:ℝ)*m*T ≤ (m:ℝ)^2 := by
    rw [sq,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqt) (by positivity)
  have hp := Real.rpow_le_rpow (by positivity) hr (show 0 ≤ d/2 by positivity)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg m),
    show ((2:ℕ):ℝ)*(d/2) = d by push_cast;ring] at hp
  have hs : Real.sqrt (q.gcd m) * Real.sqrt m ≤ (q:ℝ) * (T:ℝ)^2 := by
    rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_left (by positivity)]
    exact_mod_cast hc
  have h1 : (1:ℝ) ≤ (m:ℝ)^d := Real.one_le_rpow (by exact_mod_cast hm) hd.le
  have h2 := mul_le_mul hp hs (by positivity) (by positivity)
  have h3 := div_le_div_of_nonneg_right h2 (show (0:ℝ) ≤ q by positivity)
  rw [← mul_assoc, mul_comm (q:ℝ) ((T:ℝ)^2), ← mul_assoc, mul_div_cancel_right₀ _ (by positivity : (q:ℝ) ≠ 0)] at h3
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (T:ℝ))]

end HolShort
end GoldbachBelowTwo.Hydra051.Independent
