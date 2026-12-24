import Page151
import B5Q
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

def spike (m n : ℕ) : ℂ := if n = m then 1 else 0

theorem right_endpoint (hm : 0 < m) : m ∈ dyadic ((m:ℝ)/2) := by
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact (dyadic_ends m (show (1:ℝ)/2 ≤ (m:ℝ)/2 by linarith)).mpr ⟨by linarith, by linarith⟩

theorem spike_norm (hm : 0 < m) : bandNorm ((m:ℝ)/2) (spike m) ^ 2 = 1 := by
  rw [bandNorm, Real.sq_sqrt (by positivity), Finset.sum_eq_single_of_mem m (right_endpoint hm)]
  · simp [spike]
  · intro n _ hn
    simp [spike, hn]

/-- Exact diagonal test of the holomorphic part of Lemma 3.9 at N=m/2. -/
theorem spike_eq (H : HolData) (T : ℕ) (hm : 0 < m) :
    holSum H (slashCoeff H 1) T ((m:ℝ)/2) (spike m) = qMoment H T m := by
  unfold holSum qMoment
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [evenWeights, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨k.property.2.1, by exact_mod_cast hk⟩, k.property.1⟩
  · intro k _ l _ e
    exact Subtype.ext e
  · intro k hk
    obtain ⟨hr,hev⟩ := Finset.mem_filter.mp hk
    obtain ⟨h2,ht⟩ := Finset.mem_Icc.mp hr
    refine ⟨⟨k,hev,h2,rfl⟩,?_,rfl⟩
    simp only [evenWeights, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact_mod_cast ht
  · intro k _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem m (right_endpoint hm)]
    · have hk : 1 ≤ k.val := by have h := k.property.2.1; omega
      have hs : slashH 1 k.val (H.form k.val i) = H.form k.val i := by
        funext w
        simp [slashH, ent]
      rw [show spike m m = 1 by simp [spike], one_mul, slashCoeff, hs, a,
        norm_mul, mul_pow _ _ 2, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _),
        Real.rpow_neg (Nat.cast_nonneg m), inv_pow,
        ← Real.rpow_mul_natCast (Nat.cast_nonneg m),
        show ((k.val:ℝ)-1)/2 * ((2:ℕ):ℝ) = ((k.val-1:ℕ):ℝ) by
          rw [Nat.cast_sub hk]; push_cast; ring,
        Real.rpow_natCast, mul_pow (4*Real.pi) (m:ℝ)]
      ring
    · intro n _ hn
      simp [spike, hn]

/-- Pointwise consequence of the already supplied large sieve, all m. -/
theorem singleton_bound (s : Selected39) (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ hq : 0 < q, ∀ T : ℕ, 2 ≤ T →
      ∀ m : ℕ, 0 < m → qMoment (basis s q hq) T m ≤
        C * ((T:ℝ)^2 + 1 / (q:ℝ) * ((m:ℝ)/2) ^ (1+d)) := by
  obtain ⟨C,_,w⟩ := all_bases s d hd
  refine ⟨max C 0, le_max_right _ _, fun q hq T ht m hm => ?_⟩
  have hT : (2:ℝ) ≤ T := by exact_mod_cast ht
  have hM : (1:ℝ) ≤ m := by exact_mod_cast hm
  have c : Chart q q 1 := Or.inl ⟨rfl,rfl⟩
  obtain ⟨hs,hmu⟩ := chart_data hq c
  have u := (w q hq q 1 c hs T (by linarith) ((m:ℝ)/2) (by linarith) (spike m)).1
    _ (basis_ok s hq) _ (slashExpansion (basis_ok s hq) hs)
  rw [spike_eq _ _ hm, hmu, spike_norm hm, mul_one] at u
  exact u.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem short_arithmetic (hq : 0 < q) (ht : 2 ≤ T) (hm : 0 < m)
    (h : m ≤ 2*q*T^2) {d : ℝ} (hd : 0 < d) :
    (T:ℝ)^2 + 1 / (q:ℝ) * ((m:ℝ)/2) ^ (1+d) ≤ 2 * (m:ℝ)^d * (T:ℝ)^2 := by
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hv : (m:ℝ) ≤ 2*(q:ℝ)*(T:ℝ)^2 := by exact_mod_cast h
  have hx : 1 / (q:ℝ) * ((m:ℝ)/2) ≤ (T:ℝ)^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hw := Real.one_le_rpow hu hd.le
  have hz := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (m:ℝ)/2)
    (show (m:ℝ)/2 ≤ m by linarith) hd.le
  rw [Real.rpow_add (by positivity), Real.rpow_one, ← mul_assoc (1 / (q:ℝ))]
  have hb := mul_le_mul hx hz (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (T:ℝ))]

end B5
end GoldbachBelowTwo.Hydra051.Independent
