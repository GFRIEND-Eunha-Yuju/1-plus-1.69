import Pairs85

/-! Distribution in the sieve residue N for moduli whose prime factors
avoid the outer prime interval. The small conductor projection is signed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
open scoped Classical
namespace Article169.Product85
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod desc)
variable {N q : ℕ}

def smooth (N q : ℕ) := ∀ r ∈ OffDiagonal.outer N, ¬ r ∣ q
instance (N q : ℕ) : Decidable (smooth N q) := by unfold smooth; infer_instance
def moduli (N : ℕ) := (slice N).filter (smooth N)
def onAP (N q : ℕ) := (region N).filter fun p => (N : ZMod q) = (↑(p.1*p.2:ℕ) : ZMod q)

theorem smooth_of_factors
    (h : ∀ d : ℕ, d.Prime → d ∣ q → log d ≤ 0.41175 * log N) : smooth N q :=
  fun d hd hq => (not_lt.mpr (h d (mem_filter.mp (mem_filter.mp hd).1).2 hq))
    (mem_filter.mp hd).2

lemma coprime (hs : smooth N q) {p : ℕ × ℕ} (hp : p ∈ region N) :
    (p.1*p.2).Coprime q := by
  have h (r : ℕ) (hr : r ∈ OffDiagonal.outer N) : r.Coprime q :=
    (Nat.Prime.coprime_iff_not_dvd (mem_filter.mp (mem_filter.mp hr).1).2).mpr (hs r hr)
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp).1
  exact (h _ h1).mul_left (h _ h2)

def raw (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  (starRingEnd ℂ) (χ N) * twist N χ

def proj (N : ℕ) (p : Pair) := (raw N p.2).re

lemma orth [NeZero q] (ha : N.Coprime q) :
    ((onAP N q).card:ℂ) * q.totient = ∑ χ : DirichletCharacter ℂ q, raw N χ := by
  have hu : IsUnit (N : ZMod q) := (BV.isUnit_natCast_iff N).2 ha
  unfold raw twist
  simp_rw [mul_sum]
  rw [sum_comm]
  have h (p : ℕ × ℕ) : ∑ χ : DirichletCharacter ℂ q,
      (starRingEnd ℂ) (χ N) * χ ((p.1*p.2:ℕ):ZMod q) =
      if (N : ZMod q) = ((p.1*p.2:ℕ):ZMod q) then (q.totient:ℂ) else 0 := by
    simp_rw [LargeSieve.conj_char_of_isUnit _ hu]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu _
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

lemma lift [NeZero q] (ha : N.Coprime q) (hs : smooth N q) (χ : DirichletCharacter ℂ q) :
    raw N χ = raw N χ.primitiveCharacter := by
  have h (a : ℕ) (h : a.Coprime q) : χ a = χ.primitiveCharacter a := by
    have e := χ.primitiveCharacter_apply_of_isCoprime (a := (a:ℤ)) h.isCoprime
    simp only [Int.cast_natCast] at e
    exact e.symm
  unfold raw twist
  rw [h N ha]
  exact congrArg (_ * ·) (sum_congr rfl fun p hp => h _ (coprime hs hp))

lemma principal [NeZero q] (ha : N.Coprime q) (hs : smooth N q) :
    raw N (1 : DirichletCharacter ℂ q) = ((region N).card:ℂ) := by
  have hu : IsUnit (N : ZMod q) := (BV.isUnit_natCast_iff N).2 ha
  rw [raw, MulChar.one_apply hu, map_one, one_mul]
  unfold twist
  rw [sum_congr rfl (g := fun _ => (1:ℂ)) (fun p hp =>
    MulChar.one_apply ((BV.isUnit_natCast_iff _).2 (coprime hs hp)))]
  simp

theorem projection (hq : q ∈ moduli N) :
    ((onAP N q).card:ℝ) * q.totient =
    (region N).card + ∑ p ∈ atMod (capN N) q, proj N p := by
  obtain ⟨hq,hs⟩ := mem_filter.mp hq
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have h := congrArg Complex.re (orth ha.symm)
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), add_comm,
    principal ha.symm hs, Complex.add_re,Complex.re_sum] at h
  rw [← A80N05.reindex hq2 (proj N)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  refine h.trans ?_
  exact congrArg (_ + ·) (sum_congr rfl fun χ _ => congrArg Complex.re (lift ha.symm hs χ))

def small (N q : ℕ) := ∑ p ∈ atMod (capN N) q, if U N < p.1 then 0 else proj N p
def model (N q : ℕ) := ((region N).card + small N q) / (q.totient:ℝ)

theorem deviation (hq : q ∈ moduli N) :
    |((onAP N q).card:ℝ) - model N q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, if U N < p.1 then ‖twist N p.2‖ else 0 := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
  unfold model small
  rw [← mul_div_cancel_right₀ ((onAP N q).card:ℝ) hp.ne', ← sub_div, abs_div,
    abs_of_pos hp, inv_mul_eq_div, projection hq, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases h : U N < p.1
  · rw [ite_eq_left h, ite_eq_left h,sub_zero]
    unfold proj raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  simp [h]

theorem distribution (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ moduli N, |((onAP N q).card:ℝ) - model N q| ≤
      (N:ℝ) / (10^25 * log N ^ 4) := by
  refine (sum_le_sum (fun q hq => deviation hq)).trans (le_trans ?_ (prime_tail hn he))
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro q _ _
  exact mul_nonneg (by positivity) (sum_nonneg fun p _ => by split <;> positivity)

#print axioms projection
#print axioms distribution
end Article169.Product85
