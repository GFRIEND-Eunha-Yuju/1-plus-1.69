import Article169.Window
import Article169.J02
import Article169.J09

/-! Replace the suffix at each sieve prime by a logarithmic factor.
The finite product over omitted divisors is kept exactly. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.Transfer
open Finset Real Window J02 Sift
variable {N q : ℕ}

def interval (N q : ℕ) := (bound N).primesLE \ q.primesLE
def eta (N q : ℕ) :=
  ∏ p ∈ interval N q with p ∣ N, ((p:ℝ)-1)/(p-2)
def tail (N q : ℕ) := Q11.density ((small N ordinary).filter (q < ·))
def model (N q : ℕ) := log q / log (bound N) * eta N q

theorem split (hn : threshold ≤ N) (hq : 2 ≤ q) :
    tail N q = V q (bound N) * eta N q := by
  have hp := hq
  have he : (small N ordinary).filter (q < ·) =
      (interval N q).filter (fun p => ¬p ∣ N) := by
    rw [small_eq hn]
    ext p
    simp only [interval,mem_sdiff,mem_filter,Nat.mem_primesLE]
    grind
  have hs : ∀ p ∈ interval N q, 2 < p := by
    intro p h
    have h' := Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
    exact hp.trans_lt (lt_of_not_ge fun hx => (mem_sdiff.mp h).2
      (Nat.mem_primesLE.mpr ⟨hx,h'⟩))
  rw [tail,he,J09.omitted N hs]
  rfl

theorem eta_range (hn : threshold ≤ N) (hq : 2 ≤ q) :
    1 ≤ eta N q ∧ 65/100 * eta N q ≤ CN N := by
  have hN : 0 < N := lt_of_lt_of_le (by decide) (above hn)
  have hh : (interval N q).filter (fun p => p ∣ N) ⊆ X02.divisors N := by
    intro p h
    obtain ⟨hm,hd⟩ := mem_filter.mp h
    have hp := Nat.prime_of_mem_primesLE (mem_sdiff.mp hm).1
    have hl := hq
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hN.ne'⟩,
      hl.trans_lt (lt_of_not_ge fun hx => ?_)⟩
    exact (mem_sdiff.mp hm).2 (Nat.mem_primesLE.mpr ⟨hx,hp⟩)
  have hf (p : ℕ) (hp : p ∈ X02.divisors N) : (1:ℝ) ≤ ((p:ℝ)-1)/(p-2) := by
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hl : 1 ≤ eta N q := by
    simpa only [prod_empty,eta] using (prod_le_prod_of_subset_of_one_le₀ (f:=fun p : ℕ => ((p:ℝ)-1)/(p-2))
      (empty_subset ((interval N q).filter (fun p => p ∣ N)))
      (by simp) (fun p hp _ => hf p (hh hp)))
  refine ⟨hl, mul_le_mul P13.c2.le ?_ (zero_le_one.trans hl)
    ((by norm_num : (0:ℝ) ≤ 65/100).trans P13.c2.le)⟩
  exact prod_le_prod_of_subset_of_one_le₀ hh
    (fun p hp => zero_le_one.trans (hf p (hh hp))) (fun p hp _ => hf p hp)

theorem log_lower (hn : threshold ≤ N) :
    8/100 * log N ≤ log (bound N) := by
  have h := le_log_bound hn
  unfold ordinary at h
  linarith only [h,Sector.at_tower hn]

theorem log_pos_bound (hn : threshold ≤ N) : 0 < log (bound N) :=
  log_pos (by exact_mod_cast (show 1 < bound N from two_le_bound hn))

theorem exact_interval (hn : threshold ≤ N) (hq : 2 ≤ q) (hm : q ≤ bound N) :
    |tail N q - model N q| ≤ 5.78 / log (bound N) * eta N q := by
  rw [split hn hq,model,← sub_mul,abs_mul,abs_of_nonneg
    (zero_le_one.trans (eta_range hn hq).1)]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (eta_range hn hq).1)
  have h := comparison hq hm
  have hp := log_pos_bound hn
  rw [← mul_div_cancel_right₀ (V q (bound N)) hp.ne',← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [h.1],
    by linarith only [h.2]⟩) hp.le

theorem error (hn : threshold ≤ N) (hq : 2 ≤ q) (hm : q ≤ bound N) :
    |tail N q - model N q| ≤ 120 * CN N / log N := by
  have hL : 0 < log N := by linarith only [Sector.at_tower hn]
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  refine (exact_interval hn hq hm).trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (log_pos_bound hn) hL]
  linarith only [mul_le_mul_of_nonneg_right (eta_range hn hq).2 hL.le,
    mul_le_mul_of_nonneg_left (log_lower hn) hcn, mul_nonneg hcn hL.le]

end Article169.Transfer
