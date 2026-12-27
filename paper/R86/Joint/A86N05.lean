import Close85

/-! Explicit size of the symmetric prime-product support. We sum over
the smaller factor. A dyadic estimate of the logarithmic deficit keeps
the full theta main term in each row. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A86N05
open Finset Real Product85
open private Article169.BE13.cut Article169.BE13.cut_mem Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
variable {N : ℕ} {s : Finset ℕ} {x : ℝ}

private theorem logs_le (hs : ∀ p ∈ s, Nat.Prime p ∧ (p:ℝ) ≤ x) :
    ∑ p ∈ s, log p ≤ Chebyshev.theta x := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h,h'⟩ := hs p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.pos,Nat.le_floor h'⟩,h⟩
  · exact fun p _ _ => log_natCast_nonneg p

/-- The dyadic step costs at most x since log 2 * log 4 < 1. -/
theorem deficit (hx : 0 < x) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p:ℝ) ≤ x) :
    ∑ p ∈ s, (log x - log p) * log p ≤ 2 * x := by
  induction h : ⌊x⌋₊ using Nat.strong_induction_on generalizing x s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp only [sum_empty]; positivity
    obtain ⟨p,hp⟩ := hne
    have hx2 : 2 ≤ x := le_trans (by exact_mod_cast (hs p hp).1.two_le) (hs p hp).2
    have ht : ⌊x/2⌋₊ < n := by
      have ht := Nat.floor_le (show 0 ≤ x/2 by positivity)
      have hn := Nat.lt_floor_add_one x
      rw [h] at hn
      exact_mod_cast (show (⌊x/2⌋₊:ℝ) < n by linarith only [ht,hn,hx2])
    have hr := ih _ ht (s := s.filter fun q => (q:ℝ) ≤ x/2)
      (x := x/2) (by positivity)
      (fun q hq => ⟨(hs q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩) rfl
    have hu : (∑ q ∈ s, log 2 * log q) ≤ x := by
      rw [← mul_sum]
      have h₂ : log 4 = 2 * log 2 := by
        rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,log_pow]; norm_num
      have ht' := (logs_le hs).trans (Chebyshev.theta_le_log4_mul_x hx.le)
      rw [h₂] at ht'
      have h' := mul_le_mul_of_nonneg_right log_two_lt_d9.le hx.le
      have hl := sum_nonneg (s := s) fun q _ => log_natCast_nonneg q
      linarith only [ht',h',hx,mul_le_mul_of_nonneg_right log_two_lt_d9.le hl]
    rw [sum_filter] at hr
    have hm := add_le_add hu hr
    rw [← sum_add_distrib] at hm
    refine le_trans (sum_le_sum ?_) (hm.trans (by linarith only))
    intro q hq
    rw [log_div hx.ne' (by norm_num)]
    split_ifs with hq'
    · exact le_of_eq (by ring)
    have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr (hs q hq).1.pos
    have hlog := log_le_log (by positivity : 0 < x/2) (not_le.mp hq').le
    rw [log_div hx.ne' (by norm_num)] at hlog
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith only [hlog]) (log_natCast_nonneg q)

#print axioms deficit

/-- Uniform conversion on long rows, with no loss in the leading constant. -/
theorem prime_row (hn : threshold ≤ N) (hx : 0 < x) (hxN : log N / 2 ≤ log x)
    (hs : ∀ p ∈ s, p ∈ OffDiagonal.outer N ∧ (p:ℝ) ≤ x) :
    (s.card:ℝ) * log x ≤ (1 + 5 / log N) * x := by
  have hl := K15.huge hn
  have hL : 0 < log N := by linarith only [hl]
  have hy : 10^38 ≤ log x := by linarith only [hl,hxN]
  have h2 : 2 ≤ x := by linarith only [hy,log_le_sub_one_of_pos hx]
  have hh : ∀ p ∈ s, Nat.Prime p ∧ (p:ℝ) ≤ x :=
    fun p hp => ⟨(mem_filter.mp (mem_filter.mp (hs p hp).1).1).2,(hs p hp).2⟩
  have ht : (∑ p ∈ s, log p) ≤ x + x / (100 * log N) := by
    have hy' : 200 * log N ≤ log x ^ 14 := by
      have h3 : log x ^ 2 ≤ log x ^ 14 :=
        pow_le_pow_right₀ (by linarith only [hy]) (by decide)
      linarith only [h3,hxN,mul_le_mul_of_nonneg_right hy (show 0 ≤ log x by linarith only [hy]),hy]
    have he : 2 * x / log x ^ 14 ≤ x / (100 * log N) := by
      rw [div_le_div_iff₀ (by linarith only [hy',hL]) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hy' hx.le]
    linarith only [logs_le hh,(abs_le.mp (A81N11.theta_fourteen h2 hy)).2,he]
  have hd : 0.41175 * log N * (∑ p ∈ s, (log x - log p)) ≤ 2*x := by
    rw [mul_sum]
    refine (sum_le_sum ?_).trans (deficit hx hh)
    intro p hp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (mem_filter.mp (hs p hp).1).2.le
      (sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (hh p hp).1.pos) (hh p hp).2))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hd
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hL]
  have hc := (sub_le_iff_le_add'.mpr ht)
  have hct := (le_div_iff₀ (by positivity : 0 < 100 * log N)).mp hc
  linarith only [hd,hct,hx]

#print axioms prime_row

/- The kernel for an unweighted second prime is decreasing, in contrast
to the row kernel of A80N19. Peel the largest exponent first. -/
open A76N09 (z)
local notation "ω" => Article169.BE13.w
def kernel (t : ℝ) := 1 / (t * (1 - t))
def primitive (t : ℝ) := log t - log (1-t)

private theorem decreasing {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    kernel b ≤ kernel a := by
  have h1 : 0 < a := by linarith only [ha]
  have h2 : 0 < 1-a := by linarith only [hab,hb]
  apply one_div_le_one_div_of_le (show 0 < a*(1-a) by positivity)
  linarith only [mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ 1-b-a by linarith only [hab,hb])]

private theorem deriv {t : ℝ} (ha : 0.4 ≤ t) (hb : t ≤ 0.5) :
    HasDerivAt primitive (kernel t) t := by
  have h1 : 0 < t := by linarith only [ha]
  have h2 : 0 < 1-t := by linarith only [hb]
  have hd := ((hasDerivAt_id' t).log h1.ne').sub
    (((hasDerivAt_id' t).const_sub (1:ℝ)).log h2.ne')
  convert hd using 1
  · rfl
  unfold kernel
  field_simp
  ring

private theorem tangent {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    kernel b * (b-a) ≤ primitive b - primitive a ∧
    primitive b - primitive a ≤ kernel a * (b-a) := by
  rcases hab.eq_or_lt with rfl|h
  · simp
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope primitive kernel h
    (fun t ht ↦ (deriv (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
    (fun t ht ↦ deriv (ha.trans ht.1.le) (ht.2.le.trans hb))
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp
    ((decreasing (ha.trans hx.1.le) hx.2.le hb).trans hd.le),
    (div_le_iff₀ (sub_pos.mpr h)).mp
      (hd.symm.le.trans (decreasing ha hx.1.le (hx.2.le.trans hb)))⟩

private theorem mass (hn : threshold ≤ N) (hs : s ⊆ OffDiagonal.outer N)
    {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    (∑ p ∈ s, ω N p) ≤ b-a+10/log N := by
  have hL := log_pos (Article169.BG06.large hn)
  have h0 := mul_nonneg (show 0 ≤ a by linarith only [ha]) hL.le
  have h1 := mul_le_mul_of_nonneg_right hab hL.le
  have hsub : s ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N a := by
    intro p hp
    have hp' := (mem_filter.mp (mem_filter.mp (hs hp)).1).2
    rw [mem_sdiff,Article169.BE13.cut_mem hp',Article169.BE13.cut_mem hp']
    exact ⟨(div_le_iff₀ hL).mp (hu p hp),not_le.mpr ((lt_div_iff₀ hL).mp (hl p hp))⟩
  have hm : Article169.BE13.cut N a ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr h1))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)).trans ?_
  rw [sum_sdiff_eq_sub hm]
  simp only [← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (a*log N)) / log N ≤ _
  rw [div_le_iff₀ hL,add_mul,div_mul_cancel₀ _ hL.ne']
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans h1)).2]

private theorem abel (hn : threshold ≤ N) (hs : s ⊆ OffDiagonal.outer N)
    {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    (∑ p ∈ s, ω N p * kernel (z N p)) +
      (b - a + 10/log N - ∑ p ∈ s, ω N p) * kernel b ≤
    primitive b - primitive a + 10/log N * kernel a := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      have hL := log_pos (Article169.BG06.large hn)
      linarith only [(tangent ha hab hb).1,
        mul_le_mul_of_nonneg_left (decreasing ha hab hb) (by positivity : 0 ≤ 10/log N)]
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image (z N) hne
    have hpa := (hl p hp).le
    have hpb := hu p hp
    have ht := mass hn hs ha hpa hl hmax
    have hi := ih (s.erase p) (erase_ssubset hp) ((erase_subset p s).trans hs)
      hpa (hpb.trans hb) (fun _ h => hl _ (mem_of_mem_erase h))
      (fun _ h => hmax _ (mem_of_mem_erase h))
    have hm := mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (decreasing (ha.trans hpa) hpb hb))
    rw [← add_sum_erase s (ω N) hp] at hm ⊢
    rw [← add_sum_erase s (fun q ↦ ω N q * kernel (z N q)) hp]
    linarith only [hi,hm,(tangent (ha.trans hpa) hpb hb).1]

theorem weighted_primes (hn : threshold ≤ N) (hs : s ⊆ OffDiagonal.outer N)
    {a : ℝ} (ha : 0.4 ≤ a) (hb : a ≤ 0.5)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ 0.5) :
    (∑ p ∈ s, ω N p * kernel (z N p)) ≤ log ((1-a)/a) + 42/log N := by
  have hL := log_pos (Article169.BG06.large hn)
  have h := abel hn hs ha hb le_rfl hl hu
  have he := mul_nonneg (sub_nonneg.mpr (mass hn hs ha hb hl hu))
    (by norm_num [kernel] : 0 ≤ kernel 0.5)
  have hm := decreasing (a:=0.4) le_rfl ha hb
  have hk : kernel a ≤ 4.2 := hm.trans (by norm_num [kernel])
  have hd : 10/log N * kernel a ≤ 42/log N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hk]) hL.le
  rw [log_div (by linarith only [hb]) (by linarith only [ha])]
  unfold primitive at h
  rw [show (1:ℝ)-0.5 = 0.5 by norm_num] at h
  linarith only [he,h,hd]

#print axioms weighted_primes

/-- A variable lower cutoff for both factors. The original region uses 0.41175. -/
def band (N : ℕ) (a : ℝ) := (region N).filter fun p => a < z N p.1 ∧ a < z N p.2
def base (N : ℕ) (a : ℝ) := (OffDiagonal.outer N).filter fun p => a < z N p ∧ z N p ≤ 0.5
def partners (N r : ℕ) := (OffDiagonal.outer N).filter fun q => r*q ≤ N

theorem at_base (hn : threshold ≤ N) : band N 0.41175 = region N := by
  have h (p : ℕ) (hp : p ∈ OffDiagonal.outer N) : 0.41175 < z N p :=
    (lt_div_iff₀ (log_pos (Article169.BG06.large hn))).mpr (mem_filter.mp hp).2
  exact filter_true_of_mem fun _ hp =>
    ⟨h _ (mem_product.mp (mem_filter.mp hp).1).1,h _ (mem_product.mp (mem_filter.mp hp).1).2⟩

theorem ordered (hn : threshold ≤ N) (a : ℝ) :
    (band N a).card ≤ 2 * (∑ r ∈ base N a, (partners N r).card) := by
  let S := (base N a).biUnion fun r => (partners N r).image (Prod.mk r)
  have hsort {r q : ℕ} (hr : r ∈ OffDiagonal.outer N) (hq : q ∈ OffDiagonal.outer N)
      (ha : a < z N r) (hrq : r ≤ q) (hn' : r*q ≤ N) : (r,q) ∈ S := by
    have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hr).1).2.pos
    have hsq : (r:ℝ)^2 ≤ N := by
      exact_mod_cast (show r^2 ≤ N by rw [sq]; exact (Nat.mul_le_mul_left r hrq).trans hn')
    have hlog := log_le_log (by positivity) hsq
    rw [log_pow,Nat.cast_ofNat] at hlog
    have hz : z N r ≤ 0.5 := (div_le_iff₀ (log_pos (Article169.BG06.large hn))).mpr
      (by linarith only [hlog])
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hr,ha,hz⟩,mem_image.mpr
      ⟨q,mem_filter.mpr ⟨hq,hn'⟩,rfl⟩⟩
  have hsub : band N a ⊆ S ∪ S.image Prod.swap := by
    rintro ⟨r,q⟩ hp
    obtain ⟨h,hr',hq'⟩ := mem_filter.mp hp
    obtain ⟨hprod,hN⟩ := mem_filter.mp h
    obtain ⟨hr,hq⟩ := mem_product.mp hprod
    rcases le_total r q with hle|hle
    · exact mem_union_left _ (hsort hr hq hr' hle hN)
    exact mem_union_right _ (mem_image.mpr ⟨(q,r),hsort hq hr hq' hle
      (by rw [Nat.mul_comm]; exact hN),rfl⟩)
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_image_of_injective _ Prod.swap_injective,← two_mul] at hu
  exact hu.trans (Nat.mul_le_mul_left _ (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)))

theorem partners_bound (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ OffDiagonal.outer N)
    (hz : z N r ≤ 0.5) :
    ((partners N r).card:ℝ) ≤
      ((1 + 5/log N) * ((N:ℝ)/log N)) * (ω N r * kernel (z N r)) := by
  have hL := log_pos (Article169.BG06.large hn)
  have hn' : 0 < (N:ℝ) := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hr' := (mem_filter.mp (mem_filter.mp hr).1).2
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'.pos
  have hlr : 0 < log r := log_pos (by exact_mod_cast hr'.one_lt)
  have hlog : log ((N:ℝ)/r) = log N - log r := log_div hn'.ne' hr0.ne'
  have hxN : log N / 2 ≤ log ((N:ℝ)/r) := by
    rw [hlog]; linarith only [(div_le_iff₀ hL).mp hz]
  have hp := prime_row hn (s := partners N r) (by positivity) hxN (fun q hq => by
    obtain ⟨hqo,h⟩ := mem_filter.mp hq
    refine ⟨hqo,(le_div_iff₀ hr0).mpr ?_⟩
    rw [mul_comm]; exact_mod_cast h)
  have hp' := (le_div_iff₀ (by linarith only [hL,hxN] : 0 < log ((N:ℝ)/r))).mpr hp
  refine hp'.trans (le_of_eq ?_)
  have hc : 0 < log N - log r := by linarith only [hL,hxN,hlog]
  rw [hlog]
  unfold Article169.BE13.w kernel z
  rw [show 1 - log r / log N = (log N - log r)/log N by field_simp]
  field_simp

#print axioms ordered
#print axioms partners_bound

/-- Uniform over the lower endpoints of the two symmetric prime intervals. -/
theorem band_count (hn : threshold ≤ N) {a : ℝ} (ha : 0.4 ≤ a) (hb : a ≤ 0.5) :
    ((band N a).card:ℝ) ≤ (2 * log ((1-a)/a) + 90 / log N) * ((N:ℝ)/log N) := by
  have hl := K15.huge hn
  have hL : 0 < log N := by linarith only [hl]
  have hp : 0 < a := by linarith only [ha]
  have hm : log ((1-a)/a) ≤ 0.5 := by
    have hd : (1-a)/a ≤ 1.5 := (div_le_iff₀ hp).mpr (by linarith only [ha])
    linarith only [hd, log_le_sub_one_of_pos (div_pos (by linarith only [hb] : 0 < 1-a) hp)]
  let C := (1 + 5/log N) * ((N:ℝ)/log N)
  have hc : 0 ≤ C := by unfold C; positivity
  have ht := weighted_primes hn (s := base N a) (filter_subset _ _) ha hb
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  have hsum := sum_le_sum (s := base N a) fun r hr =>
    partners_bound hn (mem_filter.mp hr).1 (mem_filter.mp hr).2.2
  rw [← mul_sum] at hsum
  have h0 := Nat.cast_le (α:=ℝ) |>.mpr (ordered hn a)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at h0
  have hb' : (1:ℝ) / log N ≤ 1 / 420 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hl])
  have hi : 0 ≤ (1:ℝ) / log N := by positivity
  have hcoef : 2 * (1 + 5/log N) * (log ((1-a)/a) + 42/log N) ≤
      2 * log ((1-a)/a) + 90 / log N := by
    rw [show 5/log N = 5*(1/log N) by ring,show 42/log N = 42*(1/log N) by ring,
        show 90/log N = 90*(1/log N) by ring]
    linarith only [mul_le_mul_of_nonneg_right hm hi,mul_le_mul_of_nonneg_right hb' hi]
  have h1 : (∑ r ∈ base N a, ((partners N r).card:ℝ)) ≤
      C * (log ((1-a)/a) + 42/log N) :=
    hsum.trans (mul_le_mul_of_nonneg_left ht hc)
  calc
    _ ≤ 2 * (C * (log ((1-a)/a) + 42/log N)) :=
      h0.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
    _ = (2 * (1 + 5/log N) * (log ((1-a)/a) + 42/log N)) * ((N:ℝ)/log N) := by
      unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

theorem region_explicit (hn : threshold ≤ N) :
    ((region N).card:ℝ) ≤ (2 * log (2353 / 1647) + 90 / log N) * ((N:ℝ) / log N) := by
  rw [← at_base hn,show (2353:ℝ)/1647 = (1-0.41175)/0.41175 by norm_num]
  exact band_count hn (by norm_num) (by norm_num)

private theorem log_cap :
    2 * log (2353 / 1647) ≤ 0.713471317099444319910899332010271343574894 := by
  have h := Real.sum_range_sub_log_div_le (x := 353/2000) (by norm_num) 30
  norm_num [sum_range_succ] at h
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem region_card (hn : threshold ≤ N) :
    ((region N).card:ℝ) ≤ 0.713471317099444319910899332010271343575 * N / log N := by
  have hL := log_pos (Article169.BG06.large hn)
  have hsm : 90 / log N ≤ 1/10^41 :=
    (div_le_iff₀ hL).mpr (by linarith only [K15.huge hn])
  rw [mul_div_assoc]
  exact (region_explicit hn).trans
    (mul_le_mul_of_nonneg_right (by linarith only [log_cap,hsm]) (by positivity))

#print axioms band_count
#print axioms region_explicit
#print axioms region_card

/- For a signed main coefficient an upper estimate alone need not
suffice. We also give a lower estimate with the same leading constant. -/

set_option maxHeartbeats 380000
private theorem prefix_lower (hn : threshold ≤ N) {a t : ℝ} (ha : 0.41175 ≤ a)
    (_hat : a ≤ t) (ht : t ≤ 0.5) :
    t-a-11/log N ≤ ∑ p ∈ base N a with z N p < t, ω N p := by
  have hL := log_pos (Article169.BG06.large hn)
  have hnn (p : ℕ) : 0 ≤ ω N p :=
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le
  let c := t-1/log N
  have hc : c * log N = t*log N - 1 := by
    unfold c
    rw [sub_mul,div_mul_cancel₀ _ hL.ne']
  by_cases h : a ≤ c
  · have hm : Article169.BE13.cut N a ⊆ Article169.BE13.cut N c :=
      Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hL.le)))
    have hsub : Article169.BE13.cut N c \ Article169.BE13.cut N a ⊆
        (base N a).filter fun p => z N p < t := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      have hp' := Nat.prime_of_mem_primesLE h1
      have hpa := lt_of_not_ge (mt (Article169.BE13.cut_mem hp').mpr h2)
      have hpc := (Article169.BE13.cut_mem hp').mp h1
      have hpt : log p < t * log N := by linarith only [hc,hpc]
      have hpN : p < N := by
        have hlog : log p < log N := by
          linarith only [hpt,mul_le_mul_of_nonneg_right ht hL.le,hL]
        exact Nat.cast_lt (α:=ℝ) |>.mp ((log_lt_log_iff (Nat.cast_pos.mpr hp'.pos)
          (lt_trans zero_lt_one (Article169.BG06.large hn))).mp hlog)
      have ho : p ∈ OffDiagonal.outer N := mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr hpN,hp'⟩,(mul_le_mul_of_nonneg_right ha hL.le).trans_lt hpa⟩
      have hzt : z N p < t := (div_lt_iff₀ hL).mpr hpt
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨ho,(lt_div_iff₀ hL).mpr hpa,hzt.le.trans ht⟩,hzt⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hnn p))
    rw [sum_sdiff_eq_sub hm]
    simp only [Article169.BE13.w,← sum_div,← sub_div]
    change _ ≤ (M50.F (c*log N) - M50.F (a*log N)) / log N
    rw [le_div_iff₀ hL,sub_mul,div_mul_cancel₀ _ hL.ne']
    have h0 := mul_nonneg (show 0 ≤ a by linarith only [ha]) hL.le
    have h1 := h0.trans (mul_le_mul_of_nonneg_right h hL.le)
    linarith only [hc,(M59.F_bounds_five h1).1,(M59.F_bounds_five h0).2]
  · refine le_trans ?_ (sum_nonneg (fun p _ => hnn p))
    unfold c at h
    have hsm : 1/log N ≤ 11/log N := div_le_div_of_nonneg_right (by norm_num) hL.le
    linarith only [hsm,not_le.mp h]

private theorem lower_abel (hn : threshold ≤ N)
    {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a < z N p) (hu : ∀ p ∈ s, z N p ≤ b)
    (hm : ∀ t, a ≤ t → t ≤ b → t-a-11/log N ≤ ∑ p ∈ s with z N p < t, ω N p) :
    primitive b - primitive a - 11/log N * kernel a ≤
      (∑ p ∈ s, ω N p * kernel (z N p)) +
        (b - a - 11/log N - ∑ p ∈ s, ω N p) * kernel b := by
  have hL := log_pos (Article169.BG06.large hn)
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    have ht : b-a-11/log N ≤ ∑ p ∈ s, ω N p :=
      (hm b hab le_rfl).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p _ _ => div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le))
    rcases s.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty] at ht
      rw [sum_empty,sum_empty]
      linarith only [(tangent ha hab hb).2,
        mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr (decreasing ha hab hb))]
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image (z N) hne
    have hpa := (hl p hp).le
    have hpb := hu p hp
    have hh (t : ℝ) (hat : a ≤ t) (htp : t ≤ z N p) :
        t-a-11/log N ≤ ∑ q ∈ s.erase p with z N q < t, ω N q := by
      have he : ((s.erase p).filter fun q => z N q < t) = s.filter fun q => z N q < t := by
        ext q
        simp only [mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h =>
          ⟨⟨fun e => (not_lt.mpr htp) (e ▸ h.2),h.1⟩,h.2⟩⟩
      rw [he]
      exact hm _ hat (htp.trans hpb)
    have hi := ih (s.erase p) (erase_ssubset hp) hpa (hpb.trans hb)
      (fun _ h => hl _ (mem_of_mem_erase h)) (fun _ h => hmax _ (mem_of_mem_erase h)) hh
    have hv := mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (decreasing (ha.trans hpa) hpb hb))
    rw [← add_sum_erase s (ω N) hp] at hv ⊢
    rw [← add_sum_erase s (fun q ↦ ω N q * kernel (z N q)) hp]
    linarith only [hi,hv,(tangent (ha.trans hpa) hpb hb).2]

theorem weighted_lower (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) (hb : a ≤ 0.5) :
    log ((1-a)/a) - 46/log N ≤ ∑ p ∈ base N a, ω N p * kernel (z N p) := by
  have hL := log_pos (Article169.BG06.large hn)
  have ha' : 0.4 ≤ a := by linarith only [ha]
  have ht := lower_abel hn (s := base N a) ha' hb le_rfl
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
    (fun t ht hu => prefix_lower hn ha ht hu)
  have hmass : 0.5 - a - 11/log N ≤ ∑ p ∈ base N a, ω N p :=
    (prefix_lower hn ha hb le_rfl).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le))
  have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmass)
    (by norm_num [kernel] : 0 ≤ kernel 0.5)
  have hk : kernel a ≤ 46/11 := (decreasing (a:=0.4) le_rfl ha' hb).trans (by norm_num [kernel])
  have hd : 11/log N * kernel a ≤ 46/log N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hk]) hL.le
  rw [log_div (by linarith only [hb]) (by linarith only [ha])]
  unfold primitive at ht
  rw [show (1:ℝ)-0.5 = 0.5 by norm_num] at ht
  linarith only [he,ht,hd]

#print axioms weighted_lower

/-- Only use second primes above the square root for the lower estimate.
This makes the transposed rectangle disjoint, including at a square. -/
def higher (N r : ℕ) : Finset ℕ := (partners N r).filter fun (q : ℕ) => √(N:ℝ) < (q:ℝ)

private theorem base_le (hn : threshold ≤ N) {a : ℝ} {r : ℕ} (hr : r ∈ base N a) :
    (r:ℝ) ≤ √(N:ℝ) := by
  have hp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).2
  have hp0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hp.pos
  have hn' := lt_trans zero_lt_one (Article169.BG06.large hn)
  apply (log_le_log_iff hp0 (sqrt_pos.mpr hn')).mp
  rw [log_sqrt hn'.le]
  linarith only [(div_le_iff₀ (log_pos (Article169.BG06.large hn))).mp (mem_filter.mp hr).2.2]

private theorem high_z (hn : threshold ≤ N) {q : ℕ} (hq : √(N:ℝ) < (q:ℝ)) :
    0.5 < z N q := by
  have hn' := lt_trans zero_lt_one (Article169.BG06.large hn)
  have h := log_lt_log (sqrt_pos.mpr hn') hq
  rw [log_sqrt hn'.le] at h
  exact (lt_div_iff₀ (log_pos (Article169.BG06.large hn))).mpr (by linarith only [h])

theorem disjoint_order (hn : threshold ≤ N) {a : ℝ} (ha : a ≤ 0.5) :
    2 * (∑ r ∈ base N a, (higher N r).card) ≤ (band N a).card := by
  let f := fun r => (higher N r).image (Prod.mk r)
  let S := (base N a).biUnion f
  have hc : S.card = ∑ r ∈ base N a, (higher N r).card := by
    unfold S
    rw [card_biUnion]
    · exact sum_congr rfl (fun _ _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2))
    intro r _ t _ hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨q,_,rfl⟩ := mem_image.mp hx
    obtain ⟨p,_,h⟩ := mem_image.mp hy
    exact hne (Prod.mk.inj h).1.symm
  have facts (x : ℕ × ℕ) (hx : x ∈ S) :
      x ∈ band N a ∧ (x.1:ℝ) ≤ √(N:ℝ) ∧ √(N:ℝ) < (x.2:ℝ) := by
    obtain ⟨r,hr,hx⟩ := mem_biUnion.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨h,hgt⟩ := mem_filter.mp hq
    obtain ⟨hq',hle⟩ := mem_filter.mp h
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨(mem_filter.mp hr).1,hq'⟩,hle⟩,(mem_filter.mp hr).2.1,ha.trans_lt (high_z hn hgt)⟩,
      base_le hn hr,hgt⟩
  have hd : Disjoint S (S.image Prod.swap) := by
    refine disjoint_left.mpr (fun x hx hy => ?_)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact (not_lt.mpr (facts _ hx).2.1) (facts p hp).2.2
  have hs : S.image Prod.swap ⊆ band N a := by
    intro p hp
    obtain ⟨⟨r,q⟩,h,rfl⟩ := mem_image.mp hp
    have h' := (facts _ h).1
    simp only [band,region,mem_filter,mem_product,Prod.swap_prod_mk] at h' ⊢
    rw [Nat.mul_comm q r]
    exact ⟨⟨h'.1.1.symm,h'.1.2⟩,h'.2.symm⟩
  have h := card_le_card (union_subset (fun p hp => (facts p hp).1) hs)
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective,hc,← two_mul] at h
  exact h

#print axioms disjoint_order
private theorem theta_short (x : ℝ) (hx : 0 ≤ x) : Chebyshev.theta x ≤ 1.5 * x := by
  refine (Chebyshev.theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right ?_ hx)
  rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,log_pow,Nat.cast_ofNat]
  linarith only [log_two_lt_d9]

private theorem base_card (hn : threshold ≤ N) (a : ℝ) :
    ((base N a).card:ℝ) ≤ 4 * √(N:ℝ) / log N := by
  have hL := log_pos (Article169.BG06.large hn)
  have ht := logs_le (s := base N a) fun r hr =>
    ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).2,base_le hn hr⟩
  have hs : (∑ _r ∈ base N a, 0.4*log N) ≤ ∑ r ∈ base N a, log r :=
    sum_le_sum fun r hr => le_trans (mul_le_mul_of_nonneg_right (by norm_num : (0.4:ℝ) ≤ 0.41175) hL.le)
      (mem_filter.mp (mem_filter.mp hr).1).2.le
  rw [sum_const,nsmul_eq_mul] at hs
  rw [le_div_iff₀ hL]
  linarith only [hs,ht,theta_short _ (sqrt_nonneg (N:ℝ)),sqrt_nonneg (N:ℝ)]

private theorem theta_cover (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ OffDiagonal.outer N)
    (hx : x = (N:ℝ)/r) (hxN : log N / 2 ≤ log x) :
    Chebyshev.theta x ≤ ((higher N r).card:ℝ) * log x + 1.5 * √(N:ℝ) := by
  have hL := log_pos (Article169.BG06.large hn)
  have hr' := (mem_filter.mp (mem_filter.mp hr).1).2
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'.pos
  have hn' := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hx' : 0 ≤ x := by rw [hx]; positivity
  let P := Nat.primesLE ⌊x⌋₊
  have hf (q : ℕ) (hq : q ∈ P) : (q:ℝ) ≤ x :=
    (Nat.le_floor_iff hx').mp (Nat.mem_primesLE.mp hq).1
  have hsub : (P.filter fun (q : ℕ) => √(N:ℝ) < (q:ℝ)) ⊆ higher N r := by
    intro q hq
    obtain ⟨h,hgt⟩ := mem_filter.mp hq
    have hq' := Nat.prime_of_mem_primesLE h
    have he : (q:ℝ) ≤ (N:ℝ)/r := hx ▸ hf _ h
    have hqr : r*q ≤ N := by
      have h' := (le_div_iff₀ hr0).mp he
      rw [mul_comm] at h'; exact_mod_cast h'
    have hqn : q < N := (show q < r*q from by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr'.one_lt hq'.pos).trans_le hqr
    have hq0 := (lt_div_iff₀ hL).mp (high_z hn hgt)
    have hqo : q ∈ OffDiagonal.outer N :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,hq'⟩,by linarith only [hq0,hL]⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hqo,hqr⟩,hgt⟩
  have ht : (∑ q ∈ P.filter (fun (q : ℕ) => √(N:ℝ) < (q:ℝ)), log q) ≤ ((higher N r).card:ℝ) * log x := by
    refine le_trans (sum_le_sum (g := fun _ => log x) (fun q hq => log_le_log
      (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).pos)
      (hf q (mem_filter.mp hq).1))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
      (by linarith only [hxN,hL])
  rw [Chebyshev.theta_eq_sum_primesLE]
  rw [← sum_filter_add_sum_filter_not P (fun (q : ℕ) => √(N:ℝ) < (q:ℝ))]
  exact add_le_add ht ((logs_le (fun _ h =>
    ⟨Nat.prime_of_mem_primesLE (mem_filter.mp h).1,not_lt.mp (mem_filter.mp h).2⟩)).trans
      (theta_short _ (sqrt_nonneg _)))

theorem higher_bound (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ OffDiagonal.outer N)
    (hz : z N r ≤ 0.5) :
    ((1 - 1/log N) * ((N:ℝ)/log N)) * (ω N r * kernel (z N r)) ≤
      ((higher N r).card:ℝ) + 3 * √(N:ℝ)/log N := by
  have hL := log_pos (Article169.BG06.large hn)
  have hn' : 0 < (N:ℝ) := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hr' := (mem_filter.mp (mem_filter.mp hr).1).2
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr'.pos
  have hlr : 0 < log r := log_pos (by exact_mod_cast hr'.one_lt)
  let x := (N:ℝ)/r
  have hx : 0 < x := by unfold x; positivity
  have hlog : log x = log N - log r := log_div hn'.ne' hr0.ne'
  have hxN : log N / 2 ≤ log x := by
    rw [hlog]; linarith only [(div_le_iff₀ hL).mp hz]
  have he : (1 - 1/log N) * ((N:ℝ)/log N) * (ω N r * kernel (z N r)) =
      (1 - 1/log N) * x / log x := by
    have hc : 0 < log N - log r := by linarith only [hL,hxN,hlog]
    rw [hlog]
    unfold Article169.BE13.w kernel z x
    rw [show 1 - log r / log N = (log N - log r)/log N by field_simp]
    field_simp
  rw [he,div_le_iff₀ (by linarith only [hxN,hL] : 0 < log x)]
  have hy : 10^38 ≤ log x := by linarith only [K15.huge hn,hxN]
  have h2 : 2 ≤ x := by linarith only [hy,log_le_sub_one_of_pos hx]
  have hy' : 2*log N ≤ log x ^ 14 := by
    have h3 : log x ^ 2 ≤ log x ^ 14 :=
      pow_le_pow_right₀ (by linarith only [hy]) (by decide)
    linarith only [h3,hxN,mul_le_mul_of_nonneg_right hy (show 0 ≤ log x by linarith only [hy]),hy]
  have he' : 2 * x / log x ^ 14 ≤ 1 / log N * x := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith only [hy',hL]) hL]
    linarith only [mul_le_mul_of_nonneg_left hy' hx.le]
  have ht := theta_cover hn hr (x := x) rfl hxN
  have hs : 1.5 * √(N:ℝ) ≤ 3 * √(N:ℝ)/log N * log x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left hxN (sqrt_nonneg (N:ℝ))]
  linarith only [(abs_le.mp (A81N11.theta_fourteen h2 hy)).1,he',hs,ht]

#print axioms higher_bound

set_option maxHeartbeats 1500000
theorem band_lower (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) (hb : a ≤ 0.5) :
    (2 * log ((1-a)/a) - 120 / log N) * ((N:ℝ)/log N) ≤ ((band N a).card:ℝ) := by
  have hl := K15.huge hn
  have hL : 0 < log N := by linarith only [hl]
  have hp : 0 < a := by linarith only [ha]
  have hm : log ((1-a)/a) ≤ 0.5 := by
    have hd : (1-a)/a ≤ 1.5 := (div_le_iff₀ hp).mpr (by linarith only [ha])
    linarith only [hd,log_le_sub_one_of_pos (div_pos (by linarith only [hb] : 0 < 1-a) hp)]
  have hs : 0 ≤ 1 - 1/log N := sub_nonneg.mpr ((div_le_one hL).mpr (by linarith only [hl]))
  have hsum := sum_le_sum (s := base N a) fun _ hr =>
    higher_bound hn (mem_filter.mp hr).1 (mem_filter.mp hr).2.2
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have h0 := Nat.cast_le (α:=ℝ) |>.mpr (disjoint_order hn hb)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at h0
  have h1 := (mul_le_mul_of_nonneg_left (weighted_lower hn ha hb)
    (mul_nonneg hs (div_nonneg (Nat.cast_nonneg N) hL.le))).trans hsum
  have h2 : ((base N a).card:ℝ) * (3 * √(N:ℝ)/log N) ≤
      (12/log N) * ((N:ℝ)/log N) := by
    refine (mul_le_mul_of_nonneg_right (base_card hn a) (by positivity : 0 ≤ 3 * √(N:ℝ)/log N)).trans ?_
    apply le_of_eq
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) N)]
  have hi : 0 ≤ (1:ℝ) / log N := by positivity
  have hc : 2 * log ((1-a)/a) - 120 / log N ≤
      2 * (1-1/log N) * (log ((1-a)/a) - 46/log N) - 2 * (12/log N) := by
    rw [show 120/log N = 120*(1/log N) by ring,show 46/log N = 46*(1/log N) by ring,
        show 12/log N = 12*(1/log N) by ring]
    linarith only [mul_le_mul_of_nonneg_right hm hi,hi,sq_nonneg (1/log N)]
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ (N:ℝ)/log N by positivity)).trans ?_
  linarith only [h1,h2,h0]

theorem region_lower (hn : threshold ≤ N) :
    (2 * log (2353 / 1647) - 120 / log N) * ((N:ℝ) / log N) ≤ ((region N).card:ℝ) := by
  rw [← at_base hn,show (2353:ℝ)/1647 = (1-0.41175)/0.41175 by norm_num]
  exact band_lower hn le_rfl (by norm_num)

#print axioms band_lower
#print axioms region_lower


theorem region_floor (hn : threshold ≤ N) :
    0.713471317099444319910899332010271343574 * N / log N ≤ ((region N).card:ℝ) := by
  have hL := log_pos (Article169.BG06.large hn)
  have hlog : 0.713471317099444319910899332010271343574893 ≤ 2 * log (2353/1647) := by
    have h := Real.sum_range_sub_log_div_le (x := 353/2000) (by norm_num) 30
    norm_num [sum_range_succ] at h
    linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have hsm : 120/log N ≤ 1/10^41 :=
    (div_le_iff₀ hL).mpr (by linarith only [K15.huge hn])
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hlog,hsm])
    (show 0 ≤ (N:ℝ)/log N by positivity)).trans (region_lower hn)

/-- Keep the principal coefficient signed through summation. -/
def density (N : ℕ) (a : ℕ → ℝ) := ∑ q ∈ moduli N, a q / (q.totient:ℝ)
def projectionCost (N : ℕ) (a : ℕ → ℝ) :=
  ∑ q ∈ moduli N, (a q / (q.totient:ℝ)) * small N q

theorem main_eq (N : ℕ) (a : ℕ → ℝ) :
    mainCost N a = density N a * ((region N).card:ℝ) + projectionCost N a := by
  unfold mainCost density projectionCost model
  rw [sum_mul,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

/-- The principal term after ordering. A negative sieve density
uses the lower estimate. No absolute value is taken on a small projection. -/
def half (d : ℝ) :=
  if 0 ≤ d then 0.3567356585497221599554496660051356717875 * d
  else 0.356735658549722159955449666005135671787 * d

theorem main_bound (hn : threshold ≤ N) (a : ℕ → ℝ) :
    mainCost N a ≤ 2 * half (density N a) * ((N:ℝ)/log N) + projectionCost N a := by
  rw [main_eq]
  refine add_le_add_left ?_ _
  unfold half
  split_ifs with hd
  · exact (mul_le_mul_of_nonneg_left (region_card hn) hd).trans (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonpos_left (region_floor hn) (not_le.mp hd).le).trans (le_of_eq (by ring))

def estimate (N k : ℕ) (a : ℕ → ℝ) :=
  (k:ℝ) + 1 + half (density N a) * ((N:ℝ)/log N) +
    (projectionCost N a + (N:ℝ)/(10^25 * log N ^ 4)) / 2

theorem price_bound (hn : threshold ≤ N) (k : ℕ) (a : ℕ → ℝ) :
    price N k a ≤ estimate N k a := by
  unfold price estimate
  linarith only [main_bound hn a]

theorem off_diagonal (hn : threshold ≤ N) (he : Even N)
    {k : ℕ} {a : ℕ → ℝ} (ha : Upper N k a) :
    (OffDiagonal.count N:ℝ) ≤ estimate N k a :=
  (sieve hn he ha).trans (price_bound hn k a)

theorem bill (hn : threshold ≤ N) (he : Even N)
    {k : ℕ} {a : ℕ → ℝ} (ha : Upper N k a) :
    Close83.rowBill N ≤ A85N05.other N + 18 * min (A85N05.limit N) (estimate N k a) :=
  (Close85.product hn he ha).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (price_bound hn k a)) (by norm_num)))

#print axioms region_floor
#print axioms main_eq
#print axioms main_bound
#print axioms off_diagonal
#print axioms bill
end Article169.A86N05
