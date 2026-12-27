import Close88
import A88N05
import A88N12
import A85N11
import A81N07
import B76N10
import A76N10

/-! R89. Count the distinct prime marks below the strict cubic cutoff.
The sixteen existing singleton bands and the remaining interval use the
same upper sieve. The discrepancy is charged once over all the primes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.C89N07
open Finset Real Sift V04 Charge55
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.Next75A19.strip from Next75A19
open private Article169.A81N07.moment from A81N07
open private Article169.B76N10.cap Article169.B76N10.scalar_le from B76N10
open private Article169.A76N10.reciprocal Article169.A76N10.width from A76N10
open private Article169.A85N11.Shift.injective_sum Article169.A85N11.Shift.collect from A85N11
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {a b c : ℝ}

/-- Each distinct prime divisor is counted once, even when its square divides N-p. -/
def M (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N,
    (((N-p).primeFactors.filter fun q => V04.size N q < 1/3).card : ℝ)

def markedPrimes (N : ℕ) := band N ordinary (1/3)

theorem divisors_eq (hp : p ∈ V20.survivors N) :
    ((N-p).primeFactors.filter fun q => size N q < 1/3) =
      (markedPrimes N).filter fun q => q ∣ N-p := by
  obtain ⟨hpool,hr⟩ := mem_filter.mp hp
  have pp := (mem_filter.mp (mem_filter.mp hpool).1).2
  have hm := zero_lt_one.trans hr.1
  ext q
  simp only [mem_filter,markedPrimes,mem_band]
  constructor
  · rintro ⟨hf,hu⟩
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hf
    have hlt : q < N := (Nat.le_of_dvd hm hd).trans_lt
      (Nat.sub_lt (hm.trans_le (Nat.sub_le _ _)) pp.pos)
    exact ⟨⟨mem_filter.mpr ⟨mem_range.mpr hlt,pr⟩, F11.not_dvd_of_hit hpool pr hd,
      hr.2 q hf,hu⟩,hd⟩
  rintro ⟨⟨hq,_,_,hu⟩,hd⟩
  exact ⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hq).2,hd,hm.ne'⟩,hu⟩

theorem M_eq_counts (N : ℕ) :
    M N = ∑ q ∈ markedPrimes N, S14.count N q := by
  unfold M
  simp only [S14.count,← sum_boole]
  rw [sum_comm (s := markedPrimes N)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_boole,sum_boole,divisors_eq hp]

theorem M_eq_AP (N : ℕ) :
    M N = ∑ q ∈ markedPrimes N, restricted N ordinary (fun _ => 1) q := by
  simp only [M_eq_counts,Prime55.count_eq]

theorem M_eq_siftedAP (N : ℕ) :
    M N = ∑ q ∈ markedPrimes N, F11.siftedAP N q (small N ordinary) (fun _ => 1) := by
  simp only [M_eq_counts,BD13.count_eq]

private theorem strip_eq (hn : threshold ≤ N) (hb : b ≤ 1) :
    band N a b = Article169.Next75A19.strip N a b := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Cut.z N b ≤ N := Nat.ceil_le.mpr (rpow_le_self_of_one_le hN hb)
  ext q
  rw [mem_band,Article169.Next75A19.strip,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨hp,hd,hl,hu⟩
    have pr := (mem_filter.mp hp).2
    exact ⟨⟨mem_filter.mpr ⟨mem_range.mpr ((Article169.BP11.cut_iff hn pr).mpr hu),pr⟩,
      fun h => hl.not_gt ((Article169.BP11.cut_iff hn pr).mp (mem_range.mp (mem_filter.mp h).1))⟩,hd⟩
  rintro ⟨⟨hp,hlo⟩,hd⟩
  obtain ⟨hq,pr⟩ := mem_filter.mp hp
  have ht := mem_range.mp hq
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (ht.trans_le hz),pr⟩,hd,
    le_of_not_gt fun h => hlo (mem_filter.mpr ⟨mem_range.mpr
      ((Article169.BP11.cut_iff hn pr).mpr h),pr⟩), (Article169.BP11.cut_iff hn pr).mp ht⟩

private theorem split_band (N : ℕ) (f : ℕ → ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ q ∈ band N a c, f q) =
      (∑ q ∈ band N a b, f q) + ∑ q ∈ band N b c, f q := by
  have hd : Disjoint (band N a b) (band N b c) :=
    disjoint_left.mpr fun _ h h' => (mem_band.mp h).2.2.2.not_ge (mem_band.mp h').2.2.1
  rw [← sum_union hd]
  refine sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [mem_union,mem_band]
  constructor
  · rintro ⟨hp,hq,hl,hu⟩
    rcases lt_or_ge (size N q) b with h|h
    · exact Or.inl ⟨hp,hq,hl,h⟩
    exact Or.inr ⟨hp,hq,h,hu⟩
  rintro (⟨hp,hq,hl,hu⟩|⟨hp,hq,hl,hu⟩)
  · exact ⟨hp,hq,hl,hu.trans_le hbc⟩
  exact ⟨hp,hq,hab.trans hl,hu⟩

theorem by_band (hn : threshold ≤ N) (f : ℕ → ℝ) :
    (∑ q ∈ markedPrimes N, f q) =
      (∑ i ∈ range 16, ∑ q ∈ J12a.band N i, f q) +
        ∑ q ∈ band N 0.2945 (1/3), f q := by
  rw [markedPrimes,split_band N f (b:=0.2945) (by norm_num [ordinary]) (by norm_num),
    strip_eq hn (by norm_num : (0.2945:ℝ) ≤ 1)]
  have low : Article169.Next75A19.strip N ordinary 0.2945 = G19.late N := rfl
  rw [low]
  congr 1
  symm
  refine sum_fiberwise_of_maps_to (g := Tables.level N) ?_ f
  intro q hq
  obtain ⟨pr,_,hu⟩ := F18.mem_late.mp (mem_filter.mp hq).1
  exact mem_range.mpr ((F18.low_iff (above hn) pr).mpr hu)

theorem M_eq_bands (hn : threshold ≤ N) :
    M N = (∑ i ∈ range 16, J12a.bandCount N i) +
      ∑ q ∈ band N 0.2945 (1/3), S14.count N q := by
  rw [M_eq_counts,by_band hn]
  simp only [Band55.count_band]

/-- Main term for the fixed upper test at the full admissible radius. -/
def model (N q : ℕ) := scalar N (BL18.radius N q) / ((q:ℝ)-1)

private theorem prime_facts (hq : q ∈ markedPrimes N) :
    q.Prime ∧ q.Coprime N ∧ Ideal53.separated N q ordinary ∧ size N q < 1/3 := by
  obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp hq
  have pr := (mem_filter.mp hp).2
  exact ⟨pr,pr.coprime_iff_not_dvd.mpr hd,V04.coprime_small pr hl,hu⟩

private theorem reciprocal_total (hn : threshold ≤ N) :
    (∑ q ∈ markedPrimes N, (1:ℝ)/q.totient) ≤ 3 := by
  have h := Article169.A76N10.reciprocal hn (by norm_num [ordinary] : 0.01 ≤ ordinary)
    (by norm_num [ordinary] : ordinary ≤ 1/3)
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine sum_congr rfl fun q hq => ?_
    have pr := (prime_facts hq).1
    rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
  unfold Article169.A76N10.width
  linarith only [log_le_sub_one_of_pos (by norm_num [ordinary] : 0 < (1/3)/ordinary),
    show (1/3)/ordinary = 3.83 by norm_num [ordinary]]

/-- A single discrepancy budget across the table and the upper interval.
The same corrected model applies to every prime, including on the Page branch. -/
theorem discrepancy (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ markedPrimes N, excess N (BL18.radius N) q) ≤ 1.13e-12 * H N := by
  obtain ⟨A,hA⟩ := A88N12.full_account hn he
  have hf : ∀ q ∈ markedPrimes N, 0 < q ∧ q.Coprime N ∧ Ideal53.separated N q ordinary := by
    intro q hq
    obtain ⟨pr,hc,hs,_⟩ := prime_facts hq
    exact ⟨pr.pos,hc,hs⟩
  have hs : ∀ q ∈ markedPrimes N, (q:ℝ) * Kernel53.level N ordinary (BL18.radius N q) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro q hq
    apply BL18.fits_radius hn (hf q hq).1
    unfold ordinary
    linarith only [(prime_facts hq).2.2.2]
  obtain ⟨ht,hsub⟩ := Article169.A85N11.Shift.injective_sum hn ordinary
    (by norm_num [ordinary]) (modulus A.B) A.Y true _ (BL18.radius N) hf hs
  have hj : (∑ q ∈ markedPrimes N, |Bias79.rest N (modulus A.B) A.Y q|) ≤
      Bias79.error N (modulus A.B) A.Y :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  let C := 29/10^15 * (T09.X N * Q11.density (small N ordinary))
  have hc : 0 ≤ C := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hw := mul_le_mul_of_nonneg_left (reciprocal_total hn) hc
  refine le_trans (Article169.A85N11.Shift.collect _ (excess N (BL18.radius N))
    (fun q => |A85N12.change A ordinary true (BL18.radius N q) q|) _
    (fun q => (1:ℝ)/q.totient) C _ ht hj ?_) ?_
  · intro q hq
    have sep := (hf q hq).2.2
    refine (abs_sub_le _ (Ux17.center true N q ordinary (BL18.radius N q)) _).trans
      (add_le_add (A85N12.estimate A hn he (by norm_num [ordinary]) le_rfl sep true _) ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    have hz : Bias79.rest N (modulus A.B) A.Y q = Ux17.E N q := by
      rcases A.spec with h|⟨h,_⟩
      · simp [Bias79.rest,Bias79.bias,h]
      exact Bias79.zero_base h sep
    rw [hz]
    refine mul_le_mul_of_nonneg_right ((BL04.beta_small hn he le_rfl _).trans ?_) (abs_nonneg _)
    have hp : (10:ℝ)^7 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num)
  unfold C at *
  linarith only [hw,hA,Integrated56.product hn he,P13.hpos (above hn)]

theorem pointwise (hn : threshold ≤ N) (he : Even N) (hq : q ∈ markedPrimes N) :
    S14.count N q ≤ model N q + excess N (BL18.radius N) q := by
  have pr := (prime_facts hq).1
  rw [Prime55.count_eq]
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (BL18.radius N q)).2.trans ?_
  have h := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q ordinary (BL18.radius N q) (Kernel53.realAP N) -
      Ideal53.price true N q ordinary (BL18.radius N q) (T09.X N)))
  refine h.trans (add_le_add (le_of_eq ?_) le_rfl)
  rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
  unfold model scalar
  ring

theorem transfer (hn : threshold ≤ N) (he : Even N) :
    M N ≤ (∑ q ∈ markedPrimes N, model N q) + 1.13e-12 * H N := by
  rw [M_eq_counts]
  have h := sum_le_sum fun q hq => pointwise hn he (q:=q) hq
  rw [sum_add_distrib] at h
  exact h.trans (add_le_add le_rfl (discrepancy hn he))

/-- Reuse the integrated, affine upper certificate on the original 16 bands.
Only the main term is taken here, since the error was already charged globally. -/
theorem band_model (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i < 16) :
    (∑ q ∈ J12a.band N i, model N q) ≤
      (T09.X N * Q11.density (small N ordinary)) * (BE15.budget i:ℝ) := by
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (BE15.band_mass hn hi) hp)
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  unfold model scalar
  ring

theorem low_model (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, ∑ q ∈ J12a.band N i, model N q) ≤ 17.12405049135 * H N := by
  have cert : (∑ i ∈ range 16, BE15.budget i) ≤ 1327203688455 / 10^12 := by
    decide +kernel
  have h := (Rat.cast_le (K := ℝ)).mpr cert
  push_cast at h
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (sum_le_sum fun i hi => band_model hn he (mem_range.mp hi)) ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h hp).trans ?_
  linarith only [Integrated56.product hn he,P13.hpos (above hn)]

/- Split only the tail main term at the existing edge 0.315.
A secant of the rational kernel needs just two prime moments on each interval.
Its intercept is negative, so the reciprocal sum needs a lower bound. -/
private theorem secant {x k : ℝ} (hx : a ≤ x) (hu : x ≤ b) (hb : b ≤ 1/3)
    (hk : 0 ≤ k) (hcert : 3.5621452/11.49 ≤ k*((0.499899-a)*(0.499899-b))) :
    Article169.B76N10.cap x ≤ k*x - (k*(a+b-0.499899)-1/10^12) := by
  have hd : 0 < 0.499899-x := by linarith only [hu,hb]
  rw [Article169.B76N10.cap,← le_sub_iff_add_le,div_le_iff₀ hd]
  exact hcert.trans ((le_add_of_nonneg_right
    (mul_nonneg hk (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)))).trans_eq (by ring))

private theorem log_ratio {l : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : let x := (b-a)/(b+a)
         l ≤ 2 * (x + x^3/3 + x^5/5 + x^7/7)) : l ≤ log (b/a) := by
  have hb := ha.trans_le hab
  let x := (b-a)/(b+a)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hu : x < 1 := (div_lt_one (by positivity)).mpr (by linarith only [ha])
  have heq : (1+x)/(1-x) = b/a := by
    rw [div_eq_iff (by linarith only [hu] : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  have ht := Real.sum_range_le_log_div hx hu 4
  rw [heq] at ht
  norm_num [sum_range_succ] at ht
  exact le_trans h (by change 2 * (x + x^3/3 + x^5/5 + x^7/7) ≤ _; linarith only [ht])

private theorem tail_cell (hn : threshold ≤ N) (he : Even N)
    (ha : 0.2945 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3)
    {k l : ℝ} (hk : 0 ≤ k) (hcert : 3.5621452/11.49 ≤ k*((0.499899-a)*(0.499899-b)))
    (hc : 0 ≤ k*(a+b-0.499899)-1/10^12) (hl : l ≤ log (b/a)) :
    (∑ q ∈ band N a b, model N q) ≤ 12.9023394390240012902339439024 * H N *
      (k*(b-a+1/10^12) - (k*(a+b-0.499899)-1/10^12)*(l-2/10^12)) := by
  have ha' : 0.01 ≤ a := by linarith only [ha]
  have hb' : b ≤ 1 := by linarith only [hb]
  have hmass : l-2/10^12 ≤ ∑ q ∈ band N a b, 1/((q:ℝ)-1) := by
    rw [strip_eq hn hb']
    exact (sub_le_sub hl le_rfl).trans (BD11.interval_lower hn ha' hab hb')
  have hmoment : (∑ q ∈ band N a b, size N q / ((q:ℝ)-1)) ≤ b-a+1/10^12 := by
    rw [strip_eq hn hb']
    exact Article169.A81N07.moment hn ha' hab
  have hp := mul_nonneg (by norm_num : (0:ℝ) ≤ 12.9023394390240012902339439024)
    (P13.hpos (above hn)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left hmoment hk) (mul_le_mul_of_nonneg_left hmass hc)) hp)
  rw [mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hpr,hnd,hlo,hhi⟩ := mem_band.mp hq
  have hw : q ∈ B76N10.window N := mem_band.mpr
    ⟨hpr,hnd,ha.trans hlo,hhi.trans_le (by linarith only [hb])⟩
  have hs := (Article169.B76N10.scalar_le hn he hw).trans
    (mul_le_mul_of_nonneg_left (secant hlo hhi.le hb hk hcert) hp)
  exact (div_le_div_of_nonneg_right hs (sub_nonneg.mpr
    (by exact_mod_cast (mem_filter.mp hpr).2.one_le) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)

theorem tail_model (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ band N 0.2945 (1/3), model N q) ≤ 2.672856052 * H N := by
  rw [split_band N _ (b:=0.315) (by norm_num) (by norm_num)]
  have h₁ := tail_cell hn he (a:=0.2945) (b:=0.315) (k:=8.163167395) (l:=0.06729363573)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (log_ratio (by norm_num) (by norm_num) (by norm_num))
  have h₂ := tail_cell hn he (a:=0.315) (b:=1/3) (k:=10.066338720) (l:=0.05657035148)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (log_ratio (by norm_num) (by norm_num) (by norm_num))
  linarith only [h₁,h₂,P13.hpos (above hn)]

/-- The positive overruns on all sixteen observed bands and the remaining
interval share one error. This also permits selecting any subset of bands. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, max 0 (J12a.bandCount N i -
      (T09.X N * Q11.density (small N ordinary)) * (BE15.budget i:ℝ))) +
    max 0 ((∑ q ∈ band N 0.2945 (1/3), S14.count N q) - 2.672856052 * H N) ≤
      1.13e-12 * H N := by
  have h := discrepancy hn he
  rw [by_band hn] at h
  have local_bound (s : Finset ℕ) (hs : s ⊆ markedPrimes N) {u : ℝ}
      (hu : (∑ q ∈ s, model N q) ≤ u) :
      max 0 ((∑ q ∈ s, S14.count N q) - u) ≤ ∑ q ∈ s, excess N (BL18.radius N) q := by
    refine max_le (sum_nonneg fun _ _ => abs_nonneg _) ?_
    have hp := sum_le_sum (s:=s) fun _ hq => pointwise hn he (hs hq)
    rw [sum_add_distrib] at hp
    exact sub_le_iff_le_add'.mpr (hp.trans (add_le_add hu le_rfl))
  refine le_trans (add_le_add (sum_le_sum ?_) ?_) h
  · intro i hi
    rw [Band55.count_band]
    apply local_bound _ _ (band_model hn he (mem_range.mp hi))
    intro q hq
    have hlow : q ∈ band N ordinary 0.2945 := by
      rw [strip_eq hn (by norm_num : (0.2945:ℝ) ≤ 1)]
      exact (mem_filter.mp hq).1
    obtain ⟨pr,hd,hl,hu⟩ := mem_band.mp hlow
    exact mem_band.mpr ⟨pr,hd,hl,hu.trans_le (by norm_num)⟩
  · apply local_bound _ _ (tail_model hn he)
    intro q hq
    obtain ⟨pr,hd,hl,hu⟩ := mem_band.mp hq
    exact mem_band.mpr ⟨pr,hd,(by norm_num [ordinary] : ordinary ≤ 0.2945).trans hl,hu⟩

theorem upper (hn : threshold ≤ N) (he : Even N) :
    M N ≤ 19.796906544 * H N := by
  have h := transfer hn he
  rw [by_band hn] at h
  linarith only [h,low_model hn he,tail_model hn he,P13.hpos (above hn)]

theorem bound (hn : threshold ≤ N) (he : Even N) :
    M N ≤ 20.25 * H N := by
  linarith only [upper hn he,P13.hpos (above hn)]

/-- Direct interface in the original survivor notation. -/
theorem marked_bound (N : ℕ) (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N,
      (((N-p).primeFactors.filter fun q => V04.size N q < 1/3).card : ℝ)) ≤
      20.25 * H N :=
  bound hn he

#print axioms divisors_eq
#print axioms M_eq_counts
#print axioms M_eq_AP
#print axioms M_eq_siftedAP
#print axioms by_band
#print axioms M_eq_bands
#print axioms discrepancy
#print axioms pointwise
#print axioms transfer
#print axioms band_model
#print axioms low_model
#print axioms tail_model
#print axioms joint
#print axioms upper
#print axioms bound
#print axioms marked_bound
end Article169.C89N07
