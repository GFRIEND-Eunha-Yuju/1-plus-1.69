import Pool75
import Next75A12

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A76N12
open Finset Real Wider51 Charge55 Kernel53 Sift
variable {N q d : ℕ}

/-! Uniform treatment of all multiples of an exceptional conductor and of the
whole large-square tail. No asymptotic distribution input enters these bounds. -/

private theorem parts (hq : q ∈ slice N) : 1 ≤ q ∧ q ≤ capN N ∧ q.Coprime N := by
  obtain ⟨hi,hc⟩ := mem_filter.mp hq
  exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,hc⟩

theorem down (hq : q ∈ slice N) (hd : d ∣ q) : d ∈ slice N := by
  obtain ⟨h1,h2,hc⟩ := parts hq
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd h1,
    (Nat.le_of_dvd h1 hd).trans h2⟩, Nat.Coprime.of_dvd_left hd hc⟩

theorem euler_cost (hn : threshold ≤ N) (he : Even N) (hq : q ∈ slice N) :
    (q:ℝ) ≤ 0.374926 * log N * (q.totient:ℝ) := by
  obtain ⟨h1,_,hc⟩ := parts hq
  have hp (p : ℕ) (h : p ∈ q.primeFactors) : 2 < p := by
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
    have hne : p ≠ 2 := by
      intro hh
      subst p
      exact Nat.prime_two.coprime_iff_not_dvd.mp
        (Nat.Coprime.of_dvd_left hd hc) (even_iff_two_dvd.mp he)
    exact lt_of_le_of_ne pr.two_le (Ne.symm hne)
  have sub : q.primeFactors.powerset.image modulus ⊆ slice N := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hr
    have hf (p : ℕ) (h : p ∈ t) := Nat.mem_primeFactors.mp (mem_powerset.mp ht h)
    exact down hq ((Q10.forall_dvd_iff_prod_dvd t q (fun p h ↦ (hf p h).1)).mp
      (fun p h ↦ (hf p h).2.1))
  have hsum := (sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ ↦ (r:ℝ)⁻¹) sub
    (fun _ _ _ ↦ by positivity)).trans (Next75A12.full_odd_cost hn he)
  rw [sum_image (V11.modulus_injOn (fun _ ht _ h ↦
    Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h)))] at hsum
  have hm : Moment.mass q.primeFactors ≤ 0.249950002 * log N := by
    simpa only [Moment.mass_expand,Moment.recip,one_div] using hsum
  have hφ : (q.totient:ℝ) = q * ∏ p ∈ q.primeFactors, (1 - 1/(p:ℝ)) := by
    have h := congrArg (fun x : ℚ ↦ (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
      Rat.cast_inv,one_div] using h
  have ht := mul_le_mul_of_nonneg_left (Moment.comparison _ hp) (Nat.cast_nonneg q)
  rw [mul_left_comm (q:ℝ) (Moment.mass _), ← hφ] at ht
  have hl : 0 ≤ log N := log_natCast_nonneg N
  have hh : 0 ≤ (q.totient:ℝ) := Nat.cast_nonneg _
  linarith only [ht,mul_le_mul_of_nonneg_right hm hh,mul_nonneg hl hh]

theorem center_bound (hn : threshold ≤ N) (he : Even N) (hq : q ∈ slice N) :
    T09.X N / q.totient ≤ 0.375 * N / q := by
  have hq' := (parts hq).1
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq'
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq')
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  rw [div_le_div_iff₀ ht hp]
  refine (mul_le_mul_of_nonneg_right (BL01.mass_le hn) hp.le).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hl]
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left (euler_cost hn he hq) hN,
    mul_nonneg hN (mul_pos hl ht).le]

/-- Each counted prime gives a distinct odd cofactor. -/
theorem parity (he : Even N) (hq : q ∈ slice N) :
    realAP N q ≤ (N:ℝ) / (2 * q) + 1 := by
  let s := (pool N).filter (fun p ↦ p ≡ N [MOD q])
  let k (p : ℕ) := (N-p)/q
  have facts {p : ℕ} (hp : p ∈ s) : p < N ∧ k p * q = N-p ∧ Odd (k p) := by
    obtain ⟨hpool,hmod⟩ := mem_filter.mp hp
    obtain ⟨hp',_,hnd⟩ := mem_filter.mp hpool
    obtain ⟨hr,pr⟩ := mem_filter.mp hp'
    have ha := mem_range.mp hr
    have hmul : k p * q = N-p := Nat.div_mul_cancel ((Q10.dvd_sub_iff_modEq ha.le).mpr hmod)
    refine ⟨ha,hmul,Nat.not_even_iff_odd.mp fun hk ↦ ?_⟩
    have hh : Even (N-p) := hmul ▸ hk.mul_right q
    have hb := pr.odd_of_ne_two (fun h ↦ hnd (h ▸ even_iff_two_dvd.mp he))
    rw [Nat.odd_iff] at hb
    rw [Nat.even_iff] at hh he
    omega
  have hcard : s.card ≤ (range (N / (2*q) + 1)).card := by
    apply card_le_card_of_injOn (fun p ↦ k p / 2)
    · intro p hp
      have hu := (facts hp).2.1
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      rw [Nat.le_div_iff_mul_le (by have := (parts hq).1; omega : 0 < 2*q),← mul_assoc]
      exact (Nat.mul_le_mul_right q (Nat.div_mul_le_self (k p) 2)).trans
        (hu.le.trans (Nat.sub_le N p))
    · intro p hp r hr h
      obtain ⟨ha,hb,hc⟩ := facts hp
      obtain ⟨hd,hf,hg⟩ := facts hr
      rw [Nat.odd_iff] at hc hg
      change k p / 2 = k r / 2 at h
      have hk : k p = k r := by omega
      rw [hk,hf] at hb
      omega
  rw [card_range] at hcard
  simp only [realAP,ap,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine (Nat.cast_le.mpr hcard : (s.card:ℝ) ≤ ↑(N / (2*q) + 1)).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  rw [le_div_iff₀ (by have : 0 < q := (parts hq).1; positivity : (0:ℝ) < 2 * q)]
  exact_mod_cast Nat.div_mul_le_self N (2*q)

theorem pointwise (hn : threshold ≤ N) (he : Even N) (hq : q ∈ slice N) :
    |Ux17.E N q| ≤ (0.500000001 * N) * (q:ℝ)⁻¹ := by
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (parts hq).1
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  have hu : (q:ℝ) ≤ 0.000000001 * N := by
    have hb := (Nat.cast_le.mpr (parts hq).2.1 : (q:ℝ) ≤ capN N).trans
      (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.4999:ℝ)))
    refine hb.trans ?_
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_rpow hN,log_mul (by norm_num) hN.ne']
    have h := log_le_sub_one_of_pos (by norm_num : 0 < (0.000000001:ℝ)⁻¹)
    rw [log_inv] at h
    linarith only [h,Sector.at_tower hn]
  have hr : 0 ≤ realAP N q := by
    unfold realAP ap
    exact sum_nonneg fun _ _ ↦ ite_nonneg zero_le_one le_rfl
  have hm := div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)
  rw [Ux17.E,T04.err,← div_eq_mul_inv,abs_le]
  constructor
  · have h := (center_bound hn he hq).trans
      (div_le_div_of_nonneg_right (show 0.375 * N ≤ 0.500000001 * (N:ℝ) by
        linarith only [hN]) hp.le)
    linarith only [h,hr]
  · refine (sub_le_self _ hm).trans ((parity he hq).trans ?_)
    field_simp
    linarith only [hu]

/-- A pointwise budget for arbitrary sparse collections, with the prime pool and
the main term bounded separately before taking the absolute value. -/
theorem cost (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ} (hs : s ⊆ slice N) :
    ∑ q ∈ s, |Ux17.E N q| ≤ 0.500000001 * N * ∑ q ∈ s, (q:ℝ)⁻¹ := by
  rw [mul_sum]
  exact sum_le_sum fun _ h ↦ pointwise hn he (hs h)

def multiples (N d : ℕ) := (slice N).filter fun q ↦ d ∣ q
def mass (N : ℕ) (s : Finset ℕ) := ∑ q ∈ s, |Ux17.E N q|

theorem reciprocal (hn : threshold ≤ N) (he : Even N) (d : ℕ) :
    (∑ q ∈ multiples N d, (q:ℝ)⁻¹) ≤ 0.249950002 * log N * (d:ℝ)⁻¹ := by
  have recov {q : ℕ} (h : q ∈ multiples N d) : q/d*d = q :=
    Nat.div_mul_cancel (mem_filter.mp h).2
  have inj : Set.InjOn (fun q : ℕ ↦ q/d) ↑(multiples N d) := by
    intro a ha b hb eq
    exact (recov ha).symm.trans ((congrArg (· * d) eq).trans (recov hb))
  have sub : (multiples N d).image (fun q ↦ q/d) ⊆ slice N := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact down (mem_filter.mp hq).1 (Nat.div_dvd_of_dvd (mem_filter.mp hq).2)
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q:ℝ)⁻¹) sub
    (fun _ _ _ ↦ by positivity)).trans (Next75A12.full_odd_cost hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (d:ℝ)⁻¹))
  rw [sum_image inj,sum_mul]
  exact le_of_eq (sum_congr rfl fun q hq ↦ by rw [← mul_inv,← Nat.cast_mul,recov hq])

/-- Entire progression of moduli, including nonsquarefree multiples. -/
theorem multiples_bound (hn : threshold ≤ N) (he : Even N) (d : ℕ) :
    mass N (multiples N d) ≤ (0.19226924 * log N ^ 3 * H N) * (d:ℝ)⁻¹ := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  refine (cost hn he (s := multiples N d) (filter_subset _ _)).trans
    ((mul_le_mul_of_nonneg_left (reciprocal hn he d) (by positivity)).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold H
  field_simp
  nlinarith only [Sector.cn N,hl,
    mul_le_mul_of_nonneg_right (Sector.cn N).le (mul_nonneg (Nat.cast_nonneg N) hl.le),
    mul_nonneg (Nat.cast_nonneg N) hl.le]

theorem conductor (hn : threshold ≤ N) (he : Even N)
    (hd : 8.19 * log N ^ 3 ≤ d) :
    mass N (multiples N d) ≤ 0.02347611 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hH := P13.hpos (above hn)
  have hp := lt_of_lt_of_le (by positivity) hd
  refine (multiples_bound hn he d).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hd hH.le,mul_pos (pow_pos hl 3) hH]

/-- More than one divisor may cover the same modulus. Nonnegativity pays for all overlaps. -/
theorem cover (hn : threshold ≤ N) (he : Even N) {s t : Finset ℕ} (hs : s ⊆ slice N)
    (f : ℕ → ℕ) (hf : ∀ q ∈ s, ∃ j ∈ t, f j ∣ q) :
    mass N s ≤ (0.19226924 * log N ^ 3 * H N) * ∑ j ∈ t, (f j:ℝ)⁻¹ := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum (s := t) fun j _ ↦ multiples_bound hn he (f j))
  unfold mass multiples
  simp_rw [sum_filter]
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun q _ _ ↦ sum_nonneg fun _ _ ↦ ite_nonneg (abs_nonneg _) le_rfl))
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨j,hj,hd⟩ := hf q hq
  have h := single_le_sum (f := fun i ↦ if f i ∣ q then |Ux17.E N q| else 0)
    (fun _ _ ↦ ite_nonneg (abs_nonneg _) le_rfl) hj
  rwa [ite_eq_left hd] at h

/-- Restricting to odd square roots saves a factor of two over the unrestricted tail. -/
theorem odd_tail {B M : ℕ} (hb : 0 < B) :
    ∑ j ∈ Ico B M, (((2*j+1)^2:ℕ):ℝ)⁻¹ ≤ 1 / (4 * B) := by
  by_cases h : B ≤ M
  · let g (j : ℕ) := -(1 / (4 * (j:ℝ)))
    refine le_trans (b := ∑ j ∈ Ico B M, (g (j+1) - g j)) ?_ ?_
    · refine sum_le_sum fun j hj ↦ ?_
      have hp : (0:ℝ) < j := Nat.cast_pos.mpr (hb.trans_le (mem_Ico.mp hj).1)
      dsimp only [g]
      push_cast
      rw [← one_div]
      field_simp
      linarith
    · rw [sum_Ico_sub g h]
      dsimp only [g]
      linarith only [show 0 ≤ 1 / (4 * (M:ℝ)) by positivity]
  · rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty]
    positivity

def squares (N B : ℕ) := (slice N).filter fun q ↦ ∃ d : ℕ, 2*B < d ∧ d^2 ∣ q

theorem square_bound (hn : threshold ≤ N) (he : Even N) {B : ℕ} (hb : 0 < B) :
    mass N (squares N B) ≤ 0.19226924 * log N ^ 3 * H N / (4 * B) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hH := P13.hpos (above hn)
  rw [div_eq_mul_one_div]
  refine le_trans (cover hn he (s := squares N B) (t := Ico B (capN N + 1))
    (filter_subset _ _) (fun j ↦ (2*j+1)^2) ?_)
    (mul_le_mul_of_nonneg_left (odd_tail hb) (by positivity))
  intro q hq
  obtain ⟨hs,d,hd,hdq⟩ := mem_filter.mp hq
  have hm := down hs (dvd_trans (dvd_pow_self d (by decide : 2 ≠ 0)) hdq)
  obtain ⟨_,hcap,hc⟩ := parts hm
  have ho := Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he) hc)
  obtain ⟨j,rfl⟩ := ho
  exact ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,hdq⟩

def rootStart (N : ℕ) := ⌈2.0475 * log N ^ 3⌉₊

theorem square_allowance (hn : threshold ≤ N) (he : Even N) :
    mass N (squares N (rootStart N)) ≤ 0.02347611 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hH := P13.hpos (above hn)
  have h : 2.0475 * log N ^ 3 ≤ rootStart N := Nat.le_ceil _
  have hp := lt_of_lt_of_le (by positivity) h
  refine (square_bound hn he (Nat.cast_pos.mp hp)).trans ?_
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * rootStart N)]
  linarith only [mul_le_mul_of_nonneg_right h hH.le,mul_pos (pow_pos hl 3) hH]

/-- A contiguous band, with no smoothness or squarefreeness restriction. -/
def band (N a b : ℕ) := (slice N).filter fun q ↦ a < q ∧ q ≤ b

theorem band_card (he : Even N) {a b : ℕ} (_hab : a ≤ b) :
    2 * (band N a b).card ≤ b + 1 - a := by
  let s := band N a b
  have odd {q : ℕ} (h : q ∈ s) : Odd q :=
    Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he)
      (parts (mem_filter.mp h).1).2.2)
  have hd : Disjoint s (s.image Nat.succ) := by
    refine disjoint_left.mpr fun r hr h ↦ ?_
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    have h1 := Nat.odd_iff.mp (odd hq)
    have h2 := Nat.odd_iff.mp (odd hr)
    omega
  have hs : s ∪ s.image Nat.succ ⊆ Ioc a (b+1) := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · obtain ⟨_,ha,hb⟩ := mem_filter.mp h
      exact mem_Ioc.mpr ⟨ha,by omega⟩
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hr
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injective _ Nat.succ_injective,Nat.card_Ioc] at hc
  rw [two_mul]
  exact hc

/-- For example, any interval of length at most 0.061 a / log² N - 1
starting immediately after a. The endpoint loss is charged before rounding. -/
theorem interval (hn : threshold ≤ N) (he : Even N) {a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b)
    (hw : ((b:ℝ) + 1 - a) * log N ^ 2 ≤ 0.061 * a) :
    mass N (band N a b) ≤ 0.023462 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have hc := (Nat.cast_le.mpr (band_card (N := N) he hab) :
    ((2 * (band N a b).card : ℕ):ℝ) ≤ ((b+1-a:ℕ):ℝ))
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hc
  have hr : ∑ q ∈ band N a b, (q:ℝ)⁻¹ ≤ 0.0305 / log N ^ 2 := by
    refine le_trans (sum_le_sum (s := band N a b) (g := fun _ ↦ (a:ℝ)⁻¹) fun q hq ↦ ?_) ?_
    · rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le hp (Nat.cast_le.mpr (mem_filter.mp hq).2.1.le)
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_div_iff₀ hp (by positivity)]
    linarith only [hw,mul_le_mul_of_nonneg_right hc (sq_nonneg (log N))]
  refine (cost hn he (s := band N a b) (filter_subset _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 0.500000001 * (N:ℝ))).trans ?_
  rw [H,← mul_div_assoc,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right (Sector.cn N).le (Nat.cast_nonneg N),
    Nat.cast_nonneg (α := ℝ) N]

/- Adapt Article169.G20's convolution to the divisor-closed coprime slice.
This keeps the odd harmonic saving at every iteration. -/
open G20
/-- Every ordered factor pair of a slice modulus lies in the slice product. -/
private theorem convolution (N : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ slice N, ∑ d ∈ n.divisors, f d * f (n / d)) ≤
      (∑ d ∈ slice N, f d)^2 := by
  rw [sum_sigma', sq, sum_mul_sum, ← sum_product']
  let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  apply sum_le_sum_of_injOn e
  · rintro ⟨n,d⟩ hn ⟨m,c⟩ hm he
    obtain ⟨hd, hq⟩ := Prod.mk.inj he
    change d = c at hd
    change n / d = m / c at hq
    subst c
    have hnm : n = m := by
      calc
        n = d * (n / d) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hn).2)).symm
        _ = d * (m / d) := by rw [hq]
        _ = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp hm).2)
    subst m
    rfl
  · intro x hx
    obtain ⟨⟨n,d⟩, hn, rfl⟩ := mem_image.mp hx
    obtain ⟨hn',hd⟩ := mem_sigma.mp hn
    have h := Nat.dvd_of_mem_divisors hd
    exact mem_product.mpr ⟨down hn' h,down hn' (Nat.div_dvd_of_dvd h)⟩
  · exact fun _ _ ↦ le_rfl
  · exact fun _ _ _ ↦ mul_nonneg (hf _) (hf _)

theorem slice_moment (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    ∑ n ∈ slice N, tau n ^ k / n ≤ (0.249950002 * log N) ^ (2^k : ℕ) := by
  induction k with
  | zero => simpa [one_div] using Next75A12.full_odd_cost hn he
  | succ k ih =>
    rw [pow_succ 2 k, pow_mul]
    have hf (n : ℕ) : 0 ≤ tau n ^ k / n := by unfold tau; positivity
    refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun n _ => hf n) ih 2)
    apply le_trans _ (convolution N (fun n => tau n ^ k / n) hf)
    refine sum_le_sum fun n _ => ?_
    have he : tau n ^ (k+1) / n = ∑ _d ∈ n.divisors, tau n ^ k / n := by
      rw [sum_const, nsmul_eq_mul, pow_succ]
      unfold tau
      ring
    rw [he]
    refine sum_le_sum fun d hd => ?_
    have hm : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hu := tau_mul_le d (n / d)
    rw [hm] at hu
    rw [div_mul_div_comm, ← Nat.cast_mul, hm, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold tau; positivity) hu _)
      (Nat.cast_nonneg _)


def heavy (N : ℕ) (T : ℝ) := (slice N).filter fun q ↦ T ≤ tau q

theorem heavy_bound (hn : threshold ≤ N) (he : Even N) {T : ℝ} (ht : 0 < T) :
    mass N (heavy N T) ≤ 0.00301 * log N ^ 6 * H N / T ^ 2 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hs : heavy N T ⊆ slice N := filter_subset _ _
  have hm : (∑ q ∈ heavy N T, (q:ℝ)⁻¹) * T^2 ≤ (0.249950002 * log N)^4 := by
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs
      (f := fun q ↦ tau q ^ 2 / q) (fun _ _ _ ↦ by positivity)).trans (slice_moment hn he 2))
    rw [sum_mul]
    refine sum_le_sum fun q hq ↦ ?_
    rw [mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ ht.le (mem_filter.mp hq).2 2) (Nat.cast_nonneg _)
  refine (cost hn he hs).trans ?_
  rw [le_div_iff₀ (by positivity),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 0.500000001 * (N:ℝ))).trans ?_
  unfold H
  field_simp
  nlinarith only [Sector.cn N,mul_le_mul_of_nonneg_right (Sector.cn N).le
    (Nat.cast_nonneg N),Nat.cast_nonneg (α := ℝ) N]

theorem heavy_allowance (hn : threshold ≤ N) (he : Even N) :
    mass N (heavy N (0.36 * log N ^ 3)) ≤ 0.02323 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  refine (heavy_bound hn he (by positivity : 0 < 0.36 * log N ^ 3)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_pos (pow_pos hl 6) (P13.hpos (above hn))]

/-- Joint removal at negligible relative cost. A possible conductor is an
arbitrary integer here. No hypothesis about the occurrence of any zero is used. -/
def removed (N d : ℕ) :=
  multiples N d ∪ squares N ⌈log N ^ 4⌉₊ ∪ heavy N (log N ^ 4)

def rest (N d : ℕ) := slice N \ removed N d

theorem union_bound (N : ℕ) (s t : Finset ℕ) :
    mass N (s ∪ t) ≤ mass N s + mass N t := by
  unfold mass
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem joint (hn : threshold ≤ N) (he : Even N) (hd : log N ^ 4 ≤ d) :
    mass N (removed N d) ≤ 0.240337 * H N / log N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hH := P13.hpos (above hn)
  have hp : (0:ℝ) < d := (pow_pos hl 4).trans_le hd
  have h1 : mass N (multiples N d) ≤ 0.19226924 * H N / log N := by
    refine (multiples_bound hn he d).trans ?_
    rw [← div_eq_mul_inv,div_le_div_iff₀ hp hl]
    linarith only [mul_le_mul_of_nonneg_right hd hH.le]
  have hb : log N ^ 4 ≤ ⌈log N ^ 4⌉₊ := Nat.le_ceil _
  have hbp := (pow_pos hl 4).trans_le hb
  have h2 : mass N (squares N ⌈log N ^ 4⌉₊) ≤ 0.04806731 * H N / log N := by
    refine (square_bound hn he (Nat.cast_pos.mp hbp)).trans ?_
    rw [div_le_div_iff₀ (by positivity) hl]
    linarith only [mul_le_mul_of_nonneg_right hb hH.le]
  have h3 : mass N (heavy N (log N ^ 4)) ≤ 0.00000045 * H N / log N := by
    refine (heavy_bound hn he (pow_pos hl 4)).trans ?_
    rw [div_le_div_iff₀ (by positivity) hl]
    linarith only [mul_le_mul_of_nonneg_right (Sector.at_tower hn)
      (mul_pos (pow_pos hl 7) hH).le,mul_pos (pow_pos hl 7) hH]
  unfold removed
  refine (union_bound N _ _).trans ((add_le_add
    ((union_bound N _ _).trans (add_le_add h1 h2)) h3).trans_eq ?_)
  ring

theorem residual (hn : threshold ≤ N) (he : Even N) (hd : log N ^ 4 ≤ d) :
    totalErr N ≤ mass N (rest N d) + 0.240337 * H N / log N := by
  have hs : removed N d ⊆ slice N :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have eq : mass N (rest N d) = totalErr N - mass N (removed N d) :=
    sum_sdiff_eq_sub hs
  linarith only [eq,joint hn he hd]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hd : log N ^ 4 ≤ d)
    (hr : mass N (rest N d) ≤ 0.023476286949247945 * H N) :
    Joint.Pooled N 1.699998 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hH := P13.hpos (above hn)
  have h : 0.240337 * H N / log N ≤ 0.000000000000000001 * H N := by
    rw [div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_right (K15.huge hn) hH.le,hH]
  exact Pool75.pooled_of_error hn he (by linarith only [hr,h,residual hn he hd])

#print axioms pointwise
#print axioms multiples_bound
#print axioms conductor
#print axioms square_allowance
#print axioms interval
#print axioms slice_moment
#print axioms heavy_allowance
#print axioms joint
#print axioms residual
#print axioms pooled
end Article169.A76N12
