import Close85
import A85N10
import A85N19

/-! Direct counting on the complement of the main switching sector.
The extended strip is priced using the corrected discrepancy even in
the exceptional-conductor case. Only label 15 gets a flat low tariff. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A86N19

open Finset Real Sift Tables Book52 Angle Pricing Charge55 GoldbachBelowTwo.Sieve
open B81N19 (untouched remain)
open B81N06 (strip extra extra_nonneg)
open A80N10 (pending deficit)
open B76N17 (singleErr)
open private Article169.A79N10.ticket Article169.A79N10.scale from A79N10
attribute [local irreducible] Mertens52.eps
variable {N p i r s q : ℕ} {L : Finset ℕ} {Y : ℝ}

section Strip
open Kernel53
open B81N06.Extended (used)
open private Article169.B81N06.Extended.facts Article169.B81N06.Extended.in_used
  Article169.B81N06.major Article169.B81N06.chargeAt Article169.B81N06.progression
  Article169.B81N06.integral Article169.B81N06.block from B81N06

private theorem weight (hn : threshold ≤ N) :
    (∑ q ∈ strip N, 1 / (q.totient:ℝ)) ≤ 1 := by
  let a : ℝ := 0.2945
  let b : ℝ := 0.411765
  let T := primes (Cut.z N b) \ primes (Cut.z N a)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have cut (q : ℕ) (hp : q.Prime) (t : ℝ) :
      q < Cut.z N t ↔ V04.size N q < t := by
    rw [Cut.z,Nat.lt_ceil,V04.size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
      log_lt_log_iff (by exact_mod_cast hp.pos) (rpow_pos_of_pos (zero_lt_one.trans hN) _)]
  have sub : V04.band N a b ⊆ T := by
    intro q hq
    obtain ⟨hp,_,hl,hu⟩ := V04.mem_band.mp hq
    have pr := (mem_filter.mp hp).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((cut q pr b).mpr hu),pr⟩,
      fun e => hl.not_gt ((cut q pr a).mp (mem_range.mp (mem_filter.mp e).1))⟩
  have hu := BL09.interval_sharp hn (by norm_num [a] : 0.01 ≤ a) (by norm_num [a,b] : a ≤ b)
  refine le_trans ?_ (hu.trans ?_)
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
    · refine sum_le_sum fun q hq ↦ ?_
      have pr := (Article169.B81N06.Extended.facts hq).1
      rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
    · intro q hq _
      have pr := (mem_filter.mp (mem_sdiff.mp hq).1).2
      exact div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  · have h := log_le_sub_one_of_pos (show 0 < b / a by norm_num [a,b])
    unfold a b at *
    linarith only [h]

private theorem window_corrected (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) :
    (∑ d ∈ strip N, excess N (BL18.radius N) d) ≤
    1.00000000000001 * Bias79.hard N (modulus L) Y + 0.00000013 * H N := by
  let S := strip N
  let D := BL18.radius N
  have hw : S ⊆ strip N := Subset.refl _
  have hc : 0 < ordinary := by norm_num [ordinary]
  have hB : (0:ℝ) ≤ 0.00000000000001 := by norm_num
  have hβ : ∀ d ∈ S, |T04.beta true N ordinary (D d)| ≤ 0.00000000000001 := by
    · intro q _
      unfold D
      refine (BL04.beta_small hn he le_rfl _).trans ?_
      have hpow : (10:ℝ)^16 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
  have hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d ordinary := by
    · intro q hq
      obtain ⟨hp,hc,hl,_⟩ := Article169.B81N06.Extended.facts hq
      exact ⟨hp.pos,hc,V04.coprime_small hp ((by norm_num [ordinary] : ordinary ≤ 0.2945).trans hl)⟩
  have hs : ∀ d ∈ S, (d:ℝ) * T04.width N ordinary (D d) ≤ (N:ℝ)^(0.4999:ℝ) :=
    fun _ hq ↦ by
      have hi := Article169.B81N06.Extended.facts hq
      exact Ux17.width_le hn (BL18.fits_radius hn hi.1.pos (by unfold ordinary; linarith only [hi.2.2.2]))
  have hmark : used N ⊆ R70A12.marked N := filter_subset _ _
  let P := (modulus (small N ordinary)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff true N ordinary (D x.1) x.2
  let F := fun x : ℕ × ℕ => Nat.lcm x.1 x.2
  let R := (S ×ˢ P).filter fun x => w x ≠ 0
  have cop {d r : ℕ} (hd : d ∈ S) (hr : r ∈ P) : d.Coprime r :=
    Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hr).1
      (Nat.coprime_prod_right_iff.mpr (hf d hd).2.2)
  have hi : Set.InjOn F (↑R : Set (ℕ × ℕ)) := by
    rintro ⟨d,q⟩ hx ⟨e,r⟩ hy h
    obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp (show (d,q) ∈ R from hx)).1
    obtain ⟨he',hr⟩ := mem_product.mp (mem_filter.mp (show (e,r) ∈ R from hy)).1
    change Nat.lcm d q = Nat.lcm e r at h
    rw [(cop hd hq).lcm_eq_mul,(cop he' hr).lcm_eq_mul] at h
    have de : d = e := Nat.dvd_antisymm
      ((cop hd hr).dvd_of_dvd_mul_right (show d ∣ e*r by rw [← h]; exact dvd_mul_right _ _))
      ((cop he' hq).dvd_of_dvd_mul_right (show e ∣ d*q by rw [h]; exact dvd_mul_right _ _))
    change d*q = e*r at h
    rw [← de] at h ⊢
    rw [Nat.mul_left_cancel (hf d hd).1 h]
  have hsub : R.image F ⊆ used N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hwc⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hdn,_⟩ := hf d ht
    have hpc : (modulus (small N ordinary)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    apply Article169.B81N06.Extended.in_used (hw ht) (dvd_mul_right _ _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D := D d) hn hc true hq).2 hwc
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (hs d ht)
  have ht : (∑ d ∈ S, |Bias79.change N (modulus L) Y true (D d) d|) ≤
      Bias79.hard N (modulus L) Y := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x * Bias79.rest N (modulus L) Y (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        unfold Bias79.change
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x * Bias79.rest N (modulus L) Y (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Bias79.rest N (modulus L) Y m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn hc true
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (hsub.trans hmark) fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ used N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    apply Article169.B81N06.Extended.in_used (hw hd) (dvd_refl _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hf d hd).1,Nat.le_floor ?_⟩,(hf d hd).2.1⟩
    have h := (Article169.B81N06.Extended.facts (hw hd)).2.2.2
    rw [V04.size, div_lt_iff₀ (log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))),
      ← log_rpow (zero_lt_one.trans_le hN)] at h
    exact ((log_lt_log_iff (by exact_mod_cast (hf d hd).1)
      (rpow_pos_of_pos (zero_lt_one.trans_le hN) _)).mp h).le.trans
        (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have hj : (∑ d ∈ S, |Ux17.E N d|) ≤ Bias79.hard N (modulus L) Y := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (hs'.trans hmark) (fun _ _ _ ↦ abs_nonneg _))
    exact sum_le_sum fun d hd ↦ le_of_eq (by rw [Bias79.zero_base hM (hf d hd).2.2])
  let K := 1/10^8 * (T09.X N * Q11.density (small N ordinary))
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : (∑ d ∈ S, K * (1 / d.totient)) ≤ 0.00000013 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (weight hn) hK).trans ?_
    unfold K
    linarith only [Bias79.upper hn he]
  refine le_trans ?_ ((add_le_add (add_le_add ht hx) (mul_le_mul_of_nonneg_left hj hB)).trans
    (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun d hd ↦ ?_
  refine (abs_sub_le _ (Ux17.center true N d ordinary (D d)) _).trans
    (add_le_add (Bias79.estimate hn he hM (hf d hd).2.2 _ _) ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hβ d hd) (abs_nonneg _)


private theorem strip_bias (hn : threshold ≤ N) (he : Even N)
    (hM : Bias79.Model N L Y) (hb : Bias79.error N (modulus L) Y ≤ 0.000186 * H N) :
    (∑ p ∈ V20.survivors N, extra N p) ≤ 23.045838 * H N := by
  have hh : Bias79.hard N (modulus L) Y ≤ Bias79.error N (modulus L) Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have hx : (∑ p ∈ V20.survivors N, extra N p) = Article169.B81N06.major N := by
    simp only [extra,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [hx]
  have ht := mul_le_mul_of_nonneg_left (Article169.B81N06.integral hn) (P13.hpos (above hn)).le
  unfold Article169.B81N06.block at ht

  have hs : Article169.B81N06.major N ≤
      12.9023394390240012902339439024 * H N * (∑ q ∈ strip N, Article169.B81N06.chargeAt N q) +
      4.5 * (1.00000000000001 * Bias79.hard N (modulus L) Y + 0.00000013 * H N) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (window_corrected hn he hM) (by norm_num : (0:ℝ) ≤ 4.5)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ hq ↦ Article169.B81N06.progression hn he hq
  unfold strip at hs
  linarith only [hb,hh,ht,hs,P13.hpos (above hn)]

private theorem strip_regular (hn : threshold ≤ N) (he : Even N)
    (ht : totalErr N ≤ 0.000186005 * H N) :
    (∑ p ∈ V20.survivors N, extra N p) ≤ 23.045838 * H N := by
  linarith only [ht,B81N06.strip_price hn he,B81N06.Extended.window_le N,P13.hpos (above hn)]

theorem strip_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, extra N p) ≤ 23.045838 * H N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
    by_cases hs : p.1.primeFactors ⊆ small N ordinary
    · have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
      have hM : Bias79.Model N p.1.primeFactors Y := ⟨hs,by rwa [hq],hy⟩
      exact strip_bias hn he hM (by rwa [hq])
    apply strip_regular hn he
    linarith only [hb,Conductor79.outside hn he hs Y,P13.hpos (above hn)]
  apply strip_regular hn he
  linarith only [Floor82.plain_error hn he (.inl ⟨h,rfl⟩),P13.hpos (above hn)]

end Strip

def fee (i : ℕ) := if i = 15 then 583018870 else 0
def low (N p : ℕ) : ℝ := (((V20.low N (N-p)).map fee).sum:ℝ)/10^8


open private Article169.A81N10.double_cap from A81N10
open private Article169.A80N10.singleton from A80N10
open private Article169.B81N06.floor_strip Article169.B81N06.map_sum
  Article169.B81N06.price_upper from B81N06
open private Article169.A85N10.clean Article169.A85N10.singled Article169.A85N10.bounds
  Article169.A85N10.part_debit Article169.A85N10.invoice_hit Article169.A85N10.invoice_nn
  Article169.A85N10.quarter Article169.A85N10.half Article169.A85N10.flat from A85N10
open private Article169.A85N06.mixed_loss from A85N06
open Next75A17 (pairErr tripleErr)
open V04

theorem last_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, low N p) ≤ 12.070062610882 * H N + 5.8301887 * singleErr N := by
  have h := Article169.B81N06.price_upper hn he fee 0.935494107377705 583018870 5.8301887
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  unfold Article169.A79N10.scale at h
  push_cast at h
  unfold low
  rw [Article169.B81N06.map_sum fee hn]
  linarith only [h,R66A10.scale hn he,P13.hpos (above hn)]

/- The double-row estimate only charges label 15. -/
private theorem double (hn : threshold ≤ N) (hh : p ∈ pending N)
    (ht : 15 ∈ V20.low N (N-p)) (h2 : (V20.low N (N-p)).length = 2) :
    deficit N p ≤ low N p := by
  have h := (A80N10.shape hn hh).2.2
  have hb : A80N10.net N p - A80N10.toll N p ≤ 11.6603774 := by
    rcases h with ⟨_,⟨h,_⟩|⟨_,h⟩⟩|⟨_,_,_,h,_⟩
    · simp [h] at h2
    · exact h
    · simp [h] at h2
  by_cases hd : V20.low N (N-p) = [15,15]
  · norm_num [low,hd,fee,List.getD]
    unfold deficit
    linarith only [hb,A78N10.debit_nonneg N p]
  have hm := Article169.A81N10.double_cap hh h2 ht hd
  have hle : fee 15 ≤ ((V20.low N (N-p)).map fee).sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) (fee 15) (List.mem_map_of_mem ht)
  rw [show fee 15 = 583018870 by decide] at hle
  have hz := (Nat.cast_le (α:=ℝ)).mpr hle
  norm_num only [Nat.cast_ofNat] at hz
  unfold low
  linarith only [hm,hz]

/-- Positive part left after the existing debit and the strip floor. -/
def gap (N p : ℕ) := max 0 (deficit N p - extra N p)

def band (N i : ℕ) := (untouched N).filter fun p ↦ V20.low N (N-p) = [i]
def due (N i : ℕ) := ∑ p ∈ band N i, gap N p

private theorem witness (hn : threshold ≤ N) (hp : p ∈ band N i) (hg : 0 < gap N p)
    {a b l K : ℝ} (ha : 0.1345 ≤ a) (_hl : 0.25 ≤ l)
    (hi : 3 ≤ i) (hi' : i ≤ 6)
    (hsize : ∀ r : ℕ, Tables.level N r = i → a ≤ size N r ∧ size N r < b)
    (hrate : ((Article169.A79N10.ticket i:ℝ) - A80N10.tariff i) / 10^7 ≤
      18/0.10805 * (0.36935 - l))
    (hK : (A85N19.fee i:ℝ) / 10^8 ≤ K) :
    ∃ r s q : ℕ, r.Prime ∧ s.Prime ∧ q.Prime ∧ N-p = r*s*q ∧ 0.5 ≤ size N q ∧
      a ≤ size N r ∧ size N r < b ∧ l ≤ size N s ∧ size N r + size N s < 0.5 ∧
      gap N p ≤ K ∧ gap N p ≤ 18/0.10805 * (size N s - l) := by
  obtain ⟨ht,he⟩ := mem_filter.mp hp
  have hh := (mem_filter.mp ht).1
  have hc := Article169.A85N10.clean hn ht
  have hd := Article169.A80N10.singleton (mem_filter.mp hh).1 he
  have hex : 0 < deficit N p - extra N p :=
    (lt_max_iff.mp hg).resolve_left (lt_irrefl _)
  have hg' : gap N p = deficit N p - extra N p := max_eq_right hex.le
  obtain ⟨r,s,q,pr,ps,pq,hri,hs,hsl,hso,hprod,_,hsum,hq⟩ := Article169.A85N10.singled hn ht he
  obtain ⟨hra,hrb⟩ := hsize r hri
  have hq' : 0.5 ≤ size N q := by
    rcases hq with hq | hq
    · have hsq := (Exceptions.conditions (mem_inter.mp hc).2
        (mem_filter.mp (mem_inter.mp hc).1).2).2.2.2.2
      have hne : s ≠ q := by
        intro e
        have hdiv : s*s ∣ N-p := by rw [hprod,e]; exact ⟨r,by ring⟩
        exact ps.not_isUnit (hsq s hdiv)
      have hqm : q ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
        ⟨pq,by rw [hprod]; exact dvd_mul_left _ _,by rw [hprod]; exact (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pq.pos).ne'⟩
      have hw := Article169.B81N06.floor_strip (mem_inter.mp hc).1 (s:={s,q}) (fun z hz ↦ by
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨hs,hsl,hso.trans_lt hq⟩
        rw [mem_singleton.mp hz]
        exact ⟨hqm,hsl.trans hso,hq⟩)
      simp only [card_insert_of_notMem (by simp [hne] : s ∉ ({q} : Finset ℕ)),
        card_singleton,Nat.cast_add,Nat.cast_one] at hw
      unfold deficit at hex
      interval_cases i <;>
        norm_num [Article169.A79N10.ticket,A80N10.tariff,V20.debits,List.getD] at hd <;>
        linarith only [hw,hd,hex]
    · exact hq
  have hmid := Article169.A85N10.part_debit hn ht hs hsl
    (by linarith only [hsum,hq',hra,ha])
  have hprice : gap N p ≤ 18/0.10805 * (size N s - l) := by
    rw [hg',deficit]
    linarith only [hmid,hd,hrate,extra_nonneg N p]
  refine ⟨r,s,q,pr,ps,pq,hprod,hq',hra,hrb,by linarith only [hprice,hg],
    by linarith only [hsum,hq'],?_,hprice⟩
  have h := A85N19.row hn ht
  rw [A85N19.lowPay,he,List.map_singleton,List.sum_singleton] at h
  linarith only [h,hg',hK]

/- Subdivide the middle prime rather than the first. A thin vertical
slice both shortens the admissible first interval and bounds the
remaining positive price by a linear function at its right end. -/
private def steps : ℕ := 32
private def node (a l : ℚ) (j : ℕ) := l + (0.5-a-l)*j/steps
private def edge (a b l : ℚ) (j : ℕ) := min b (0.5 - node a l j)
private def rate (a l K : ℚ) (j : ℕ) :=
  min K (18/0.10805 * (node a l (j+1) - l))

private def half (a b : ℚ) :=
  ((a+b)/2-a+1/10^12)/a + (b-(a+b)/2+1/10^12)/((a+b)/2)
private def quarter (a b : ℚ) := half a ((a+b)/2) + half ((a+b)/2) b

private def cost (a b l K : ℚ) (j : ℕ) :=
  64.23 * quarter a (edge a b l j) *
    (rate a l K j * quarter (node a l j) (node a l (j+1)))

private def slice (N p : ℕ) (a b l K : ℚ) (j : ℕ) :=
  A85N10.invoice N p a (edge a b l j) (node a l j) (node a l (j+1)) 0.5
    (fun _ ↦ rate a l K j)

private theorem cast_quarter (a b : ℚ) :
    ((quarter a b:ℚ):ℝ) = Article169.A85N10.quarter a b := by
  unfold quarter half Article169.A85N10.quarter Article169.A85N10.half
  push_cast
  rfl

private theorem locate {a l : ℚ} {t : ℝ}
    (ht : (l:ℝ) ≤ t) (hu : t < 0.5-(a:ℝ)) :
    ∃ j ∈ range steps, (node a l j:ℝ) ≤ t ∧ t < (node a l (j+1):ℝ) := by
  have h (k : ℕ) (hk : t < (node a l k:ℝ)) :
      ∃ j ∈ range k, (node a l j:ℝ) ≤ t ∧ t < (node a l (j+1):ℝ) := by
    induction k with
    | zero => simp [node] at hk; exact (not_lt_of_ge ht hk).elim
    | succ k ih =>
      rcases lt_or_ge t (node a l k:ℝ) with h|h
      · obtain ⟨j,hj,hw⟩ := ih h
        exact ⟨j,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)),hw⟩
      · exact ⟨k,mem_range.mpr (Nat.lt_succ_self k),h,hk⟩
  apply h
  unfold node steps
  push_cast
  linarith only [hu]

private theorem grid (hn : threshold ≤ N) (he : Even N)
    {a b l K R : ℚ} (ha : 0.1345 ≤ (a:ℝ)) (hb : (a:ℝ) ≤ b)
    (hl : 0.25 ≤ (l:ℝ)) (htu : (a:ℝ)+l ≤ 0.5) (hK0 : 0 ≤ (K:ℝ))
    (hi : 3 ≤ i) (hi' : i ≤ 6)
    (hsize : ∀ r : ℕ, Tables.level N r = i → (a:ℝ) ≤ size N r ∧ size N r < (b:ℝ))
    (hrate : ((Article169.A79N10.ticket i:ℝ) - A80N10.tariff i) / 10^7 ≤
      18/0.10805 * (0.36935 - (l:ℝ)))
    (hK : (A85N19.fee i:ℝ) / 10^8 ≤ K)
    (hcost : (∑ j ∈ range steps, cost a b l K j) ≤ R) :
    due N i ≤ (R:ℝ) * H N := by
  have hstep : 0 ≤ 0.5 - (a:ℝ) - l := by linarith only [htu]
  have bounds (j : ℕ) (hj : j ∈ range steps) :
      (l:ℝ) ≤ node a l j ∧ (node a l j:ℝ) ≤ node a l (j+1) ∧
      (a:ℝ) ≤ edge a b l j ∧ 0 ≤ (rate a l K j:ℝ) := by
    have hu : (j:ℝ) ≤ 32 := by exact_mod_cast (Nat.le_of_lt (mem_range.mp hj))
    have hh := mul_le_mul_of_nonneg_left hu hstep
    have hz := mul_nonneg hstep (Nat.cast_nonneg (α:=ℝ) j)
    unfold rate edge node steps
    push_cast
    refine ⟨?_,?_,le_min hb ?_,le_min hK0 ?_⟩ <;> linarith only [hh,hz,hstep]
  have nn (p j : ℕ) (hj : j ∈ range steps) : 0 ≤ slice N p a b l K j :=
    Article169.A85N10.invoice_nn hn p _ _ _ (fun _ _ _ ↦ (bounds j hj).2.2.2)
  have pay (p : ℕ) (hp : p ∈ band N i) : gap N p ≤ ∑ j ∈ range steps, slice N p a b l K j := by
    by_cases hg : 0 < gap N p
    case neg => exact (le_of_not_gt hg).trans (sum_nonneg (nn p))
    obtain ⟨r,s,q,pr,ps,pq,heq,hq,hra,hrb,hsl,hsu,hk,hlin⟩ :=
      witness hn hp hg ha hl hi hi' hsize hrate hK
    obtain ⟨j,hj,hlo,hup⟩ := locate (a:=a) hsl (by linarith only [hra,hsu])
    have hpr : gap N p ≤ (rate a l K j:ℝ) := by
      unfold rate
      push_cast
      exact le_min hk (by linarith only [hlin,hup])
    have hv := (mem_inter.mp (Article169.A85N10.clean hn (mem_filter.mp hp).1)).1
    refine hpr.trans (le_trans ?_ (single_le_sum (nn p) hj))
    unfold slice
    refine Article169.A85N10.invoice_hit hn hv pr ps pq hra ?_ hlo hup hsu.le
      (by linarith only [hq]) heq (fun _ _ _ ↦ (bounds j hj).2.2.2)
    unfold edge
    push_cast
    exact lt_min hrb (by linarith only [hsu,hlo])
  have sub : band N i ⊆ V20.survivors N := fun p hp ↦
    (mem_inter.mp (Article169.A85N10.clean hn (mem_filter.mp hp).1)).1
  refine le_trans (sum_le_sum pay) ?_
  rw [sum_comm]
  have h := mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr hcost) (P13.hpos (above hn)).le
  rw [Rat.cast_sum,sum_mul] at h
  refine le_trans ?_ h
  refine sum_le_sum fun j hj ↦ ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ ↦ nn p j hj)) ?_
  obtain ⟨h1,h2,h3,h4⟩ := bounds j hj
  have hflat := Article169.A85N10.flat (v:=0.5) (d:=0.24995) (C:=64.23)
    hn he ((by norm_num [ordinary] : ordinary ≤ 0.1345).trans ha) h3
    (hl.trans h1) h2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h4
  refine hflat.trans_eq ?_
  unfold cost
  push_cast
  rw [cast_quarter,cast_quarter]
  ring

theorem due3 (hn : threshold ≤ N) (he : Even N) :
    due N 3 ≤ 0.351928 * H N := by
  have h := grid (i:=3) (a:=0.1345) (b:=0.14275) (l:=0.334352) (K:=1.3301887) (R:=0.351928)
    hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by
      intro r hr
      have hx := Article169.A85N10.bounds (by decide : 3 < 16) (by decide) hr
      norm_num [edges,List.getD] at hx ⊢
      constructor <;> linarith only [hx])
    (by norm_num [Article169.A79N10.ticket,A80N10.tariff,V20.debits,List.getD])
    (by norm_num [A85N19.fee,List.getD]) (by decide +kernel)
  push_cast at h
  exact h

theorem due4 (hn : threshold ≤ N) (he : Even N) :
    due N 4 ≤ 0.325163 * H N := by
  have h := grid (i:=4) (a:=0.14275) (b:=0.15175) (l:=0.331974) (K:=1.7264151) (R:=0.325163)
    hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by
      intro r hr
      have hx := Article169.A85N10.bounds (by decide : 4 < 16) (by decide) hr
      norm_num [edges,List.getD] at hx ⊢
      constructor <;> linarith only [hx])
    (by norm_num [Article169.A79N10.ticket,A80N10.tariff,V20.debits,List.getD])
    (by norm_num [A85N19.fee,List.getD]) (by decide +kernel)
  push_cast at h
  exact h

theorem due5 (hn : threshold ≤ N) (he : Even N) :
    due N 5 ≤ 0.326506 * H N := by
  have h := grid (i:=5) (a:=0.15175) (b:=0.16675) (l:=0.327217) (K:=2.5188679) (R:=0.326506)
    hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by
      intro r hr
      have hx := Article169.A85N10.bounds (by decide : 5 < 16) (by decide) hr
      norm_num [edges,List.getD] at hx ⊢
      constructor <;> linarith only [hx])
    (by norm_num [Article169.A79N10.ticket,A80N10.tariff,V20.debits,List.getD])
    (by norm_num [A85N19.fee,List.getD]) (by decide +kernel)
  push_cast at h
  exact h

theorem due6 (hn : threshold ≤ N) (he : Even N) :
    due N 6 ≤ 0.044358 * H N := by
  have h := grid (i:=6) (a:=0.16675) (b:=0.18375) (l:=0.322460) (K:=1.79743824) (R:=0.044358)
    hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by
      intro r hr
      have hx := Article169.A85N10.bounds (by decide : 6 < 16) (by decide) hr
      norm_num [edges,List.getD] at hx ⊢
      constructor <;> linarith only [hx])
    (by norm_num [Article169.A79N10.ticket,A80N10.tariff,V20.debits,List.getD])
    (by norm_num [A85N19.fee,List.getD]) (by decide +kernel)
  push_cast at h
  exact h

/- Doubles use no strip at all. Singletons only use strip weight
up to their positive deficit. Outside untouched both prices return. -/
def rebate (N p : ℕ) :=
  if (V20.low N (N-p)).length = 2 then extra N p
  else max 0 (extra N p - deficit N p)

def free (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ untouched N, (low N p + extra N p)) +
  ∑ p ∈ untouched N, rebate N p

theorem free_nn (N : ℕ) : 0 ≤ free N := by
  refine add_nonneg (sum_nonneg fun p _ ↦ add_nonneg (by unfold low; positivity)
    (extra_nonneg _ _)) (sum_nonneg fun p _ ↦ ?_)
  unfold rebate
  split
  · exact extra_nonneg _ _
  · exact le_max_left _ _

private def part (N p i : ℕ) :=
  if V20.low N (N-p) = [i] then gap N p else 0

private theorem row (hn : threshold ≤ N) (hp : p ∈ untouched N) :
    deficit N p + rebate N p ≤ low N p + extra N p +
      (part N p 3 + part N p 4 + part N p 5 + part N p 6) := by
  have hh := (mem_filter.mp hp).1
  have hnn : 0 ≤ low N p := by unfold low; positivity
  have hn' (j : ℕ) : 0 ≤ part N p j :=
    ite_nonneg (le_max_left _ _) le_rfl
  by_cases h2 : (V20.low N (N-p)).length = 2
  · have ht : 15 ∈ V20.low N (N-p) := by
      rcases (A80N10.shape hn hh).2.2 with ⟨h,_⟩|⟨i,_,_,hi,_⟩
      · exact h
      · simp [hi] at h2
    rw [rebate,ite_eq_left h2]
    linarith only [double hn hh ht h2,hn' 3,hn' 4,hn' 5,hn' 6]
  rw [rebate,ite_eq_right h2]
  rcases le_total (deficit N p) (extra N p) with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    linarith only [hnn,hn' 3,hn' 4,hn' 5,hn' 6]
  rw [max_eq_left (sub_nonpos.mpr h),add_zero]
  obtain ⟨i,hlo,hhi,hi⟩ : ∃ i, 3 ≤ i ∧ i ≤ 15 ∧ V20.low N (N-p) = [i] := by
    rcases (A80N10.shape hn hh).2.2 with ⟨_,⟨hi,_⟩|⟨ht,_⟩⟩|⟨i,hl,hu,hi,_⟩
    · exact ⟨15,by decide,le_rfl,hi⟩
    · exact False.elim (h2 ht)
    · exact ⟨i,hl,hu.le,hi⟩
  by_cases h7 : 7 ≤ i
  · have heq : A85N19.lowPay N p = low N p := by
      interval_cases i <;> norm_num [A85N19.lowPay,A85N19.fee,low,fee,hi,List.getD]
    have ht := A85N19.row hn hp
    rw [heq] at ht
    linarith only [ht,hn' 3,hn' 4,hn' 5,hn' 6]
  have h6 : i ≤ 6 := by omega
  interval_cases i <;> norm_num [part,hi,gap,max_eq_right (sub_nonneg.mpr h)] <;>
    linarith only [hnn]

theorem aggregate (hn : threshold ≤ N) :
    remain N + free N ≤
      (∑ p ∈ V20.survivors N, low N p) + (∑ p ∈ V20.survivors N, extra N p) +
      (due N 3 + due N 4 + due N 5 + due N 6) := by
  have hs : untouched N ⊆ V20.survivors N :=
    fun p hp ↦ (mem_inter.mp (Article169.A85N10.clean hn hp)).1
  have h := sum_le_sum (s:=untouched N) fun p hp ↦ row hn hp
  simp only [part,sum_add_distrib] at h
  unfold remain free due band
  rw [sum_sdiff_eq_sub hs]
  simp only [sum_filter,sum_add_distrib]
  linarith only [h]

theorem strip_net (hn : threshold ≤ N) (he : Even N) :
    remain N + free N ≤ (∑ p ∈ V20.survivors N, low N p) + 24.093793 * H N := by
  linarith only [aggregate hn,strip_bound hn he,due3 hn he,due4 hn he,due5 hn he,due6 hn he]

theorem residual_budget (hn : threshold ≤ N) (he : Even N) :
    remain N + free N + 5.8301887 * (pairErr N + B81N10.extraErr N + tripleErr N) ≤
      36.164949913981 * H N := by
  linarith only [strip_net hn he,last_price hn he,Article169.A85N06.mixed_loss hn he,
    P13.hpos (above hn)]

open private Article169.B81N19.prices Article169.B81N19.tariff_total Article169.B81N19.pooled from B81N19

private def price (i : ℕ) := 10 * Article169.B81N19.prices i + fee i

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    remain N + free N + A79N10.singles N + (∑ p ∈ V20.survivors N, A80N10.toll N p) ≤
    3.065906712644565 * (T09.X N * Q11.density (small N ordinary)) +
      8.7169811 * singleErr N + 24.093793 * H N := by
  have h := Article169.B81N06.price_upper hn he price 3.065906712644565 871698110 8.7169811
    (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  unfold Article169.A79N10.scale at h
  push_cast at h
  have ht := strip_net hn he
  unfold low at ht
  rw [Article169.B81N06.map_sum fee hn] at ht
  have hx : (∑ i ∈ range 16, (Article169.B81N19.prices i:ℝ) / 10^7 * J12a.bandCount N i) +
      (∑ i ∈ range 16, (fee i:ℝ) / 10^8 * J12a.bandCount N i) =
      ∑ i ∈ range 16, (price i:ℝ) / 10^8 * J12a.bandCount N i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold price
    push_cast
    ring
  linarith only [h,hx,ht,Article169.B81N19.tariff_total hn]

/- Transfer the unspent high-rank allowance *after* removing the
credits already present in gain.  This quantity has no discrepancy
term from the uncorrected high-rank test. -/
open A85N06 (gain priced uplift tightCredit highLoss)
open A78N06 (rankSaving common)
open A80N06 (cellCredit)
open A80N06.Early (bandSlack)
open A79N10 (shortCount)
open B81N10 (extraErr)
open private Article169.A78N06.log_upper from A78N06
open private Article169.A80N10.balance_raw from A80N10
open private Article169.A85N06.extra_nonneg from A85N06

def highSpare (N : ℕ) :=
  5.624018015697002141363 * H N + 5.0519545 * (0.000187696 * H N) -
    (Top.total N - B76N06.low N + B76N06.credits N - A85N08.reserve N +
      A85N06.rebate N + tightCredit N + cellCredit N + rankSaving N)

theorem high_recovery (hn : threshold ≤ N) (he : Even N) :
    max 0 (A85N08.delta N) + 5.0519545 * (0.000187696 * H N - highLoss N) ≤
      highSpare N := by
  have h := A80N06.high hn he
  unfold A78N06.upperSaving A79N06.rowCredit A78N06.room at h
  unfold highSpare A85N08.reserve
  rw [← max_add_add_right]
  apply max_le
  · unfold A85N06.rebate tightCredit
    linarith only [h]
  · unfold A85N08.delta
    linarith only [A85N06.high_exact hn he]

theorem high_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ highSpare N :=
  le_trans (add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (A85N06.high_loss hn he)))) (high_recovery hn he)

/-- These four balances are available simultaneously. -/
def spare (N : ℕ) :=
  highSpare N + (32.633017 * H N - A85N08.emptyCost N) +
    (Budget64.S N - (priced N + uplift N)) + Close85.extra N

theorem spare_floor (hn : threshold ≤ N) (he : Even N) :
    highSpare N + Close85.extra N ≤ spare N := by
  unfold spare A85N08.emptyCost
  linarith only [A85N06.empty hn he,A85N06.joint hn he]

private theorem account (hn : threshold ≤ N) :
    Budget64.S N + Ledger77.refund N + Close85.extra N -
      Pool76.bill N - 2 * (H N / 10^143) ≤ 18 * (Article169.D b170 N:ℝ) := by
  have h := A85N08.account hn
  unfold A85N08.net Close83.rowBill at h
  unfold Close85.extra
  rcases max_choice (A85N09.gain N) (A85N08.credit N) with h'|h' <;>
    rw [h'] <;> linarith only [h,A85N09.account hn]

private theorem raw (N : ℕ) :
    Sharp54.bill N + B76N06.credits N - A85N08.reserve N +
      (A85N06.rebate N + tightCredit N + cellCredit N) + rankSaving N + highSpare N =
    B76N06.low N + 18 * (OffDiagonal.count N:ℝ) - J07a.credit N - V17.saving N +
    5.624018015697002141363 * H N + 5.0519545 * (0.000187696 * H N) := by
  unfold highSpare Sharp54.bill
  ring

private theorem early (hn : threshold ≤ N) (he : Even N) :
    8.06141011519719 * H N - A79N10.bill N + 18 * shortCount N +
    gain N + bandSlack N + A85N08.earlySaving N + spare N +
      9.5094336 * extraErr N < 18 * (Article169.D b170 N:ℝ) := by
  have h := raw N
  rw [B76N06.low,A76N10.split_low] at h
  have ht := account hn
  unfold Pool76.bill at ht
  have ha := A85N08.early hn he
  unfold Sieve76.marked at ha
  unfold gain spare A85N08.emptyCost priced
  unfold A85N08.reserve at h
  linarith only [ht,h,ha,Article169.A85N06.mixed_loss hn he,
    P13.hpos (above hn),Article169.A78N06.log_upper hn]

def credit (N : ℕ) : ℝ :=
  A81N10.excess N + 18 * A81N19.survivors N + 18 * shortCount N +
  gain N + spare N + 3.1698114 * singleErr N + 6.6037733 * extraErr N +
  A79N10.deductions N + A80N10.returned N + A80N10.otherDebit N +
  A85N08.unredeemed N + A85N08.change N

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    highSpare N + Close85.extra N + gain N + A80N10.returned N + A80N10.otherDebit N ≤
      credit N := by
  have hx : 0 ≤ A81N10.excess N := sum_nonneg fun _ _ ↦ le_max_left _ _
  have hy : 0 ≤ A81N19.survivors N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hs : 0 ≤ shortCount N := by unfold shortCount; positivity
  have hi : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold credit
  linarith only [hx,hy,hs,hi,spare_floor hn he,Article169.A85N06.extra_nonneg N,
    A79N10.deductions_nonneg N,A85N08.unredeemed_nn N,A85N08.change_nn N]

/-- The high-rank credit remains available also when actual positive
costs are used instead of their analytic majorant. -/
theorem actual (hn : threshold ≤ N) (he : Even N) :
    2.35185473 * H N - A85N06.cost N - remain N + credit N <
      18 * (Article169.D b170 N:ℝ) := by
  have ht := early hn he
  unfold bandSlack A85N08.earlySaving at ht
  have hh := (le_max_right _ _).trans (A85N08.surplus_dominates hn)
  have hp := Article169.B81N19.pooled hn he
  unfold Article169.A79N10.scale at hp
  unfold credit
  linarith only [ht,hh,hp,A85N06.pool hn he,B81N19.settlement hn he,
    Article169.A80N10.balance_raw hn,Merge83.lower8 hn he,Merge83.transfer8 N,
    R66A10.scale hn he,P13.hpos (above hn)]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    -(33.812000876527 * H N) - A85N06.cost N + credit N + free N <
      18 * (Article169.D b170 N:ℝ) := by
  have ht := early hn he
  unfold bandSlack A85N08.earlySaving at ht
  have hh := (le_max_right _ _).trans (A85N08.surplus_dominates hn)
  unfold credit
  linarith only [ht,hh,pooled hn he,A85N06.pool hn he,B81N19.settlement hn he,
    Article169.A80N10.balance_raw hn,Merge83.lower8 hn he,Merge83.transfer8 N,
    R66A10.scale hn he,P13.hpos (above hn)]

#print axioms strip_bound
#print axioms last_price
#print axioms due3
#print axioms due4
#print axioms due5
#print axioms due6
#print axioms free_nn
#print axioms aggregate
#print axioms strip_net
#print axioms residual_budget
#print axioms pooled
#print axioms high_recovery
#print axioms high_nn
#print axioms spare_floor
#print axioms credit_floor
#print axioms actual
#print axioms effective
end Article169.A86N19
