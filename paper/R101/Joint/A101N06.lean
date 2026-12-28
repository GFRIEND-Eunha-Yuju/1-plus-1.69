import A100N06
import A100N20

/-! Separate the staircase certificate from the 011 correction by restricting
each 001 step to rows with both anchors below the largest possible panel cutoff.
The full Mix97 payment is never added to the correction. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A101N06
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Anchor57
open private Article169.Next75A19.strip Article169.Next75A19.mass from Next75A19
open private Article169.A99N20.nested Article169.A99N20.seg Article169.A99N20.seg0
  Article169.A99N20.subseg from A99N20
open private Article169.BD11.inside from Route55.D11
variable {N p : ℕ}
local notation "anchors" => J12a.band

def band (N : ℕ) := Article169.A99N20.seg N 0.090975
def nLow (N p : ℕ) := ((band N).filter fun q ↦ q ∣ N-p).card
def reserved (N p : ℕ) := if nLow N p = 2 then Mix97.pay N p else 0
def paid (N : ℕ) := ∑ p ∈ V20.survivors N, reserved N p

theorem band_sub (hn : threshold ≤ N) : band N ⊆ anchors N 0 :=
  (Article169.A99N20.subseg hn (by norm_num : (0.090975:ℝ) ≤ 0.105)).trans
    (Article169.A99N20.seg0 hn).subset

section
open A76N15
open private Article169.A76N15.scale Article169.A76N15.scale_pos
  Article169.A76N15.value Article169.A76N15.extra_eq Article169.A76N15.localCount
  from A76N15
open private Article169.A98N20.charge from A98N20
open private Article169.A100N06.priced Article169.A100N06.main Article169.A100N06.limit
  Article169.A100N06.advance from A100N06
local notation "scale" => Article169.A76N15.scale
local notation "scale_pos" => Article169.A76N15.scale_pos
local notation "hits011" => Article169.A76N15.localCount

private theorem mass_cap (hn : threshold ≤ N) : Z10.mass (band N) ≤ 0.04434 := by
  refine le_trans ?_ ((BL09.interval_sharp hn (by norm_num [ordinary] : 0.01 ≤ ordinary)
    (by norm_num [ordinary] : ordinary ≤ 0.090975)).trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro q hq _
    have hp := (Article169.BD11.inside hq).1
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  · have h := log_le_log (by norm_num [ordinary] : (0:ℝ) < 0.090975 / ordinary)
      (by norm_num [ordinary] : (0.090975:ℝ) / ordinary ≤ (1 + 0.044339/32)^32)
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1 + 0.044339/32)]

private theorem band_price (hn : threshold ≤ N) (he : Even N) :
    Article169.A100N06.main N (band N) ≤ 0.1259401 * scale N * mass3 N := by
  have h175 : Article169.A100N06.priced N 0.0875 2.795530 0.00000000 := by
    unfold Article169.A100N06.priced
    rw [show (0.00000000:ℝ) = 0 by norm_num,zero_mul,zero_mul,sub_zero]
    exact Article169.A100N06.limit hn he (by norm_num) (Subset.refl _) (by norm_num) (by norm_num)
  have h176 : Article169.A100N06.priced N 0.088 2.808191 0.00006787 := by
    apply Article169.A100N06.advance hn he h175 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h177 : Article169.A100N06.priced N 0.0885 2.820967 0.00020915 := by
    apply Article169.A100N06.advance hn he h176 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h178 : Article169.A100N06.priced N 0.089 2.833860 0.00042477 := by
    apply Article169.A100N06.advance hn he h177 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h179 : Article169.A100N06.priced N 0.0895 2.846872 0.00071568 := by
    apply Article169.A100N06.advance hn he h178 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h180 : Article169.A100N06.priced N 0.09 2.860003 0.00108280 := by
    apply Article169.A100N06.advance hn he h179 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h181 : Article169.A100N06.priced N 0.0905 2.873256 0.00152715 := by
    apply Article169.A100N06.advance hn he h180 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h182 : Article169.A100N06.priced N 0.090975 2.885961 0.00202349 := by
    apply Article169.A100N06.advance hn he h181 <;> norm_num [ordinary,Article169.Next75A19.mass]
  unfold Article169.A100N06.priced at h182
  have hk : 0 ≤ 2.885961 * scale N * mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (scale_pos hn he))
      (le_trans (by norm_num) (mass_lower hn))
  have hm := mul_le_mul_of_nonneg_left (mass_cap hn) hk
  unfold band at hm ⊢
  linarith only [hm,h182,hk]

def net (N : ℕ) := raw N - (extra N (anchors N 0) + extra N (band N)) / 2

theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.00000081227 * H N < net N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h₁ := A100N06.raw_bound a hn he
  have h₂ := Article169.A98N20.charge a hn he (Subset.refl (anchors N 0))
  have h₃ := Article169.A98N20.charge a hn he (band_sub hn)
  have h₄ := A100N06.price hn he
  have h₅ := band_price hn he
  have hy (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 12.9023388 * H N * 0.0000016823 ≤ scale N * mass3 N :=
    mul_le_mul (BG08.base_lower hn he) (mass_lower hn) (by norm_num) (scale_pos hn he)
  unfold A85N12.fee at h₁ h₂ h₃
  unfold Article169.A100N06.main at h₄ h₅
  unfold net
  linarith only [P13.hpos (above hn),hs,h₁,h₂,h₃,h₄,h₅,ha,hy 1,hy 2,hy 3,hy 4,
    A85N12.split_net a]
def row (N p : ℕ) : ℝ :=
  (1 - (((start N p).card:ℝ) - 1 + ((nLow N p:ℝ) - 1)) / 2) * hits011 N p

private theorem nested_low (hn : threshold ≤ N) : low N ⊆ band N :=
  Article169.A99N20.nested hn (by norm_num)

theorem net_eq (hn : threshold ≤ N) :
    net N = ∑ p ∈ V20.survivors N, row N p := by
  have h : raw N = ∑ p ∈ V20.survivors N, (hits011 N p:ℝ) := by
    simp only [raw,A76N15.actual,← Prime55.count_eq,S14.count,Article169.A76N15.localCount,← sum_boole]
    rw [sum_comm]
  rw [net,h,Article169.A76N15.extra_eq hn (low_sub hn) (Subset.refl _),
    Article169.A76N15.extra_eq hn (nested_low hn) (band_sub hn),
    ← sum_add_distrib,Finset.sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold row nLow num start
  ring

theorem disjoint (hn : threshold ≤ N) (hw : nLow N p = 2) : row N p ≤ 0 := by
  have hs : nLow N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (band_sub hn))
  have hh : (2:ℝ) ≤ (start N p).card := by exact_mod_cast hw ▸ hs
  unfold row
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
  rw [hw,Nat.cast_ofNat]
  linarith only [hh]

#print axioms net_lower

/-- Positive 011 contribution, retaining the exceptional-row debit. -/
def fresh (N p : ℕ) := max 0 (2 * row N p / 3 - A99N06.debit N p)
def gain (N : ℕ) := ∑ p ∈ V20.survivors N, fresh N p

theorem fresh_zero (hn : threshold ≤ N) (hw : nLow N p = 2) : fresh N p = 0 := by
  have hd : 0 ≤ A99N06.debit N p := by unfold A99N06.debit; split <;> norm_num
  exact max_eq_left (by linarith only [disjoint hn hw,hd])

theorem support_disjoint (hn : threshold ≤ N) (p : ℕ) :
    reserved N p = 0 ∨ fresh N p = 0 := by
  by_cases hw : nLow N p = 2
  · exact Or.inr (fresh_zero hn hw)
  · exact Or.inl (ite_eq_right hw)

theorem fresh_lower (hn : threshold ≤ N) (he : Even N) :
    0.00000054151 * H N < gain N := by
  have hd : ∑ p ∈ V20.survivors N, A99N06.debit N p ≤ 20 * H N / 10^107 := by
    have hf : ((V20.survivors N).filter fun p ↦ p ∈ Exceptions.removed N) ⊆
        Exceptions.removed N := fun _ hp ↦ (mem_filter.mp hp).2
    have hh := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hf)).trans (Exceptions.removed_card hn)
    unfold A99N06.debit
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    linarith only [hh]

  have h := sum_le_sum (s := V20.survivors N) fun p _ ↦
    (show 2 * row N p / 3 - A99N06.debit N p ≤ fresh N p from le_max_right _ _)
  rw [sum_sub_distrib,← sum_div,← mul_sum,← net_eq hn] at h
  unfold gain
  linarith only [h,hd,net_lower hn he,P13.hpos (above hn)]

theorem pointwise (hn : threshold ≤ N) (p : ℕ) :
    reserved N p + fresh N p ≤ A100N06.both N p := by
  have hp : 0 ≤ Mix97.pay N p := by unfold Mix97.pay; split <;> positivity
  have hr : 0 ≤ A98N20.residual N p := by unfold A98N20.residual; split <;> positivity
  have hpaid : Mix97.pay N p ≤ A100N06.both N p :=
    le_max_of_le_left (le_add_of_nonneg_right hr)
  by_cases hw : nLow N p = 2
  · rw [fresh_zero hn hw,add_zero,reserved,ite_eq_left hw]
    exact hpaid
  rw [reserved,ite_eq_right hw,zero_add]
  refine max_le (hp.trans hpaid) (le_max_of_le_right ?_)
  have hs : (smallCount N p:ℝ) ≤ nLow N p :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (nested_low hn)))
  have hv : row N p ≤ Article169.A76N15.value N p := by
    unfold row Article169.A76N15.value
    exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (Nat.cast_nonneg _)
  have hk : 0 ≤ A98N06.keep N p := by unfold A98N06.keep; split <;> positivity
  unfold A99N06.bonus
  linarith only [hv,hk]

theorem combined (hn : threshold ≤ N) : paid N + gain N ≤ A100N06.total N := by
  unfold paid gain A100N06.total
  rw [← sum_add_distrib]
  exact sum_le_sum fun p _ ↦ pointwise hn p

end

section
open A100N20 (Panel side low raw credit volume)
open A92N06.Extra (more)
open BQ16 (countAt)
open private Article169.A100N20.localCount Article169.A100N20.sideCount
  Article169.A100N20.smallCount Article169.A100N20.local_eq Article169.A100N20.extra_ge
  Article169.A100N20.strips_join Article169.A100N20.stripSub from A100N20
local notation "strip" => Article169.Next75A19.strip
variable (d : Panel)

theorem panel_sub (hn : threshold ≤ N) : low d N ⊆ band N := by
  have hx : d.x ≤ 0.090975 := by linarith only [d.cap,d.al,d.ab]
  exact Article169.A99N20.nested hn hx


/- Inside each 001 panel, the smaller product of the two low primes
raises the lower sieve parameter. Integrate its improvement separately. -/
open A100N20 (triples mass3 low_sub)
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique from Route60.Q14
open private Article169.Next75A19.strip_mass from Next75A19
open private Article169.BG17.fits from Route57.G17
open private Article169.R66A01.constant_lower from R66A01
open private Article169.A100N20.scale Article169.A100N20.dis
  Article169.A100N20.side_early Article169.A100N20.low_early
  Article169.A100N20.lower_factor Article169.A100N20.s_upper
  Article169.A100N20.support Article169.A100N20.charge Article169.A100N20.main
  from A100N20
local notation "mu" => Article169.Next75A19.mass
local notation "scale" => Article169.A100N20.scale
variable {t : Finset ℕ}

def y := (2*d.x + ordinary)/3
def delta := d.x - y d
def innerLow (N : ℕ) := strip N ordinary (y d)
def inner (N : ℕ) :=
  (Article169.BQ14.rows (side d N) (innerLow d N)).image Article169.BQ14.pack
def weight (N : ℕ) := ∑ t ∈ inner d N, 1 / ((modulus t).totient:ℝ)
def vol := mu d.lo d.hi * (mu ordinary (y d) * (mu ordinary (y d) - 1/10^20) / 2)

private theorem y_le : y d ≤ d.x := by unfold y; linarith only [d.xl]
private theorem delta_nn : 0 ≤ delta d := sub_nonneg.mpr (y_le d)
private theorem inc (hn : threshold ≤ N) : innerLow d N ⊆ low d N :=
  Article169.A99N20.nested hn (y_le d)
private theorem subset (hn : threshold ≤ N) : inner d N ⊆ triples d N := by
  apply image_mono
  refine product_subset_product (Subset.refl _) ?_
  exact fun _ h ↦ mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp h).1.trans (inc d hn),(mem_powersetCard.mp h).2⟩

private theorem weight_lower (hn : threshold ≤ N)
    (hx0 : 1/10^20 ≤ mu ordinary (y d)) : vol d ≤ weight d N := by
  have hd := (Article169.A100N20.dis d hn).mono (Subset.refl _) (inc d hn)
  have hx : mu ordinary (y d) ≤ Z10.mass (innerLow d N) :=
    Article169.Next75A19.strip_mass hn (by norm_num [ordinary]) (show ordinary ≤ y d by unfold y; linarith only [d.xl]) (((y_le d).trans d.xu).trans (by norm_num))
  have hy : mu d.lo d.hi ≤ Z10.mass (side d N) :=
    Article169.Next75A19.strip_mass hn (le_trans (by norm_num) d.al) d.ab d.be
  have hp := BD11.pair_lower hn (((inc d hn).trans (low_sub d hn)).trans (filter_subset _ _)) hx0 hx
  have hu := sub_nonneg.mpr hx0
  have hv : 0 ≤ mu ordinary (y d) := le_trans (by norm_num) hx0
  refine (mul_le_mul hy hp (div_nonneg (mul_nonneg hv hu) (by norm_num)) (d.yp.trans hy)).trans_eq ?_
  rw [weight,inner,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
    Z10.mass,Z10.layer,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  have pq := BD05.early_prime N q (Article169.A100N20.side_early d hn hq)
  have su := (mem_powersetCard.mp hu).1
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (su h)
  have co : Nat.Coprime q (modulus u) := by
    refine Nat.coprime_prod_right_iff.mpr fun a ha ↦ ?_
    exact (Nat.coprime_primes pq (BD05.early_prime N a
      (Article169.A100N20.low_early d hn (inc d hn (su ha))))).mpr
        (fun h ↦ nq (h.symm ▸ ha))
  change _ = 1 / ((modulus (insert q u)).totient : ℝ)
  rw [show modulus (insert q u) = q * modulus u from prod_insert nq,
    Nat.totient_mul co,Nat.totient_prime pq,Nat.cast_mul,Nat.cast_sub pq.one_le,Nat.cast_one]
  simp only [one_div,mul_inv]

private theorem prod_le (hn : threshold ≤ N) (ht : t ∈ inner d N) :
    (modulus t:ℝ) ≤ (N:ℝ)^(0.28695 - 2*delta d:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have hd := (Article169.A100N20.dis d hn).mono (Subset.refl _) (inc d hn)
  have nq : q ∉ u := fun h ↦ disjoint_left.mp hd hq (hs h)
  have ql : (q:ℝ) < (N:ℝ)^d.hi := Nat.lt_ceil.mp
    (Article169.BD11.inside (mem_filter.mp hq).1).2.2
  change (modulus (insert q u):ℝ) ≤ _
  rw [modulus,prod_insert nq,Nat.cast_mul,show (0.28695 - 2*delta d:ℝ) = d.hi + y d * u.card by rw [hc,Nat.cast_ofNat]; unfold delta; linarith only [d.cap],
    rpow_add (zero_lt_one.trans hN),Nat.cast_prod,rpow_mul_natCast (Nat.cast_nonneg N),← prod_const]
  refine mul_le_mul ql.le ?_ (by positivity) (by positivity)
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ h ↦
    (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (hs h)).1).2.2).le

private theorem inner_factor (hn : threshold ≤ N) (ht : t ∈ inner d N) :
    0.53768 + 15.4*delta d ≤ Kernel53.factor false N ordinary (BE07.radius N t) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
  have hu : s ≤ 2.539 := Article169.A100N20.s_upper d hn (subset d hn ht)
  have hm : (0:ℝ) < modulus t := by
    exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
      (BD05.early_prime N p ((mem_powersetCard.mp (Article169.A100N20.support d hn (subset d hn ht))).1 h)).pos)
  have hr : (N:ℝ)^(0.212949 + 2*delta d:ℝ) ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left (prod_le d hn ht) (by positivity)).trans ?_
    rw [← rpow_add h0]
    apply le_of_eq
    congr 1
    ring
  have hl₁ : 2.44678 + 22.98 * delta d ≤ s := by
    have h := log_le_log (by positivity) hr
    rw [log_rpow h0] at h
    unfold s Core53.z
    rw [log_rpow h0,le_div_iff₀ (mul_pos (by norm_num [ordinary]) (log_pos hN))]
    unfold ordinary at h ⊢
    linarith only [h,log_pos hN]
  have hl : 2.44678 ≤ s := by linarith only [hl₁,delta_nn d]
  have ht2 : 2 ≤ s := by linarith only [hl]
  have hk : (0.537681 + 15.4*delta d) * s ≤ cBuchstab * log (s-1) := by
    have hh : 0.369339 ≤ log (s-1) := by
      have h := Real.sum_range_le_log_div (x:=0.44678/2.44678) (by norm_num) (by norm_num) 4
      norm_num [sum_range_succ] at h
      exact le_trans (by linarith only [h] : 0.369339 ≤ log (1.44678:ℝ))
        (log_le_log (by norm_num) (by linarith only [hl]))
    have hm' : 0 < s-1 := by linarith only [hl]
    have hd := Real.log_le_sub_one_of_pos (by positivity : 0 < 1.44678 / (s-1))
    rw [log_div (by norm_num) hm'.ne'] at hd
    have hstep : 1.44678 / (s-1) ≤ 1 - 0.64*(s-2.44678) := by
      rw [div_le_iff₀ hm']
      nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    have hconst : 0.369339 ≤ log (1.44678:ℝ) := by
      have h := Real.sum_range_le_log_div (x:=0.44678/2.44678) (by norm_num) (by norm_num) 4
      norm_num [sum_range_succ] at h
      linarith only [h]
    linarith only [hl₁,delta_nn d,mul_le_mul_of_nonneg_left hu (delta_nn d),hd,hstep,hconst,mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower (by linarith only [hh] : 0 ≤ log (s-1))]
  have hs : 0 < s := by linarith only [hl]
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false]
  rw [buchstabf_eq_on_2_4 _ ht2 (by linarith only [hu])]
  linarith only [(le_div_iff₀ hs).mpr hk,Positive54.eps_small]
theorem raw_lower (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.53768 * scale N * mass3 d N + 15.4 * delta d * scale N * weight d N - 1.00000000000001 * A85N12.fee a 3 ≤ raw d N := by
  have herr := A85N12.localized a (s:=triples d N) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun _ ht ↦ by obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (Article169.A100N20.support d hn ht); exact ⟨l,hl⟩)
    (fun _ ht ↦ (mem_powersetCard.mp (Article169.A100N20.support d hn ht)).2)
    (fun _ ht ↦ BG17.support hn (Article169.A100N20.support d hn ht)) false

  have hl : 0.53768 * scale N * mass3 d N + 15.4 * delta d * scale N * weight d N ≤
      ∑ t ∈ triples d N, Dual69.lowerPrice N t := by

    have sub := subset d hn
    have hx : 0.53768 * scale N * (mass3 d N - weight d N) ≤
        ∑ t ∈ triples d N \ inner d N, Dual69.lowerPrice N t := by
      rw [mass3,weight,← sum_sdiff_eq_sub sub,mul_sum]
      refine sum_le_sum fun t ht ↦ ?_
      have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
        (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
      unfold Dual69.lowerPrice Ideal53.price Article169.A100N20.scale
      convert mul_le_mul_of_nonneg_left
        (Article169.A100N20.lower_factor d hn (mem_sdiff.mp ht).1) hc using 1 <;> ring
    have hy : (0.53768 + 15.4 * delta d) * scale N * weight d N ≤
        ∑ t ∈ inner d N, Dual69.lowerPrice N t := by
      rw [weight,mul_sum]
      refine sum_le_sum fun t ht ↦ ?_
      have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
        (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
      unfold Dual69.lowerPrice Ideal53.price Article169.A100N20.scale
      convert mul_le_mul_of_nonneg_left (inner_factor d hn ht) hc using 1 <;> ring
    rw [sum_sdiff_eq_sub sub] at hx
    linarith only [hx,hy]
  refine (sub_le_sub hl herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  unfold Dual69.lowerPrice
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _

def richer := credit d + 15.4 * delta d * 12.9023388 * vol d

theorem richer_lower (hn : threshold ≤ N) (he : Even N)
    (hx0 : 1/10^20 ≤ mu ordinary (y d)) :
    richer d * H N < raw d N - A100N20.extra d N (anchors N 0) := by
  have hw : 12.9023388 * H N * vol d ≤ scale N * weight d N :=
    (mul_le_mul_of_nonneg_left (weight_lower d hn hx0)
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)).trans
        (mul_le_mul_of_nonneg_right (BG08.base_lower hn he)
          (show 0 ≤ weight d N from sum_nonneg fun _ _ ↦ by positivity))
  have hdel := mul_le_mul_of_nonneg_left hw (delta_nn d)
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h₁ := raw_lower d a hn he
  have h₂ := Article169.A100N20.charge d a hn he (Subset.refl (anchors N 0))
  have h₃ := A100N20.price d hn he
  unfold Article169.A100N20.main at h₃

  have hs := mul_le_mul_of_nonneg_right (BG08.base_lower hn he)
    (show 0 ≤ mass3 d N from sum_nonneg fun _ _ ↦ by positivity)
  change 12.9023388 * H N * mass3 d N ≤ scale N * mass3 d N at hs
  have hm := mul_le_mul_of_nonneg_left (A100N20.mass_lower d hn) (P13.hpos (above hn)).le
  have hy (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h₁ h₂
  unfold richer credit
  linarith only [hdel,h₁,h₂,h₃,ha,hs,hm,hy 1,hy 2,hy 3,hy 4,
    A85N12.split_net a,P13.hpos (above hn)]

def bucket (N : ℕ) := ∑ p ∈ V20.survivors N,
  if (start N p).card = 2 ∧ nLow N p = 2 then
    (Article169.A100N20.sideCount d N p:ℝ) else 0

theorem bucket_lower (hn : threshold ≤ N) (he : Even N) :
    1/10^20 ≤ mu ordinary (y d) → richer d * H N < bucket d N := by
  intro hx0
  have h : raw d N = ∑ p ∈ V20.survivors N, (Article169.A100N20.localCount d N p:ℝ) := by
    simp only [raw,A100N20.actual,← Prime55.count_eq,S14.count,
      Article169.A100N20.localCount,← sum_boole]
    rw [sum_comm]
  refine (richer_lower d hn he hx0).trans_le
    ((sub_le_sub h.le (Article169.A100N20.extra_ge d hn)).trans ?_)
  rw [← sum_sub_distrib,bucket]
  refine sum_le_sum fun p _ ↦ ?_
  have hs : Article169.A100N20.smallCount d N p ≤ nLow N p :=
    card_le_card (filter_subset_filter _ (panel_sub d hn))
  have hw : nLow N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (band_sub hn))
  by_cases ha : (start N p).card = 2
  · by_cases hb : Article169.A100N20.smallCount d N p = 2
    · simp [ha,Article169.A100N20.local_eq d hn,hb,
        show nLow N p = 2 by omega]
    have hc : Article169.A100N20.smallCount d N p < 2 := by omega
    simp only [Article169.A100N20.local_eq d hn,Nat.choose_eq_zero_of_lt hc,
      mul_zero,Nat.cast_zero,sub_zero]
    split <;> positivity
  rw [ite_eq_right (fun h ↦ ha h.1)]
  by_cases hx : (start N p).card < 2
  · simp [Article169.A100N20.local_eq d hn,Nat.choose_eq_zero_of_lt ((hs.trans hw).trans_lt hx)]
  have hh : (3:ℝ) ≤ (start N p).card := by exact_mod_cast (by omega : 3 ≤ (start N p).card)
  nlinarith only [mul_le_mul_of_nonneg_right hh
    (Nat.cast_nonneg (α:=ℝ) (Article169.A100N20.localCount d N p))]
def tally (N : ℕ) (u : ℝ) := ∑ p ∈ V20.survivors N,
  if (start N p).card = 2 ∧ nLow N p = 2 then
    (((strip N 0.105 u).filter fun r ↦ r ∣ N-p).card:ℝ) else 0

theorem tally_add (hn : threshold ≤ N) :
    tally N d.lo + bucket d N = tally N d.hi := by
  obtain ⟨hd,hu⟩ := Article169.A100N20.strips_join d hn
  unfold tally bucket Article169.A100N20.sideCount
  rw [← sum_add_distrib,← hu]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
    Nat.cast_add]
  split_ifs <;> simp

theorem tally_le (hn : threshold ≤ N) {u : ℝ} (hu : u ≤ Range52.edge (1+1)) :
    tally N u ≤ paid N := by
  have hs : strip N 0.105 u ⊆ anchors N 1 :=
    Article169.A100N20.stripSub hn (by decide) (by norm_num [Range52.edge,Tables.edges,List.getD]) hu
  refine sum_le_sum fun p _ ↦ ?_
  have hb : ((strip N 0.105 u).filter fun r ↦ r ∣ N-p).card ≤ countAt N p 1 :=
    card_le_card (filter_subset_filter _ hs)
  have hm : countAt N p 1 ≤ more N p :=
    single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
      (show 0 ∈ range 11 by decide)

  unfold reserved Mix97.pay
  by_cases ha : (start N p).card = 2
  · by_cases hw : nLow N p = 2
    · simp [ha,hw]
      exact hb.trans hm
    simp [ha,hw]
  simp [ha]

theorem step (hn : threshold ≤ N) (he : Even N) {a b : ℝ}
    (hx0 : 1/10^20 ≤ mu ordinary (y d)) (h : a * H N ≤ tally N d.lo) (h' : b ≤ a + richer d) :
    b * H N < tally N d.hi := by
  rw [← tally_add d hn]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h' (P13.hpos (above hn)).le) ?_
  rw [add_mul]
  exact add_lt_add_of_le_of_lt h (bucket_lower d hn he hx0)


private theorem start_tally (N : ℕ) : 0 * H N ≤ tally N 0.105 := by
  rw [zero_mul]
  exact sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

#print axioms combined
#print axioms bucket_lower


/- Nonuniform grid, with shorter steps where the allowed anchor width is largest.
All panel inequalities and all downward roundings are checked in the kernel. -/
set_option maxHeartbeats 3000000

private def panel1 : Panel := by
  refine ⟨0.09093405, 0.105, 0.1050819, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound1 (hn : threshold ≤ N) (he : Even N) :
    0.0000004661355375 * H N < tally N 0.1050819 :=
  step panel1 hn he (a:=0)
    (by norm_num [y,panel1,Article169.Next75A19.mass,ordinary]) (start_tally N)
    (by norm_num [richer,credit,volume,delta,vol,y,panel1,Article169.Next75A19.mass,ordinary])

private def panel2 : Panel := by
  refine ⟨0.0908929, 0.1050819, 0.1051642, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound2 (hn : threshold ≤ N) (he : Even N) :
    0.0000009236539878 * H N < tally N 0.1051642 :=
  step panel2 hn he (a:=0.0000004661355375)
    (by norm_num [y,panel2,Article169.Next75A19.mass,ordinary]) ((bound1 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel2,Article169.Next75A19.mass,ordinary])

private def panel3 : Panel := by
  refine ⟨0.09085155, 0.1051642, 0.1052469, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound3 (hn : threshold ≤ N) (he : Even N) :
    0.00000137254867 * H N < tally N 0.1052469 :=
  step panel3 hn he (a:=0.0000009236539878)
    (by norm_num [y,panel3,Article169.Next75A19.mass,ordinary]) ((bound2 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel3,Article169.Next75A19.mass,ordinary])

private def panel4 : Panel := by
  refine ⟨0.09080995, 0.1052469, 0.1053301, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound4 (hn : threshold ≤ N) (he : Even N) :
    0.0000018133328698 * H N < tally N 0.1053301 :=
  step panel4 hn he (a:=0.00000137254867)
    (by norm_num [y,panel4,Article169.Next75A19.mass,ordinary]) ((bound3 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel4,Article169.Next75A19.mass,ordinary])

private def panel5 : Panel := by
  refine ⟨0.0907681, 0.1053301, 0.1054138, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound5 (hn : threshold ≤ N) (he : Even N) :
    0.0000022459672478 * H N < tally N 0.1054138 :=
  step panel5 hn he (a:=0.0000018133328698)
    (by norm_num [y,panel5,Article169.Next75A19.mass,ordinary]) ((bound4 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel5,Article169.Next75A19.mass,ordinary])

private def panel6 : Panel := by
  refine ⟨0.09072605, 0.1054138, 0.1054979, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound6 (hn : threshold ≤ N) (he : Even N) :
    0.0000026699243949 * H N < tally N 0.1054979 :=
  step panel6 hn he (a:=0.0000022459672478)
    (by norm_num [y,panel6,Article169.Next75A19.mass,ordinary]) ((bound5 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel6,Article169.Next75A19.mass,ordinary])

private def panel7 : Panel := by
  refine ⟨0.09068375, 0.1054979, 0.1055825, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound7 (hn : threshold ≤ N) (he : Even N) :
    0.0000030856889559 * H N < tally N 0.1055825 :=
  step panel7 hn he (a:=0.0000026699243949)
    (by norm_num [y,panel7,Article169.Next75A19.mass,ordinary]) ((bound6 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel7,Article169.Next75A19.mass,ordinary])

private def panel8 : Panel := by
  refine ⟨0.0906412, 0.1055825, 0.1056676, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound8 (hn : threshold ≤ N) (he : Even N) :
    0.0000034932320853 * H N < tally N 0.1056676 :=
  step panel8 hn he (a:=0.0000030856889559)
    (by norm_num [y,panel8,Article169.Next75A19.mass,ordinary]) ((bound7 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel8,Article169.Next75A19.mass,ordinary])

private def panel9 : Panel := by
  refine ⟨0.09059835, 0.1056676, 0.1057533, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound9 (hn : threshold ≤ N) (he : Even N) :
    0.0000038929829511 * H N < tally N 0.1057533 :=
  step panel9 hn he (a:=0.0000034932320853)
    (by norm_num [y,panel9,Article169.Next75A19.mass,ordinary]) ((bound8 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel9,Article169.Next75A19.mass,ordinary])

private def panel10 : Panel := by
  refine ⟨0.0905553, 0.1057533, 0.1058394, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound10 (hn : threshold ≤ N) (he : Even N) :
    0.0000042839991825 * H N < tally N 0.1058394 :=
  step panel10 hn he (a:=0.0000038929829511)
    (by norm_num [y,panel10,Article169.Next75A19.mass,ordinary]) ((bound9 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel10,Article169.Next75A19.mass,ordinary])

private def panel11 : Panel := by
  refine ⟨0.09051195, 0.1058394, 0.1059261, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound11 (hn : threshold ≤ N) (he : Even N) :
    0.0000046671597856 * H N < tally N 0.1059261 :=
  step panel11 hn he (a:=0.0000042839991825)
    (by norm_num [y,panel11,Article169.Next75A19.mass,ordinary]) ((bound10 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel11,Article169.Next75A19.mass,ordinary])

private def panel12 : Panel := by
  refine ⟨0.09046835, 0.1059261, 0.1060133, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound12 (hn : threshold ≤ N) (he : Even N) :
    0.0000050419968035 * H N < tally N 0.1060133 :=
  step panel12 hn he (a:=0.0000046671597856)
    (by norm_num [y,panel12,Article169.Next75A19.mass,ordinary]) ((bound11 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel12,Article169.Next75A19.mass,ordinary])

private def panel13 : Panel := by
  refine ⟨0.0904245, 0.1060133, 0.106101, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound13 (hn : threshold ≤ N) (he : Even N) :
    0.0000054085004462 * H N < tally N 0.106101 :=
  step panel13 hn he (a:=0.0000050419968035)
    (by norm_num [y,panel13,Article169.Next75A19.mass,ordinary]) ((bound12 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel13,Article169.Next75A19.mass,ordinary])

private def panel14 : Panel := by
  refine ⟨0.0903803, 0.106101, 0.1061894, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound14 (hn : threshold ≤ N) (he : Even N) :
    0.0000057674538225 * H N < tally N 0.1061894 :=
  step panel14 hn he (a:=0.0000054085004462)
    (by norm_num [y,panel14,Article169.Next75A19.mass,ordinary]) ((bound13 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel14,Article169.Next75A19.mass,ordinary])

private def panel15 : Panel := by
  refine ⟨0.09033585, 0.1061894, 0.1062783, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound15 (hn : threshold ≤ N) (he : Even N) :
    0.0000061180193979 * H N < tally N 0.1062783 :=
  step panel15 hn he (a:=0.0000057674538225)
    (by norm_num [y,panel15,Article169.Next75A19.mass,ordinary]) ((bound14 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel15,Article169.Next75A19.mass,ordinary])

private def panel16 : Panel := by
  refine ⟨0.0902911, 0.1062783, 0.1063678, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound16 (hn : threshold ≤ N) (he : Even N) :
    0.0000064605712215 * H N < tally N 0.1063678 :=
  step panel16 hn he (a:=0.0000061180193979)
    (by norm_num [y,panel16,Article169.Next75A19.mass,ordinary]) ((bound15 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel16,Article169.Next75A19.mass,ordinary])

private def panel17 : Panel := by
  refine ⟨0.090246, 0.1063678, 0.106458, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound17 (hn : threshold ≤ N) (he : Even N) :
    0.0000067954418654 * H N < tally N 0.106458 :=
  step panel17 hn he (a:=0.0000064605712215)
    (by norm_num [y,panel17,Article169.Next75A19.mass,ordinary]) ((bound16 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel17,Article169.Next75A19.mass,ordinary])

private def panel18 : Panel := by
  refine ⟨0.0902006, 0.106458, 0.1065488, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound18 (hn : threshold ≤ N) (he : Even N) :
    0.000007122226039 * H N < tally N 0.1065488 :=
  step panel18 hn he (a:=0.0000067954418654)
    (by norm_num [y,panel18,Article169.Next75A19.mass,ordinary]) ((bound17 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel18,Article169.Next75A19.mass,ordinary])

private def panel19 : Panel := by
  refine ⟨0.0901549, 0.1065488, 0.1066402, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound19 (hn : threshold ≤ N) (he : Even N) :
    0.0000074409062084 * H N < tally N 0.1066402 :=
  step panel19 hn he (a:=0.000007122226039)
    (by norm_num [y,panel19,Article169.Next75A19.mass,ordinary]) ((bound18 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel19,Article169.Next75A19.mass,ordinary])

private def panel20 : Panel := by
  refine ⟨0.0901088, 0.1066402, 0.1067324, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound20 (hn : threshold ≤ N) (he : Even N) :
    0.0000077521231698 * H N < tally N 0.1067324 :=
  step panel20 hn he (a:=0.0000074409062084)
    (by norm_num [y,panel20,Article169.Next75A19.mass,ordinary]) ((bound19 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel20,Article169.Next75A19.mass,ordinary])

private def panel21 : Panel := by
  refine ⟨0.0900624, 0.1067324, 0.1068252, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound21 (hn : threshold ≤ N) (he : Even N) :
    0.0000080551722933 * H N < tally N 0.1068252 :=
  step panel21 hn he (a:=0.0000077521231698)
    (by norm_num [y,panel21,Article169.Next75A19.mass,ordinary]) ((bound20 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel21,Article169.Next75A19.mass,ordinary])

private def panel22 : Panel := by
  refine ⟨0.09001565, 0.1068252, 0.1069187, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound22 (hn : threshold ≤ N) (he : Even N) :
    0.0000083503567647 * H N < tally N 0.1069187 :=
  step panel22 hn he (a:=0.0000080551722933)
    (by norm_num [y,panel22,Article169.Next75A19.mass,ordinary]) ((bound21 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel22,Article169.Next75A19.mass,ordinary])

private def panel23 : Panel := by
  refine ⟨0.0899685, 0.1069187, 0.107013, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound23 (hn : threshold ≤ N) (he : Even N) :
    0.0000086379424034 * H N < tally N 0.107013 :=
  step panel23 hn he (a:=0.0000083503567647)
    (by norm_num [y,panel23,Article169.Next75A19.mass,ordinary]) ((bound22 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel23,Article169.Next75A19.mass,ordinary])

private def panel24 : Panel := by
  refine ⟨0.089921, 0.107013, 0.107108, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound24 (hn : threshold ≤ N) (he : Even N) :
    0.0000089175909566 * H N < tally N 0.107108 :=
  step panel24 hn he (a:=0.0000086379424034)
    (by norm_num [y,panel24,Article169.Next75A19.mass,ordinary]) ((bound23 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel24,Article169.Next75A19.mass,ordinary])

private def panel25 : Panel := by
  refine ⟨0.08987305, 0.107108, 0.1072039, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound25 (hn : threshold ≤ N) (he : Even N) :
    0.0000091898334147 * H N < tally N 0.1072039 :=
  step panel25 hn he (a:=0.0000089175909566)
    (by norm_num [y,panel25,Article169.Next75A19.mass,ordinary]) ((bound24 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel25,Article169.Next75A19.mass,ordinary])

private def panel26 : Panel := by
  refine ⟨0.08982475, 0.1072039, 0.1073005, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound26 (hn : threshold ≤ N) (he : Even N) :
    0.0000094540712613 * H N < tally N 0.1073005 :=
  step panel26 hn he (a:=0.0000091898334147)
    (by norm_num [y,panel26,Article169.Next75A19.mass,ordinary]) ((bound25 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel26,Article169.Next75A19.mass,ordinary])

private def panel27 : Panel := by
  refine ⟨0.089776, 0.1073005, 0.107398, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound27 (hn : threshold ≤ N) (he : Even N) :
    0.0000097108079659 * H N < tally N 0.107398 :=
  step panel27 hn he (a:=0.0000094540712613)
    (by norm_num [y,panel27,Article169.Next75A19.mass,ordinary]) ((bound26 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel27,Article169.Next75A19.mass,ordinary])

private def panel28 : Panel := by
  refine ⟨0.0897268, 0.107398, 0.1074964, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound28 (hn : threshold ≤ N) (he : Even N) :
    0.0000099599868085 * H N < tally N 0.1074964 :=
  step panel28 hn he (a:=0.0000097108079659)
    (by norm_num [y,panel28,Article169.Next75A19.mass,ordinary]) ((bound27 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel28,Article169.Next75A19.mass,ordinary])

private def panel29 : Panel := by
  refine ⟨0.08967715, 0.1074964, 0.1075957, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound29 (hn : threshold ≤ N) (he : Even N) :
    0.0000102015591025 * H N < tally N 0.1075957 :=
  step panel29 hn he (a:=0.0000099599868085)
    (by norm_num [y,panel29,Article169.Next75A19.mass,ordinary]) ((bound28 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel29,Article169.Next75A19.mass,ordinary])

private def panel30 : Panel := by
  refine ⟨0.08962705, 0.1075957, 0.1076959, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound30 (hn : threshold ≤ N) (he : Even N) :
    0.0000104354843323 * H N < tally N 0.1076959 :=
  step panel30 hn he (a:=0.0000102015591025)
    (by norm_num [y,panel30,Article169.Next75A19.mass,ordinary]) ((bound29 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel30,Article169.Next75A19.mass,ordinary])

private def panel31 : Panel := by
  refine ⟨0.08957645, 0.1076959, 0.1077971, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound31 (hn : threshold ≤ N) (he : Even N) :
    0.0000106619446401 * H N < tally N 0.1077971 :=
  step panel31 hn he (a:=0.0000104354843323)
    (by norm_num [y,panel31,Article169.Next75A19.mass,ordinary]) ((bound30 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel31,Article169.Next75A19.mass,ordinary])

private def panel32 : Panel := by
  refine ⟨0.0895253, 0.1077971, 0.1078994, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound32 (hn : threshold ≤ N) (he : Even N) :
    0.0000108810929701 * H N < tally N 0.1078994 :=
  step panel32 hn he (a:=0.0000106619446401)
    (by norm_num [y,panel32,Article169.Next75A19.mass,ordinary]) ((bound31 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel32,Article169.Next75A19.mass,ordinary])

private def panel33 : Panel := by
  refine ⟨0.0894737, 0.1078994, 0.1080026, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound33 (hn : threshold ≤ N) (he : Even N) :
    0.000011092467684 * H N < tally N 0.1080026 :=
  step panel33 hn he (a:=0.0000108810929701)
    (by norm_num [y,panel33,Article169.Next75A19.mass,ordinary]) ((bound32 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel33,Article169.Next75A19.mass,ordinary])

private def panel34 : Panel := by
  refine ⟨0.0894215, 0.1080026, 0.108107, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound34 (hn : threshold ≤ N) (he : Even N) :
    0.0000112966233667 * H N < tally N 0.108107 :=
  step panel34 hn he (a:=0.000011092467684)
    (by norm_num [y,panel34,Article169.Next75A19.mass,ordinary]) ((bound33 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel34,Article169.Next75A19.mass,ordinary])

private def panel35 : Panel := by
  refine ⟨0.0893687, 0.108107, 0.1082126, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound35 (hn : threshold ≤ N) (he : Even N) :
    0.0000114934831119 * H N < tally N 0.1082126 :=
  step panel35 hn he (a:=0.0000112966233667)
    (by norm_num [y,panel35,Article169.Next75A19.mass,ordinary]) ((bound34 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel35,Article169.Next75A19.mass,ordinary])

private def panel36 : Panel := by
  refine ⟨0.0893153, 0.1082126, 0.1083194, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound36 (hn : threshold ≤ N) (he : Even N) :
    0.0000116829818613 * H N < tally N 0.1083194 :=
  step panel36 hn he (a:=0.0000114934831119)
    (by norm_num [y,panel36,Article169.Next75A19.mass,ordinary]) ((bound35 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel36,Article169.Next75A19.mass,ordinary])

private def panel37 : Panel := by
  refine ⟨0.0892613, 0.1083194, 0.1084274, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound37 (hn : threshold ≤ N) (he : Even N) :
    0.0000118650666811 * H N < tally N 0.1084274 :=
  step panel37 hn he (a:=0.0000116829818613)
    (by norm_num [y,panel37,Article169.Next75A19.mass,ordinary]) ((bound36 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel37,Article169.Next75A19.mass,ordinary])

private def panel38 : Panel := by
  refine ⟨0.0892066, 0.1084274, 0.1085368, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound38 (hn : threshold ≤ N) (he : Even N) :
    0.0000120399999506 * H N < tally N 0.1085368 :=
  step panel38 hn he (a:=0.0000118650666811)
    (by norm_num [y,panel38,Article169.Next75A19.mass,ordinary]) ((bound37 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel38,Article169.Next75A19.mass,ordinary])

private def panel39 : Panel := by
  refine ⟨0.08915125, 0.1085368, 0.1086475, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound39 (hn : threshold ≤ N) (he : Even N) :
    0.0000122075604308 * H N < tally N 0.1086475 :=
  step panel39 hn he (a:=0.0000120399999506)
    (by norm_num [y,panel39,Article169.Next75A19.mass,ordinary]) ((bound38 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel39,Article169.Next75A19.mass,ordinary])

private def panel40 : Panel := by
  refine ⟨0.0890951, 0.1086475, 0.1087598, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound40 (hn : threshold ≤ N) (he : Even N) :
    0.0000123681140461 * H N < tally N 0.1087598 :=
  step panel40 hn he (a:=0.0000122075604308)
    (by norm_num [y,panel40,Article169.Next75A19.mass,ordinary]) ((bound39 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel40,Article169.Next75A19.mass,ordinary])

private def panel41 : Panel := by
  refine ⟨0.08903825, 0.1087598, 0.1088735, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound41 (hn : threshold ≤ N) (he : Even N) :
    0.0000125213104235 * H N < tally N 0.1088735 :=
  step panel41 hn he (a:=0.0000123681140461)
    (by norm_num [y,panel41,Article169.Next75A19.mass,ordinary]) ((bound40 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel41,Article169.Next75A19.mass,ordinary])

private def panel42 : Panel := by
  refine ⟨0.0889805, 0.1088735, 0.108989, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound42 (hn : threshold ≤ N) (he : Even N) :
    0.0000126675931657 * H N < tally N 0.108989 :=
  step panel42 hn he (a:=0.0000125213104235)
    (by norm_num [y,panel42,Article169.Next75A19.mass,ordinary]) ((bound41 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel42,Article169.Next75A19.mass,ordinary])

private def panel43 : Panel := by
  refine ⟨0.0889219, 0.108989, 0.1091062, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound43 (hn : threshold ≤ N) (he : Even N) :
    0.0000128067427148 * H N < tally N 0.1091062 :=
  step panel43 hn he (a:=0.0000126675931657)
    (by norm_num [y,panel43,Article169.Next75A19.mass,ordinary]) ((bound42 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel43,Article169.Next75A19.mass,ordinary])

private def panel44 : Panel := by
  refine ⟨0.0888624, 0.1091062, 0.1092252, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound44 (hn : threshold ≤ N) (he : Even N) :
    0.0000129387976577 * H N < tally N 0.1092252 :=
  step panel44 hn he (a:=0.0000128067427148)
    (by norm_num [y,panel44,Article169.Next75A19.mass,ordinary]) ((bound43 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel44,Article169.Next75A19.mass,ordinary])

private def panel45 : Panel := by
  refine ⟨0.0888019, 0.1092252, 0.1093462, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound45 (hn : threshold ≤ N) (he : Even N) :
    0.000013063883433 * H N < tally N 0.1093462 :=
  step panel45 hn he (a:=0.0000129387976577)
    (by norm_num [y,panel45,Article169.Next75A19.mass,ordinary]) ((bound44 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel45,Article169.Next75A19.mass,ordinary])

private def panel46 : Panel := by
  refine ⟨0.08874035, 0.1093462, 0.1094693, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound46 (hn : threshold ≤ N) (he : Even N) :
    0.0000131820010304 * H N < tally N 0.1094693 :=
  step panel46 hn he (a:=0.000013063883433)
    (by norm_num [y,panel46,Article169.Next75A19.mass,ordinary]) ((bound45 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel46,Article169.Next75A19.mass,ordinary])

private def panel47 : Panel := by
  refine ⟨0.08867765, 0.1094693, 0.1095947, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound47 (hn : threshold ≤ N) (he : Even N) :
    0.0000132932302018 * H N < tally N 0.1095947 :=
  step panel47 hn he (a:=0.0000131820010304)
    (by norm_num [y,panel47,Article169.Next75A19.mass,ordinary]) ((bound46 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel47,Article169.Next75A19.mass,ordinary])

private def panel48 : Panel := by
  refine ⟨0.08861375, 0.1095947, 0.1097225, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound48 (hn : threshold ≤ N) (he : Even N) :
    0.0000133975483092 * H N < tally N 0.1097225 :=
  step panel48 hn he (a:=0.0000132932302018)
    (by norm_num [y,panel48,Article169.Next75A19.mass,ordinary]) ((bound47 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel48,Article169.Next75A19.mass,ordinary])

private def panel49 : Panel := by
  refine ⟨0.0885485, 0.1097225, 0.109853, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound49 (hn : threshold ≤ N) (he : Even N) :
    0.0000134950731201 * H N < tally N 0.109853 :=
  step panel49 hn he (a:=0.0000133975483092)
    (by norm_num [y,panel49,Article169.Next75A19.mass,ordinary]) ((bound48 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel49,Article169.Next75A19.mass,ordinary])

private def panel50 : Panel := by
  refine ⟨0.0884818, 0.109853, 0.1099864, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound50 (hn : threshold ≤ N) (he : Even N) :
    0.0000135858164101 * H N < tally N 0.1099864 :=
  step panel50 hn he (a:=0.0000134950731201)
    (by norm_num [y,panel50,Article169.Next75A19.mass,ordinary]) ((bound49 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel50,Article169.Next75A19.mass,ordinary])

private def panel51 : Panel := by
  refine ⟨0.08841355, 0.1099864, 0.1101229, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound51 (hn : threshold ≤ N) (he : Even N) :
    0.0000136697786064 * H N < tally N 0.1101229 :=
  step panel51 hn he (a:=0.0000135858164101)
    (by norm_num [y,panel51,Article169.Next75A19.mass,ordinary]) ((bound50 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel51,Article169.Next75A19.mass,ordinary])

private def panel52 : Panel := by
  refine ⟨0.08834355, 0.1101229, 0.1102629, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound52 (hn : threshold ≤ N) (he : Even N) :
    0.0000137470534516 * H N < tally N 0.1102629 :=
  step panel52 hn he (a:=0.0000136697786064)
    (by norm_num [y,panel52,Article169.Next75A19.mass,ordinary]) ((bound51 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel52,Article169.Next75A19.mass,ordinary])

private def panel53 : Panel := by
  refine ⟨0.0882716, 0.1102629, 0.1104068, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound53 (hn : threshold ≤ N) (he : Even N) :
    0.0000138176896541 * H N < tally N 0.1104068 :=
  step panel53 hn he (a:=0.0000137470534516)
    (by norm_num [y,panel53,Article169.Next75A19.mass,ordinary]) ((bound52 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel53,Article169.Next75A19.mass,ordinary])

private def panel54 : Panel := by
  refine ⟨0.0881975, 0.1104068, 0.110555, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound54 (hn : threshold ≤ N) (he : Even N) :
    0.0000138817033367 * H N < tally N 0.110555 :=
  step panel54 hn he (a:=0.0000138176896541)
    (by norm_num [y,panel54,Article169.Next75A19.mass,ordinary]) ((bound53 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel54,Article169.Next75A19.mass,ordinary])

private def panel55 : Panel := by
  refine ⟨0.0881209, 0.110555, 0.1107082, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound55 (hn : threshold ≤ N) (he : Even N) :
    0.0000139391883419 * H N < tally N 0.1107082 :=
  step panel55 hn he (a:=0.0000138817033367)
    (by norm_num [y,panel55,Article169.Next75A19.mass,ordinary]) ((bound54 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel55,Article169.Next75A19.mass,ordinary])

private def panel56 : Panel := by
  refine ⟨0.08804155, 0.1107082, 0.1108669, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound56 (hn : threshold ≤ N) (he : Even N) :
    0.0000139901196674 * H N < tally N 0.1108669 :=
  step panel56 hn he (a:=0.0000139391883419)
    (by norm_num [y,panel56,Article169.Next75A19.mass,ordinary]) ((bound55 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel56,Article169.Next75A19.mass,ordinary])

private def panel57 : Panel := by
  refine ⟨0.08795885, 0.1108669, 0.1110323, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound57 (hn : threshold ≤ N) (he : Even N) :
    0.0000140346272594 * H N < tally N 0.1110323 :=
  step panel57 hn he (a:=0.0000139901196674)
    (by norm_num [y,panel57,Article169.Next75A19.mass,ordinary]) ((bound56 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel57,Article169.Next75A19.mass,ordinary])

private def panel58 : Panel := by
  refine ⟨0.0878723, 0.1110323, 0.1112054, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound58 (hn : threshold ≤ N) (he : Even N) :
    0.0000140727028437 * H N < tally N 0.1112054 :=
  step panel58 hn he (a:=0.0000140346272594)
    (by norm_num [y,panel58,Article169.Next75A19.mass,ordinary]) ((bound57 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel58,Article169.Next75A19.mass,ordinary])

private def panel59 : Panel := by
  refine ⟨0.08778095, 0.1112054, 0.1113881, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound59 (hn : threshold ≤ N) (he : Even N) :
    0.000014104439864 * H N < tally N 0.1113881 :=
  step panel59 hn he (a:=0.0000140727028437)
    (by norm_num [y,panel59,Article169.Next75A19.mass,ordinary]) ((bound58 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel59,Article169.Next75A19.mass,ordinary])

private def panel60 : Panel := by
  refine ⟨0.0876836, 0.1113881, 0.1115828, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound60 (hn : threshold ≤ N) (he : Even N) :
    0.0000141298776676 * H N < tally N 0.1115828 :=
  step panel60 hn he (a:=0.000014104439864)
    (by norm_num [y,panel60,Article169.Next75A19.mass,ordinary]) ((bound59 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel60,Article169.Next75A19.mass,ordinary])

private def panel61 : Panel := by
  refine ⟨0.0875782, 0.1115828, 0.1117936, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound61 (hn : threshold ≤ N) (he : Even N) :
    0.0000141490930635 * H N < tally N 0.1117936 :=
  step panel61 hn he (a:=0.0000141298776676)
    (by norm_num [y,panel61,Article169.Next75A19.mass,ordinary]) ((bound60 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel61,Article169.Next75A19.mass,ordinary])

private def panel62 : Panel := by
  refine ⟨0.0874612, 0.1117936, 0.1120276, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound62 (hn : threshold ≤ N) (he : Even N) :
    0.0000141621554721 * H N < tally N 0.1120276 :=
  step panel62 hn he (a:=0.0000141490930635)
    (by norm_num [y,panel62,Article169.Next75A19.mass,ordinary]) ((bound61 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel62,Article169.Next75A19.mass,ordinary])

private def panel63 : Panel := by
  refine ⟨0.08732465, 0.1120276, 0.1123007, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound63 (hn : threshold ≤ N) (he : Even N) :
    0.0000141691657258 * H N < tally N 0.1123007 :=
  step panel63 hn he (a:=0.0000141621554721)
    (by norm_num [y,panel63,Article169.Next75A19.mass,ordinary]) ((bound62 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel63,Article169.Next75A19.mass,ordinary])

private def panel64 : Panel := by
  refine ⟨0.08713735, 0.1123007, 0.1126753, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem bound64 (hn : threshold ≤ N) (he : Even N) :
    0.0000141703689428 * H N < tally N 0.1126753 :=
  step panel64 hn he (a:=0.0000141691657258)
    (by norm_num [y,panel64,Article169.Next75A19.mass,ordinary]) ((bound63 hn he).le)
    (by norm_num [richer,credit,volume,delta,vol,y,panel64,Article169.Next75A19.mass,ordinary])

theorem lower_paid (hn : threshold ≤ N) (he : Even N) :
    0.0000141703689428 * H N < paid N :=
  (bound64 hn he).trans_le (tally_le hn (by norm_num [Range52.edge,Tables.edges,List.getD]))

end

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.0000147118789428 * H N < A100N06.total N := by
  linarith only [lower_paid hn he,fresh_lower hn he,combined hn]

/-- Only the excess over the payment already present in A100N06 passes to D12. -/
theorem bridge (hn : threshold ≤ N) (he : Even N) :
    (A100N06.total N - 0.00000711215 * H N) / 6 ≤ A100N06.savedCredit N := by
  rw [A100N06.savedCredit,A100N06.raised,Full96.savedCredit,A96N15.remainder_eq]
  have hp := P13.hpos (above hn)
  have h11 : 0 ≤ A97N20.refund11 N := A97N20.outside_nn _ _ _
  linarith only [A97N15.loss hn he,A95N17.extra_nn hn he,
    A95N20.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N),A78N17.plus_nonneg N,hp,h11]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76685908400080314792 * H N +
      (paid N + gain N - 0.00000711215 * H N) / 6 < (D12 N:ℝ) := by
  linarith only [bridge hn he,combined hn,A100N06.chen hn he]


theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76686035062229361458 * H N < (D12 N:ℝ) := by
  linarith only [joint hn he,bridge hn he,A100N06.chen hn he,P13.hpos (above hn)]

#print axioms support_disjoint
#print axioms fresh_lower
#print axioms lower_paid
#print axioms joint
#print axioms chen
#print axioms d12

section
open A76N15 (sideCount side_sub low_sub)
open A92N06.Extra (more)
open BQ16 (countAt)
open private Article169.A76N15.value_pos Article169.A76N15.local_eq
  Article169.A76N15.value from A76N15
local notation "v011" => Article169.A76N15.value

/-- On every two-anchor row the full old payment already dominates the 011 bonus. -/
theorem two (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (h2 : (start N p).card = 2) : A99N06.bonus N p ≤ Mix97.pay N p := by
  by_cases hv : 0 < 2 * v011 N p / 3 - A99N06.debit N p
  · have hv' : 0 < v011 N p := by
      have hd : 0 ≤ A99N06.debit N p := by unfold A99N06.debit; split <;> norm_num
      linarith only [hv,hd]
    obtain ⟨⟨hs,_,_⟩,h28⟩ := Article169.A76N15.value_pos hn hp hv'
    have hc : p ∉ Exceptions.removed N := by
      intro h
      rw [A99N06.debit,ite_eq_left h] at hv
      linarith only [hv,h28]
    have hb : sideCount N p ≤ more N p := by
      have h : sideCount N p ≤ countAt N p 1 := card_le_card (filter_subset_filter _ (side_sub hn))
      exact h.trans (single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
        (show 0 ∈ range 11 by decide))
    have h7 : sideCount N p ≤ 7 := by
      by_cases hx : 7 ≤ sideCount N p
      · exact (A99N06.seven hn hp hc (by omega) hx).1.le
      omega
    have ht : ∀ n ∈ range 8, n.choose 2 ≤ 3*n := by decide +kernel
    have ht' : ((sideCount N p).choose 2:ℝ) ≤ 3 * (more N p:ℝ) := by
      exact_mod_cast (ht _ (mem_range.mpr (by omega : sideCount N p < 8))).trans
        (Nat.mul_le_mul_left 3 hb)
    norm_num [A99N06.bonus,A98N06.keep,Article169.A76N15.value,Article169.A76N15.local_eq hn,
      A99N06.debit,hc,hs,h2,Mix97.pay]
    linarith only [ht']
  have hk : A98N06.keep N p ≤ Mix97.pay N p := by
    unfold A98N06.keep Mix97.pay
    split_ifs <;> simp
  unfold A99N06.bonus
  linarith only [hv,hk]

def outside (N p : ℕ) := if (start N p).card = 2 then 0 else A100N06.both N p
def supplement (N : ℕ) := ∑ p ∈ V20.survivors N, outside N p

theorem no_overlap (N p : ℕ) : Mix97.pay N p = 0 ∨ outside N p = 0 := by
  by_cases h : (start N p).card = 2
  · exact Or.inr (ite_eq_left h)
  exact Or.inl (ite_eq_right h)

theorem split_total (hn : threshold ≤ N) :
    A100N06.total N = Mix97.paid N + supplement N := by
  unfold A100N06.total Mix97.paid supplement
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  by_cases h2 : (start N p).card = 2
  · rw [outside,ite_eq_left h2,add_zero,A100N06.both,A98N20.residual,
      ite_eq_right (by omega : (start N p).card ≠ 1),add_zero]
    exact max_eq_left (two hn hp h2)
  · simp only [outside,Mix97.pay,ite_eq_right h2,zero_add]

theorem full_joint (hn : threshold ≤ N) (he : Even N) :
    0.0000147118789428 * H N < Mix97.paid N + supplement N := by
  rw [← split_total hn]
  exact joint hn he

theorem full_chen (hn : threshold ≤ N) (he : Even N) :
    0.76685908400080314792 * H N +
      (Mix97.paid N + supplement N - 0.00000711215 * H N) / 6 < (D12 N:ℝ) := by
  rw [← split_total hn]
  linarith only [bridge hn he,A100N06.chen hn he]
end
#print axioms no_overlap
#print axioms split_total
#print axioms full_joint
#print axioms full_chen

end Article169.A101N06
