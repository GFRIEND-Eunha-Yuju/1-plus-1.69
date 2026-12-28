import A101N06
import A101N20

/-! Ordered anchor rectangles inside the two-low-anchor support.  Bound the
fourth-prime charge separately for every triple, so the smaller anchor may
be integrated again without paying for a second error estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.A102N06
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Anchor57
open A101N20 (Panel left right low side pairs triples mass3 volume slack actual raw extra)
open A101N06 (nLow reserved paid)
open private Article169.Next75A19.strip Article169.Next75A19.mass
  Article169.Next75A19.strip_mass from Next75A19
open private Article169.BD11.inside from Route55.D11
open private Article169.BG17.fits from Route57.G17
open private Article169.A101N20.dn Article169.A101N20.du Article169.A101N20.scale
  Article169.A101N20.scale_pos Article169.A101N20.lower_factor Article169.A101N20.level4
  Article169.A101N20.subseg Article169.A101N20.seg Article169.A101N20.seg0
  Article169.A101N20.prime0 Article169.A101N20.support Article169.A101N20.charge
  Article169.A101N20.links Article169.A101N20.extend Article169.A101N20.strips_join
  from A101N20
attribute [local irreducible] Mertens52.eps
local notation "strip" => Article169.Next75A19.strip
local notation "mu" => Article169.Next75A19.mass
local notation "anchors" => J12a.band
local notation "scale" => Article169.A101N20.scale
local notation "seg" => Article169.A101N20.seg
variable {N p : ℕ} {t : Finset ℕ} {S : Finset ℕ}
variable (d : Panel)

private def w (t : Finset ℕ) := 1 / ((modulus t).totient:ℝ)
private def fourth (N : ℕ) (t S : Finset ℕ) :=
  ∑ r ∈ S, if r ∉ t then BG17.main N (insert r t) else 0


open private Article169.BQ14.first from Route60.Q14
open private Article169.A101N20.prod_le Article169.A101N20.s_upper from A101N20
variable {r : ℕ}

/- The response of the fourth-prime price to a saving in the product
depends on its own interval. Use an interval-specific secant slope M. -/
private theorem factor4 (hn : threshold ≤ N) (ht : t ∈ triples d N)
    (hr : r ∈ anchors N 0) (ho : r ∉ t) {u₀ K M : ℝ} (hx : u₀ ≤ 0.105)
    (hp : (r:ℝ) ≤ (N:ℝ)^u₀) (hk : 2.49 ≤ K)
    (hk' : 3.5621452 ≤ (K-0.000001) * ((0.210199-u₀)*11.49)) (hm₀ : 0 ≤ M)
    (hm₁ : M ≤ 26) (hm₂ : M * (0.220899-u₀) ≤ K-0.000001) :
    (modulus (insert r t):ℝ) * Kernel53.level N ordinary (BE07.radius N (insert r t)) ≤
        (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N (insert r t)) ≤ K - M * slack d := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hlog := log_pos hN
  let u := insert r t
  have hm : (0:ℝ) < modulus u := by
    exact_mod_cast (show 0 < modulus u from prod_pos fun p h ↦
      (BD05.early_prime N p ((insert_subset (Article169.BQ14.first N hr)
        (mem_powersetCard.mp (Article169.A101N20.support d hn ht)).1) h)).pos)
  have hprod : (modulus u:ℝ) ≤ (N:ℝ)^(u₀ + (0.2897-slack d):ℝ) := by
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    refine (mul_le_mul hp (Article169.A101N20.prod_le d hn ht) (by positivity) (by positivity)).trans ?_
    rw [← rpow_add h0]
  have hradius : (N:ℝ)^(0.210199+slack d-u₀:ℝ) ≤ BE07.radius N u := by
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
    rw [← rpow_add h0]
    apply le_of_eq
    congr 1
    ring
  have eq : Kernel53.level N ordinary (BE07.radius N u) = BE07.radius N u :=
    max_eq_right ((rpow_le_rpow_of_exponent_le hN.le
      (by unfold ordinary; linarith only [hx,Article169.A101N20.dn d] : ordinary ≤ 0.210199+slack d-u₀)).trans hradius)
  constructor
  · rw [eq,BE07.radius,mul_div_cancel₀ _ hm.ne']
  have hsmall : BE07.radius N u ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    have ht0 : (0:ℝ) < modulus t := by
      exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
        (BD05.early_prime N p ((mem_powersetCard.mp (Article169.A101N20.support d hn ht)).1 h)).pos)
    refine div_le_div_of_nonneg_left (by positivity) ht0 ?_
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    exact le_mul_of_one_le_left ht0.le (by exact_mod_cast (Article169.A101N20.prime0 hr).one_le)
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z,log_rpow h0]
    exact mul_pos (by norm_num [ordinary]) hlog
  let s := log (Kernel53.level N ordinary (BE07.radius N u)) / log (Core53.z N ordinary)
  have hl : (0.210199+slack d-u₀)*11.49 ≤ s := by
    have h := log_le_log (by positivity) hradius
    rw [log_rpow h0] at h
    unfold s
    rw [eq,le_div_iff₀ hz,Core53.z,log_rpow h0]
    unfold ordinary
    linarith only [h,hlog]
  have hs : 0 < s := by linarith only [hl,hx,Article169.A101N20.dn d]
  have hu : s ≤ 3 := by
    have hv := Article169.A101N20.s_upper d hn ht
    unfold s
    rw [eq]
    exact (div_le_div_of_nonneg_right (log_le_log (lt_of_lt_of_le (by positivity) hradius)
      hsmall) hz.le).trans (hv.trans (by norm_num))
  simp only [Kernel53.factor,ite_true]
  rw [buchstabF_on_zero_three _ hs hu]


  have hk0 : 0 ≤ K - M * slack d - 0.000001 := by
    linarith only [hk,hm₁,mul_le_mul_of_nonneg_left (Article169.A101N20.du d) hm₀]
  have hk1 : 3.5621452 ≤ (K - M * slack d - 0.000001) * ((0.210199+slack d-u₀)*11.49) := by
    have hf : 0 ≤ K - 0.000001 - M * (0.210199 + slack d - u₀) := by
      linarith only [hm₂,mul_le_mul_of_nonneg_left (Article169.A101N20.du d) hm₀]
    linarith only [hk',mul_nonneg hf (Article169.A101N20.dn d)]
  have hh : cBuchstab / s ≤ K - M * slack d - 0.000001 :=
    (div_le_iff₀ hs).mpr (BP15.constant_upper.trans (hk1.trans
      (mul_le_mul_of_nonneg_left hl hk0)))
  linarith only [hh,Positive54.eps_small]

private theorem limit {u K M : ℝ} (hn : threshold ≤ N) (he : Even N)
    (ht : t ∈ triples d N)
    (hu : u ≤ 0.105) (hsub : S ⊆ seg N u)
    (hk : 2.49 ≤ K) (hk' : 3.5621452 ≤ (K-0.000001) * ((0.210199-u)*11.49))
    (hm₀ : 0 ≤ M) (hm₁ : M ≤ 26) (hm₂ : M * (0.220899-u) ≤ K-0.000001) :
    fourth N t S ≤ (K - M * slack d) * scale N * w t * Z10.mass S := by
  have hS := hsub.trans ((Article169.A101N20.subseg hn hu).trans (Article169.A101N20.seg0 hn).subset)
  have hk0 : 0 ≤ K - M * slack d := by
    linarith only [hk,hm₁,mul_le_mul_of_nonneg_left (Article169.A101N20.du d) hm₀]
  rw [fourth,Z10.mass,mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  have hpr := Article169.A101N20.prime0 (hS hr)
  have h0 : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hpr.one_le)
  have hx := Article169.A101N20.scale_pos hn he
  by_cases ho : r ∈ t
  · rw [ite_eq_right (not_not.mpr ho)]
    unfold w
    positivity
  rw [ite_eq_left ho]
  have hc : r.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    exact (Nat.coprime_primes hpr (BD05.early_prime N q
      ((mem_powersetCard.mp (Article169.A101N20.support d hn ht)).1 hq))).mpr (fun e ↦ ho (e.symm ▸ hq))
  have hp : (r:ℝ) ≤ (N:ℝ)^u := (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (hsub hr)).1).2.2).le
  have h := mul_le_mul_of_nonneg_left (factor4 d hn ht (hS hr) ho hu hp hk hk' hm₀ hm₁ hm₂).2
    (mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus (insert r t)).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le)
  change BG17.main N (insert r t) ≤ _
  unfold BG17.main Ideal53.price
  rw [← mul_assoc]
  refine h.trans_eq ?_
  rw [show modulus (insert r t) = r * modulus t from prod_insert ho,
    Nat.totient_mul hc,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_le,Nat.cast_one,Article169.A101N20.scale,w]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private def priced (N : ℕ) (t : Finset ℕ) (u K M D R : ℝ) : Prop :=
  fourth N t (seg N u) ≤ (K - M * slack d) * scale N * w t * Z10.mass (seg N u)
    - (D - R * slack d) * scale N * w t

private theorem advance {u v K L M P D E R T : ℝ} (hn : threshold ≤ N) (he : Even N)
    (ht : t ∈ triples d N) (h : priced d N t u K M D R)
    (hu : ordinary ≤ u) (huv : u ≤ v) (hv : v ≤ 0.105)
    (hmp : M ≤ P) (hkl : (P-M)*0.0107 ≤ L-K) (hl : 2.49 ≤ L)
    (hl' : 3.5621452 ≤ (L-0.000001) * ((0.210199-v)*11.49))
    (hp₀ : 0 ≤ P) (hp₁ : P ≤ 26) (hp₂ : P * (0.220899-v) ≤ L-0.000001)
    (hd : E ≤ D + (L-K) * mu ordinary u)
    (hr : R + (P-M) * mu ordinary u ≤ T) : priced d N t v L P E T := by
  have sub := Article169.A101N20.subseg hn huv
  have hdiff := limit d hn he ht hv (show seg N v \ seg N u ⊆ seg N v from sdiff_subset)
    hl hl' hp₀ hp₁ hp₂
  have hm : mu ordinary u ≤ Z10.mass (seg N u) :=
    Article169.Next75A19.strip_mass hn (by norm_num [ordinary]) hu (by linarith only [huv,hv])
  have hx : 0 ≤ scale N * w t :=
    mul_nonneg (Article169.A101N20.scale_pos hn he) (by unfold w; positivity)
  have h0 : 0 ≤ L - K - (P-M) * slack d := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left (Article169.A101N20.du d) (sub_nonneg.mpr hmp)).trans hkl)
  have hb : E - T * slack d ≤ D - R * slack d +
      (L-K-(P-M)*slack d)*Z10.mass (seg N u) := by
    linarith only [hd,mul_le_mul_of_nonneg_right hr (Article169.A101N20.dn d),
      mul_le_mul_of_nonneg_left hm h0]
  have hy := mul_le_mul_of_nonneg_right hb hx
  unfold priced at h ⊢
  unfold fourth Z10.mass at hdiff
  rw [sum_sdiff_eq_sub sub,sum_sdiff_eq_sub sub] at hdiff
  unfold fourth Z10.mass at h ⊢
  unfold Z10.mass at hy
  linarith only [hy,hdiff,h]

set_option maxHeartbeats 80000000 in
private theorem price (hn : threshold ≤ N) (he : Even N) (ht : t ∈ triples d N) :
    fourth N t (anchors N 0) ≤ (0.5100089 - 4.094 * slack d) * scale N * w t := by
  have h1 : priced d N t 0.08725 2.5215453 18.86691 0.0 0.0 := by
    unfold priced
    norm_num only [zero_mul,sub_zero]
    apply limit d hn he ht (hsub:=Subset.refl _) <;> norm_num
  have h2 : priced d N t 0.0875 2.5266829 18.94078 1.284e-05 0.000184629 := by
    apply advance d hn he ht h1 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h3 : priced d N t 0.08775 2.5318416 19.01509 4.0493e-05 0.000582975 := by
    apply advance d hn he ht h2 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h4 : priced d N t 0.088 2.5370213 19.08983 8.3037e-05 0.001196862 := by
    apply advance d hn he ht h3 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h5 : priced d N t 0.08825 2.5422223 19.16502 0.000140552 0.002028352 := by
    apply advance d hn he ht h4 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h6 : priced d N t 0.0885 2.5474447 19.24065 0.000213118 0.003079253 := by
    apply advance d hn he ht h5 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h7 : priced d N t 0.08875 2.5526885 19.31673 0.000300815 0.004351614 := by
    apply advance d hn he ht h6 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h8 : priced d N t 0.089 2.557954 19.39327 0.000403727 0.00584756 := by
    apply advance d hn he ht h7 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h9 : priced d N t 0.08925 2.5632413 19.47026 0.000521936 0.007568845 := by
    apply advance d hn he ht h8 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h10 : priced d N t 0.0895 2.5685504 19.5477 0.000655523 0.009517383 := by
    apply advance d hn he ht h9 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h11 : priced d N t 0.08975 2.5738816 19.62562 0.000804575 0.011695919 := by
    apply advance d hn he ht h10 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h12 : priced d N t 0.09 2.579235 19.704 0.000969178 0.014105902 := by
    apply advance d hn he ht h11 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h13 : priced d N t 0.09025 2.5846107 19.78285 0.001149416 0.016749612 := by
    apply advance d hn he ht h12 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h14 : priced d N t 0.0905 2.5900088 19.86217 0.001345374 0.019629041 := by
    apply advance d hn he ht h13 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h15 : priced d N t 0.09075 2.5954296 19.94197 0.001557146 0.022746564 := by
    apply advance d hn he ht h14 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h16 : priced d N t 0.091 2.600873 20.02226 0.001784811 0.026104629 := by
    apply advance d hn he ht h15 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h17 : priced d N t 0.09125 2.6063394 20.10303 0.002028469 0.029704866 := by
    apply advance d hn he ht h16 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h18 : priced d N t 0.0915 2.6118288 20.18429 0.002288205 0.033549763 := by
    apply advance d hn he ht h17 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h19 : priced d N t 0.09175 2.6173413 20.26605 0.002564107 0.037641879 := by
    apply advance d hn he ht h18 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h20 : priced d N t 0.092 2.6228772 20.3483 0.002856275 0.041982791 := by
    apply advance d hn he ht h19 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h21 : priced d N t 0.09225 2.6284366 20.43106 0.0031648 0.046575652 := by
    apply advance d hn he ht h20 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h22 : priced d N t 0.0925 2.6340195 20.51432 0.003489767 0.051422022 := by
    apply advance d hn he ht h21 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h23 : priced d N t 0.09275 2.6396263 20.59809 0.003831286 0.056524588 := by
    apply advance d hn he ht h22 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h24 : priced d N t 0.093 2.6452569 20.68238 0.004189437 0.061886111 := by
    apply advance d hn he ht h23 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h25 : priced d N t 0.09325 2.6509116 20.76718 0.004564326 0.067508098 := by
    apply advance d hn he ht h24 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h26 : priced d N t 0.0935 2.6565906 20.85251 0.004956054 0.073394034 := by
    apply advance d hn he ht h25 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h27 : priced d N t 0.09375 2.6622939 20.93837 0.00536471 0.079546124 := by
    apply advance d hn he ht h26 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h28 : priced d N t 0.094 2.6680218 21.02475 0.005790403 0.085965821 := by
    apply advance d hn he ht h27 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h29 : priced d N t 0.09425 2.6737743 21.11168 0.006233222 0.092657567 := by
    apply advance d hn he ht h28 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h30 : priced d N t 0.0945 2.6795518 21.19914 0.006693287 0.099622053 := by
    apply advance d hn he ht h29 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h31 : priced d N t 0.09475 2.6853542 21.28715 0.00717068 0.106863093 := by
    apply advance d hn he ht h30 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h32 : priced d N t 0.095 2.6911819 21.37571 0.007665525 0.114382952 := by
    apply advance d hn he ht h31 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h33 : priced d N t 0.09525 2.6970349 21.46482 0.008177912 0.122183885 := by
    apply advance d hn he ht h32 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h34 : priced d N t 0.0955 2.7029134 21.55449 0.00870795 0.130269041 := by
    apply advance d hn he ht h33 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h35 : priced d N t 0.09575 2.7088176 21.64473 0.00925575 0.138641636 := by
    apply advance d hn he ht h34 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h36 : priced d N t 0.096 2.7147476 21.73553 0.009821412 0.147303049 := by
    apply advance d hn he ht h35 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h37 : priced d N t 0.09625 2.7207036 21.82691 0.010405049 0.156257511 := by
    apply advance d hn he ht h36 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h38 : priced d N t 0.0965 2.7266859 21.91886 0.011006783 0.16550638 := by
    apply advance d hn he ht h37 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h39 : priced d N t 0.09675 2.7326945 22.0114 0.011626709 0.175054024 := by
    apply advance d hn he ht h38 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h40 : priced d N t 0.097 2.7387297 22.10452 0.012264952 0.184901783 := by
    apply advance d hn he ht h39 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h41 : priced d N t 0.09725 2.7447915 22.19824 0.012921606 0.195054159 := by
    apply advance d hn he ht h40 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h42 : priced d N t 0.0975 2.7508803 22.29255 0.01359681 0.205512473 := by
    apply advance d hn he ht h41 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h43 : priced d N t 0.09775 2.7569961 22.38747 0.014290661 0.216281362 := by
    apply advance d hn he ht h42 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h44 : priced d N t 0.098 2.7631392 22.48299 0.015003289 0.227362127 := by
    apply advance d hn he ht h43 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h45 : priced d N t 0.09825 2.7693098 22.57913 0.015734814 0.238759539 := by
    apply advance d hn he ht h44 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h46 : priced d N t 0.0985 2.7755079 22.67589 0.016485334 0.25047609 := by
    apply advance d hn he ht h45 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h47 : priced d N t 0.09875 2.7817339 22.77327 0.017254995 0.262514261 := by
    apply advance d hn he ht h46 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h48 : priced d N t 0.099 2.7879878 22.87128 0.018043896 0.274877786 := by
    apply advance d hn he ht h47 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h49 : priced d N t 0.09925 2.79427 22.96992 0.018852187 0.287569176 := by
    apply advance d hn he ht h48 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h50 : priced d N t 0.0995 2.8005805 23.06921 0.019679967 0.300593557 := by
    apply advance d hn he ht h49 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h51 : priced d N t 0.09975 2.8069195 23.16914 0.020527363 0.313952185 := by
    apply advance d hn he ht h50 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h52 : priced d N t 0.1 2.8132874 23.26972 0.021394529 0.327648952 := by
    apply advance d hn he ht h51 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h53 : priced d N t 0.10025 2.8196842 23.37096 0.022281567 0.341687817 := by
    apply advance d hn he ht h52 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h54 : priced d N t 0.1005 2.8261101 23.47286 0.023188607 0.356071391 := by
    apply advance d hn he ht h53 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h55 : priced d N t 0.10075 2.8325654 23.57543 0.024115793 0.37080371 := by
    apply advance d hn he ht h54 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h56 : priced d N t 0.101 2.8390503 23.67867 0.025063258 0.385887413 := by
    apply advance d hn he ht h55 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h57 : priced d N t 0.10125 2.8455649 23.78259 0.02603112 0.401326616 := by
    apply advance d hn he ht h56 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h58 : priced d N t 0.1015 2.8521095 23.8872 0.027019527 0.417125495 := by
    apply advance d hn he ht h57 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h59 : priced d N t 0.10175 2.8586843 23.9925 0.028028615 0.433286757 := by
    apply advance d hn he ht h58 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h60 : priced d N t 0.102 2.8652895 24.0985 0.029058521 0.449814657 := by
    apply advance d hn he ht h59 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h61 : priced d N t 0.10225 2.8719252 24.20521 0.030109366 0.466713511 := by
    apply advance d hn he ht h60 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h62 : priced d N t 0.1025 2.8785918 24.31262 0.03118132 0.483984482 := by
    apply advance d hn he ht h61 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h63 : priced d N t 0.10275 2.8852893 24.42075 0.032274491 0.501633547 := by
    apply advance d hn he ht h62 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h64 : priced d N t 0.103 2.8920181 24.52961 0.033389051 0.519665159 := by
    apply advance d hn he ht h63 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h65 : priced d N t 0.10325 2.8987784 24.6392 0.034525143 0.538082154 := by
    apply advance d hn he ht h64 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h66 : priced d N t 0.1035 2.9055704 24.74952 0.03568291 0.556887355 := by
    apply advance d hn he ht h65 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h67 : priced d N t 0.10375 2.9123942 24.86058 0.036862479 0.576085304 := by
    apply advance d hn he ht h66 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h68 : priced d N t 0.104 2.9192502 24.9724 0.038064029 0.595682355 := by
    apply advance d hn he ht h67 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h69 : priced d N t 0.10425 2.9261385 25.08497 0.039287689 0.615679665 := by
    apply advance d hn he ht h68 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h70 : priced d N t 0.1045 2.9330595 25.19831 0.040533642 0.63608371 := by
    apply advance d hn he ht h69 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h71 : priced d N t 0.10475 2.9400132 25.31241 0.041802001 0.656895624 := by
    apply advance d hn he ht h70 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h72 : priced d N t 0.105 2.947 25.4273 0.043092951 0.678123849 := by
    apply advance d hn he ht h71 <;> norm_num [ordinary,Article169.Next75A19.mass]
  unfold priced at h72
  rw [Article169.A101N20.seg0 hn] at h72
  have hm : Z10.mass (anchors N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])

  have hx : 0 ≤ scale N * w t := mul_nonneg (Article169.A101N20.scale_pos hn he) (by unfold w; positivity)
  have hy := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (show 0 ≤ 2.947 - 25.4273 * slack d by linarith only [Article169.A101N20.du d]) hx)
  linarith only [h72,hy,hx,mul_nonneg (Article169.A101N20.dn d) hx]

private def net (N : ℕ) (t : Finset ℕ) :=
  Dual69.lowerPrice N t - fourth N t (anchors N 0)

private def base := 0.0020911 + 12.684 * slack d

private theorem single (hn : threshold ≤ N) (he : Even N) (ht : t ∈ triples d N) :
    base d * scale N * w t ≤ net N t := by
  have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
    (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
  have h : (0.5121 + 8.59 * slack d) * scale N * w t ≤ Dual69.lowerPrice N t := by
    unfold Dual69.lowerPrice Ideal53.price Article169.A101N20.scale w
    convert mul_le_mul_of_nonneg_left (Article169.A101N20.lower_factor d hn ht) hc using 1 <;> ring
  unfold base net
  linarith only [price d hn he ht,h]


/- Pay for the actual smaller anchor in nested intervals.  At each step,
only the improvement of the lower price is retained on the previous set. -/
private def width := d.x - ordinary
private def node (u : ℝ) := ordinary + u * width d
private def Good (u : ℝ) := (1:ℝ)/64 ≤ u ∧ u ≤ 1

private theorem bounds {u : ℝ} (hw : 0.000001 ≤ width d) (hu : Good u) :
    ordinary ≤ node d u ∧ node d u ≤ d.x := by
  have h0 : 0 ≤ u := le_trans (by norm_num) hu.1
  have hw' : 0 ≤ width d := le_trans (by norm_num) hw
  unfold node
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg h0 hw')
  · have hx := mul_le_mul_of_nonneg_right hu.2 hw'
    unfold width at hx ⊢
    linarith only [hx]

private theorem strip_floor {u : ℝ} (hw : 0.000001 ≤ width d) (hu : Good u) :
    (u - 0.00001) * mu ordinary d.x ≤ mu ordinary (node d u) := by
  have h := bounds d hw hu
  have h0 : 0 ≤ u := le_trans (by norm_num) hu.1
  have h1 : 0 < node d u + ordinary := by linarith only [h.1,show (0:ℝ) < ordinary by norm_num [ordinary]]
  have hh : u * ((d.x-ordinary)/(d.x+ordinary)) ≤
      (node d u-ordinary)/(node d u+ordinary) := by
    rw [← mul_div_assoc,show u*(d.x-ordinary) = node d u-ordinary by unfold node width; ring]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr h.1) h1 (by linarith only [h.2])
  have h3 : (0.000001:ℝ) ≤ (d.x-ordinary)/(d.x+ordinary) := by
    rw [le_div_iff₀ (by linarith only [h1,h.2])]
    unfold width at hw
    linarith only [hw,d.xa,d.ab',d.xu,show ordinary ≤ 0.1 by norm_num [ordinary]]
  unfold Article169.Next75A19.mass
  linarith only [hh,h3,h0]

private def subPanel (hw : 0.000001 ≤ width d) (u : ℝ) (hu : Good u) : Panel :=
  { d with
    x := node d u
    xl := (bounds d hw hu).1
    xa := (bounds d hw hu).2.trans d.xa
    cap := (add_le_add le_rfl (bounds d hw hu).2).trans d.cap
    xp := (mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num) hu.1)) d.xp).trans
      (strip_floor d hw hu) }

private theorem inner_mass (hn : threshold ≤ N) (hw : 0.000001 ≤ width d)
    {u : ℝ} (hu : Good u) :
    (u - 0.00001) * volume d ≤ mass3 (subPanel d hw u hu) N := by
  refine le_trans ?_ (A101N20.mass_lower _ hn)
  change _ ≤ mu d.lo d.hi * (mu ordinary (node d u) * mu d.a d.b)
  unfold volume
  rw [mul_left_comm,← mul_assoc (u - 0.00001)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (strip_floor d hw hu) d.mp) d.yp

private theorem panel_sub (hn : threshold ≤ N) (hw : 0.000001 ≤ width d)
    {u v : ℝ} (hu : Good u) (hv : Good v) (huv : u ≤ v) :
    triples (subPanel d hw u hu) N ⊆ triples (subPanel d hw v hv) N := by
  have h : node d u ≤ node d v :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right huv (le_trans (by norm_num) hw))
  apply image_mono
  refine product_subset_product (Subset.refl _) ?_
  apply image_mono
  exact product_subset_product (Article169.A101N20.subseg hn h) (Subset.refl _)

private def balance (N : ℕ) :=
  ∑ t ∈ triples d N, (net N t - base d * scale N * w t)

private theorem nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ balance d N :=
  sum_nonneg fun _ ht ↦ sub_nonneg.mpr (single d hn he ht)

private def earns (N : ℕ) (hw : 0.000001 ≤ width d) (u c : ℝ) : Prop :=
  ∃ hu : Good u, c * width d * scale N * volume d ≤ balance (subPanel d hw u hu) N

private theorem upgrade {u v c e : ℝ} (hn : threshold ≤ N) (he : Even N)
    {hw : 0.000001 ≤ width d} (h : earns d N hw u c) (huv : u ≤ v) (hv : v ≤ 1)
    (he' : e ≤ c + 12.684*(v-u)*(u-0.00001)) : earns d N hw v e := by
  obtain ⟨hu,h⟩ := h
  have hv' : Good v := ⟨hu.1.trans huv,hv⟩
  let A := subPanel d hw u hu
  let B := subPanel d hw v hv'
  refine ⟨hv',?_⟩
  have hsub : triples A N ⊆ triples B N := panel_sub d hn hw hu hv' huv
  have hb : base A - base B = 12.684*(v-u)*width d := by
    change (0.0020911 + 12.684*(0.2897-(d.hi+d.b+node d u))) -
      (0.0020911 + 12.684*(0.2897-(d.hi+d.b+node d v))) = _
    unfold node
    ring
  have hbig : balance A N + (12.684*(v-u)*width d * scale N) * mass3 A N ≤ balance B N := by
    unfold balance mass3
    rw [mul_sum,← sum_add_distrib]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun t ht _ ↦ sub_nonneg.mpr (single B hn he ht)))
    refine sum_le_sum fun t _ ↦ ?_
    rw [← hb]
    unfold w
    exact le_of_eq (by ring)
  have hsc := Article169.A101N20.scale_pos hn he
  have hp : 0 ≤ width d := le_trans (by norm_num) hw
  have hvol : 0 ≤ volume d := mul_nonneg d.yp (mul_nonneg d.xp d.mp)
  have hmass : (u-0.00001)*volume d ≤ mass3 A N := inner_mass d hn hw hu
  have hi := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ 12.684*(v-u)*width d * scale N from
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr huv)) hp) hsc)
  have hx := mul_le_mul_of_nonneg_right he' (mul_nonneg (mul_nonneg hp hsc) hvol)
  change c * width d * scale N * volume d ≤ balance A N at h
  change _ ≤ balance B N
  linarith only [hi,hx,h,hbig]

theorem recovery (hn : threshold ≤ N) (he : Even N) (hw : 0.000001 ≤ width d) :
    6.242 * width d * scale N * volume d ≤ balance d N := by
  have h1 : earns d N hw (1/64) 0 := by
    refine ⟨by constructor <;> norm_num,?_⟩
    simp only [zero_mul]
    exact nn _ hn he
  have h2 : earns d N hw (2/64) 0.00309469781250 := by
    apply upgrade d hn he h1 <;> norm_num
  have h3 : earns d N hw (3/64) 0.00928607531250 := by
    apply upgrade d hn he h2 <;> norm_num
  have h4 : earns d N hw (4/64) 0.01857413250000 := by
    apply upgrade d hn he h3 <;> norm_num
  have h5 : earns d N hw (5/64) 0.03095886937500 := by
    apply upgrade d hn he h4 <;> norm_num
  have h6 : earns d N hw (6/64) 0.04644028593750 := by
    apply upgrade d hn he h5 <;> norm_num
  have h7 : earns d N hw (7/64) 0.06501838218750 := by
    apply upgrade d hn he h6 <;> norm_num
  have h8 : earns d N hw (8/64) 0.08669315812500 := by
    apply upgrade d hn he h7 <;> norm_num
  have h9 : earns d N hw (9/64) 0.11146461375000 := by
    apply upgrade d hn he h8 <;> norm_num
  have h10 : earns d N hw (10/64) 0.13933274906250 := by
    apply upgrade d hn he h9 <;> norm_num
  have h11 : earns d N hw (11/64) 0.17029756406250 := by
    apply upgrade d hn he h10 <;> norm_num
  have h12 : earns d N hw (12/64) 0.20435905875000 := by
    apply upgrade d hn he h11 <;> norm_num
  have h13 : earns d N hw (13/64) 0.24151723312500 := by
    apply upgrade d hn he h12 <;> norm_num
  have h14 : earns d N hw (14/64) 0.28177208718750 := by
    apply upgrade d hn he h13 <;> norm_num
  have h15 : earns d N hw (15/64) 0.32512362093750 := by
    apply upgrade d hn he h14 <;> norm_num
  have h16 : earns d N hw (16/64) 0.37157183437500 := by
    apply upgrade d hn he h15 <;> norm_num
  have h17 : earns d N hw (17/64) 0.42111672750000 := by
    apply upgrade d hn he h16 <;> norm_num
  have h18 : earns d N hw (18/64) 0.47375830031250 := by
    apply upgrade d hn he h17 <;> norm_num
  have h19 : earns d N hw (19/64) 0.52949655281250 := by
    apply upgrade d hn he h18 <;> norm_num
  have h20 : earns d N hw (20/64) 0.58833148500000 := by
    apply upgrade d hn he h19 <;> norm_num
  have h21 : earns d N hw (21/64) 0.65026309687500 := by
    apply upgrade d hn he h20 <;> norm_num
  have h22 : earns d N hw (22/64) 0.71529138843750 := by
    apply upgrade d hn he h21 <;> norm_num
  have h23 : earns d N hw (23/64) 0.78341635968750 := by
    apply upgrade d hn he h22 <;> norm_num
  have h24 : earns d N hw (24/64) 0.85463801062500 := by
    apply upgrade d hn he h23 <;> norm_num
  have h25 : earns d N hw (25/64) 0.92895634125000 := by
    apply upgrade d hn he h24 <;> norm_num
  have h26 : earns d N hw (26/64) 1.00637135156250 := by
    apply upgrade d hn he h25 <;> norm_num
  have h27 : earns d N hw (27/64) 1.08688304156250 := by
    apply upgrade d hn he h26 <;> norm_num
  have h28 : earns d N hw (28/64) 1.17049141125000 := by
    apply upgrade d hn he h27 <;> norm_num
  have h29 : earns d N hw (29/64) 1.25719646062500 := by
    apply upgrade d hn he h28 <;> norm_num
  have h30 : earns d N hw (30/64) 1.34699818968750 := by
    apply upgrade d hn he h29 <;> norm_num
  have h31 : earns d N hw (31/64) 1.43989659843750 := by
    apply upgrade d hn he h30 <;> norm_num
  have h32 : earns d N hw (32/64) 1.53589168687500 := by
    apply upgrade d hn he h31 <;> norm_num
  have h33 : earns d N hw (33/64) 1.63498345500000 := by
    apply upgrade d hn he h32 <;> norm_num
  have h34 : earns d N hw (34/64) 1.73717190281250 := by
    apply upgrade d hn he h33 <;> norm_num
  have h35 : earns d N hw (35/64) 1.84245703031250 := by
    apply upgrade d hn he h34 <;> norm_num
  have h36 : earns d N hw (36/64) 1.95083883750000 := by
    apply upgrade d hn he h35 <;> norm_num
  have h37 : earns d N hw (37/64) 2.06231732437500 := by
    apply upgrade d hn he h36 <;> norm_num
  have h38 : earns d N hw (38/64) 2.17689249093750 := by
    apply upgrade d hn he h37 <;> norm_num
  have h39 : earns d N hw (39/64) 2.29456433718750 := by
    apply upgrade d hn he h38 <;> norm_num
  have h40 : earns d N hw (40/64) 2.41533286312500 := by
    apply upgrade d hn he h39 <;> norm_num
  have h41 : earns d N hw (41/64) 2.53919806875000 := by
    apply upgrade d hn he h40 <;> norm_num
  have h42 : earns d N hw (42/64) 2.66615995406250 := by
    apply upgrade d hn he h41 <;> norm_num
  have h43 : earns d N hw (43/64) 2.79621851906250 := by
    apply upgrade d hn he h42 <;> norm_num
  have h44 : earns d N hw (44/64) 2.92937376375000 := by
    apply upgrade d hn he h43 <;> norm_num
  have h45 : earns d N hw (45/64) 3.06562568812500 := by
    apply upgrade d hn he h44 <;> norm_num
  have h46 : earns d N hw (46/64) 3.20497429218750 := by
    apply upgrade d hn he h45 <;> norm_num
  have h47 : earns d N hw (47/64) 3.34741957593750 := by
    apply upgrade d hn he h46 <;> norm_num
  have h48 : earns d N hw (48/64) 3.49296153937500 := by
    apply upgrade d hn he h47 <;> norm_num
  have h49 : earns d N hw (49/64) 3.64160018250000 := by
    apply upgrade d hn he h48 <;> norm_num
  have h50 : earns d N hw (50/64) 3.79333550531250 := by
    apply upgrade d hn he h49 <;> norm_num
  have h51 : earns d N hw (51/64) 3.94816750781250 := by
    apply upgrade d hn he h50 <;> norm_num
  have h52 : earns d N hw (52/64) 4.10609619000000 := by
    apply upgrade d hn he h51 <;> norm_num
  have h53 : earns d N hw (53/64) 4.26712155187500 := by
    apply upgrade d hn he h52 <;> norm_num
  have h54 : earns d N hw (54/64) 4.43124359343750 := by
    apply upgrade d hn he h53 <;> norm_num
  have h55 : earns d N hw (55/64) 4.59846231468750 := by
    apply upgrade d hn he h54 <;> norm_num
  have h56 : earns d N hw (56/64) 4.76877771562500 := by
    apply upgrade d hn he h55 <;> norm_num
  have h57 : earns d N hw (57/64) 4.94218979625000 := by
    apply upgrade d hn he h56 <;> norm_num
  have h58 : earns d N hw (58/64) 5.11869855656250 := by
    apply upgrade d hn he h57 <;> norm_num
  have h59 : earns d N hw (59/64) 5.29830399656250 := by
    apply upgrade d hn he h58 <;> norm_num
  have h60 : earns d N hw (60/64) 5.48100611625000 := by
    apply upgrade d hn he h59 <;> norm_num
  have h61 : earns d N hw (61/64) 5.66680491562500 := by
    apply upgrade d hn he h60 <;> norm_num
  have h62 : earns d N hw (62/64) 5.85570039468750 := by
    apply upgrade d hn he h61 <;> norm_num
  have h63 : earns d N hw (63/64) 6.04769255343750 := by
    apply upgrade d hn he h62 <;> norm_num
  have h64 : earns d N hw 1 6.24278139187500 := by
    apply upgrade d hn he h63 <;> norm_num
  obtain ⟨hu,h⟩ := h64
  have heq : subPanel d hw 1 hu = d := by
    have hx : node d 1 = d.x := by unfold node width; ring
    unfold subPanel
    simp only [hx]
  rw [heq] at h
  have hvol : 0 ≤ volume d := mul_nonneg d.yp (mul_nonneg d.xp d.mp)
  linarith only [h,mul_nonneg (mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 0.000001) hw)
    (Article169.A101N20.scale_pos hn he)) hvol]


private theorem raw_main (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ triples d N, Dual69.lowerPrice N t) - 1.00000000000001 * A85N12.fee a 3 ≤
      raw d N := by
  have herr := A85N12.localized a (s:=triples d N) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun _ ht ↦ by obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (Article169.A101N20.support d hn ht); exact ⟨l,hl⟩)
    (fun _ ht ↦ (mem_powersetCard.mp (Article169.A101N20.support d hn ht)).2)
    (fun _ ht ↦ BG17.support hn (Article169.A101N20.support d hn ht)) false

  refine (sub_le_sub le_rfl herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  unfold Dual69.lowerPrice
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem fourth_main (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    extra d N (anchors N 0) ≤ (∑ t ∈ triples d N, fourth N t (anchors N 0)) +
      4.00000000000004 * A85N12.fee a 4 := by
  have h := Article169.A101N20.charge d a hn he (Subset.refl (anchors N 0))
  rw [Article169.A101N20.links,sum_filter,sum_product] at h
  exact h

def credit := 12.9023388 * volume d * (base d + 6.242 * width d) - 0.000000000031

theorem lower (hn : threshold ≤ N) (he : Even N) (hw : 0.000001 ≤ width d) :
    credit d * H N < raw d N - extra d N (anchors N 0) := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h₁ := raw_main d a hn he
  have h₂ := fourth_main d a hn he
  have h₃ := recovery d hn he hw
  unfold balance net at h₃
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum] at h₃
  have hvol : 0 ≤ volume d := mul_nonneg d.yp (mul_nonneg d.xp d.mp)
  have h₄ : 12.9023388 * H N * volume d ≤ scale N * volume d :=
    mul_le_mul_of_nonneg_right (BG08.base_lower hn he) hvol
  have h₅ : volume d ≤ ∑ t ∈ triples d N, w t := A101N20.mass_lower d hn
  have hb : 0 ≤ base d := by unfold base; linarith only [Article169.A101N20.dn d]
  have hp : 0 ≤ width d := le_trans (by norm_num) hw
  have hy (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold A85N12.fee at h₁ h₂
  unfold credit
  linarith only [h₁,h₂,h₃,ha,mul_le_mul_of_nonneg_left h₄ hb,mul_le_mul_of_nonneg_left h₄ hp,
    mul_le_mul_of_nonneg_left h₅ (mul_nonneg hb (Article169.A101N20.scale_pos hn he)),
    hy 1,hy 2,hy 3,hy 4,A85N12.split_net a,P13.hpos (above hn)]

open A101N20 (bin piece low_sub)
open private Article169.A101N20.localCount Article169.A101N20.piece_mono
  Article169.A101N20.smallCount Article169.A101N20.sideCount Article169.A101N20.local_le
  Article169.A101N20.extra_ge Article169.A101N20.tagged from A101N20
theorem bin_lower (hn : threshold ≤ N) (he : Even N) (hw : 0.000001 ≤ width d) :
    credit d * H N < bin N d.lo d.hi d.b - bin N d.lo d.hi d.a := by
  have h : raw d N = ∑ p ∈ V20.survivors N, (Article169.A101N20.localCount d N p:ℝ) := by
    simp only [raw,A101N20.actual,← Prime55.count_eq,S14.count,Article169.A101N20.localCount,← sum_boole]
    rw [sum_comm]
  refine (lower d hn he hw).trans_le ((sub_le_sub h.le (Article169.A101N20.extra_ge d hn)).trans ?_)
  rw [← sum_sub_distrib,bin,bin,← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have sub : Article169.A101N20.smallCount d N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (low_sub d hn))
  have nn := sub_nonneg.mpr (Article169.A101N20.piece_mono d hn p)
  by_cases hzero : Article169.A101N20.localCount d N p = 0
  · simpa only [hzero,Nat.cast_zero,mul_zero,sub_zero] using nn
  by_cases ha : (start N p).card = 2
  · obtain ⟨hb,hc⟩ := Article169.A101N20.tagged d hn p ha hzero
    have ht : Article169.A101N20.localCount d N p ≤ Article169.A101N20.sideCount d N p := by
      refine (Article169.A101N20.local_le d hn p).trans ?_
      apply le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (sub.trans_eq ha)))
      simp
    change start N p ⊆ strip N ordinary d.b at hb
    simp only [piece,ha,hb,hc,true_and,ite_true,ite_false,Nat.cast_ofNat,sub_self,
      zero_mul,sub_zero]
    exact_mod_cast ht
  refine le_trans ?_ nn
  have hh : (3:ℝ) ≤ (start N p).card := by
    have h₂ : 2 ≤ (start N p).card := by
      by_contra! h₁
      have hle := Article169.A101N20.local_le d hn p
      rw [Nat.choose_eq_zero_of_lt (sub.trans_lt h₁),mul_zero] at hle
      exact hzero (Nat.eq_zero_of_le_zero hle)
    exact_mod_cast (by omega : 3 ≤ (start N p).card)
  nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (Article169.A101N20.localCount d N p))]


open A101N06 (tally)

private theorem step (hn : threshold ≤ N) (he : Even N) {a b : ℝ}
    (hw : 0.000001 ≤ width d)
    (h : a * H N ≤ bin N d.lo d.hi d.a) (h' : b ≤ a + credit d) :
    b * H N < bin N d.lo d.hi d.b := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h' (P13.hpos (above hn)).le) ?_
  rw [add_mul]
  linarith only [h,bin_lower d hn he hw]

private theorem zero_bin (N : ℕ) (l h v : ℝ) : 0 * H N ≤ bin N l h v := by
  rw [zero_mul]
  exact sum_nonneg fun _ _ ↦ by unfold piece; split_ifs <;> positivity

/-- A panel may be counted only if both anchors lie in the reserved band. -/
theorem guard (hn : threshold ≤ N) (hb : d.b ≤ 0.090975)
    (h : (start N p).card = 2 ∧ start N p ⊆ strip N ordinary d.b) : nLow N p = 2 := by
  have hs : start N p ⊆ A101N06.band N :=
    h.2.trans (Article169.A101N20.subseg hn hb)
  have he : (A101N06.band N).filter (fun q ↦ q ∣ N-p) = start N p := by
    refine Subset.antisymm (filter_subset_filter _ (A101N06.band_sub hn)) ?_
    exact fun q hq ↦ mem_filter.mpr ⟨hs hq,(mem_filter.mp hq).2⟩
  exact (congrArg card he).trans h.1

theorem sweep (hn : threshold ≤ N) {a b c : ℝ} (hb : d.b ≤ 0.090975)
    (h : a * H N ≤ tally N d.lo) (g : b * H N < bin N d.lo d.hi d.b)
    (h' : c ≤ a + b) : c * H N < tally N d.hi := by
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h' (P13.hpos (above hn)).le) ?_
  rw [add_mul]
  refine (add_lt_add_of_le_of_lt h g).trans_le ?_
  obtain ⟨hd,hu⟩ := Article169.A101N20.strips_join d hn
  unfold tally bin piece
  unfold A101N20.side at hd hu
  rw [← sum_add_distrib,← hu]
  refine sum_le_sum fun p _ ↦ ?_
  rw [filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
    Nat.cast_add]
  by_cases hp : (start N p).card = 2 ∧ start N p ⊆ strip N ordinary d.b
  · simp [hp.1,hp.2,guard d hn hb hp]
  rw [ite_eq_right hp]
  split_ifs <;> simp

private theorem zero_tally (N : ℕ) : 0 * H N ≤ tally N 0.105 := by
  rw [zero_mul]
  exact sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

#print axioms recovery
#print axioms lower
#print axioms bin_lower
#print axioms sweep


/- Ordered certificate. Coordinates and each accumulated lower bound are exact
decimals. No estimate depends on the procedure used to choose these endpoints. -/
set_option maxHeartbeats 2600000

private def p1_1 : Panel := by
  refine ⟨0.08729487, 0.08729487, 0.08755773, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000548915537 * H N < bin N 0.105 0.1054 0.08755773 :=
  step p1_1 hn he (a:=0) (by norm_num [width,p1_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p1_1,Article169.Next75A19.mass,ordinary])

private def p1_2 : Panel := by
  refine ⟨0.08755773, 0.08755773, 0.08784689, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000001699580092 * H N < bin N 0.105 0.1054 0.08784689 :=
  step p1_2 hn he (a:=0.0000000548915537) (by norm_num [width,p1_2,ordinary])
    ((b1_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_2,Article169.Next75A19.mass,ordinary])

private def p1_3 : Panel := by
  refine ⟨0.08784689, 0.08784689, 0.08813604, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000003391609577 * H N < bin N 0.105 0.1054 0.08813604 :=
  step p1_3 hn he (a:=0.0000001699580092) (by norm_num [width,p1_3,ordinary])
    ((b1_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_3,Article169.Next75A19.mass,ordinary])

private def p1_4 : Panel := by
  refine ⟨0.08813604, 0.08813604, 0.08842519, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000005561008296 * H N < bin N 0.105 0.1054 0.08842519 :=
  step p1_4 hn he (a:=0.0000003391609577) (by norm_num [width,p1_4,ordinary])
    ((b1_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_4,Article169.Next75A19.mass,ordinary])

private def p1_5 : Panel := by
  refine ⟨0.08842519, 0.08842519, 0.08871435, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000008144772814 * H N < bin N 0.105 0.1054 0.08871435 :=
  step p1_5 hn he (a:=0.0000005561008296) (by norm_num [width,p1_5,ordinary])
    ((b1_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_5,Article169.Next75A19.mass,ordinary])

private def p1_6 : Panel := by
  refine ⟨0.08871435, 0.08871435, 0.0890035, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000011080563762 * H N < bin N 0.105 0.1054 0.0890035 :=
  step p1_6 hn he (a:=0.0000008144772814) (by norm_num [width,p1_6,ordinary])
    ((b1_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_6,Article169.Next75A19.mass,ordinary])

private def p1_7 : Panel := by
  refine ⟨0.0890035, 0.0890035, 0.08931894, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000014587088157 * H N < bin N 0.105 0.1054 0.08931894 :=
  step p1_7 hn he (a:=0.0000011080563762) (by norm_num [width,p1_7,ordinary])
    ((b1_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_7,Article169.Next75A19.mass,ordinary])

private def p1_8 : Panel := by
  refine ⟨0.08931894, 0.08931894, 0.08963438, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000018362570929 * H N < bin N 0.105 0.1054 0.08963438 :=
  step p1_8 hn he (a:=0.0000014587088157) (by norm_num [width,p1_8,ordinary])
    ((b1_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_8,Article169.Next75A19.mass,ordinary])

private def p1_9 : Panel := by
  refine ⟨0.08963438, 0.08963438, 0.08994982, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_9 (hn : threshold ≤ N) (he : Even N) :
    0.000002232986136 * H N < bin N 0.105 0.1054 0.08994982 :=
  step p1_9 hn he (a:=0.0000018362570929) (by norm_num [width,p1_9,ordinary])
    ((b1_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_9,Article169.Next75A19.mass,ordinary])

private def p1_10 : Panel := by
  refine ⟨0.08994982, 0.08994982, 0.09029155, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000026732254388 * H N < bin N 0.105 0.1054 0.09029155 :=
  step p1_10 hn he (a:=0.000002232986136) (by norm_num [width,p1_10,ordinary])
    ((b1_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_10,Article169.Next75A19.mass,ordinary])

private def p1_11 : Panel := by
  refine ⟨0.09029155, 0.09029155, 0.09063327, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000031176901154 * H N < bin N 0.105 0.1054 0.09063327 :=
  step p1_11 hn he (a:=0.0000026732254388) (by norm_num [width,p1_11,ordinary])
    ((b1_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_11,Article169.Next75A19.mass,ordinary])

private def p1_12 : Panel := by
  refine ⟨0.09063327, 0.09063327, 0.090975, 0.105, 0.1054,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b1_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000035570661308 * H N < bin N 0.105 0.1054 0.090975 :=
  step p1_12 hn he (a:=0.0000031176901154) (by norm_num [width,p1_12,ordinary])
    ((b1_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p1_12,Article169.Next75A19.mass,ordinary])

private theorem band1 (hn : threshold ≤ N) (he : Even N) :
    0.0000035570661308 * H N < tally N 0.1054 :=
  sweep p1_12 hn (a:=0) (by norm_num [p1_12])
    (zero_tally N) (b1_12 hn he) (by norm_num)

private def p2_1 : Panel := by
  refine ⟨0.08729487, 0.08729487, 0.08755773, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000524368627 * H N < bin N 0.1054 0.1058 0.08755773 :=
  step p2_1 hn he (a:=0) (by norm_num [width,p2_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p2_1,Article169.Next75A19.mass,ordinary])

private def p2_2 : Panel := by
  refine ⟨0.08755773, 0.08755773, 0.08784689, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000001621456485 * H N < bin N 0.1054 0.1058 0.08784689 :=
  step p2_2 hn he (a:=0.0000000524368627) (by norm_num [width,p2_2,ordinary])
    ((b2_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_2,Article169.Next75A19.mass,ordinary])

private def p2_3 : Panel := by
  refine ⟨0.08784689, 0.08784689, 0.08813604, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000003231157226 * H N < bin N 0.1054 0.1058 0.08813604 :=
  step p2_3 hn he (a:=0.0000001621456485) (by norm_num [width,p2_3,ordinary])
    ((b2_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_3,Article169.Next75A19.mass,ordinary])

private def p2_4 : Panel := by
  refine ⟨0.08813604, 0.08813604, 0.08842519, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000005289980108 * H N < bin N 0.1054 0.1058 0.08842519 :=
  step p2_4 hn he (a:=0.0000003231157226) (by norm_num [width,p2_4,ordinary])
    ((b2_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_4,Article169.Next75A19.mass,ordinary])

private def p2_5 : Panel := by
  refine ⟨0.08842519, 0.08842519, 0.08871435, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000007735416207 * H N < bin N 0.1054 0.1058 0.08871435 :=
  step p2_5 hn he (a:=0.0000005289980108) (by norm_num [width,p2_5,ordinary])
    ((b2_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_5,Article169.Next75A19.mass,ordinary])

private def p2_6 : Panel := by
  refine ⟨0.08871435, 0.08871435, 0.0890035, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000010505627602 * H N < bin N 0.1054 0.1058 0.0890035 :=
  step p2_6 hn he (a:=0.0000007735416207) (by norm_num [width,p2_6,ordinary])
    ((b2_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_6,Article169.Next75A19.mass,ordinary])

private def p2_7 : Panel := by
  refine ⟨0.0890035, 0.0890035, 0.08931894, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000013802395459 * H N < bin N 0.1054 0.1058 0.08931894 :=
  step p2_7 hn he (a:=0.0000010505627602) (by norm_num [width,p2_7,ordinary])
    ((b2_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_7,Article169.Next75A19.mass,ordinary])

private def p2_8 : Panel := by
  refine ⟨0.08931894, 0.08931894, 0.08963438, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000017336873708 * H N < bin N 0.1054 0.1058 0.08963438 :=
  step p2_8 hn he (a:=0.0000013802395459) (by norm_num [width,p2_8,ordinary])
    ((b2_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_8,Article169.Next75A19.mass,ordinary])

private def p2_9 : Panel := by
  refine ⟨0.08963438, 0.08963438, 0.08994982, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000021032526293 * H N < bin N 0.1054 0.1058 0.08994982 :=
  step p2_9 hn he (a:=0.0000017336873708) (by norm_num [width,p2_9,ordinary])
    ((b2_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_9,Article169.Next75A19.mass,ordinary])

private def p2_10 : Panel := by
  refine ⟨0.08994982, 0.08994982, 0.09029155, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000025108237452 * H N < bin N 0.1054 0.1058 0.09029155 :=
  step p2_10 hn he (a:=0.0000021032526293) (by norm_num [width,p2_10,ordinary])
    ((b2_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_10,Article169.Next75A19.mass,ordinary])

private def p2_11 : Panel := by
  refine ⟨0.09029155, 0.09029155, 0.09063327, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000029191715716 * H N < bin N 0.1054 0.1058 0.09063327 :=
  step p2_11 hn he (a:=0.0000025108237452) (by norm_num [width,p2_11,ordinary])
    ((b2_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_11,Article169.Next75A19.mass,ordinary])

private def p2_12 : Panel := by
  refine ⟨0.09063327, 0.09063327, 0.090975, 0.1054, 0.1058,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b2_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000033190548935 * H N < bin N 0.1054 0.1058 0.090975 :=
  step p2_12 hn he (a:=0.0000029191715716) (by norm_num [width,p2_12,ordinary])
    ((b2_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p2_12,Article169.Next75A19.mass,ordinary])

private theorem band2 (hn : threshold ≤ N) (he : Even N) :
    0.0000068761210243 * H N < tally N 0.1058 :=
  sweep p2_12 hn (a:=0.0000035570661308) (by norm_num [p2_12])
    ((band1 hn he).le) (b2_12 hn he) (by norm_num)

private def p3_1 : Panel := by
  refine ⟨0.08729487, 0.08729487, 0.08755773, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000500006977 * H N < bin N 0.1058 0.1062 0.08755773 :=
  step p3_1 hn he (a:=0) (by norm_num [width,p3_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p3_1,Article169.Next75A19.mass,ordinary])

private def p3_2 : Panel := by
  refine ⟨0.08755773, 0.08755773, 0.0878206, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000001452055376 * H N < bin N 0.1058 0.1062 0.0878206 :=
  step p3_2 hn he (a:=0.0000000500006977) (by norm_num [width,p3_2,ordinary])
    ((b3_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_2,Article169.Next75A19.mass,ordinary])

private def p3_3 : Panel := by
  refine ⟨0.0878206, 0.0878206, 0.08810975, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000002938651731 * H N < bin N 0.1058 0.1062 0.08810975 :=
  step p3_3 hn he (a:=0.0000001452055376) (by norm_num [width,p3_3,ordinary])
    ((b3_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_3,Article169.Next75A19.mass,ordinary])

private def p3_4 : Panel := by
  refine ⟨0.08810975, 0.08810975, 0.08839891, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000004852090669 * H N < bin N 0.1058 0.1062 0.08839891 :=
  step p3_4 hn he (a:=0.0000002938651731) (by norm_num [width,p3_4,ordinary])
    ((b3_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_4,Article169.Next75A19.mass,ordinary])

private def p3_5 : Panel := by
  refine ⟨0.08839891, 0.08839891, 0.08868806, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000007130079581 * H N < bin N 0.1058 0.1062 0.08868806 :=
  step p3_5 hn he (a:=0.0000004852090669) (by norm_num [width,p3_5,ordinary])
    ((b3_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_5,Article169.Next75A19.mass,ordinary])

private def p3_6 : Panel := by
  refine ⟨0.08868806, 0.08868806, 0.08897721, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_6 (hn : threshold ≤ N) (he : Even N) :
    0.00000097113908 * H N < bin N 0.1058 0.1062 0.08897721 :=
  step p3_6 hn he (a:=0.0000007130079581) (by norm_num [width,p3_6,ordinary])
    ((b3_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_6,Article169.Next75A19.mass,ordinary])

private def p3_7 : Panel := by
  refine ⟨0.08897721, 0.08897721, 0.08929265, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000012779292548 * H N < bin N 0.1058 0.1062 0.08929265 :=
  step p3_7 hn he (a:=0.00000097113908) (by norm_num [width,p3_7,ordinary])
    ((b3_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_7,Article169.Next75A19.mass,ordinary])

private def p3_8 : Panel := by
  refine ⟨0.08929265, 0.08929265, 0.08960809, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_8 (hn : threshold ≤ N) (he : Even N) :
    0.000001606027504 * H N < bin N 0.1058 0.1062 0.08960809 :=
  step p3_8 hn he (a:=0.0000012779292548) (by norm_num [width,p3_8,ordinary])
    ((b3_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_8,Article169.Next75A19.mass,ordinary])

private def p3_9 : Panel := by
  refine ⟨0.08960809, 0.08960809, 0.08992353, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000019478311824 * H N < bin N 0.1058 0.1062 0.08992353 :=
  step p3_9 hn he (a:=0.000001606027504) (by norm_num [width,p3_9,ordinary])
    ((b3_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_9,Article169.Next75A19.mass,ordinary])

private def p3_10 : Panel := by
  refine ⟨0.08992353, 0.08992353, 0.09026526, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000023227982314 * H N < bin N 0.1058 0.1062 0.09026526 :=
  step p3_10 hn he (a:=0.0000019478311824) (by norm_num [width,p3_10,ordinary])
    ((b3_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_10,Article169.Next75A19.mass,ordinary])

private def p3_11 : Panel := by
  refine ⟨0.09026526, 0.09026526, 0.09060699, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000026958428942 * H N < bin N 0.1058 0.1062 0.09060699 :=
  step p3_11 hn he (a:=0.0000023227982314) (by norm_num [width,p3_11,ordinary])
    ((b3_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_11,Article169.Next75A19.mass,ordinary])

private def p3_12 : Panel := by
  refine ⟨0.09060699, 0.09060699, 0.090975, 0.1058, 0.1062,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b3_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000030828945973 * H N < bin N 0.1058 0.1062 0.090975 :=
  step p3_12 hn he (a:=0.0000026958428942) (by norm_num [width,p3_12,ordinary])
    ((b3_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p3_12,Article169.Next75A19.mass,ordinary])

private theorem band3 (hn : threshold ≤ N) (he : Even N) :
    0.0000099590156216 * H N < tally N 0.1062 :=
  sweep p3_12 hn (a:=0.0000068761210243) (by norm_num [p3_12])
    ((band2 hn he).le) (b3_12 hn he) (by norm_num)

private def p4_1 : Panel := by
  refine ⟨0.08729487, 0.08729487, 0.08755773, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000475828498 * H N < bin N 0.1062 0.1066 0.08755773 :=
  step p4_1 hn he (a:=0) (by norm_num [width,p4_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p4_1,Article169.Next75A19.mass,ordinary])

private def p4_2 : Panel := by
  refine ⟨0.08755773, 0.08755773, 0.0878206, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_2 (hn : threshold ≤ N) (he : Even N) :
    0.000000137988414 * H N < bin N 0.1062 0.1066 0.0878206 :=
  step p4_2 hn he (a:=0.0000000475828498) (by norm_num [width,p4_2,ordinary])
    ((b4_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_2,Article169.Next75A19.mass,ordinary])

private def p4_3 : Panel := by
  refine ⟨0.0878206, 0.0878206, 0.08810975, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000002787941777 * H N < bin N 0.1062 0.1066 0.08810975 :=
  step p4_3 hn he (a:=0.000000137988414) (by norm_num [width,p4_3,ordinary])
    ((b4_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_3,Article169.Next75A19.mass,ordinary])

private def p4_4 : Panel := by
  refine ⟨0.08810975, 0.08810975, 0.08839891, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000004594970175 * H N < bin N 0.1062 0.1066 0.08839891 :=
  step p4_4 hn he (a:=0.0000002787941777) (by norm_num [width,p4_4,ordinary])
    ((b4_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_4,Article169.Next75A19.mass,ordinary])

private def p4_5 : Panel := by
  refine ⟨0.08839891, 0.08839891, 0.08868806, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000006739175478 * H N < bin N 0.1062 0.1066 0.08868806 :=
  step p4_5 hn he (a:=0.0000004594970175) (by norm_num [width,p4_5,ordinary])
    ((b4_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_5,Article169.Next75A19.mass,ordinary])

private def p4_6 : Panel := by
  refine ⟨0.08868806, 0.08868806, 0.08897721, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000009159813338 * H N < bin N 0.1062 0.1066 0.08897721 :=
  step p4_6 hn he (a:=0.0000006739175478) (by norm_num [width,p4_6,ordinary])
    ((b4_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_6,Article169.Next75A19.mass,ordinary])

private def p4_7 : Panel := by
  refine ⟨0.08897721, 0.08897721, 0.08929265, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000012023699671 * H N < bin N 0.1062 0.1066 0.08929265 :=
  step p4_7 hn he (a:=0.0000009159813338) (by norm_num [width,p4_7,ordinary])
    ((b4_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_7,Article169.Next75A19.mass,ordinary])

private def p4_8 : Panel := by
  refine ⟨0.08929265, 0.08929265, 0.08960809, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000015069836926 * H N < bin N 0.1062 0.1066 0.08960809 :=
  step p4_8 hn he (a:=0.0000012023699671) (by norm_num [width,p4_8,ordinary])
    ((b4_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_8,Article169.Next75A19.mass,ordinary])

private def p4_9 : Panel := by
  refine ⟨0.08960809, 0.08960809, 0.08992353, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000018222804798 * H N < bin N 0.1062 0.1066 0.08992353 :=
  step p4_9 hn he (a:=0.0000015069836926) (by norm_num [width,p4_9,ordinary])
    ((b4_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_9,Article169.Next75A19.mass,ordinary])

private def p4_10 : Panel := by
  refine ⟨0.08992353, 0.08992353, 0.09026526, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000021653341616 * H N < bin N 0.1062 0.1066 0.09026526 :=
  step p4_10 hn he (a:=0.0000018222804798) (by norm_num [width,p4_10,ordinary])
    ((b4_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_10,Article169.Next75A19.mass,ordinary])

private def p4_11 : Panel := by
  refine ⟨0.09026526, 0.09026526, 0.09060699, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000025030618034 * H N < bin N 0.1062 0.1066 0.09060699 :=
  step p4_11 hn he (a:=0.0000021653341616) (by norm_num [width,p4_11,ordinary])
    ((b4_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_11,Article169.Next75A19.mass,ordinary])

private def p4_12 : Panel := by
  refine ⟨0.09060699, 0.09060699, 0.090975, 0.1062, 0.1066,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b4_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000028485105425 * H N < bin N 0.1062 0.1066 0.090975 :=
  step p4_12 hn he (a:=0.0000025030618034) (by norm_num [width,p4_12,ordinary])
    ((b4_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p4_12,Article169.Next75A19.mass,ordinary])

private theorem band4 (hn : threshold ≤ N) (he : Even N) :
    0.0000128075261641 * H N < tally N 0.1066 :=
  sweep p4_12 hn (a:=0.0000099590156216) (by norm_num [p4_12])
    ((band3 hn he).le) (b4_12 hn he) (by norm_num)

private def p5_1 : Panel := by
  refine ⟨0.08729487, 0.08729487, 0.08755773, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000045183113 * H N < bin N 0.1066 0.107 0.08755773 :=
  step p5_1 hn he (a:=0) (by norm_num [width,p5_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p5_1,Article169.Next75A19.mass,ordinary])

private def p5_2 : Panel := by
  refine ⟨0.08755773, 0.08755773, 0.0878206, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000001308253511 * H N < bin N 0.1066 0.107 0.0878206 :=
  step p5_2 hn he (a:=0.000000045183113) (by norm_num [width,p5_2,ordinary])
    ((b5_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_2,Article169.Next75A19.mass,ordinary])

private def p5_3 : Panel := by
  refine ⟨0.0878206, 0.0878206, 0.08810975, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000002638360736 * H N < bin N 0.1066 0.107 0.08810975 :=
  step p5_3 hn he (a:=0.0000001308253511) (by norm_num [width,p5_3,ordinary])
    ((b5_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_3,Article169.Next75A19.mass,ordinary])

private def p5_4 : Panel := by
  refine ⟨0.08810975, 0.08810975, 0.08839891, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000004339775677 * H N < bin N 0.1066 0.107 0.08839891 :=
  step p5_4 hn he (a:=0.0000002638360736) (by norm_num [width,p5_4,ordinary])
    ((b5_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_4,Article169.Next75A19.mass,ordinary])

private def p5_5 : Panel := by
  refine ⟨0.08839891, 0.08839891, 0.08868806, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000006351199496 * H N < bin N 0.1066 0.107 0.08868806 :=
  step p5_5 hn he (a:=0.0000004339775677) (by norm_num [width,p5_5,ordinary])
    ((b5_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_5,Article169.Next75A19.mass,ordinary])

private def p5_6 : Panel := by
  refine ⟨0.08868806, 0.08868806, 0.08897721, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000008612367542 * H N < bin N 0.1066 0.107 0.08897721 :=
  step p5_6 hn he (a:=0.0000006351199496) (by norm_num [width,p5_6,ordinary])
    ((b5_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_6,Article169.Next75A19.mass,ordinary])

private def p5_7 : Panel := by
  refine ⟨0.08897721, 0.08897721, 0.08929265, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000011273766665 * H N < bin N 0.1066 0.107 0.08929265 :=
  step p5_7 hn he (a:=0.0000008612367542) (by norm_num [width,p5_7,ordinary])
    ((b5_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_7,Article169.Next75A19.mass,ordinary])

private def p5_8 : Panel := by
  refine ⟨0.08929265, 0.08929265, 0.08960809, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000014086817824 * H N < bin N 0.1066 0.107 0.08960809 :=
  step p5_8 hn he (a:=0.0000011273766665) (by norm_num [width,p5_8,ordinary])
    ((b5_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_8,Article169.Next75A19.mass,ordinary])

private def p5_9 : Panel := by
  refine ⟨0.08960809, 0.08960809, 0.08992353, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000016976702318 * H N < bin N 0.1066 0.107 0.08992353 :=
  step p5_9 hn he (a:=0.0000014086817824) (by norm_num [width,p5_9,ordinary])
    ((b5_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_9,Article169.Next75A19.mass,ordinary])

private def p5_10 : Panel := by
  refine ⟨0.08992353, 0.08992353, 0.09026526, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000020090495978 * H N < bin N 0.1066 0.107 0.09026526 :=
  step p5_10 hn he (a:=0.0000016976702318) (by norm_num [width,p5_10,ordinary])
    ((b5_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_10,Article169.Next75A19.mass,ordinary])

private def p5_11 : Panel := by
  refine ⟨0.09026526, 0.09026526, 0.09060699, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000023117247655 * H N < bin N 0.1066 0.107 0.09060699 :=
  step p5_11 hn he (a:=0.0000020090495978) (by norm_num [width,p5_11,ordinary])
    ((b5_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_11,Article169.Next75A19.mass,ordinary])

private def p5_12 : Panel := by
  refine ⟨0.09060699, 0.09060699, 0.090975, 0.1066, 0.107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b5_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000026158821733 * H N < bin N 0.1066 0.107 0.090975 :=
  step p5_12 hn he (a:=0.0000023117247655) (by norm_num [width,p5_12,ordinary])
    ((b5_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p5_12,Article169.Next75A19.mass,ordinary])

private theorem band5 (hn : threshold ≤ N) (he : Even N) :
    0.0000154234083374 * H N < tally N 0.107 :=
  sweep p5_12 hn (a:=0.0000128075261641) (by norm_num [p5_12])
    ((band4 hn he).le) (b5_12 hn he) (by norm_num)

private def p6_1 : Panel := by
  refine ⟨0.08729487, 0.08729487, 0.08755773, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000428012848 * H N < bin N 0.107 0.1074 0.08755773 :=
  step p6_1 hn he (a:=0) (by norm_num [width,p6_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p6_1,Article169.Next75A19.mass,ordinary])

private def p6_2 : Panel := by
  refine ⟨0.08755773, 0.08755773, 0.0878206, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000001237157441 * H N < bin N 0.107 0.1074 0.0878206 :=
  step p6_2 hn he (a:=0.0000000428012848) (by norm_num [width,p6_2,ordinary])
    ((b6_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_2,Article169.Next75A19.mass,ordinary])

private def p6_3 : Panel := by
  refine ⟨0.0878206, 0.0878206, 0.08810975, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000002489895972 * H N < bin N 0.107 0.1074 0.08810975 :=
  step p6_3 hn he (a:=0.0000001237157441) (by norm_num [width,p6_3,ordinary])
    ((b6_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_3,Article169.Next75A19.mass,ordinary])

private def p6_4 : Panel := by
  refine ⟨0.08810975, 0.08810975, 0.08839891, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000004086485616 * H N < bin N 0.107 0.1074 0.08839891 :=
  step p6_4 hn he (a:=0.0000002489895972) (by norm_num [width,p6_4,ordinary])
    ((b6_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_4,Article169.Next75A19.mass,ordinary])

private def p6_5 : Panel := by
  refine ⟨0.08839891, 0.08839891, 0.08868806, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000005966118857 * H N < bin N 0.107 0.1074 0.08868806 :=
  step p6_5 hn he (a:=0.0000004086485616) (by norm_num [width,p6_5,ordinary])
    ((b6_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_5,Article169.Next75A19.mass,ordinary])

private def p6_6 : Panel := by
  refine ⟨0.08868806, 0.08868806, 0.08897721, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000008069007163 * H N < bin N 0.107 0.1074 0.08897721 :=
  step p6_6 hn he (a:=0.0000005966118857) (by norm_num [width,p6_6,ordinary])
    ((b6_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_6,Article169.Next75A19.mass,ordinary])

private def p6_7 : Panel := by
  refine ⟨0.08897721, 0.08897721, 0.08929265, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000010529430174 * H N < bin N 0.107 0.1074 0.08929265 :=
  step p6_7 hn he (a:=0.0000008069007163) (by norm_num [width,p6_7,ordinary])
    ((b6_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_7,Article169.Next75A19.mass,ordinary])

private def p6_8 : Panel := by
  refine ⟨0.08929265, 0.08929265, 0.08960809, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000013111134684 * H N < bin N 0.107 0.1074 0.08960809 :=
  step p6_8 hn he (a:=0.0000010529430174) (by norm_num [width,p6_8,ordinary])
    ((b6_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_8,Article169.Next75A19.mass,ordinary])

private def p6_9 : Panel := by
  refine ⟨0.08960809, 0.08960809, 0.08992353, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000015739899109 * H N < bin N 0.107 0.1074 0.08992353 :=
  step p6_9 hn he (a:=0.0000013111134684) (by norm_num [width,p6_9,ordinary])
    ((b6_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_9,Article169.Next75A19.mass,ordinary])

private def p6_10 : Panel := by
  refine ⟨0.08992353, 0.08992353, 0.09026526, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000018539313367 * H N < bin N 0.107 0.1074 0.09026526 :=
  step p6_10 hn he (a:=0.0000015739899109) (by norm_num [width,p6_10,ordinary])
    ((b6_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_10,Article169.Next75A19.mass,ordinary])

private def p6_11 : Panel := by
  refine ⟨0.09026526, 0.09026526, 0.09060699, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_11 (hn : threshold ≤ N) (he : Even N) :
    0.000002121815616 * H N < bin N 0.107 0.1074 0.09060699 :=
  step p6_11 hn he (a:=0.0000018539313367) (by norm_num [width,p6_11,ordinary])
    ((b6_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_11,Article169.Next75A19.mass,ordinary])

private def p6_12 : Panel := by
  refine ⟨0.09060699, 0.09060699, 0.090975, 0.107, 0.1074,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b6_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000023849898369 * H N < bin N 0.107 0.1074 0.090975 :=
  step p6_12 hn he (a:=0.000002121815616) (by norm_num [width,p6_12,ordinary])
    ((b6_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p6_12,Article169.Next75A19.mass,ordinary])

private theorem band6 (hn : threshold ≤ N) (he : Even N) :
    0.0000178083981743 * H N < tally N 0.1074 :=
  sweep p6_12 hn (a:=0.0000154234083374) (by norm_num [p6_12])
    ((band5 hn he).le) (b6_12 hn he) (by norm_num)

private def p7_1 : Panel := by
  refine ⟨0.08729487, 0.08729487, 0.08755773, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000404371653 * H N < bin N 0.1074 0.1078 0.08755773 :=
  step p7_1 hn he (a:=0) (by norm_num [width,p7_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p7_1,Article169.Next75A19.mass,ordinary])

private def p7_2 : Panel := by
  refine ⟨0.08755773, 0.08755773, 0.0878206, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000001166589965 * H N < bin N 0.1074 0.1078 0.0878206 :=
  step p7_2 hn he (a:=0.0000000404371653) (by norm_num [width,p7_2,ordinary])
    ((b7_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_2,Article169.Next75A19.mass,ordinary])

private def p7_3 : Panel := by
  refine ⟨0.0878206, 0.0878206, 0.08808347, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000002240097595 * H N < bin N 0.1074 0.1078 0.08808347 :=
  step p7_3 hn he (a:=0.0000001166589965) (by norm_num [width,p7_3,ordinary])
    ((b7_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_3,Article169.Next75A19.mass,ordinary])

private def p7_4 : Panel := by
  refine ⟨0.08808347, 0.08808347, 0.08837262, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000003706323476 * H N < bin N 0.1074 0.1078 0.08837262 :=
  step p7_4 hn he (a:=0.0000002240097595) (by norm_num [width,p7_4,ordinary])
    ((b7_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_4,Article169.Next75A19.mass,ordinary])

private def p7_5 : Panel := by
  refine ⟨0.08837262, 0.08837262, 0.08866177, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000005434307177 * H N < bin N 0.1074 0.1078 0.08866177 :=
  step p7_5 hn he (a:=0.0000003706323476) (by norm_num [width,p7_5,ordinary])
    ((b7_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_5,Article169.Next75A19.mass,ordinary])

private def p7_6 : Panel := by
  refine ⟨0.08866177, 0.08866177, 0.08895093, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000007364677596 * H N < bin N 0.1074 0.1078 0.08895093 :=
  step p7_6 hn he (a:=0.0000005434307177) (by norm_num [width,p7_6,ordinary])
    ((b7_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_6,Article169.Next75A19.mass,ordinary])

private def p7_7 : Panel := by
  refine ⟨0.08895093, 0.08895093, 0.08926637, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000009614666425 * H N < bin N 0.1074 0.1078 0.08926637 :=
  step p7_7 hn he (a:=0.0000007364677596) (by norm_num [width,p7_7,ordinary])
    ((b7_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_7,Article169.Next75A19.mass,ordinary])

private def p7_8 : Panel := by
  refine ⟨0.08926637, 0.08926637, 0.08958181, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000011961979266 * H N < bin N 0.1074 0.1078 0.08958181 :=
  step p7_8 hn he (a:=0.0000009614666425) (by norm_num [width,p7_8,ordinary])
    ((b7_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_8,Article169.Next75A19.mass,ordinary])

private def p7_9 : Panel := by
  refine ⟨0.08958181, 0.08958181, 0.08989725, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000014332889498 * H N < bin N 0.1074 0.1078 0.08989725 :=
  step p7_9 hn he (a:=0.0000011961979266) (by norm_num [width,p7_9,ordinary])
    ((b7_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_9,Article169.Next75A19.mass,ordinary])

private def p7_10 : Panel := by
  refine ⟨0.08989725, 0.08989725, 0.09023897, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000016828294387 * H N < bin N 0.1074 0.1078 0.09023897 :=
  step p7_10 hn he (a:=0.0000014332889498) (by norm_num [width,p7_10,ordinary])
    ((b7_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_10,Article169.Next75A19.mass,ordinary])

private def p7_11 : Panel := by
  refine ⟨0.09023897, 0.09023897, 0.09060699, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000019333617097 * H N < bin N 0.1074 0.1078 0.09060699 :=
  step p7_11 hn he (a:=0.0000016828294387) (by norm_num [width,p7_11,ordinary])
    ((b7_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_11,Article169.Next75A19.mass,ordinary])

private def p7_12 : Panel := by
  refine ⟨0.09060699, 0.09060699, 0.090975, 0.1074, 0.1078,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b7_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000021558574513 * H N < bin N 0.1074 0.1078 0.090975 :=
  step p7_12 hn he (a:=0.0000019333617097) (by norm_num [width,p7_12,ordinary])
    ((b7_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p7_12,Article169.Next75A19.mass,ordinary])

private theorem band7 (hn : threshold ≤ N) (he : Even N) :
    0.0000199642556256 * H N < tally N 0.1078 :=
  sweep p7_12 hn (a:=0.0000178083981743) (by norm_num [p7_12])
    ((band6 hn he).le) (b7_12 hn he) (by norm_num)

private def p8_1 : Panel := by
  refine ⟨0.08729487, 0.08729487, 0.08755773, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000380905577 * H N < bin N 0.1078 0.1082 0.08755773 :=
  step p8_1 hn he (a:=0) (by norm_num [width,p8_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p8_1,Article169.Next75A19.mass,ordinary])

private def p8_2 : Panel := by
  refine ⟨0.08755773, 0.08755773, 0.0878206, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000001096545211 * H N < bin N 0.1078 0.1082 0.0878206 :=
  step p8_2 hn he (a:=0.0000000380905577) (by norm_num [width,p8_2,ordinary])
    ((b8_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_2,Article169.Next75A19.mass,ordinary])

private def p8_3 : Panel := by
  refine ⟨0.0878206, 0.0878206, 0.08808347, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000002100729741 * H N < bin N 0.1078 0.1082 0.08808347 :=
  step p8_3 hn he (a:=0.0000001096545211) (by norm_num [width,p8_3,ordinary])
    ((b8_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_3,Article169.Next75A19.mass,ordinary])

private def p8_4 : Panel := by
  refine ⟨0.08808347, 0.08808347, 0.08837262, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000003466122353 * H N < bin N 0.1078 0.1082 0.08837262 :=
  step p8_4 hn he (a:=0.0000002100729741) (by norm_num [width,p8_4,ordinary])
    ((b8_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_4,Article169.Next75A19.mass,ordinary])

private def p8_5 : Panel := by
  refine ⟨0.08837262, 0.08837262, 0.08866177, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000005066660427 * H N < bin N 0.1078 0.1082 0.08866177 :=
  step p8_5 hn he (a:=0.0000003466122353) (by norm_num [width,p8_5,ordinary])
    ((b8_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_5,Article169.Next75A19.mass,ordinary])

private def p8_6 : Panel := by
  refine ⟨0.08866177, 0.08866177, 0.08895093, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000006843439833 * H N < bin N 0.1078 0.1082 0.08895093 :=
  step p8_6 hn he (a:=0.0000005066660427) (by norm_num [width,p8_6,ordinary])
    ((b8_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_6,Article169.Next75A19.mass,ordinary])

private def p8_7 : Panel := by
  refine ⟨0.08895093, 0.08895093, 0.08926637, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000008897944068 * H N < bin N 0.1078 0.1082 0.08926637 :=
  step p8_7 hn he (a:=0.0000006843439833) (by norm_num [width,p8_7,ordinary])
    ((b8_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_7,Article169.Next75A19.mass,ordinary])

private def p8_8 : Panel := by
  refine ⟨0.08926637, 0.08926637, 0.08958181, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000011019801491 * H N < bin N 0.1078 0.1082 0.08958181 :=
  step p8_8 hn he (a:=0.0000008897944068) (by norm_num [width,p8_8,ordinary])
    ((b8_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_8,Article169.Next75A19.mass,ordinary])

private def p8_9 : Panel := by
  refine ⟨0.08958181, 0.08958181, 0.08989725, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000013135874455 * H N < bin N 0.1078 0.1082 0.08989725 :=
  step p8_9 hn he (a:=0.0000011019801491) (by norm_num [width,p8_9,ordinary])
    ((b8_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_9,Article169.Next75A19.mass,ordinary])

private def p8_10 : Panel := by
  refine ⟨0.08989725, 0.08989725, 0.09023897, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000015324128049 * H N < bin N 0.1078 0.1082 0.09023897 :=
  step p8_10 hn he (a:=0.0000013135874455) (by norm_num [width,p8_10,ordinary])
    ((b8_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_10,Article169.Next75A19.mass,ordinary])

private def p8_11 : Panel := by
  refine ⟨0.09023897, 0.09023897, 0.09060699, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000017463166755 * H N < bin N 0.1078 0.1082 0.09060699 :=
  step p8_11 hn he (a:=0.0000015324128049) (by norm_num [width,p8_11,ordinary])
    ((b8_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_11,Article169.Next75A19.mass,ordinary])

private def p8_12 : Panel := by
  refine ⟨0.090525, 0.09060699, 0.090975, 0.1078, 0.1082,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b8_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000019283647492 * H N < bin N 0.1078 0.1082 0.090975 :=
  step p8_12 hn he (a:=0.0000017463166755) (by norm_num [width,p8_12,ordinary])
    ((b8_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p8_12,Article169.Next75A19.mass,ordinary])

private theorem band8 (hn : threshold ≤ N) (he : Even N) :
    0.0000218926203748 * H N < tally N 0.1082 :=
  sweep p8_12 hn (a:=0.0000199642556256) (by norm_num [p8_12])
    ((band7 hn he).le) (b8_12 hn he) (by norm_num)

private def p9_1 : Panel := by
  refine ⟨0.08729487, 0.08729487, 0.08755773, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000357612684 * H N < bin N 0.1082 0.1086 0.08755773 :=
  step p9_1 hn he (a:=0) (by norm_num [width,p9_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p9_1,Article169.Next75A19.mass,ordinary])

private def p9_2 : Panel := by
  refine ⟨0.08755773, 0.08755773, 0.0878206, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000001027017393 * H N < bin N 0.1082 0.1086 0.0878206 :=
  step p9_2 hn he (a:=0.0000000357612684) (by norm_num [width,p9_2,ordinary])
    ((b9_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_2,Article169.Next75A19.mass,ordinary])

private def p9_3 : Panel := by
  refine ⟨0.0878206, 0.0878206, 0.08808347, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000001962390432 * H N < bin N 0.1082 0.1086 0.08808347 :=
  step p9_3 hn he (a:=0.0000001027017393) (by norm_num [width,p9_3,ordinary])
    ((b9_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_3,Article169.Next75A19.mass,ordinary])

private def p9_4 : Panel := by
  refine ⟨0.08808347, 0.08808347, 0.08834633, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000311847367 * H N < bin N 0.1082 0.1086 0.08834633 :=
  step p9_4 hn he (a:=0.0000001962390432) (by norm_num [width,p9_4,ordinary])
    ((b9_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_4,Article169.Next75A19.mass,ordinary])

private def p9_5 : Panel := by
  refine ⟨0.08834633, 0.08834633, 0.08863549, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000004576006266 * H N < bin N 0.1082 0.1086 0.08863549 :=
  step p9_5 hn he (a:=0.000000311847367) (by norm_num [width,p9_5,ordinary])
    ((b9_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_5,Article169.Next75A19.mass,ordinary])

private def p9_6 : Panel := by
  refine ⟨0.08863549, 0.08863549, 0.08892464, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_6 (hn : threshold ≤ N) (he : Even N) :
    0.000000618901527 * H N < bin N 0.1082 0.1086 0.08892464 :=
  step p9_6 hn he (a:=0.0000004576006266) (by norm_num [width,p9_6,ordinary])
    ((b9_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_6,Article169.Next75A19.mass,ordinary])

private def p9_7 : Panel := by
  refine ⟨0.08892464, 0.08892464, 0.08924008, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000008043031724 * H N < bin N 0.1082 0.1086 0.08924008 :=
  step p9_7 hn he (a:=0.000000618901527) (by norm_num [width,p9_7,ordinary])
    ((b9_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_7,Article169.Next75A19.mass,ordinary])

private def p9_8 : Panel := by
  refine ⟨0.08924008, 0.08924008, 0.08955552, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_8 (hn : threshold ≤ N) (he : Even N) :
    0.000000994075099 * H N < bin N 0.1082 0.1086 0.08955552 :=
  step p9_8 hn he (a:=0.0000008043031724) (by norm_num [width,p9_8,ordinary])
    ((b9_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_8,Article169.Next75A19.mass,ordinary])

private def p9_9 : Panel := by
  refine ⟨0.08955552, 0.08955552, 0.08989725, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000011947723258 * H N < bin N 0.1082 0.1086 0.08989725 :=
  step p9_9 hn he (a:=0.000000994075099) (by norm_num [width,p9_9,ordinary])
    ((b9_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_9,Article169.Next75A19.mass,ordinary])

private def p9_10 : Panel := by
  refine ⟨0.08989725, 0.08989725, 0.09023897, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000013831092357 * H N < bin N 0.1082 0.1086 0.09023897 :=
  step p9_10 hn he (a:=0.0000011947723258) (by norm_num [width,p9_10,ordinary])
    ((b9_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_10,Article169.Next75A19.mass,ordinary])

private def p9_11 : Panel := by
  refine ⟨0.09023897, 0.09023897, 0.09060699, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000015606550262 * H N < bin N 0.1082 0.1086 0.09060699 :=
  step p9_11 hn he (a:=0.0000013831092357) (by norm_num [width,p9_11,ordinary])
    ((b9_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_11,Article169.Next75A19.mass,ordinary])

private def p9_12 : Panel := by
  refine ⟨0.090125, 0.09060699, 0.090975, 0.1082, 0.1086,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b9_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000017047951723 * H N < bin N 0.1082 0.1086 0.090975 :=
  step p9_12 hn he (a:=0.0000015606550262) (by norm_num [width,p9_12,ordinary])
    ((b9_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p9_12,Article169.Next75A19.mass,ordinary])

private theorem band9 (hn : threshold ≤ N) (he : Even N) :
    0.0000235974155471 * H N < tally N 0.1086 :=
  sweep p9_12 hn (a:=0.0000218926203748) (by norm_num [p9_12])
    ((band8 hn he).le) (b9_12 hn he) (by norm_num)

private def p10_1 : Panel := by
  refine ⟨0.08726858, 0.08726858, 0.08753145, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000303074166 * H N < bin N 0.1086 0.109 0.08753145 :=
  step p10_1 hn he (a:=0) (by norm_num [width,p10_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p10_1,Article169.Next75A19.mass,ordinary])

private def p10_2 : Panel := by
  refine ⟨0.08753145, 0.08753145, 0.08779431, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000000899723386 * H N < bin N 0.1086 0.109 0.08779431 :=
  step p10_2 hn he (a:=0.0000000303074166) (by norm_num [width,p10_2,ordinary])
    ((b10_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_2,Article169.Next75A19.mass,ordinary])

private def p10_3 : Panel := by
  refine ⟨0.08779431, 0.08779431, 0.08805718, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000001744461034 * H N < bin N 0.1086 0.109 0.08805718 :=
  step p10_3 hn he (a:=0.0000000899723386) (by norm_num [width,p10_3,ordinary])
    ((b10_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_3,Article169.Next75A19.mass,ordinary])

private def p10_4 : Panel := by
  refine ⟨0.08805718, 0.08805718, 0.08832005, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000002792358008 * H N < bin N 0.1086 0.109 0.08832005 :=
  step p10_4 hn he (a:=0.0000001744461034) (by norm_num [width,p10_4,ordinary])
    ((b10_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_4,Article169.Next75A19.mass,ordinary])

private def p10_5 : Panel := by
  refine ⟨0.08832005, 0.08832005, 0.0886092, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000004111975496 * H N < bin N 0.1086 0.109 0.0886092 :=
  step p10_5 hn he (a:=0.0000002792358008) (by norm_num [width,p10_5,ordinary])
    ((b10_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_5,Article169.Next75A19.mass,ordinary])

private def p10_6 : Panel := by
  refine ⟨0.0886092, 0.0886092, 0.08889835, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000005566559826 * H N < bin N 0.1086 0.109 0.08889835 :=
  step p10_6 hn he (a:=0.0000004111975496) (by norm_num [width,p10_6,ordinary])
    ((b10_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_6,Article169.Next75A19.mass,ordinary])

private def p10_7 : Panel := by
  refine ⟨0.08889835, 0.08889835, 0.08921379, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000007225981978 * H N < bin N 0.1086 0.109 0.08921379 :=
  step p10_7 hn he (a:=0.0000005566559826) (by norm_num [width,p10_7,ordinary])
    ((b10_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_7,Article169.Next75A19.mass,ordinary])

private def p10_8 : Panel := by
  refine ⟨0.08921379, 0.08921379, 0.08952923, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000008905585899 * H N < bin N 0.1086 0.109 0.08952923 :=
  step p10_8 hn he (a:=0.0000007225981978) (by norm_num [width,p10_8,ordinary])
    ((b10_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_8,Article169.Next75A19.mass,ordinary])

private def p10_9 : Panel := by
  refine ⟨0.08952923, 0.08952923, 0.08987096, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000010651581907 * H N < bin N 0.1086 0.109 0.08987096 :=
  step p10_9 hn he (a:=0.0000008905585899) (by norm_num [width,p10_9,ordinary])
    ((b10_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_9,Article169.Next75A19.mass,ordinary])

private def p10_10 : Panel := by
  refine ⟨0.08987096, 0.08987096, 0.09021269, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000012247581241 * H N < bin N 0.1086 0.109 0.09021269 :=
  step p10_10 hn he (a:=0.0000010651581907) (by norm_num [width,p10_10,ordinary])
    ((b10_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_10,Article169.Next75A19.mass,ordinary])

private def p10_11 : Panel := by
  refine ⟨0.0901193, 0.09021269, 0.0905807, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000013684940603 * H N < bin N 0.1086 0.109 0.0905807 :=
  step p10_11 hn he (a:=0.0000012247581241) (by norm_num [width,p10_11,ordinary])
    ((b10_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_11,Article169.Next75A19.mass,ordinary])

private def p10_12 : Panel := by
  refine ⟨0.089725, 0.0905807, 0.090975, 0.1086, 0.109,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b10_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000014871094296 * H N < bin N 0.1086 0.109 0.090975 :=
  step p10_12 hn he (a:=0.0000013684940603) (by norm_num [width,p10_12,ordinary])
    ((b10_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p10_12,Article169.Next75A19.mass,ordinary])

private theorem band10 (hn : threshold ≤ N) (he : Even N) :
    0.0000250845249767 * H N < tally N 0.109 :=
  sweep p10_12 hn (a:=0.0000235974155471) (by norm_num [p10_12])
    ((band9 hn he).le) (b10_12 hn he) (by norm_num)

private def p11_1 : Panel := by
  refine ⟨0.08726858, 0.08726858, 0.08753145, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000282401943 * H N < bin N 0.109 0.1094 0.08753145 :=
  step p11_1 hn he (a:=0) (by norm_num [width,p11_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p11_1,Article169.Next75A19.mass,ordinary])

private def p11_2 : Panel := by
  refine ⟨0.08753145, 0.08753145, 0.08779431, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000000835737846 * H N < bin N 0.109 0.1094 0.08779431 :=
  step p11_2 hn he (a:=0.0000000282401943) (by norm_num [width,p11_2,ordinary])
    ((b11_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_2,Article169.Next75A19.mass,ordinary])

private def p11_3 : Panel := by
  refine ⟨0.08779431, 0.08779431, 0.08805718, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000001614879183 * H N < bin N 0.109 0.1094 0.08805718 :=
  step p11_3 hn he (a:=0.0000000835737846) (by norm_num [width,p11_3,ordinary])
    ((b11_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_3,Article169.Next75A19.mass,ordinary])

private def p11_4 : Panel := by
  refine ⟨0.08805718, 0.08805718, 0.08832005, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000002575253947 * H N < bin N 0.109 0.1094 0.08832005 :=
  step p11_4 hn he (a:=0.0000001614879183) (by norm_num [width,p11_4,ordinary])
    ((b11_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_4,Article169.Next75A19.mass,ordinary])

private def p11_5 : Panel := by
  refine ⟨0.08832005, 0.08832005, 0.0886092, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000003774914395 * H N < bin N 0.109 0.1094 0.0886092 :=
  step p11_5 hn he (a:=0.0000002575253947) (by norm_num [width,p11_5,ordinary])
    ((b11_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_5,Article169.Next75A19.mass,ordinary])

private def p11_6 : Panel := by
  refine ⟨0.0886092, 0.0886092, 0.08889835, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000005083890446 * H N < bin N 0.109 0.1094 0.08889835 :=
  step p11_6 hn he (a:=0.0000003774914395) (by norm_num [width,p11_6,ordinary])
    ((b11_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_6,Article169.Next75A19.mass,ordinary])

private def p11_7 : Panel := by
  refine ⟨0.08889835, 0.08889835, 0.08921379, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000006557051538 * H N < bin N 0.109 0.1094 0.08921379 :=
  step p11_7 hn he (a:=0.0000005083890446) (by norm_num [width,p11_7,ordinary])
    ((b11_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_7,Article169.Next75A19.mass,ordinary])

private def p11_8 : Panel := by
  refine ⟨0.08921379, 0.08921379, 0.08952923, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000008020983037 * H N < bin N 0.109 0.1094 0.08952923 :=
  step p11_8 hn he (a:=0.0000006557051538) (by norm_num [width,p11_8,ordinary])
    ((b11_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_8,Article169.Next75A19.mass,ordinary])

private def p11_9 : Panel := by
  refine ⟨0.08952923, 0.08952923, 0.08987096, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000009502195829 * H N < bin N 0.109 0.1094 0.08987096 :=
  step p11_9 hn he (a:=0.0000008020983037) (by norm_num [width,p11_9,ordinary])
    ((b11_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_9,Article169.Next75A19.mass,ordinary])

private def p11_10 : Panel := by
  refine ⟨0.08987096, 0.08987096, 0.09023897, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000010879264762 * H N < bin N 0.109 0.1094 0.09023897 :=
  step p11_10 hn he (a:=0.0000009502195829) (by norm_num [width,p11_10,ordinary])
    ((b11_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_10,Article169.Next75A19.mass,ordinary])

private def p11_11 : Panel := by
  refine ⟨0.08969301, 0.09023897, 0.09060699, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000011962088005 * H N < bin N 0.109 0.1094 0.09060699 :=
  step p11_11 hn he (a:=0.0000010879264762) (by norm_num [width,p11_11,ordinary])
    ((b11_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_11,Article169.Next75A19.mass,ordinary])

private def p11_12 : Panel := by
  refine ⟨0.089325, 0.09060699, 0.090975, 0.109, 0.1094,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b11_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000012778815138 * H N < bin N 0.109 0.1094 0.090975 :=
  step p11_12 hn he (a:=0.0000011962088005) (by norm_num [width,p11_12,ordinary])
    ((b11_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p11_12,Article169.Next75A19.mass,ordinary])

private theorem band11 (hn : threshold ≤ N) (he : Even N) :
    0.0000263624064905 * H N < tally N 0.1094 :=
  sweep p11_12 hn (a:=0.0000250845249767) (by norm_num [p11_12])
    ((band10 hn he).le) (b11_12 hn he) (by norm_num)

private def p12_1 : Panel := by
  refine ⟨0.08726858, 0.08726858, 0.08750516, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000236847067 * H N < bin N 0.1094 0.1098 0.08750516 :=
  step p12_1 hn he (a:=0) (by norm_num [width,p12_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p12_1,Article169.Next75A19.mass,ordinary])

private def p12_2 : Panel := by
  refine ⟨0.08750516, 0.08750516, 0.08776803, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000000724379923 * H N < bin N 0.1094 0.1098 0.08776803 :=
  step p12_2 hn he (a:=0.0000000236847067) (by norm_num [width,p12_2,ordinary])
    ((b12_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_2,Article169.Next75A19.mass,ordinary])

private def p12_3 : Panel := by
  refine ⟨0.08776803, 0.08776803, 0.08803089, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000001420015344 * H N < bin N 0.1094 0.1098 0.08803089 :=
  step p12_3 hn he (a:=0.0000000724379923) (by norm_num [width,p12_3,ordinary])
    ((b12_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_3,Article169.Next75A19.mass,ordinary])

private def p12_4 : Panel := by
  refine ⟨0.08803089, 0.08803089, 0.08829376, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000002279530927 * H N < bin N 0.1094 0.1098 0.08829376 :=
  step p12_4 hn he (a:=0.0000001420015344) (by norm_num [width,p12_4,ordinary])
    ((b12_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_4,Article169.Next75A19.mass,ordinary])

private def p12_5 : Panel := by
  refine ⟨0.08829376, 0.08829376, 0.08855663, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000003259229661 * H N < bin N 0.1094 0.1098 0.08855663 :=
  step p12_5 hn he (a:=0.0000002279530927) (by norm_num [width,p12_5,ordinary])
    ((b12_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_5,Article169.Next75A19.mass,ordinary])

private def p12_6 : Panel := by
  refine ⟨0.08855663, 0.08855663, 0.08884578, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000004412636349 * H N < bin N 0.1094 0.1098 0.08884578 :=
  step p12_6 hn he (a:=0.0000003259229661) (by norm_num [width,p12_6,ordinary])
    ((b12_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_6,Article169.Next75A19.mass,ordinary])

private def p12_7 : Panel := by
  refine ⟨0.08884578, 0.08884578, 0.08913493, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000005603666488 * H N < bin N 0.1094 0.1098 0.08913493 :=
  step p12_7 hn he (a:=0.0000004412636349) (by norm_num [width,p12_7,ordinary])
    ((b12_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_7,Article169.Next75A19.mass,ordinary])

private def p12_8 : Panel := by
  refine ⟨0.08913493, 0.08913493, 0.08945037, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000006869808354 * H N < bin N 0.1094 0.1098 0.08945037 :=
  step p12_8 hn he (a:=0.0000005603666488) (by norm_num [width,p12_8,ordinary])
    ((b12_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_8,Article169.Next75A19.mass,ordinary])

private def p12_9 : Panel := by
  refine ⟨0.08945037, 0.08945037, 0.0897921, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000008125463365 * H N < bin N 0.1094 0.1098 0.0897921 :=
  step p12_9 hn he (a:=0.0000006869808354) (by norm_num [width,p12_9,ordinary])
    ((b12_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_9,Article169.Next75A19.mass,ordinary])

private def p12_10 : Panel := by
  refine ⟨0.08973989, 0.0897921, 0.09016011, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000009245744343 * H N < bin N 0.1094 0.1098 0.09016011 :=
  step p12_10 hn he (a:=0.0000008125463365) (by norm_num [width,p12_10,ordinary])
    ((b12_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_10,Article169.Next75A19.mass,ordinary])

private def p12_11 : Panel := by
  refine ⟨0.08934559, 0.09016011, 0.09055441, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000010136525983 * H N < bin N 0.1094 0.1098 0.09055441 :=
  step p12_11 hn he (a:=0.0000009245744343) (by norm_num [width,p12_11,ordinary])
    ((b12_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_11,Article169.Next75A19.mass,ordinary])

private def p12_12 : Panel := by
  refine ⟨0.088925, 0.09055441, 0.090975, 0.1094, 0.1098,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b12_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000010789027164 * H N < bin N 0.1094 0.1098 0.090975 :=
  step p12_12 hn he (a:=0.0000010136525983) (by norm_num [width,p12_12,ordinary])
    ((b12_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p12_12,Article169.Next75A19.mass,ordinary])

private theorem band12 (hn : threshold ≤ N) (he : Even N) :
    0.0000274413092069 * H N < tally N 0.1098 :=
  sweep p12_12 hn (a:=0.0000263624064905) (by norm_num [p12_12])
    ((band11 hn he).le) (b12_12 hn he) (by norm_num)

private def p13_1 : Panel := by
  refine ⟨0.08726858, 0.08726858, 0.08750516, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000243344018 * H N < bin N 0.1098 0.11025 0.08750516 :=
  step p13_1 hn he (a:=0) (by norm_num [width,p13_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p13_1,Article169.Next75A19.mass,ordinary])

private def p13_2 : Panel := by
  refine ⟨0.08750516, 0.08750516, 0.08776803, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000000740773123 * H N < bin N 0.1098 0.11025 0.08776803 :=
  step p13_2 hn he (a:=0.0000000243344018) (by norm_num [width,p13_2,ordinary])
    ((b13_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_2,Article169.Next75A19.mass,ordinary])

private def p13_3 : Panel := by
  refine ⟨0.08776803, 0.08776803, 0.08803089, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000001444543942 * H N < bin N 0.1098 0.11025 0.08803089 :=
  step p13_3 hn he (a:=0.0000000740773123) (by norm_num [width,p13_3,ordinary])
    ((b13_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_3,Article169.Next75A19.mass,ordinary])

private def p13_4 : Panel := by
  refine ⟨0.08803089, 0.08803089, 0.08829376, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000002305334837 * H N < bin N 0.1098 0.11025 0.08829376 :=
  step p13_4 hn he (a:=0.0000001444543942) (by norm_num [width,p13_4,ordinary])
    ((b13_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_4,Article169.Next75A19.mass,ordinary])

private def p13_5 : Panel := by
  refine ⟨0.08829376, 0.08829376, 0.08858291, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000003362895571 * H N < bin N 0.1098 0.11025 0.08858291 :=
  step p13_5 hn he (a:=0.0000002305334837) (by norm_num [width,p13_5,ordinary])
    ((b13_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_5,Article169.Next75A19.mass,ordinary])

private def p13_6 : Panel := by
  refine ⟨0.08858291, 0.08858291, 0.08887207, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000004488626645 * H N < bin N 0.1098 0.11025 0.08887207 :=
  step p13_6 hn he (a:=0.0000003362895571) (by norm_num [width,p13_6,ordinary])
    ((b13_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_6,Article169.Next75A19.mass,ordinary])

private def p13_7 : Panel := by
  refine ⟨0.08887207, 0.08887207, 0.08918751, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000005709070012 * H N < bin N 0.1098 0.11025 0.08918751 :=
  step p13_7 hn he (a:=0.0000004488626645) (by norm_num [width,p13_7,ordinary])
    ((b13_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_7,Article169.Next75A19.mass,ordinary])

private def p13_8 : Panel := by
  refine ⟨0.08918751, 0.08918751, 0.08950295, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000006856253828 * H N < bin N 0.1098 0.11025 0.08950295 :=
  step p13_8 hn he (a:=0.0000005709070012) (by norm_num [width,p13_8,ordinary])
    ((b13_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_8,Article169.Next75A19.mass,ordinary])

private def p13_9 : Panel := by
  refine ⟨0.08950295, 0.08950295, 0.08984467, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000007914853319 * H N < bin N 0.1098 0.11025 0.08984467 :=
  step p13_9 hn he (a:=0.0000006856253828) (by norm_num [width,p13_9,ordinary])
    ((b13_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_9,Article169.Next75A19.mass,ordinary])

private def p13_10 : Panel := by
  refine ⟨0.0892636, 0.08984467, 0.0901864, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000008726941418 * H N < bin N 0.1098 0.11025 0.0901864 :=
  step p13_10 hn he (a:=0.0000007914853319) (by norm_num [width,p13_10,ordinary])
    ((b13_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_10,Article169.Next75A19.mass,ordinary])

private def p13_11 : Panel := by
  refine ⟨0.08889559, 0.0901864, 0.09055441, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000009351301782 * H N < bin N 0.1098 0.11025 0.09055441 :=
  step p13_11 hn he (a:=0.0000008726941418) (by norm_num [width,p13_11,ordinary])
    ((b13_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_11,Article169.Next75A19.mass,ordinary])

private def p13_12 : Panel := by
  refine ⟨0.088475, 0.09055441, 0.090975, 0.1098, 0.11025,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b13_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000009797140349 * H N < bin N 0.1098 0.11025 0.090975 :=
  step p13_12 hn he (a:=0.0000009351301782) (by norm_num [width,p13_12,ordinary])
    ((b13_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p13_12,Article169.Next75A19.mass,ordinary])

private theorem band13 (hn : threshold ≤ N) (he : Even N) :
    0.0000284210232418 * H N < tally N 0.11025 :=
  sweep p13_12 hn (a:=0.0000274413092069) (by norm_num [p13_12])
    ((band12 hn he).le) (b13_12 hn he) (by norm_num)

private def p14_1 : Panel := by
  refine ⟨0.08726858, 0.08726858, 0.08750516, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000220324534 * H N < bin N 0.11025 0.1107 0.08750516 :=
  step p14_1 hn he (a:=0) (by norm_num [width,p14_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p14_1,Article169.Next75A19.mass,ordinary])

private def p14_2 : Panel := by
  refine ⟨0.08750516, 0.08750516, 0.08774174, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000000624886445 * H N < bin N 0.11025 0.1107 0.08774174 :=
  step p14_2 hn he (a:=0.0000000220324534) (by norm_num [width,p14_2,ordinary])
    ((b14_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_2,Article169.Next75A19.mass,ordinary])

private def p14_3 : Panel := by
  refine ⟨0.08774174, 0.08774174, 0.08797832, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000001177523437 * H N < bin N 0.11025 0.1107 0.08797832 :=
  step p14_3 hn he (a:=0.0000000624886445) (by norm_num [width,p14_3,ordinary])
    ((b14_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_3,Article169.Next75A19.mass,ordinary])

private def p14_4 : Panel := by
  refine ⟨0.08797832, 0.08797832, 0.08824119, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000001910674203 * H N < bin N 0.11025 0.1107 0.08824119 :=
  step p14_4 hn he (a:=0.0000001177523437) (by norm_num [width,p14_4,ordinary])
    ((b14_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_4,Article169.Next75A19.mass,ordinary])

private def p14_5 : Panel := by
  refine ⟨0.08824119, 0.08824119, 0.08850405, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000002734964184 * H N < bin N 0.11025 0.1107 0.08850405 :=
  step p14_5 hn he (a:=0.0000001910674203) (by norm_num [width,p14_5,ordinary])
    ((b14_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_5,Article169.Next75A19.mass,ordinary])

private def p14_6 : Panel := by
  refine ⟨0.08850405, 0.08850405, 0.08879321, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000003679775025 * H N < bin N 0.11025 0.1107 0.08879321 :=
  step p14_6 hn he (a:=0.0000002734964184) (by norm_num [width,p14_6,ordinary])
    ((b14_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_6,Article169.Next75A19.mass,ordinary])

private def p14_7 : Panel := by
  refine ⟨0.08879321, 0.08879321, 0.08908236, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000004615410857 * H N < bin N 0.11025 0.1107 0.08908236 :=
  step p14_7 hn he (a:=0.0000003679775025) (by norm_num [width,p14_7,ordinary])
    ((b14_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_7,Article169.Next75A19.mass,ordinary])

private def p14_8 : Panel := by
  refine ⟨0.08908236, 0.08908236, 0.0893978, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000005544211127 * H N < bin N 0.11025 0.1107 0.0893978 :=
  step p14_8 hn he (a:=0.0000004615410857) (by norm_num [width,p14_8,ordinary])
    ((b14_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_8,Article169.Next75A19.mass,ordinary])

private def p14_9 : Panel := by
  refine ⟨0.08926047, 0.0893978, 0.08973953, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000006354910241 * H N < bin N 0.11025 0.1107 0.08973953 :=
  step p14_9 hn he (a:=0.0000005544211127) (by norm_num [width,p14_9,ordinary])
    ((b14_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_9,Article169.Next75A19.mass,ordinary])

private def p14_10 : Panel := by
  refine ⟨0.08889246, 0.08973953, 0.09010754, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000006977889963 * H N < bin N 0.11025 0.1107 0.09010754 :=
  step p14_10 hn he (a:=0.0000006354910241) (by norm_num [width,p14_10,ordinary])
    ((b14_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_10,Article169.Next75A19.mass,ordinary])

private def p14_11 : Panel := by
  refine ⟨0.08849816, 0.09010754, 0.09050184, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000007408464833 * H N < bin N 0.11025 0.1107 0.09050184 :=
  step p14_11 hn he (a:=0.0000006977889963) (by norm_num [width,p14_11,ordinary])
    ((b14_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_11,Article169.Next75A19.mass,ordinary])

private def p14_12 : Panel := by
  refine ⟨0.088025, 0.09050184, 0.090975, 0.11025, 0.1107,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b14_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000007665788178 * H N < bin N 0.11025 0.1107 0.090975 :=
  step p14_12 hn he (a:=0.0000007408464833) (by norm_num [width,p14_12,ordinary])
    ((b14_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p14_12,Article169.Next75A19.mass,ordinary])

private theorem band14 (hn : threshold ≤ N) (he : Even N) :
    0.0000291876020596 * H N < tally N 0.1107 :=
  sweep p14_12 hn (a:=0.0000284210232418) (by norm_num [p14_12])
    ((band13 hn he).le) (b14_12 hn he) (by norm_num)

private def p15_1 : Panel := by
  refine ⟨0.08724229, 0.08724229, 0.08745259, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_1 (hn : threshold ≤ N) (he : Even N) :
    0.000000017407447 * H N < bin N 0.1107 0.1112 0.08745259 :=
  step p15_1 hn he (a:=0) (by norm_num [width,p15_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p15_1,Article169.Next75A19.mass,ordinary])

private def p15_2 : Panel := by
  refine ⟨0.08745259, 0.08745259, 0.08768917, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000000531873371 * H N < bin N 0.1107 0.1112 0.08768917 :=
  step p15_2 hn he (a:=0.000000017407447) (by norm_num [width,p15_2,ordinary])
    ((b15_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_2,Article169.Next75A19.mass,ordinary])

private def p15_3 : Panel := by
  refine ⟨0.08768917, 0.08768917, 0.08792575, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000001035632625 * H N < bin N 0.1107 0.1112 0.08792575 :=
  step p15_3 hn he (a:=0.0000000531873371) (by norm_num [width,p15_3,ordinary])
    ((b15_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_3,Article169.Next75A19.mass,ordinary])

private def p15_4 : Panel := by
  refine ⟨0.08792575, 0.08792575, 0.08816233, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000001645933494 * H N < bin N 0.1107 0.1112 0.08816233 :=
  step p15_4 hn he (a:=0.0000001035632625) (by norm_num [width,p15_4,ordinary])
    ((b15_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_4,Article169.Next75A19.mass,ordinary])

private def p15_5 : Panel := by
  refine ⟨0.08816233, 0.08816233, 0.08842519, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000002391610988 * H N < bin N 0.1107 0.1112 0.08842519 :=
  step p15_5 hn he (a:=0.0000001645933494) (by norm_num [width,p15_5,ordinary])
    ((b15_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_5,Article169.Next75A19.mass,ordinary])

private def p15_6 : Panel := by
  refine ⟨0.08842519, 0.08842519, 0.08868806, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000003168948772 * H N < bin N 0.1107 0.1112 0.08868806 :=
  step p15_6 hn he (a:=0.0000002391610988) (by norm_num [width,p15_6,ordinary])
    ((b15_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_6,Article169.Next75A19.mass,ordinary])

private def p15_7 : Panel := by
  refine ⟨0.08868806, 0.08868806, 0.08897721, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_7 (hn : threshold ≤ N) (he : Even N) :
    0.000000398955346 * H N < bin N 0.1107 0.1112 0.08897721 :=
  step p15_7 hn he (a:=0.0000003168948772) (by norm_num [width,p15_7,ordinary])
    ((b15_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_7,Article169.Next75A19.mass,ordinary])

private def p15_8 : Panel := by
  refine ⟨0.08897721, 0.08897721, 0.08929265, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_8 (hn : threshold ≤ N) (he : Even N) :
    0.00000047692232 * H N < bin N 0.1107 0.1112 0.08929265 :=
  step p15_8 hn he (a:=0.000000398955346) (by norm_num [width,p15_8,ordinary])
    ((b15_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_8,Article169.Next75A19.mass,ordinary])

private def p15_9 : Panel := by
  refine ⟨0.08891819, 0.08929265, 0.08958181, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000005327615745 * H N < bin N 0.1107 0.1112 0.08958181 :=
  step p15_9 hn he (a:=0.00000047692232) (by norm_num [width,p15_9,ordinary])
    ((b15_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_9,Article169.Next75A19.mass,ordinary])

private def p15_10 : Panel := by
  refine ⟨0.08857647, 0.08958181, 0.08992353, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000005784030452 * H N < bin N 0.1107 0.1112 0.08992353 :=
  step p15_10 hn he (a:=0.0000005327615745) (by norm_num [width,p15_10,ordinary])
    ((b15_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_10,Article169.Next75A19.mass,ordinary])

private def p15_11 : Panel := by
  refine ⟨0.08820845, 0.08992353, 0.09029155, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000006084450207 * H N < bin N 0.1107 0.1112 0.09029155 :=
  step p15_11 hn he (a:=0.0000005784030452) (by norm_num [width,p15_11,ordinary])
    ((b15_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_11,Article169.Next75A19.mass,ordinary])

private def p15_12 : Panel := by
  refine ⟨0.08776158, 0.09029155, 0.09073842, 0.1107, 0.1112,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b15_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000006243306181 * H N < bin N 0.1107 0.1112 0.09073842 :=
  step p15_12 hn he (a:=0.0000006084450207) (by norm_num [width,p15_12,ordinary])
    ((b15_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p15_12,Article169.Next75A19.mass,ordinary])

private theorem band15 (hn : threshold ≤ N) (he : Even N) :
    0.0000298119326777 * H N < tally N 0.1112 :=
  sweep p15_12 hn (a:=0.0000291876020596) (by norm_num [p15_12])
    ((band14 hn he).le) (b15_12 hn he) (by norm_num)

private def p16_1 : Panel := by
  refine ⟨0.08721601, 0.08721601, 0.08740001, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000128547347 * H N < bin N 0.1112 0.11175 0.08740001 :=
  step p16_1 hn he (a:=0) (by norm_num [width,p16_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p16_1,Article169.Next75A19.mass,ordinary])

private def p16_2 : Panel := by
  refine ⟨0.08740001, 0.08740001, 0.08761031, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000000397110573 * H N < bin N 0.1112 0.11175 0.08761031 :=
  step p16_2 hn he (a:=0.0000000128547347) (by norm_num [width,p16_2,ordinary])
    ((b16_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_2,Article169.Next75A19.mass,ordinary])

private def p16_3 : Panel := by
  refine ⟨0.08761031, 0.08761031, 0.0878206, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_3 (hn : threshold ≤ N) (he : Even N) :
    0.000000077722713 * H N < bin N 0.1112 0.11175 0.0878206 :=
  step p16_3 hn he (a:=0.0000000397110573) (by norm_num [width,p16_3,ordinary])
    ((b16_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_3,Article169.Next75A19.mass,ordinary])

private def p16_4 : Panel := by
  refine ⟨0.0878206, 0.0878206, 0.08803089, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000001238641951 * H N < bin N 0.1112 0.11175 0.08803089 :=
  step p16_4 hn he (a:=0.000000077722713) (by norm_num [width,p16_4,ordinary])
    ((b16_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_4,Article169.Next75A19.mass,ordinary])

private def p16_5 : Panel := by
  refine ⟨0.08803089, 0.08803089, 0.08826747, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000001808976113 * H N < bin N 0.1112 0.11175 0.08826747 :=
  step p16_5 hn he (a:=0.0000001238641951) (by norm_num [width,p16_5,ordinary])
    ((b16_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_5,Article169.Next75A19.mass,ordinary])

private def p16_6 : Panel := by
  refine ⟨0.08826747, 0.08826747, 0.08850405, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000002402993349 * H N < bin N 0.1112 0.11175 0.08850405 :=
  step p16_6 hn he (a:=0.0000001808976113) (by norm_num [width,p16_6,ordinary])
    ((b16_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_6,Article169.Next75A19.mass,ordinary])

private def p16_7 : Panel := by
  refine ⟨0.08850405, 0.08850405, 0.08876692, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000003032441832 * H N < bin N 0.1112 0.11175 0.08876692 :=
  step p16_7 hn he (a:=0.0000002402993349) (by norm_num [width,p16_7,ordinary])
    ((b16_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_7,Article169.Next75A19.mass,ordinary])

private def p16_8 : Panel := by
  refine ⟨0.08876692, 0.08876692, 0.08902979, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000003584292447 * H N < bin N 0.1112 0.11175 0.08902979 :=
  step p16_8 hn he (a:=0.0000003032441832) (by norm_num [width,p16_8,ordinary])
    ((b16_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_8,Article169.Next75A19.mass,ordinary])

private def p16_9 : Panel := by
  refine ⟨0.08865735, 0.08902979, 0.08929265, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000400879062 * H N < bin N 0.1112 0.11175 0.08929265 :=
  step p16_9 hn he (a:=0.0000003584292447) (by norm_num [width,p16_9,ordinary])
    ((b16_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_9,Article169.Next75A19.mass,ordinary])

private def p16_10 : Panel := by
  refine ⟨0.08836819, 0.08929265, 0.08958181, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000004335500318 * H N < bin N 0.1112 0.11175 0.08958181 :=
  step p16_10 hn he (a:=0.000000400879062) (by norm_num [width,p16_10,ordinary])
    ((b16_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_10,Article169.Next75A19.mass,ordinary])

private def p16_11 : Panel := by
  refine ⟨0.08805275, 0.08958181, 0.08989725, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000004555910223 * H N < bin N 0.1112 0.11175 0.08989725 :=
  step p16_11 hn he (a:=0.0000004335500318) (by norm_num [width,p16_11,ordinary])
    ((b16_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_11,Article169.Next75A19.mass,ordinary])

private def p16_12 : Panel := by
  refine ⟨0.08765845, 0.08989725, 0.09029155, 0.1112, 0.11175,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b16_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000004675453743 * H N < bin N 0.1112 0.11175 0.09029155 :=
  step p16_12 hn he (a:=0.0000004555910223) (by norm_num [width,p16_12,ordinary])
    ((b16_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p16_12,Article169.Next75A19.mass,ordinary])

private theorem band16 (hn : threshold ≤ N) (he : Even N) :
    0.000030279478052 * H N < tally N 0.11175 :=
  sweep p16_12 hn (a:=0.0000298119326777) (by norm_num [p16_12])
    ((band15 hn he).le) (b16_12 hn he) (by norm_num)

private def p17_1 : Panel := by
  refine ⟨0.08718972, 0.08718972, 0.08734744, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000092906287 * H N < bin N 0.11175 0.1124 0.08734744 :=
  step p17_1 hn he (a:=0) (by norm_num [width,p17_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p17_1,Article169.Next75A19.mass,ordinary])

private def p17_2 : Panel := by
  refine ⟨0.08734744, 0.08734744, 0.08750516, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000000263920203 * H N < bin N 0.11175 0.1124 0.08750516 :=
  step p17_2 hn he (a:=0.0000000092906287) (by norm_num [width,p17_2,ordinary])
    ((b17_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_2,Article169.Next75A19.mass,ordinary])

private def p17_3 : Panel := by
  refine ⟨0.08750516, 0.08750516, 0.08768917, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000000534102306 * H N < bin N 0.11175 0.1124 0.08768917 :=
  step p17_3 hn he (a:=0.0000000263920203) (by norm_num [width,p17_3,ordinary])
    ((b17_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_3,Article169.Next75A19.mass,ordinary])

private def p17_4 : Panel := by
  refine ⟨0.08768917, 0.08768917, 0.08787317, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_4 (hn : threshold ≤ N) (he : Even N) :
    0.0000000866808342 * H N < bin N 0.11175 0.1124 0.08787317 :=
  step p17_4 hn he (a:=0.0000000534102306) (by norm_num [width,p17_4,ordinary])
    ((b17_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_4,Article169.Next75A19.mass,ordinary])

private def p17_5 : Panel := by
  refine ⟨0.08787317, 0.08787317, 0.08805718, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000001238492954 * H N < bin N 0.11175 0.1124 0.08805718 :=
  step p17_5 hn he (a:=0.0000000866808342) (by norm_num [width,p17_5,ordinary])
    ((b17_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_5,Article169.Next75A19.mass,ordinary])

private def p17_6 : Panel := by
  refine ⟨0.08805718, 0.08805718, 0.08826747, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000001674111237 * H N < bin N 0.11175 0.1124 0.08826747 :=
  step p17_6 hn he (a:=0.0000001238492954) (by norm_num [width,p17_6,ordinary])
    ((b17_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_6,Article169.Next75A19.mass,ordinary])

private def p17_7 : Panel := by
  refine ⟨0.08826747, 0.08826747, 0.08847777, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000002096373381 * H N < bin N 0.11175 0.1124 0.08847777 :=
  step p17_7 hn he (a:=0.0000001674111237) (by norm_num [width,p17_7,ordinary])
    ((b17_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_7,Article169.Next75A19.mass,ordinary])

private def p17_8 : Panel := by
  refine ⟨0.08847777, 0.08847777, 0.08871435, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000002506940032 * H N < bin N 0.11175 0.1124 0.08871435 :=
  step p17_8 hn he (a:=0.0000002096373381) (by norm_num [width,p17_8,ordinary])
    ((b17_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_8,Article169.Next75A19.mass,ordinary])

private def p17_9 : Panel := by
  refine ⟨0.08837536, 0.08871435, 0.08892464, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_9 (hn : threshold ≤ N) (he : Even N) :
    0.000000279084704 * H N < bin N 0.11175 0.1124 0.08892464 :=
  step p17_9 hn he (a:=0.0000002506940032) (by norm_num [width,p17_9,ordinary])
    ((b17_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_9,Article169.Next75A19.mass,ordinary])

private def p17_10 : Panel := by
  refine ⟨0.08813878, 0.08892464, 0.08916122, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000003016566431 * H N < bin N 0.11175 0.1124 0.08916122 :=
  step p17_10 hn he (a:=0.000000279084704) (by norm_num [width,p17_10,ordinary])
    ((b17_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_10,Article169.Next75A19.mass,ordinary])

private def p17_11 : Panel := by
  refine ⟨0.08787591, 0.08916122, 0.08942409, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000003172622454 * H N < bin N 0.11175 0.1124 0.08942409 :=
  step p17_11 hn he (a:=0.0000003016566431) (by norm_num [width,p17_11,ordinary])
    ((b17_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_11,Article169.Next75A19.mass,ordinary])

private def p17_12 : Panel := by
  refine ⟨0.08756047, 0.08942409, 0.08973953, 0.11175, 0.1124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b17_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000003258233628 * H N < bin N 0.11175 0.1124 0.08973953 :=
  step p17_12 hn he (a:=0.0000003172622454) (by norm_num [width,p17_12,ordinary])
    ((b17_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p17_12,Article169.Next75A19.mass,ordinary])

private theorem band17 (hn : threshold ≤ N) (he : Even N) :
    0.0000306053014148 * H N < tally N 0.1124 :=
  sweep p17_12 hn (a:=0.000030279478052) (by norm_num [p17_12])
    ((band16 hn he).le) (b17_12 hn he) (by norm_num)

private def p18_1 : Panel := by
  refine ⟨0.08716343, 0.08716343, 0.08729487, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_1 (hn : threshold ≤ N) (he : Even N) :
    0.0000000061862704 * H N < bin N 0.1124 0.11325 0.08729487 :=
  step p18_1 hn he (a:=0) (by norm_num [width,p18_1,ordinary])
    (zero_bin N _ _ _)
    (by norm_num [credit,volume,base,slack,width,p18_1,Article169.Next75A19.mass,ordinary])

private def p18_2 : Panel := by
  refine ⟨0.08729487, 0.08729487, 0.0874263, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_2 (hn : threshold ≤ N) (he : Even N) :
    0.0000000174630099 * H N < bin N 0.1124 0.11325 0.0874263 :=
  step p18_2 hn he (a:=0.0000000061862704) (by norm_num [width,p18_2,ordinary])
    ((b18_1 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_2,Article169.Next75A19.mass,ordinary])

private def p18_3 : Panel := by
  refine ⟨0.0874263, 0.0874263, 0.08755773, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_3 (hn : threshold ≤ N) (he : Even N) :
    0.0000000327011799 * H N < bin N 0.1124 0.11325 0.08755773 :=
  step p18_3 hn he (a:=0.0000000174630099) (by norm_num [width,p18_3,ordinary])
    ((b18_2 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_3,Article169.Next75A19.mass,ordinary])

private def p18_4 : Panel := by
  refine ⟨0.08755773, 0.08755773, 0.08768917, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_4 (hn : threshold ≤ N) (he : Even N) :
    0.000000050780585 * H N < bin N 0.1124 0.11325 0.08768917 :=
  step p18_4 hn he (a:=0.0000000327011799) (by norm_num [width,p18_4,ordinary])
    ((b18_3 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_4,Article169.Next75A19.mass,ordinary])

private def p18_5 : Panel := by
  refine ⟨0.08768917, 0.08768917, 0.0878206, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_5 (hn : threshold ≤ N) (he : Even N) :
    0.0000000705848615 * H N < bin N 0.1124 0.11325 0.0878206 :=
  step p18_5 hn he (a:=0.000000050780585) (by norm_num [width,p18_5,ordinary])
    ((b18_4 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_5,Article169.Next75A19.mass,ordinary])

private def p18_6 : Panel := by
  refine ⟨0.0878206, 0.0878206, 0.08797832, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_6 (hn : threshold ≤ N) (he : Even N) :
    0.0000000945720952 * H N < bin N 0.1124 0.11325 0.08797832 :=
  step p18_6 hn he (a:=0.0000000705848615) (by norm_num [width,p18_6,ordinary])
    ((b18_5 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_6,Article169.Next75A19.mass,ordinary])

private def p18_7 : Panel := by
  refine ⟨0.08797832, 0.08797832, 0.08813604, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_7 (hn : threshold ≤ N) (he : Even N) :
    0.0000001176082498 * H N < bin N 0.1124 0.11325 0.08813604 :=
  step p18_7 hn he (a:=0.0000000945720952) (by norm_num [width,p18_7,ordinary])
    ((b18_6 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_7,Article169.Next75A19.mass,ordinary])

private def p18_8 : Panel := by
  refine ⟨0.08813604, 0.08813604, 0.08829376, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_8 (hn : threshold ≤ N) (he : Even N) :
    0.0000001378102404 * H N < bin N 0.1124 0.11325 0.08829376 :=
  step p18_8 hn he (a:=0.0000001176082498) (by norm_num [width,p18_8,ordinary])
    ((b18_7 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_8,Article169.Next75A19.mass,ordinary])

private def p18_9 : Panel := by
  refine ⟨0.08799852, 0.08829376, 0.08845148, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_9 (hn : threshold ≤ N) (he : Even N) :
    0.0000001533387432 * H N < bin N 0.1124 0.11325 0.08845148 :=
  step p18_9 hn he (a:=0.0000001378102404) (by norm_num [width,p18_9,ordinary])
    ((b18_8 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_9,Article169.Next75A19.mass,ordinary])

private def p18_10 : Panel := by
  refine ⟨0.08781451, 0.08845148, 0.08863549, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_10 (hn : threshold ≤ N) (he : Even N) :
    0.0000001659148594 * H N < bin N 0.1124 0.11325 0.08863549 :=
  step p18_10 hn he (a:=0.0000001533387432) (by norm_num [width,p18_10,ordinary])
    ((b18_9 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_10,Article169.Next75A19.mass,ordinary])

private def p18_11 : Panel := by
  refine ⟨0.08763051, 0.08863549, 0.08881949, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_11 (hn : threshold ≤ N) (he : Even N) :
    0.0000001739292539 * H N < bin N 0.1124 0.11325 0.08881949 :=
  step p18_11 hn he (a:=0.0000001659148594) (by norm_num [width,p18_11,ordinary])
    ((b18_10 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_11,Article169.Next75A19.mass,ordinary])

private def p18_12 : Panel := by
  refine ⟨0.08739393, 0.08881949, 0.08905607, 0.1124, 0.11325,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [ordinary,Article169.Next75A19.mass,Range52.edge,Tables.edges,List.getD]

private theorem b18_12 (hn : threshold ≤ N) (he : Even N) :
    0.0000001785623181 * H N < bin N 0.1124 0.11325 0.08905607 :=
  step p18_12 hn he (a:=0.0000001739292539) (by norm_num [width,p18_12,ordinary])
    ((b18_11 hn he).le)
    (by norm_num [credit,volume,base,slack,width,p18_12,Article169.Next75A19.mass,ordinary])

private theorem band18 (hn : threshold ≤ N) (he : Even N) :
    0.0000307838637329 * H N < tally N 0.11325 :=
  sweep p18_12 hn (a:=0.0000306053014148) (by norm_num [p18_12])
    ((band17 hn he).le) (b18_12 hn he) (by norm_num)

theorem lower_paid (hn : threshold ≤ N) (he : Even N) :
    0.0000307838637329 * H N < A101N06.paid N :=
  (band18 hn he).trans_le (A101N06.tally_le hn (by norm_num [Range52.edge,Tables.edges,List.getD]))

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.0000313253737329 * H N < A100N06.total N := by
  linarith only [lower_paid hn he,A101N06.fresh_lower hn he,A101N06.combined hn]

theorem full_joint (hn : threshold ≤ N) (he : Even N) :
    0.0000313253737329 * H N < Mix97.paid N + A101N06.supplement N := by
  rw [← A101N06.split_total hn]
  exact joint hn he

/-- Retain the entire 011 payment when only the restricted 001 floor has been used. -/
theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76686302928642529792 * H N +
      A101N06.gain N / 6 < (D12 N:ℝ) := by
  linarith only [A101N06.chen hn he,lower_paid hn he,P13.hpos (above hn)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76686311953809196458 * H N < (D12 N:ℝ) := by
  linarith only [A101N06.chen hn he,lower_paid hn he,A101N06.fresh_lower hn he,P13.hpos (above hn)]

#print axioms lower_paid
#print axioms full_joint
#print axioms joint
#print axioms chen
#print axioms d12
end Article169.A102N06
