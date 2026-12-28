import A99N06
import Score99

/-! Disjoint support for the 001 and 011 credits.  The 011 moment is charged
against the full 001 low strip, with size-dependent prices for the fourth prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 14000000
open scoped Classical
namespace Article169.A100N06

/- Sharpen the 001 price on a mesh of width 1/2000. -/
section
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve A99N20
open private Article169.Next75A19.mass from Next75A19
open private Article169.A99N20.scale Article169.A99N20.scale_pos Article169.A99N20.main
  Article169.A99N20.charge Article169.A99N20.priced Article169.A99N20.limit
  Article169.A99N20.advance Article169.A99N20.seg0 from A99N20
variable {N : ℕ}
local notation "anchors" => J12a.band
set_option maxHeartbeats 30000000 in
private theorem price001 (hn : threshold ≤ N) (he : Even N) :
    Article169.A99N20.main N (anchors N 0) ≤
      0.498513 * Article169.A99N20.scale N * A99N20.mass3 N := by
  have h175 : Article169.A99N20.priced N 0.0875 2.471295 0.00000000 := by
    unfold Article169.A99N20.priced
    rw [show (0.00000000:ℝ) = 0 by norm_num,zero_mul,zero_mul,sub_zero]
    exact Article169.A99N20.limit hn he (by norm_num) (Subset.refl _) (by norm_num) (by norm_num)
  have h176 : Article169.A99N20.priced N 0.088 2.481185 0.00005301 := by
    apply Article169.A99N20.advance hn he h175 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h177 : Article169.A99N20.priced N 0.0885 2.491153 0.00016324 := by
    apply Article169.A99N20.advance hn he h176 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h178 : Article169.A99N20.priced N 0.089 2.501202 0.00033129 := by
    apply Article169.A99N20.advance hn he h177 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h179 : Article169.A99N20.priced N 0.0895 2.511333 0.00055779 := by
    apply Article169.A99N20.advance hn he h178 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h180 : Article169.A99N20.priced N 0.09 2.521546 0.00084333 := by
    apply Article169.A99N20.advance hn he h179 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h181 : Article169.A99N20.priced N 0.0905 2.531842 0.00118853 := by
    apply Article169.A99N20.advance hn he h180 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h182 : Article169.A99N20.priced N 0.091 2.542223 0.00159408 := by
    apply Article169.A99N20.advance hn he h181 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h183 : Article169.A99N20.priced N 0.0915 2.552689 0.00206059 := by
    apply Article169.A99N20.advance hn he h182 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h184 : Article169.A99N20.priced N 0.092 2.563242 0.00258877 := by
    apply Article169.A99N20.advance hn he h183 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h185 : Article169.A99N20.priced N 0.0925 2.573882 0.00317924 := by
    apply Article169.A99N20.advance hn he h184 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h186 : Article169.A99N20.priced N 0.093 2.584611 0.00383276 := by
    apply Article169.A99N20.advance hn he h185 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h187 : Article169.A99N20.priced N 0.0935 2.595430 0.00455002 := by
    apply Article169.A99N20.advance hn he h186 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h188 : Article169.A99N20.priced N 0.094 2.606340 0.00533174 := by
    apply Article169.A99N20.advance hn he h187 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h189 : Article169.A99N20.priced N 0.0945 2.617342 0.00617865 := by
    apply Article169.A99N20.advance hn he h188 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h190 : Article169.A99N20.priced N 0.095 2.628437 0.00709149 := by
    apply Article169.A99N20.advance hn he h189 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h191 : Article169.A99N20.priced N 0.0955 2.639627 0.00807109 := by
    apply Article169.A99N20.advance hn he h190 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h192 : Article169.A99N20.priced N 0.096 2.650912 0.00911812 := by
    apply Article169.A99N20.advance hn he h191 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h193 : Article169.A99N20.priced N 0.0965 2.662294 0.01023345 := by
    apply Article169.A99N20.advance hn he h192 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h194 : Article169.A99N20.priced N 0.097 2.673775 0.01141798 := by
    apply Article169.A99N20.advance hn he h193 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h195 : Article169.A99N20.priced N 0.0975 2.685355 0.01267240 := by
    apply Article169.A99N20.advance hn he h194 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h196 : Article169.A99N20.priced N 0.098 2.697035 0.01399752 := by
    apply Article169.A99N20.advance hn he h195 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h197 : Article169.A99N20.priced N 0.0985 2.708818 0.01539439 := by
    apply Article169.A99N20.advance hn he h196 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h198 : Article169.A99N20.priced N 0.099 2.720704 0.01686374 := by
    apply Article169.A99N20.advance hn he h197 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h199 : Article169.A99N20.priced N 0.0995 2.732695 0.01840654 := by
    apply Article169.A99N20.advance hn he h198 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h200 : Article169.A99N20.priced N 0.1 2.744792 0.02002366 := by
    apply Article169.A99N20.advance hn he h199 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h201 : Article169.A99N20.priced N 0.1005 2.756997 0.02171611 := by
    apply Article169.A99N20.advance hn he h200 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h202 : Article169.A99N20.priced N 0.101 2.769310 0.02348464 := by
    apply Article169.A99N20.advance hn he h201 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h203 : Article169.A99N20.priced N 0.1015 2.781734 0.02533045 := by
    apply Article169.A99N20.advance hn he h202 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h204 : Article169.A99N20.priced N 0.102 2.794270 0.02725445 := by
    apply Article169.A99N20.advance hn he h203 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h205 : Article169.A99N20.priced N 0.1025 2.806920 0.02925773 := by
    apply Article169.A99N20.advance hn he h204 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h206 : Article169.A99N20.priced N 0.103 2.819685 0.03134124 := by
    apply Article169.A99N20.advance hn he h205 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h207 : Article169.A99N20.priced N 0.1035 2.832566 0.03350593 := by
    apply Article169.A99N20.advance hn he h206 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h208 : Article169.A99N20.priced N 0.104 2.845565 0.03575295 := by
    apply Article169.A99N20.advance hn he h207 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h209 : Article169.A99N20.priced N 0.1045 2.858685 0.03808363 := by
    apply Article169.A99N20.advance hn he h208 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h210 : Article169.A99N20.priced N 0.105 2.871926 0.04049879 := by
    apply Article169.A99N20.advance hn he h209 <;> norm_num [ordinary,Article169.Next75A19.mass]
  unfold Article169.A99N20.priced at h210
  rw [Article169.A99N20.seg0 hn] at h210
  have hm : Z10.mass (anchors N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hx : 0 ≤ Article169.A99N20.scale N * mass3 N := mul_nonneg (Article169.A99N20.scale_pos hn he)
    (le_trans (by norm_num) (mass_lower hn))
  linarith only [h210,mul_le_mul_of_nonneg_left hm hx,hx]
theorem lower001 (hn : threshold ≤ N) (he : Even N) :
    0.0000062799 * H N < raw N - A99N20.extra N (anchors N 0) := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h₁ := raw_lower a hn he
  have h₂ := Article169.A99N20.charge a hn he (Subset.refl (anchors N 0))
  have h₃ := price001 hn he
  unfold Article169.A99N20.main at h₃
  have hs : 12.9023388 * H N * 0.0000109427 ≤ Article169.A99N20.scale N * mass3 N :=
    mul_le_mul (BG08.base_lower hn he) (mass_lower hn) (by norm_num) (Article169.A99N20.scale_pos hn he)
  have hs' : 12.9023388 * H N * 0.000001983 ≤ Article169.A99N20.scale N * Mix97.mass3 N :=
    mul_le_mul (BG08.base_lower hn he) (Mix97.mass_lower hn) (by norm_num) (Article169.A99N20.scale_pos hn he)
  have hy (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h₁ h₂
  linarith only [h₁,h₂,h₃,ha,hs,hs',hy 1,hy 2,hy 3,hy 4,
    A85N12.split_net a,P13.hpos (above hn)]

end
section
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Anchor57 A76N15
variable {N p r : ℕ} {t : Finset ℕ} {S : Finset ℕ}
local notation "anchors" => J12a.band
open private Article169.BQ14.first from Route60.Q14
open private Article169.BD11.inside from Route55.D11
open private Article169.Next75A19.strip Article169.Next75A19.level_range
  Article169.Next75A19.mass Article169.Next75A19.strip_mass from Next75A19
open private Article169.A76N15.scale Article169.A76N15.scale_pos Article169.A76N15.prod_le
  Article169.A76N15.incl Article169.A76N15.support Article169.A76N15.prime0
  Article169.A76N15.links Article169.A76N15.extend Article169.A76N15.value
  Article169.A76N15.extra_eq Article169.A76N15.localCount Article169.A76N15.local_eq
  from A76N15
open private Article169.A98N20.charge from A98N20
open private Article169.A99N20.seg Article169.A99N20.seg0 Article169.A99N20.subseg
  Article169.A99N20.nested Article169.A99N20.localCount Article169.A99N20.local_eq
  Article169.A99N20.smallCount Article169.A99N20.sideCount Article169.A99N20.extra_ge
  from A99N20
attribute [local irreducible] Mertens52.eps
local notation "scale" => Article169.A76N15.scale
local notation "scale_pos" => Article169.A76N15.scale_pos
local notation "prod_le" => Article169.A76N15.prod_le
local notation "incl" => Article169.A76N15.incl
local notation "support" => Article169.A76N15.support
local notation "prime0" => Article169.A76N15.prime0
local notation "links" => Article169.A76N15.links
local notation "extend" => Article169.A76N15.extend
local notation "seg" => Article169.A99N20.seg
local notation "seg0" => Article169.A99N20.seg0
local notation "subseg" => Article169.A99N20.subseg

/- Reprice A76N15's 011 support using the segmented argument of A99N20.
The exponent left after an 011 triple is 0.499899 - 0.3015. -/
private theorem level4 (hn : threshold ≤ N) (ht : t ∈ triples N)
    (hr : r ∈ anchors N 0) (ho : r ∉ t) {u₀ K : ℝ} (hx : u₀ ≤ 0.105)
    (hp : (r:ℝ) ≤ (N:ℝ)^u₀) (hk : 0.000001 ≤ K)
    (hk' : 3.5621452 ≤ (K-0.000001) * ((0.198399-u₀)*11.49)) :
    (modulus (insert r t):ℝ) * Kernel53.level N ordinary (BE07.radius N (insert r t)) ≤
        (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N (insert r t)) ≤ K := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hlog := log_pos hN
  let u := insert r t
  have hm : (0:ℝ) < modulus u := by
    exact_mod_cast (show 0 < modulus u from prod_pos fun p h ↦
      (BD05.early_prime N p ((insert_subset (Article169.BQ14.first N hr)
        (mem_powersetCard.mp (support hn ht)).1) h)).pos)
  have hprod : (modulus u:ℝ) ≤ (N:ℝ)^(u₀ + 0.3015:ℝ) := by
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    refine (mul_le_mul hp (prod_le hn ht) (by positivity) (by positivity)).trans ?_
    rw [← rpow_add h0]
  have hradius : (N:ℝ)^(0.198399-u₀:ℝ) ≤ BE07.radius N u := by
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
    rw [← rpow_add h0]
    apply le_of_eq
    congr 1
    ring
  have eq : Kernel53.level N ordinary (BE07.radius N u) = BE07.radius N u :=
    max_eq_right ((rpow_le_rpow_of_exponent_le hN.le
      (by unfold ordinary; linarith only [hx] : ordinary ≤ 0.198399-u₀)).trans hradius)
  constructor
  · rw [eq,BE07.radius,mul_div_cancel₀ _ hm.ne']
  have hsmall : BE07.radius N u ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    have ht0 : (0:ℝ) < modulus t := by
      exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
        (BD05.early_prime N p ((mem_powersetCard.mp (support hn ht)).1 h)).pos)
    refine div_le_div_of_nonneg_left (by positivity) ht0 ?_
    rw [show modulus u = r * modulus t from prod_insert ho,Nat.cast_mul]
    exact le_mul_of_one_le_left ht0.le (by exact_mod_cast (prime0 hr).one_le)
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z,log_rpow h0]
    exact mul_pos (by norm_num [ordinary]) hlog
  let s := log (Kernel53.level N ordinary (BE07.radius N u)) / log (Core53.z N ordinary)
  have hl : (0.198399-u₀)*11.49 ≤ s := by
    have h := log_le_log (by positivity) hradius
    rw [log_rpow h0] at h
    unfold s
    rw [eq,le_div_iff₀ hz,Core53.z,log_rpow h0]
    unfold ordinary
    linarith only [h,hlog]
  have hs : 0 < s := by linarith only [hl,hx]
  have hu : s ≤ 3 := by
    have hv := (Article169.Next75A19.level_range hn (incl hn ht)).2
    unfold s
    rw [eq]
    exact (div_le_div_of_nonneg_right (log_le_log (lt_of_lt_of_le (by positivity) hradius)
      hsmall) hz.le).trans (hv.trans (by norm_num))
  simp only [Kernel53.factor,ite_true]
  rw [buchstabF_on_zero_three _ hs hu]

  have hh : cBuchstab / s ≤ K-0.000001 :=
    (div_le_iff₀ hs).mpr (BP15.constant_upper.trans (hk'.trans
      (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hk))))
  linarith only [hh,Positive54.eps_small]

private def main (N : ℕ) (S : Finset ℕ) :=
  ∑ x ∈ links N S, BG17.main N (extend x)

private theorem limit {u K : ℝ} (hn : threshold ≤ N) (he : Even N)
    (hu : u ≤ 0.105) (hsub : S ⊆ seg N u)
    (hk : 0.000001 ≤ K) (hk' : 3.5621452 ≤ (K-0.000001) * ((0.198399-u)*11.49)) :
    main N S ≤ K * scale N * mass3 N * Z10.mass S := by
  have hS := hsub.trans ((subseg hn hu).trans (seg0 hn).subset)
  have hk0 : 0 ≤ K := by linarith only [hk]
  unfold main
  rw [mass3,Z10.mass,Article169.A76N15.links,sum_filter,sum_product,mul_sum (a:=K * scale N),sum_mul]
  refine sum_le_sum fun t ht ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  have hpr := prime0 (hS hr)
  have h0 : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hpr.one_le)
  have hx := scale_pos hn he
  by_cases ho : r ∈ t
  · rw [ite_eq_right (not_not.mpr ho)]
    positivity
  rw [ite_eq_left ho]
  have hc : r.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    exact (Nat.coprime_primes hpr (BD05.early_prime N q
      ((mem_powersetCard.mp (support hn ht)).1 hq))).mpr (fun e ↦ ho (e.symm ▸ hq))
  have hp : (r:ℝ) ≤ (N:ℝ)^u := (Nat.lt_ceil.mp (Article169.BD11.inside (mem_filter.mp (hsub hr)).1).2.2).le
  have h := mul_le_mul_of_nonneg_left (level4 hn ht (hS hr) ho hu hp hk hk').2
    (mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus (insert r t)).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le)
  change BG17.main N (insert r t) ≤ _
  unfold BG17.main Ideal53.price
  rw [← mul_assoc]
  refine h.trans_eq ?_
  rw [show modulus (insert r t) = r * modulus t from prod_insert ho,
    Nat.totient_mul hc,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_le,Nat.cast_one,Article169.A76N15.scale]
  simp only [div_eq_mul_inv,mul_inv]
  ring

private def priced (N : ℕ) (u K D : ℝ) : Prop :=
  main N (seg N u) ≤ K * scale N * mass3 N * Z10.mass (seg N u) - D * scale N * mass3 N

private theorem advance {u v K L D E : ℝ} (hn : threshold ≤ N) (he : Even N)
    (h : priced N u K D) (hu : ordinary ≤ u) (huv : u ≤ v) (hv : v ≤ 0.105)
    (hkl : K ≤ L) (hl : 0.000001 ≤ L)
    (hl' : 3.5621452 ≤ (L-0.000001) * ((0.198399-v)*11.49))
    (hd : E ≤ D + (L-K) * Article169.Next75A19.mass ordinary u) : priced N v L E := by
  have sub := subseg hn huv
  have ss : links N (seg N u) ⊆ links N (seg N v) :=
    filter_subset_filter _ (product_subset_product (Subset.refl _) sub)
  have eq : links N (seg N v \ seg N u) = links N (seg N v) \ links N (seg N u) := by
    ext x
    simp only [Article169.A76N15.links,mem_filter,mem_sdiff,mem_product]
    tauto
  have hdiff := limit hn he hv (show seg N v \ seg N u ⊆ seg N v from sdiff_subset) hl hl'
  have hm : Article169.Next75A19.mass ordinary u ≤ Z10.mass (seg N u) :=
    Article169.Next75A19.strip_mass hn (by norm_num [ordinary]) hu (by linarith only [huv,hv])
  have hx : 0 ≤ scale N * mass3 N := mul_nonneg (scale_pos hn he)
    (le_trans (by norm_num) (mass_lower hn))
  have hy := mul_le_mul_of_nonneg_right (hd.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hkl)))) hx
  unfold priced at h ⊢
  unfold main Z10.mass at hdiff
  rw [eq,sum_sdiff_eq_sub ss,sum_sdiff_eq_sub sub] at hdiff
  unfold main Z10.mass at h ⊢
  unfold Z10.mass at hy
  linarith only [hy,hdiff,h]


set_option maxHeartbeats 30000000 in
theorem price (hn : threshold ≤ N) (he : Even N) :
    main N (anchors N 0) ≤ 0.569692 * scale N * mass3 N := by
  have h175 : priced N 0.0875 2.795530 0.00000000 := by
    unfold priced
    rw [show (0.00000000:ℝ) = 0 by norm_num,zero_mul,zero_mul,sub_zero]
    exact limit hn he (by norm_num) (Subset.refl _) (by norm_num) (by norm_num)
  have h176 : priced N 0.088 2.808191 0.00006787 := by
    apply advance hn he h175 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h177 : priced N 0.0885 2.820967 0.00020915 := by
    apply advance hn he h176 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h178 : priced N 0.089 2.833860 0.00042477 := by
    apply advance hn he h177 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h179 : priced N 0.0895 2.846872 0.00071568 := by
    apply advance hn he h178 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h180 : priced N 0.09 2.860003 0.00108280 := by
    apply advance hn he h179 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h181 : priced N 0.0905 2.873256 0.00152715 := by
    apply advance hn he h180 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h182 : priced N 0.091 2.886633 0.00204974 := by
    apply advance hn he h181 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h183 : priced N 0.0915 2.900135 0.00265157 := by
    apply advance hn he h182 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h184 : priced N 0.092 2.913763 0.00333365 := by
    apply advance hn he h183 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h185 : priced N 0.0925 2.927521 0.00409716 := by
    apply advance hn he h184 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h186 : priced N 0.093 2.941408 0.00494303 := by
    apply advance hn he h185 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h187 : priced N 0.0935 2.955429 0.00587258 := by
    apply advance hn he h186 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h188 : priced N 0.094 2.969583 0.00688675 := by
    apply advance hn he h187 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h189 : priced N 0.0945 2.983874 0.00798685 := by
    apply advance hn he h188 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h190 : priced N 0.095 2.998303 0.00917399 := by
    apply advance hn he h189 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h191 : priced N 0.0955 3.012872 0.01044940 := by
    apply advance hn he h190 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h192 : priced N 0.096 3.027583 0.01181430 := by
    apply advance hn he h191 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h193 : priced N 0.0965 3.042439 0.01327006 := by
    apply advance hn he h192 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h194 : priced N 0.097 3.057441 0.01481786 := by
    apply advance hn he h193 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h195 : priced N 0.0975 3.072592 0.01645911 := by
    apply advance hn he h194 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h196 : priced N 0.098 3.087894 0.01819515 := by
    apply advance hn he h195 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h197 : priced N 0.0985 3.103349 0.02002734 := by
    apply advance hn he h196 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h198 : priced N 0.099 3.118960 0.02195718 := by
    apply advance hn he h197 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h199 : priced N 0.0995 3.134728 0.02398594 := by
    apply advance hn he h198 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h200 : priced N 0.1 3.150657 0.02611532 := by
    apply advance hn he h199 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h201 : priced N 0.1005 3.166748 0.02834664 := by
    apply advance hn he h200 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h202 : priced N 0.101 3.183005 0.03068166 := by
    apply advance hn he h201 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h203 : priced N 0.1015 3.199429 0.03312174 := by
    apply advance hn he h202 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h204 : priced N 0.102 3.216024 0.03566871 := by
    apply advance hn he h203 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h205 : priced N 0.1025 3.232792 0.03832413 := by
    apply advance hn he h204 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h206 : priced N 0.103 3.249735 0.04108957 := by
    apply advance hn he h205 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h207 : priced N 0.1035 3.266857 0.04396698 := by
    apply advance hn he h206 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h208 : priced N 0.104 3.284161 0.04695816 := by
    apply advance hn he h207 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h209 : priced N 0.1045 3.301648 0.05006460 := by
    apply advance hn he h208 <;> norm_num [ordinary,Article169.Next75A19.mass]
  have h210 : priced N 0.105 3.319323 0.05328853 := by
    apply advance hn he h209 <;> norm_num [ordinary,Article169.Next75A19.mass]
  unfold priced at h210
  rw [seg0 hn] at h210
  have hm : Z10.mass (anchors N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hx : 0 ≤ scale N * mass3 N := mul_nonneg (scale_pos hn he)
    (le_trans (by norm_num) (mass_lower hn))
  linarith only [h210,mul_le_mul_of_nonneg_left hm hx,hx]

private theorem wide_mass (hn : threshold ≤ N) : Z10.mass (A99N20.low N) ≤ 0.030079 := by
  refine le_trans ?_ ((BL09.interval_sharp hn (by norm_num [ordinary] : 0.01 ≤ ordinary)
    (by norm_num [ordinary] : ordinary ≤ 0.08965)).trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro q hq _
    have hp := (Article169.BD11.inside hq).1
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  · linarith only [log_le_sub_one_of_pos (by norm_num [ordinary] : 0 < 0.08965 / ordinary),
      show 0.08965 / ordinary ≤ 1.0300785 by norm_num [ordinary]]

def net (N : ℕ) :=
  raw N - (extra N (anchors N 0) + extra N (A99N20.low N)) / 2


open private Article169.R66A01.constant_lower from R66A01
open private Article169.BG17.fits from Route57.G17
private theorem lower_factor (hn : threshold ≤ N) (ht : t ∈ triples N) :
    0.38524 ≤ Kernel53.factor false N ordinary (BE07.radius N t) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let s := log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary)
  have hu : s ≤ 2.33093951 := (Article169.Next75A19.level_range hn (incl hn ht)).2
  have hm : (0:ℝ) < modulus t := by
    exact_mod_cast (show 0 < modulus t from prod_pos fun p h ↦
      (BD05.early_prime N p ((mem_powersetCard.mp (support hn ht)).1 h)).pos)
  have hr : (N:ℝ)^(0.198399:ℝ) ≤ Kernel53.level N ordinary (BE07.radius N t) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [BE07.radius,le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left (prod_le hn ht) (by positivity)).trans ?_
    rw [← rpow_add h0]
    norm_num
  have hl : 2.2796 ≤ s := by
    have h := log_le_log (by positivity) hr
    rw [log_rpow h0] at h
    unfold s Core53.z
    rw [log_rpow h0,le_div_iff₀ (mul_pos (by norm_num [ordinary]) (log_pos hN))]
    unfold ordinary at h ⊢
    linarith only [h,log_pos hN]
  have ht2 : 2 ≤ s := by linarith only [hl]
  have hk : 0.385241 * s ≤ cBuchstab * log (s-1) := by
    have hh : 0.246547 ≤ log (s-1) := by
      have h := Real.sum_range_le_log_div (x:=0.2796/2.2796) (by norm_num) (by norm_num) 4
      norm_num [sum_range_succ] at h
      exact le_trans (by linarith only [h] : 0.246547 ≤ log (1.2796:ℝ))
        (log_le_log (by norm_num) (by linarith only [hl]))
    have hm' : 0 < s-1 := by linarith only [hl]
    have hd := Real.log_le_sub_one_of_pos (by positivity : 0 < 1.2796 / (s-1))
    rw [log_div (by norm_num) hm'.ne'] at hd
    have hstep : 1.2796 / (s-1) ≤ 1 - 0.6*(s-2.2796) := by
      rw [div_le_iff₀ hm']
      nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    have hconst : 0.246547 ≤ log (1.2796:ℝ) := by
      have h := Real.sum_range_le_log_div (x:=0.2796/2.2796) (by norm_num) (by norm_num) 4
      norm_num [sum_range_succ] at h
      linarith only [h]
    linarith only [hl,hd,hstep,hconst,mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower (by linarith only [hh] : 0 ≤ log (s-1))]
  have hs : 0 < s := by linarith only [hl]
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false]
  rw [buchstabf_eq_on_2_4 _ ht2 (by linarith only [hu])]
  linarith only [(le_div_iff₀ hs).mpr hk,Positive54.eps_small]

theorem raw_bound (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    0.38524 * Article169.A76N15.scale N * mass3 N - 1.00000000000001 * A85N12.fee a 3 ≤ raw N := by
  have herr := A85N12.localized a (s:=triples N) (D:=BE07.radius N) hn he
    (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun _ ht ↦ by obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (Article169.A76N15.support hn ht); exact ⟨l,hl⟩)
    (fun _ ht ↦ (mem_powersetCard.mp (Article169.A76N15.support hn ht)).2)
    (fun _ ht ↦ BG17.support hn (Article169.A76N15.support hn ht)) false
  have hl : 0.38524 * Article169.A76N15.scale N * mass3 N ≤ ∑ t ∈ triples N, Dual69.lowerPrice N t := by
    rw [mass3,mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    unfold Dual69.lowerPrice Ideal53.price Article169.A76N15.scale
    convert mul_le_mul_of_nonneg_left (lower_factor hn ht) hc using 1 <;> ring
  refine (sub_le_sub hl herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  unfold Dual69.lowerPrice
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _


theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.0000012484 * H N < net N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h₁ := raw_bound a hn he
  have h₂ := Article169.A98N20.charge a hn he (Subset.refl (anchors N 0))
  have h₃ := Article169.A98N20.charge a hn he (A99N20.low_sub hn)
  have h₄ := price hn he
  have h₅ := limit hn he (by norm_num : (0.08965:ℝ) ≤ 0.105)
    (show A99N20.low N ⊆ seg N 0.08965 from Subset.refl _)
    (by norm_num : (0.000001:ℝ) ≤ 2.8508) (by norm_num)
  have hy (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 12.9023388 * H N * 0.0000016823 ≤ scale N * mass3 N :=
    mul_le_mul (BG08.base_lower hn he) (mass_lower hn) (by norm_num) (scale_pos hn he)
  have hk : 0 ≤ 2.8508 * scale N * mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (scale_pos hn he))
      (le_trans (by norm_num) (mass_lower hn))
  unfold A85N12.fee at h₁ h₂ h₃
  unfold main at h₄ h₅
  unfold net
  linarith only [P13.hpos (above hn),hs,h₁,h₂,h₃,h₄,h₅,ha,hy 1,hy 2,hy 3,hy 4,
    A85N12.split_net a,mul_le_mul_of_nonneg_left (wide_mass hn) hk]


open A92N06.Extra (more pairAt)
open BQ16 (countAt)
local notation "wide" => Article169.A99N20.smallCount
local notation "hits011" => Article169.A76N15.localCount
local notation "hits001" => Article169.A99N20.localCount

def cut (N p : ℕ) : ℝ := if wide N p = 2 then Mix97.pay N p else 0

theorem cut_lower (hn : threshold ≤ N) (he : Even N) :
    0.0000062799 * H N < ∑ p ∈ V20.survivors N, cut N p := by
  have h : A99N20.raw N = ∑ p ∈ V20.survivors N, (Article169.A99N20.localCount N p:ℝ) := by
    simp only [A99N20.raw,A99N20.actual,← Prime55.count_eq,S14.count,Article169.A99N20.localCount,← sum_boole]
    rw [sum_comm]
  refine (lower001 hn he).trans_le ((sub_le_sub h.le (Article169.A99N20.extra_ge hn)).trans ?_)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have sub : Article169.A99N20.smallCount N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (Article169.A99N20.low_sub hn))
  unfold cut
  by_cases ha : (start N p).card = 2
  · have hs : Article169.A99N20.sideCount N p ≤ countAt N p 1 :=
      card_le_card (filter_subset_filter _ (Article169.A99N20.side_sub hn))
    have hb : Article169.A99N20.sideCount N p ≤ more N p :=
      hs.trans (single_le_sum (f:=fun i ↦ countAt N p (i+1)) (fun _ _ ↦ Nat.zero_le _)
        (show 0 ∈ range 11 by decide))
    have ht : Article169.A99N20.localCount N p ≤ more N p := by
      rw [Article169.A99N20.local_eq hn]
      apply le_trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (sub.trans_eq ha)))
      simpa using hb
    by_cases hw : wide N p = 2
    · simp [Mix97.pay,ha,hw]
      exact ht
    have hsmall : wide N p < 2 := by omega
    simp [hw,Article169.A99N20.local_eq hn,Nat.choose_eq_zero_of_lt hsmall]
  · simp only [Mix97.pay,ite_eq_right ha,ite_self]
    by_cases hx : (start N p).card < 2
    · simp [Article169.A99N20.local_eq hn,Nat.choose_eq_zero_of_lt (sub.trans_lt hx)]
    have hh : (3:ℝ) ≤ (start N p).card := by exact_mod_cast (by omega : 3 ≤ (start N p).card)
    nlinarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (Article169.A99N20.localCount N p))]


def row (N p : ℕ) : ℝ :=
  (1 - (((start N p).card:ℝ) - 1 + ((wide N p:ℝ) - 1)) / 2) * hits011 N p

private theorem nested_low (hn : threshold ≤ N) : low N ⊆ A99N20.low N :=
  Article169.A99N20.nested hn (by norm_num)

theorem net_eq (hn : threshold ≤ N) :
    net N = ∑ p ∈ V20.survivors N, row N p := by
  have h : raw N = ∑ p ∈ V20.survivors N, (hits011 N p:ℝ) := by
    simp only [raw,A76N15.actual,← Prime55.count_eq,S14.count,Article169.A76N15.localCount,← sum_boole]
    rw [sum_comm]
  rw [net,h,Article169.A76N15.extra_eq hn (low_sub hn) (Subset.refl _),
    Article169.A76N15.extra_eq hn (nested_low hn) (A99N20.low_sub hn),
    ← sum_add_distrib,Finset.sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold row Article169.A99N20.smallCount num start
  ring

theorem disjoint (hn : threshold ≤ N) (hw : wide N p = 2) : row N p ≤ 0 := by
  have hs : wide N p ≤ (start N p).card :=
    card_le_card (filter_subset_filter _ (A99N20.low_sub hn))
  have hh : (2:ℝ) ≤ (start N p).card := by exact_mod_cast hw ▸ hs
  unfold row
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (Nat.cast_nonneg _)
  rw [hw,Nat.cast_ofNat]
  linarith only [hh]

def both (N p : ℕ) : ℝ :=
  max (Mix97.pay N p + A98N20.residual N p) (A99N06.bonus N p)

theorem support_bound (hn : threshold ≤ N) (p : ℕ) :
    cut N p + (2 * row N p / 3 - A99N06.debit N p) ≤ both N p := by
  unfold both cut
  by_cases hw : wide N p = 2
  · rw [ite_eq_left hw]
    refine le_max_of_le_left (add_le_add le_rfl ?_)
    have hd : 0 ≤ A99N06.debit N p := by unfold A99N06.debit; split <;> norm_num
    have hr : 0 ≤ A98N20.residual N p := by unfold A98N20.residual; split <;> positivity
    linarith only [disjoint hn hw,hd,hr]
  · rw [ite_eq_right hw]
    refine le_max_of_le_right ?_
    have hs : (smallCount N p:ℝ) ≤ wide N p :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (nested_low hn)))
    have hv : row N p ≤ Article169.A76N15.value N p := by
      unfold row Article169.A76N15.value
      exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (Nat.cast_nonneg _)
    have hk : 0 ≤ A98N06.keep N p := by unfold A98N06.keep Mix97.pay; split_ifs <;> positivity
    unfold A99N06.bonus
    linarith only [hv,hk]

def total (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, both N p

theorem total_bound (hn : threshold ≤ N) :
    (∑ p ∈ V20.survivors N, cut N p) + 2 * net N / 3 - 20 * H N / 10^107 ≤ total N := by
  have hd : ∑ p ∈ V20.survivors N, A99N06.debit N p ≤ 20 * H N / 10^107 := by
    have hf : ((V20.survivors N).filter fun p ↦ p ∈ Exceptions.removed N) ⊆
        Exceptions.removed N := fun _ hp ↦ (mem_filter.mp hp).2
    have hh := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hf)).trans (Exceptions.removed_card hn)
    unfold A99N06.debit
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    linarith only [hh]

  have h := sum_le_sum (s := V20.survivors N) fun p _ ↦ support_bound hn p
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,← net_eq hn] at h
  unfold total
  linarith only [hd,h]

theorem total_lower (hn : threshold ≤ N) (he : Even N) :
    0.00000711215 * H N < total N := by
  linarith only [total_bound hn,cut_lower hn he,net_lower hn he,P13.hpos (above hn)]

end

/- Transfer the pointwise maximum through the R99 score once. -/
open Finset Real Sift Charge55 Anchor57 GoldbachBelowTwo.Sieve
open A90N18 (Y marksAt wing)
open A92N06.Extra (more pairAt)
open A92N08 (liftUnits)
open Clip90 (saved)
open Tail90 (tailT)
open B90N08 (cross crossAt units)
open Union92 (extraAt liftAt liftSum crowded hit)
open BQ16 (countAt)
variable {N p : ℕ}
open Full96 (enlarged)
open A97N20 (refund11)
theorem multi_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    enlarged N p + (if p ∈ wing N Y then (1:ℝ) else 0) + both N p ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by

  unfold both
  rw [add_max]
  exact max_le (by simpa only [add_assoc] using A98N20.multi_row hn hp)
    (A99N06.multi_row hn hp)

theorem combined (hn : threshold ≤ N) :
    (A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12) +
      ((wing N Y).card:ℝ) + total N ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp ↦ multi_row hn hp
  unfold Anchor90.excess at h
  unfold saved total crowded
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',BM13.count] at h
  have heq : ∑ p ∈ V20.survivors N, pairAt N p = A90N08.pairs N + BQ16.cross N 0 11 := by
    rw [A90N08.pair_eq,BQ16.cross,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold pairAt more
    rw [sum_range_succ,Nat.cast_add,mul_add,← add_assoc]
    rfl
  have heq' : ∑ p ∈ V20.survivors N, enlarged N p =
      A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12 := by
    rw [← heq]
    unfold enlarged
    simp only [sum_add_distrib,← mul_sum]
    rfl
  rw [heq'] at h
  exact h
#print axioms combined

open A92N18 (scored)
open Reverse92 (score)
open Best93 (anchorCredit reserve credit)
open B90N16 (spare)
open B90N07 (cleanTwo)
open A95N16 (earned)
open A95N17 (higher unusedPrice)
open A94N09 (scale scale_ge)

open B95N09 (extra recovered)


def raised (N : ℕ) := (total N - cross N / 6) / 6
def increment (N : ℕ) := BQ16.cross N 0 12 / 6 + raised N +
  (0.000001419254165516881536 * scale N + refund11 N) / 6

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657999646470980 * H N + reserve N - liftSum N / 36 + earned N + extra N + increment N) +
      2 * H N / 10^107 < score N := by
  unfold increment raised score Best93.reserve Best92.reserve extra recovered A95N17.extra A95N20.gain
  have h := A97N20.anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh : 0 ≤ higher N := by unfold higher; positivity
  linarith only [h,combined hn,A96N20.switch_total hn he,
    hp,div_nonneg hp.le hl,hh]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470980 * H N + credit N - liftSum N / 36 + earned N + extra N + increment N < (D12 N:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,hs,A92N11.chen_cut hn Y,Clip90.split N Y]

open Score97 (credit_floor)
open A92N08 (bill)
def savedCredit (N : ℕ) := Full96.savedCredit N + (bill N - crowded N) / 6 +
  raised N + refund11 N / 6 - 0.00002704342470403193 * H N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ savedCredit N := by
  rw [savedCredit,raised,Full96.savedCredit,A96N15.remainder_eq]
  have hp := P13.hpos (above hn)
  have h11 : 0 ≤ refund11 N := A97N20.outside_nn _ _ _
  linarith only [A97N15.loss hn he,total_lower hn he,A95N17.extra_nn hn he,
    A95N20.gain_nn hn he,div_nonneg hp.le (log_natCast_nonneg N),A78N17.plus_nonneg N,hp,h11]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76685908400080314792 * H N + savedCredit N < (D12 N:ℝ) := by
  have h := signed hn he
  unfold increment at h
  unfold savedCredit Full96.savedCredit A96N15.remainder
  linarith only [h,credit_floor hn he,A97N16.earned_floor hn he,
    A97N06.cross_lower hn he,scale_ge hn,P13.hpos (above hn)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76685908400080314792 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (saved_nn hn he)) (chen hn he)



/-- Extra support after cancelling both credits in the R99 score. -/
def refund (N : ℕ) := total N - (Mix97.paid N + A98N20.gain N)

theorem refund_nn (N : ℕ) : 0 ≤ refund N := by
  unfold refund total Mix97.paid A98N20.gain
  rw [sub_nonneg,← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ le_max_left _ _

#print axioms lower001
#print axioms refund_nn
#print axioms net_lower
#print axioms total_lower
#print axioms chen
#print axioms saved_nn
#print axioms d12
end Article169.A100N06
