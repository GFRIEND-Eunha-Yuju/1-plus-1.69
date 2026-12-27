import Pair77

/-! Joint upper sieve for the four labelled triples. In the 222 corner
we evaluate the last thirty tiles using a kernel-checked rational table. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000
open scoped Classical
namespace Article169.A78N15
open Finset Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Fine66 BQ16
open private Article169.R70A16.cover Article169.R70A16.cells Article169.R70A16.Cover
  Article169.R70A16.value Article169.R70A16.inner Article169.R70A16.cost
  Article169.R70A16.align2 Article169.R70A16.compression Article169.R70A16.main_le
  Article169.R70A16.local_sieve Article169.R70A16.code Article169.R70A16.digit
  Article169.R70A16.loss Article169.R70A16.code_band Article169.R70A16.cube1_local
  Article169.R70A16.tri12_local Article169.R70A16.tri21_local from R70A16
open private Article169.Fine66.divisors from Fine66Bounds
variable {N : ℕ}
local notation "tiles" => Article169.R70A16.cells
local notation "errAt" => Article169.R70A16.loss
local notation "tag3" => Article169.R70A16.code

private def row22 (t : ℕ) : ℚ :=
  (([27376864059914449, 27479579787087651, 27583070004808152, 27687343515325193, 27792409254925952,
    27898276296499434, 28004953852159507, 28112451275928672, 28220778066484236, 28329943869968558,
    28439958482865152, 28550831854942440, 28662574092267023, 28775195460288395, 28888706386997094,
    29003117466158325, 29118439460623188, 29234683305719679, 29351860112725728, 29469981172426601,
    29589057958759061, 29709102132544781, 29830125545315568, 29952140243233040, 30075158471105504,
    30199192676504854, 30324255513986408, 30450359849414713, 30577518764398431, 30705745560837537,
    30835053765586164, 30965457135234550, 31096969661013641, 31229605573826068, 31363379349407293,
    31498305713620885, 31634399647892024, 31771676394783451, 31910151463718263, 32049840636854076,
    32190759975113264, 32332925824374138, 32476354821828105, 32621063902508031, 32767070305993214,
    32914391583296583, 33063045603939935, 33213050563223219, 33364424989694149, 33517187752824582,
    33671358070900425, 33826955519132003, 33984000037992155, 34142511941789533, 34302511927484925,
    34464021083758659, 34627060900337517, 34791653277589842, 34957820536397937, 35125585428317119,
    35294971146031252] : List ℕ).getD (t-166) 0 : ℚ) / 10^17

private theorem rows22 : ∀ t ∈ Icc 166 226, Article169.R70A16.inner (tiles 2) t ≤ row22 t := by
  decide +kernel

private theorem num22 : Article169.R70A16.value (tiles 2) (tiles 2) ≤ 0.00431233374363028 := by
  refine (Article169.R70A16.compression (by decide) Article169.R70A16.align2 rows22).trans ?_
  decide +kernel

private theorem cube2_local (hn : threshold ≤ N) (he : Even N) :
    cube N 2 ≤ 0.0092731990282185 * H N + errAt N (fun k ↦ k = 0) := by
  have hs := Article169.R70A16.cover hn (by decide : 2 < 3)
  have heq : cube N 2 = ∑ t ∈ (J12a.band N 2).powersetCard 3,
      V04.restricted N ordinary (fun _ => 1) (modulus t) := by
    simp only [cube,BQ16.countAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm (s := (J12a.band N 2).powersetCard 3)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_boole,Article169.Fine66.divisors hs.2.1,card_powersetCard]
  rw [heq]
  have sub : (J12a.band N 2).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs.2.1,hc⟩
  have hk : ∀ t ∈ (J12a.band N 2).powersetCard 3, tag3 N t = 0 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    rw [Article169.R70A16.code_band h,hc]
    decide
  refine (Article169.R70A16.local_sieve hn he sub (P := fun k ↦ k = 0) hk).trans (add_le_add ?_ le_rfl)
  refine (Article169.R70A16.main_le hn he hs (K := 0.00431233374363028/6) ?_).trans ?_
  · have h := (Rat.cast_le (K := ℝ)).mpr num22
    norm_num at h ⊢
    exact h
  · refine (mul_le_mul_of_nonneg_left (R66A10.scale hn he) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le


#print axioms cube2_local

/-- Each of the four error classes is priced once, at no more than m. -/
theorem priced_losses (N : ℕ) {a b c d m : ℝ} (hm : 0 ≤ m)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) :
    a * errAt N (fun k ↦ k = 3) + b * errAt N (fun k ↦ k = 2) +
    c * errAt N (fun k ↦ k = 1) + d * errAt N (fun k ↦ k = 0) ≤
      m * Next75A17.tripleErr N := by
  simp only [Article169.R70A16.loss,Next75A17.tripleErr,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  have h : 0 ≤ BG17.err N t := abs_nonneg _
  generalize tag3 N t = k
  by_cases hk : k ≤ 3
  · interval_cases k <;> norm_num <;>
      exact mul_le_mul_of_nonneg_right (by assumption) h
  · simp only [ite_eq_right (by omega : k ≠ 3),ite_eq_right (by omega : k ≠ 2),
      ite_eq_right (by omega : k ≠ 1),ite_eq_right (by omega : k ≠ 0),mul_zero,add_zero]
    exact mul_nonneg hm h

def third (N : ℕ) (a b c d : ℝ) :=
  a * cube N 1 + b * tri N 2 1 + c * tri N 1 2 + d * cube N 2

def rate (a b c d : ℝ) :=
  0.008836846216273*a + 0.026649175398349*b +
    0.027059116485093*c + 0.0092731990282185*d

theorem weighted_local (hn : threshold ≤ N) (he : Even N) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    third N a b c d ≤ rate a b c d * H N +
      max (max a b) (max c d) * Next75A17.tripleErr N := by
  have h := priced_losses N (m := max (max a b) (max c d))
    ((ha.trans (le_max_left _ _)).trans (le_max_left _ _))
    ((le_max_left a b).trans (le_max_left _ _)) ((le_max_right a b).trans (le_max_left _ _))
    ((le_max_left c d).trans (le_max_right _ _)) ((le_max_right c d).trans (le_max_right _ _))
  unfold third rate
  linarith only [h,mul_le_mul_of_nonneg_left (Article169.R70A16.cube1_local hn he) ha,
    mul_le_mul_of_nonneg_left (Article169.R70A16.tri21_local hn he) hb,
    mul_le_mul_of_nonneg_left (Article169.R70A16.tri12_local hn he) hc,
    mul_le_mul_of_nonneg_left (cube2_local hn he) hd]

theorem weighted (hn : threshold ≤ N) (he : Even N) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    third N a b c d ≤ rate a b c d * H N +
      max (max a b) (max c d) * (1.00000000000001 * totalErr N) := by
  refine (weighted_local hn he ha hb hc hd).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ ((ha.trans (le_max_left _ _)).trans (le_max_left _ _))))
  have h0 : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [h0,Next75A17.joint_error hn he,R70A12.marked_le N]

theorem triples_local (hn : threshold ≤ N) (he : Even N) :
    0.0115 * cube N 1 + 0.0415 * tri N 2 1 + 0.0715 * tri N 1 2 + 0.1015 * cube N 2 ≤
      0.00408352104056695025 * H N + 0.1015 * Next75A17.tripleErr N := by
  have h := weighted_local hn he (a:=0.0115) (b:=0.0415) (c:=0.0715) (d:=0.1015)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [third,rate] at h
  linarith only [h]

theorem triples (hn : threshold ≤ N) (he : Even N) :
    0.0115 * cube N 1 + 0.0415 * tri N 2 1 + 0.0715 * tri N 1 2 + 0.1015 * cube N 2 ≤
      0.00408352104056695025 * H N + 0.101500000000001015 * totalErr N := by
  have h0 : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [triples_local hn he,h0,Next75A17.joint_error hn he,R70A12.marked_le N]

#print axioms weighted
#print axioms triples


open private Article169.BQ16.keys Article169.BQ16.cross_eq Article169.BQ16.diag_eq
  Article169.BQ16.apart Article169.BQ16.inject Article169.BQ16.acts
  Article169.BQ16.early from Route60.Q16
open private Article169.A76N18.pairCost Article169.A76N18.base_nn
  Article169.A76N18.mass_nonneg from A76N18
open private Article169.BE07.cap_nonneg from Route56.E07
open private Article169.BG17.fits from Route57.G17
variable {i j : ℕ}

def pairBudget (N : ℕ) := ∑ t ∈ duo N, BG17.err N t
private def twoLoss (N k : ℕ) :=
  ∑ t ∈ duo N, if tag3 N t = k then BG17.err N t else 0

private theorem pair_sieve (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)}
    {k : ℕ} (hs : S ⊆ duo N) {c : ℝ}
    (hf : ∀ t ∈ S, Kernel53.factor true N ordinary (BE07.radius N t) ≤ c)
    (hk : ∀ t ∈ S, tag3 N t = k) :
    (∑ t ∈ S, Article169.BQ16.acts N t) ≤ BE11.base N * c *
      (∑ t ∈ S, 1 / ((modulus t).totient:ℝ)) + twoLoss N k := by
  have herr : (∑ t ∈ S, BG17.err N t) ≤ twoLoss N k := by
    unfold twoLoss
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun t ht ↦ mem_filter.mpr ⟨hs ht,hk t ht⟩)
      (fun _ _ _ ↦ abs_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl herr)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have h : Article169.BQ16.acts N t ≤
      Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N) + BG17.err N t := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (BE07.radius N t)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  refine h.trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf t ht) (Article169.A76N18.base_nn N he))
    (by positivity : 0 ≤ 1/((modulus t).totient:ℝ)))
  exact le_of_eq (by unfold Ideal53.price BE11.base; ring)

private theorem cross_upper (hn : threshold ≤ N) (he : Even N)
    (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    cross N i j ≤ (Article169.A76N18.pairCost i j:ℝ) * BE11.base N + twoLoss N (Article169.R70A16.digit i + Article169.R70A16.digit j) := by
  rw [Article169.BQ16.cross_eq hi hj hne N]
  have hc := Article169.BE07.cap_nonneg hi hj
  refine le_trans (pair_sieve (c := (BE07.cap i j:ℝ)) hn he ?_ ?_ ?_) (add_le_add ?_ le_rfl)
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h|h
    · rw [h]; exact Article169.BQ16.early hi hp
    · rw [mem_singleton.mp h]; exact Article169.BQ16.early hj hq
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact BE07.factor hn hi hj hp hq (Article169.BQ16.apart hne hp hq)
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    have hnq : p ∉ ({q} : Finset ℕ) := by simpa only [mem_singleton] using Article169.BQ16.apart hne hp hq
    change tag3 N {p,q} = _
    rw [Article169.R70A16.code,sum_insert hnq,sum_singleton,(mem_filter.mp hp).2,(mem_filter.mp hq).2]
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N),sum_product]
    have h1 : Z10.mass (J12a.band N i) ≤ (BL09.width i:ℝ) :=
      BL09.band_numeric hn (by omega)
    have h2 : Z10.mass (J12a.band N j) ≤ (BL09.width j:ℝ) :=
      BL09.band_numeric hn (by omega)
    have h := mul_le_mul h1 h2 (Article169.A76N18.mass_nonneg hn hj) ((Article169.A76N18.mass_nonneg hn hi).trans h1)
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ h)
      (mul_nonneg (Article169.A76N18.base_nn N he) hc)) (le_of_eq (by unfold Article169.A76N18.pairCost; push_cast; ring))
    rw [← BD11.cross N hne]
    refine le_of_eq (sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_)
    dsimp only
    rw [modulus,prod_pair (Article169.BQ16.apart hne hp hq)]

private theorem diag_upper (hn : threshold ≤ N) (he : Even N) (hi : i < 3) :
    diag N i ≤ (Article169.A76N18.pairCost i i:ℝ) / 2 * BE11.base N + twoLoss N (2 * Article169.R70A16.digit i) := by
  rw [Article169.BQ16.diag_eq N hi]
  have hc := Article169.BE07.cap_nonneg hi hi
  refine le_trans (pair_sieve (c := (BE07.cap i i:ℝ)) hn he ?_ ?_ ?_) (add_le_add ?_ le_rfl)
  · intro t ht
    obtain ⟨hs,hc'⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun p hp => Article169.BQ16.early hi (hs hp),hc'⟩
  · intro t ht
    obtain ⟨hs,hc'⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc'
    exact BE07.factor hn hi hi (hs (mem_insert_self _ _))
      (hs (mem_insert_of_mem (mem_singleton_self _))) hpq
  · intro t ht
    obtain ⟨h,hc'⟩ := mem_powersetCard.mp ht
    rw [Article169.R70A16.code_band h,hc']
  · have h1 : Z10.mass (J12a.band N i) ≤ (BL09.width i:ℝ) :=
      BL09.band_numeric hn (by omega)
    have h2 := (BD11.layers (J12a.band N i) (fun q hq =>
      (Prime55.facts hn (mem_filter.mp hq).1).1)).2
    have hh : Z10.layer (J12a.band N i) 2 ≤ (BL09.width i:ℝ)^2 / 2 := by
      have h3 : 0 ≤ ∑ p ∈ J12a.band N i, (1/((p:ℝ)-1))^2 :=
        sum_nonneg fun _ _ => sq_nonneg _
      linarith only [h2,h3,pow_le_pow_left₀ (Article169.A76N18.mass_nonneg hn hi) h1 2]
    exact (mul_le_mul_of_nonneg_left hh (mul_nonneg (Article169.A76N18.base_nn N he) hc)).trans_eq
      (by unfold Article169.A76N18.pairCost; push_cast; ring)


private theorem two_priced (N : ℕ) :
    0.0555 * twoLoss N 2 + 0.0405 * twoLoss N 1 + 0.0255 * twoLoss N 0 ≤
      0.0555 * pairBudget N := by
  simp only [twoLoss,pairBudget,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  have h : 0 ≤ BG17.err N t := abs_nonneg _
  generalize tag3 N t = k
  by_cases hk : k ≤ 2
  · interval_cases k <;> norm_num <;> linarith only [h]
  · simp only [ite_eq_right (by omega : k ≠ 2),ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 0),mul_zero,add_zero]
    exact mul_nonneg (by norm_num) h

local notation "pc" => Article169.A76N18.pairCost

theorem pairs_local (hn : threshold ≤ N) (he : Even N) :
    0.0555 * diag N 1 + 0.0405 * cross N 1 2 + 0.0255 * diag N 2 ≤
      0.020287206663338227 * H N + 0.0555 * pairBudget N := by
  have n : 12.902353 * (0.0555*pc 1 1 / 2 + 0.0405*pc 1 2 + 0.0255*pc 2 2 / 2) ≤
      (0.020287206663338227:ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr n
  push_cast at hc
  have h1 := diag_upper hn he (by decide : 1 < 3)
  have h2 := diag_upper hn he (by decide : 2 < 3)
  have h12 := cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide)
  norm_num [Article169.R70A16.digit] at h1 h2 h12
  linarith only [h1,h2,h12,two_priced N,
    mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he),
    (show BE11.base N ≤ 12.902353 * H N from Integrated56.product hn he),P13.hpos (above hn)]

theorem upper_local (hn : threshold ≤ N) (he : Even N) :
    Pair77.spent N ≤ 0.02437072770390517725 * H N + 0.0555 * pairBudget N +
      0.1015 * Next75A17.tripleErr N := by
  rw [Pair77.spent_eq]
  linarith only [pairs_local hn he,triples_local hn he]

#print axioms upper_local

/-- The upper sieve tail is shared by all early pairs, all early triples
and a disjoint family of anchor pairs. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N) {W : Finset (Finset ℕ)}
    (hs : ∀ t ∈ W, ∃ i, i < 16 ∧ t ∈ Anchor57.bag N i)
    (hd : Disjoint (duo N ∪ (early N).powersetCard 3) W) :
    pairBudget N + Next75A17.tripleErr N + (∑ t ∈ W, BG17.err N t) ≤
      1.00000000000001 * totalErr N := by
  have hw : Disjoint (duo N) ((early N).powersetCard 3) := by
    refine disjoint_left.mpr fun t hp ht ↦ ?_
    exact (by decide : (2:ℕ) ≠ 3) ((mem_powersetCard.mp hp).2.symm.trans
      (mem_powersetCard.mp ht).2)
  unfold pairBudget Next75A17.tripleErr
  rw [← sum_union hw,← sum_union hd,show (1.00000000000001:ℝ) = 1 + 1/10^14 by norm_num]
  refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num) ?_
  · intro t ht
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with ha|ha
      · exact BD08.fits_some hn ha
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn ha
      exact ⟨l,hl⟩
    obtain ⟨i,hi,ht'⟩ := hs t h
    exact ⟨[0,i],BM06.eligible hn hi ht'⟩
  · intro t ht
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with ha|ha
      · exact BE07.support hn ha
      exact BG17.support hn ha
    obtain ⟨i,hi,ht'⟩ := hs t h
    exact BM15.support hn hi ht'
  · intro t _
    refine (BL04.beta_small hn he le_rfl _).trans ?_
    have hp : (10:ℝ)^15 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp).trans (by norm_num)

theorem upper (hn : threshold ≤ N) (he : Even N) :
    Pair77.spent N ≤ 0.02437072770390517725 * H N + 0.101500000000001015 * totalErr N := by
  have h := joint_error (W := ∅) hn he (by simp) (by simp)
  rw [sum_empty] at h
  have h0 : 0 ≤ pairBudget N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [upper_local hn he,h,h0]

#print axioms joint_error
#print axioms upper


open Anchor57
open private Article169.A77N08.label Article169.A77N08.range_r from A77N08
open private Article169.B76N08.label from B76N08

/-- The two late strips have second exponent at least 0.1953125, hence
their moduli do not meet either early family. -/
theorem shared_strips (hn : threshold ≤ N) (he : Even N) {t : ℝ} (ht : A77N08.Valid t) :
    pairBudget N + Next75A17.tripleErr N + (B76N08.error N + A77N08.error N t) ≤
      1.00000000000001 * totalErr N := by
  let f := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  let S := B76N08.strip N ∪ A77N08.strip N t
  have hd : Disjoint (B76N08.strip N) (A77N08.strip N t) := by
    exact disjoint_left.mpr fun x hx hy ↦
      (mem_filter.mp hx).2.2.not_ge (mem_filter.mp hy).2.1
  have size_bounds (z) (hz : z ∈ S) :
      V04.size N z.1 < 0.105 ∧ 0.1953125 ≤ V04.size N z.2 := by
    rcases mem_union.mp hz with h|h
    · exact ⟨(Article169.A77N08.range_r (mem_product.mp (B76N08.strip_sub hn h)).1).2,(mem_filter.mp h).2.1⟩
    · exact ⟨(Article169.A77N08.range_r (mem_product.mp (A77N08.strip_sub hn ht h)).1).2,
        le_trans (by norm_num) (mem_filter.mp h).2.1⟩
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy eq
    have h₁ : x.1 ∈ f y := eq ▸ (show x.1 ∈ f x by simp [f])
    have h₂ : x.2 ∈ f y := eq ▸ (show x.2 ∈ f x by simp [f])
    refine Prod.ext ?_ ?_
    · rcases mem_insert.mp h₁ with h|h
      · exact h
      have ha := (size_bounds x hx).1
      rw [mem_singleton.mp h] at ha
      linarith only [ha,(size_bounds y hy).2]
    rcases mem_insert.mp h₂ with h|h
    · have ha := (size_bounds y hy).1
      rw [← h] at ha
      linarith only [ha,(size_bounds x hx).2]
    exact mem_singleton.mp h
  have hb : ∀ d ∈ S.image f, ∃ i, i < 16 ∧ d ∈ bag N i := by
    intro d h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have h' : ∃ i, i < 16 ∧ x ∈ pairs N i :=
      (mem_union.mp hx).elim (Article169.B76N08.label hn) (Article169.A77N08.label hn ht)
    obtain ⟨i,hi,hp⟩ := h'
    exact ⟨i,hi,mem_image.mpr ⟨x,hp,rfl⟩⟩
  have hw : Disjoint (duo N ∪ (early N).powersetCard 3) (S.image f) := by
    refine disjoint_left.mpr fun d hd' hx ↦ ?_
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have hsub : f z ⊆ early N := by
      rcases mem_union.mp hd' with h|h <;> exact (mem_powersetCard.mp h).1
    have hq := hsub (show z.2 ∈ f z by simp [f])
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have hq0 : 0 < (z.2:ℝ) := by exact_mod_cast (BD05.early_prime N z.2 hq).pos
    have hh := Real.log_lt_log hq0 (BD06.label hn hq)
    rw [Real.log_rpow (zero_lt_one.trans hN)] at hh
    have hx' : V04.size N z.2 < 0.1345 := (div_lt_iff₀ (Real.log_pos hN)).mpr hh
    linarith only [hx',(size_bounds z hz).2]
  have hh := joint_error hn he hb hw
  rw [sum_image hi] at hh
  unfold S at hh
  rw [sum_union hd] at hh
  exact hh

theorem pairBudget_nn (N : ℕ) : 0 ≤ pairBudget N := sum_nonneg fun _ _ ↦ abs_nonneg _
theorem tripleBudget_nn (N : ℕ) : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The maximum tariff over both early families is already smaller than
the strip tariff. Keep the excess as a nonnegative explicit refund. -/
def refund (N : ℕ) :=
  0.432 * pairBudget N + 0.173 * Next75A17.tripleErr N + 0.021 * B76N08.error N

theorem refund_nn (N : ℕ) : 0 ≤ refund N := by
  have h : 0 ≤ B76N08.error N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold refund
  linarith only [h,pairBudget_nn N,tripleBudget_nn N]

theorem middle_spent (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N + (500/89) * Pair77.spent N + refund N ≤
      A77N08.remaining N 0.222 +
        (0.0805547098 + (500/89) * 0.02437072770390517725) * H N +
        (1.00000000000001 * A77N08.jointFee 0.222) * totalErr N := by
  have ht : A77N08.Valid 0.222 := by norm_num [A77N08.Valid]
  have hp : 0 ≤ B76N08.error N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx := A77N08.joint_local hn he ht
  have hc := mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.1 (P13.hpos (above hn)).le
  rw [A77N08.split_middle hn ht,add_assoc (A77N08.base N 0.222),A77N08.ordered_eq]
  change A77N08.remaining N 0.222 + (A77N08.amount N 0.222 false +
    A77N08.amount N 0.222 true) + _ + _ + _ ≤ _
  unfold refund A77N08.jointFee
  unfold A77N08.jointFee at hx
  linarith only [shared_strips hn he ht,upper_local hn he,hp,pairBudget_nn N,
    tripleBudget_nn N,hx,hc]

theorem strip_spent (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + (500/89) * Pair77.spent N + refund N ≤ Pair77.rest N +
      (0.543516751077458 + (500/89) * 0.02437072770390517725) * H N +
      1.833922261485708 * totalErr N := by
  have hl := A77N03.reduce hn he
  have hf := A77N03.reduce_full hn he
  have h := middle_spent hn he
  unfold A77N08.jointFee at h
  unfold A77N03.error at hl hf
  unfold Pair77.rest
  rcases max_choice (0:ℝ) (A77N03.Left.base N - 0.076584186333421 * H N) with hx|hx <;>
    rw [hx] <;> linarith only [hl,hf,h,Band55.total_nonneg N]

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.275821791046553049 * H N + 5.963748024437799 * (H N / Real.log N) -
      42.326922261485708 * totalErr N - Pair77.cost N - (OffDiagonal.count N:ℝ) + refund N <
        (D b170 N:ℝ) := by
  have h := Surplus77.count hn he
  unfold Surplus77.cost at h
  unfold Pair77.cost
  linarith only [h,strip_spent hn he,Pair77.separate hn,P13.hpos (above hn)]

open Filter
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.022383382361183739 * H N + 5.963748024437799 * (H N / Real.log N) -
      Pair77.cost N + A77N09.gain N + refund N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms shared_strips
#print axioms refund_nn
#print axioms middle_spent
#print axioms count
#print axioms eventual

/- Retain the upper-triple error allowance in Surplus77. On the lower
side the net 000 coefficient is two, so the entire 00i family can be
paid out of the same lower sieve budget as 000. -/
open private Article169.A77N16.shared Article169.A77N16.loss Article169.A77N16.raw
  Article169.A77N16.exact0 Article169.A77N16.shared_nn Article169.A77N16.separated
  Article169.A77N16.separate0 Article169.A77N16.join Article169.A77N16.Good
  Article169.A77N16.good3 Article169.A77N16.early_good from A77N16
open private Article169.A76N13.family Article169.A76N13.valid from A76N13
open private Article169.Dual69.early from Dual69
open private Article169.R71A12.family Article169.R71A12.subset from R71A12
open private Article169.BQ14.apart from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.A77N04.joint Article169.A77N04.tail_nn
  Article169.A77N04.early_pairs from A77N04
open private Article169.A77N17.root_lower from A77N17
open private Article169.Next75A17.price00 Article169.Next75A17.fee from Next75A17

theorem lower_error (hn : threshold ≤ N) (he : Even N) :
    Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N) ≤ 1.00000000000001 * totalErr N := by
  have hd (i : ℕ) (hi : 3 ≤ i) : Disjoint (Article169.R71A12.family N)
      (Article169.A76N13.family N i) := by
    refine Article169.A77N16.separated (Article169.BQ14.apart N).symm ?_
    refine disjoint_left.mpr fun q h g => ?_
    have hx := (mem_filter.mp (mem_sdiff.mp h).1).2
    have hy := (mem_filter.mp g).2
    omega
  have hh (i j : ℕ) (hi : i ≠ 0) (h : i ≠ j) : Disjoint (Article169.A76N13.family N i)
      (Article169.A76N13.family N j) :=
    Article169.A77N16.separated (Article169.BQ13.bands_disjoint hi) (Article169.BQ13.bands_disjoint h)
  have hz (i : ℕ) (hi : i ≠ 0) : Disjoint (Article169.A76N13.family N i) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ13.bands_disjoint hi)
  have hz' : Disjoint (Article169.R71A12.family N) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ14.apart N).symm
  have d4 := disjoint_union_left.mpr ⟨hd 4 (by decide),hh 3 4 (by decide) (by decide)⟩
  have d5 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 5 (by decide),hh 3 5 (by decide) (by decide)⟩,hh 4 5 (by decide) (by decide)⟩
  have d0 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hz',hz 3 (by decide)⟩,hz 4 (by decide)⟩,hz 5 (by decide)⟩
  have h4 : Article169.A77N16.Good N (Article169.A76N13.family N 4) := Article169.A76N13.valid hn (Or.inl rfl)
  have h5 : Article169.A77N16.Good N (Article169.A76N13.family N 5) := Article169.A76N13.valid hn (Or.inr rfl)
  have h0 : Article169.A77N16.Good N (Triple67.window N) := Article169.A77N16.early_good hn (fun _ h => Article169.Dual69.early h)
  have h := Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.early_good hn (Article169.R71A12.subset N)) (Article169.A77N16.good3 hn)) h4) h5) h0
  unfold Article169.A77N16.shared Article169.A77N16.loss
  rw [← sum_union (hd 3 (by decide)),← sum_union d4,← sum_union d5,← sum_union d0,
    show (1.00000000000001:ℝ) = 1 + 0.00000000000001 by norm_num]
  refine BM17.mixed_abs_sum (D := BE07.radius N) hn h.1 h.2 false (by norm_num) ?_
  intro t _
  have hv := (T10.density_le hn he (le_refl ordinary)).trans
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
      (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
  exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
    ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))

theorem surplus (hn : threshold ≤ N) (he : Even N) :
    0.94944715412304086 * (H N + 0.999999999999 * (H N / Real.log N)) -
      1.42 * totalErr N - 0.178 * Base58.triples N + 0.178 * Next75A17.tripleErr N ≤ Unified77.total N := by
  rw [Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) :=
    Article169.Next75A17.price00 hn he
  have h1 := A76N18.label1 hn he
  have h2 := A76N18.label2 hn he
  have ha := B76N04.anchors hn he
  have hg := B76N04.gap_base hn he
  unfold BE11.base at ha hg h1 h2
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,h1,h2,ha,hg,ht,hm,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    Article169.A77N04.joint hn he,Article169.A77N04.tail_nn N,A77N04.gain_rows hn he,
    A77N04.marked hn he,Article169.A77N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he]


theorem shared_count (hn : threshold ≤ N) (he : Even N) :
    5.275821791046553049 * H N + 5.963748024437799 * (H N / Real.log N) -
      36.483978513917539 * totalErr N - Pair77.cost N - (OffDiagonal.count N:ℝ) +
      refund N + Next75A17.tripleErr N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht := Band55.total_nonneg N
  have h : 5.956252742707748 * H N + 5.963748024437799 * (H N / Real.log N) -
      34.650056252431831 * totalErr N - Surplus77.cost N - (OffDiagonal.count N:ℝ) +
      Next75A17.tripleErr N < (D b170 N:ℝ) := by
    unfold Surplus77.cost
    linarith only [surplus hn he,Unified77.book hn,Article169.A77N16.raw hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,Article169.A77N16.shared_nn N,ht,hp,
      div_nonneg hp.le (Real.log_natCast_nonneg N)]
  unfold Surplus77.cost at h
  unfold Pair77.cost
  linarith only [h,strip_spent hn he,Pair77.separate hn,hp]

#print axioms lower_error
#print axioms surplus
#print axioms shared_count

/-- Reusable estimate for arbitrary nonnegative weights, in the same order
as Pair77.units. The two error terms can be combined with later strips. -/
def pairRate (x y z : ℝ) :=
  x * ((pc 1 1:ℝ)/2) + y * (pc 1 2:ℝ) + z * ((pc 2 2:ℝ)/2)

theorem seven_local (hn : threshold ≤ N) (he : Even N) {x y z a b c d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    x * diag N 1 + y * cross N 1 2 + z * diag N 2 + third N a b c d ≤
      pairRate x y z * BE11.base N + rate a b c d * H N +
      max (max x y) z * pairBudget N + max (max a b) (max c d) * Next75A17.tripleErr N := by
  have hp : x * twoLoss N 2 + y * twoLoss N 1 + z * twoLoss N 0 ≤
      max (max x y) z * pairBudget N := by
    simp only [twoLoss,pairBudget,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ ?_
    have h : 0 ≤ BG17.err N t := abs_nonneg _
    generalize tag3 N t = k
    by_cases hk : k ≤ 2
    · have h1 := (le_max_left x y).trans (le_max_left _ z)
      have h2 := (le_max_right x y).trans (le_max_left _ z)
      have h3 := le_max_right (max x y) z
      interval_cases k <;> norm_num <;> exact mul_le_mul_of_nonneg_right (by assumption) h
    · simp only [ite_eq_right (by omega : k ≠ 2),ite_eq_right (by omega : k ≠ 1),
        ite_eq_right (by omega : k ≠ 0),mul_zero,add_zero]
      exact mul_nonneg (hz.trans (le_max_right _ _)) h
  have h1 := diag_upper hn he (by decide : 1 < 3)
  have h2 := diag_upper hn he (by decide : 2 < 3)
  have h12 := cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide)
  norm_num [Article169.R70A16.digit] at h1 h2 h12
  unfold pairRate
  linarith only [weighted_local hn he ha hb hc hd,hp,mul_le_mul_of_nonneg_left h1 hx,
    mul_le_mul_of_nonneg_left h12 hy,mul_le_mul_of_nonneg_left h2 hz]

theorem seven (hn : threshold ≤ N) (he : Even N) {x y z a b c d : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    x * diag N 1 + y * cross N 1 2 + z * diag N 2 + third N a b c d ≤
      (12.902353 * pairRate x y z + rate a b c d) * H N +
      max (max (max x y) z) (max (max a b) (max c d)) * (1.00000000000001 * totalErr N) := by
  let p := max (max x y) z
  let q := max (max a b) (max c d)
  have hn1 : 0 ≤ max p q := (hz.trans (le_max_right _ _)).trans (le_max_left _ _)
  have hr : 0 ≤ pairRate x y z := by
    have h1 : (0:ℝ) ≤ (pc 1 1:ℝ) := by exact_mod_cast (show 0 ≤ pc 1 1 by decide +kernel)
    have h2 : (0:ℝ) ≤ (pc 2 2:ℝ) := by exact_mod_cast (show 0 ≤ pc 2 2 by decide +kernel)
    have h3 : (0:ℝ) ≤ (pc 1 2:ℝ) := by exact_mod_cast (show 0 ≤ pc 1 2 by decide +kernel)
    unfold pairRate
    positivity
  have he1 := joint_error (W := ∅) hn he (by simp) (by simp)
  rw [sum_empty,add_zero] at he1
  have he2 := mul_le_mul_of_nonneg_left he1 hn1
  have hp := mul_le_mul_of_nonneg_right (le_max_left p q) (pairBudget_nn N)
  have hq := mul_le_mul_of_nonneg_right (le_max_right p q) (tripleBudget_nn N)
  dsimp only [p,q] at he2 hp hq
  have hbase : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  linarith only [seven_local hn he hx hy hz ha hb hc hd,he2,hp,hq,
    mul_le_mul_of_nonneg_left hbase hr]

theorem shared_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.022383382361183739 * H N + 5.963748024437799 * (H N / Real.log N) -
      Pair77.cost N + A77N09.gain N + refund N + Next75A17.tripleErr N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [shared_count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms seven_local
#print axioms seven
#print axioms shared_eventual
end Article169.A78N15

