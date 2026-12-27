import Close80
import A80N07
import A78N02
import Next75A19

/-! An unanchored side times a medium prime.  The pair modulus is
sifted directly at .105, so no lower estimate for an anchor triple
or subtraction of the existing anchor rebate is needed. -/
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000
open scoped Classical
namespace Article169.A81N07
open Finset Real Sift Base57 BQ16 Charge55 GoldbachBelowTwo.Sieve
open V04 (size)
open A80N07 (mark tariff poly multi netCredit relief)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.Next75A19.strip Article169.Next75A19.mass
  Article169.Next75A19.strip_mass from Next75A19
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.BE11.shifted_ratio from Route56.E11
open private Article169.R66A01.constant_lower from R66A01
open private Article169.Clip76.counts from Clip76
attribute [local irreducible] Mertens52.eps
variable {N p q r : ℕ} {x : ℕ × ℕ}
local notation "strip" => Article169.Next75A19.strip

/- Localized two-sign variant of A76N02.Triangle.shared_error_at. -/
/- Charge the error only to the modulus interval containing its largest
prime divisor. Extending a mark by a sifted divisor cannot change it. -/
private def large (N m : ℕ) (a : ℝ) := ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ a ≤ size N q
private def upper (N : ℕ) (a : ℝ) := (Wider51.slice N).filter fun m => large N m a
private def high (N : ℕ) (a : ℝ) := ∑ m ∈ upper N a, |Ux17.E N m|
def localErr (N : ℕ) (a b : ℝ) := high N a - high N b

private theorem nested (N : ℕ) {a b : ℝ} (h : a ≤ b) : upper N b ⊆ upper N a := by
  intro m hm
  obtain ⟨hs,q,hp,hd,hl⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hs,q,hp,hd,h.trans hl⟩

theorem localErr_nn (N : ℕ) {a b : ℝ} (h : a ≤ b) : 0 ≤ localErr N a b :=
  sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (nested N h) fun _ _ _ => abs_nonneg _)

theorem localErr_le (N : ℕ) (a b : ℝ) : localErr N a b ≤ totalErr N :=
  (sub_le_self _ (sum_nonneg fun _ _ => abs_nonneg _ : 0 ≤ high N b)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _)

private theorem extend {m r : ℕ} {a b c : ℝ} (hab : a ≤ b) (hc : c ≤ a)
    (h : large N m a ∧ ¬ large N m b) (hr : r ∣ modulus (small N c)) :
    large N (m*r) a ∧ ¬ large N (m*r) b := by
  obtain ⟨⟨q,hq,hd,hl⟩,hn⟩ := h
  refine ⟨⟨q,hq,dvd_mul_of_dvd_left hd _,hl⟩,?_⟩
  rintro ⟨t,ht,hd',hl'⟩
  rcases ht.dvd_mul.mp hd' with hx|hx
  · exact hn ⟨t,ht,hx,hl'⟩
  have hp : 0 < modulus (small N c) := prod_pos fun _ h => (is_prime _ _ _ h).pos
  have he := Nat.mem_primeFactors.mpr ⟨ht,dvd_trans hx hr,hp.ne'⟩
  rw [show (modulus (small N c)).primeFactors = small N c from Nat.primeFactors_prod (is_prime N c)] at he
  exact (mem_filter.mp he).2.1.not_ge ((hc.trans hab).trans hl')

open Kernel53 in
private theorem error_at (hn : threshold ≤ N) (up : Bool) {a b : ℝ} (hab : a ≤ b) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (S : Finset ℕ) (L : ℕ → ℝ)
    (hca : c ≤ a) (hkey : ∀ m ∈ S, large N m a ∧ ¬ large N m b)
    (hβ : ∀ d ∈ S, |T04.beta up N c (L d)| ≤ B)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d c)
    (hs : ∀ d ∈ S, (d:ℝ) * level N c (L d) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ d ∈ S, |test up N d c (L d) (realAP N) -
      Ideal53.price up N d c (L d) (T09.X N)|) ≤ (1+B) * localErr N a b := by
  rw [localErr,high,high,← sum_sdiff_eq_sub (nested N hab)]
  let P := (modulus (small N c)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff up N c (L x.1) x.2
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
  have hsub : R.image F ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hdn,_⟩ := hf d ht
    have hpc : (modulus (small N c)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D := L d) hn hc up hq).2 hw
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (Ux17.width_le hn (hs d ht))
  have sub : R.image F ⊆ upper N a \ upper N b := by
    intro m hm
    have hs0 := hsub hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    have he : large N (F (d,q)) a ∧ ¬ large N (F (d,q)) b := by
      change large N (Nat.lcm d q) a ∧ ¬ large N (Nat.lcm d q) b
      rw [(cop hd hq).lcm_eq_mul]
      exact extend hab hca (hkey d hd) (Nat.mem_divisors.mp hq).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs0,he.1⟩,fun hh => he.2 (mem_filter.mp hh).2⟩
  have ht : (∑ d ∈ S, |test up N d c (L d) (realAP N) -
      Ux17.center up N d c (L d)|) ≤ (∑ m ∈ upper N a \ upper N b, |Ux17.E N m|) := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x * Ux17.E N (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        rw [Ux17.test_eq (hf d hd).2.2]
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := L x.1) hn hc up
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ Wider51.slice N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hl : 1 ≤ level N c (L d) :=
      (one_le_rpow hN hc.le).trans (le_max_left _ _)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hf d hd).1,Nat.le_floor
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
        ((hs d hd).trans (rpow_le_rpow_of_exponent_le hN (by norm_num))))⟩,(hf d hd).2.1⟩
  have hj : (∑ d ∈ S, |Ux17.E N d|) ≤ (∑ m ∈ upper N a \ upper N b, |Ux17.E N m|) :=
    sum_le_sum_of_subset_of_nonneg (fun m hm => mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hs' hm,(hkey m hm).1⟩,fun hh => (hkey m hm).2 (mem_filter.mp hh).2⟩) fun _ _ _ => abs_nonneg _
  refine le_trans ?_ ((add_le_add ht (mul_le_mul_of_nonneg_left hj
    hB)).trans (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  refine (abs_sub_le _ (Ux17.center up N d c (L d)) _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hβ d hd) (abs_nonneg _)

def left (N : ℕ) := strip N 0.105 0.1345
def right (N : ℕ) := strip N 0.1345 0.16675
def box (N : ℕ) := left N ×ˢ right N
def d (x : ℕ × ℕ) := x.1*x.2
def stage (N : ℕ) := (V20.survivors N).filter fun p => countAt N p 0 = 0
def u (N p : ℕ) := countAt N p 3 + countAt N p 4 + countAt N p 5
def hits (N p : ℕ) : ℝ := (Base60.b N p : ℝ) * u N p
def actual (N : ℕ) := ∑ p ∈ stage N, hits N p

private theorem facts {a b : ℝ} (hn : threshold ≤ N) (hq : q ∈ strip N a b) :
    q.Prime ∧ q.Coprime N ∧ a ≤ size N q ∧ size N q < b := by
  obtain ⟨hq,hd⟩ := mem_filter.mp hq
  obtain ⟨hs,ht⟩ := mem_sdiff.mp hq
  obtain ⟨hk,pr⟩ := mem_filter.mp hs
  exact ⟨pr,pr.coprime_iff_not_dvd.mpr hd,le_of_not_gt fun h =>
    ht (mem_filter.mpr ⟨mem_range.mpr ((Article169.BP11.cut_iff hn pr).mpr h),pr⟩),
    (Article169.BP11.cut_iff hn pr).mp (mem_range.mp hk)⟩

private theorem inj (hn : threshold ≤ N) : Set.InjOn d ↑(box N) := by
  intro x hx y hy eq
  obtain ⟨hr,hs⟩ := mem_product.mp (show x ∈ box N from hx)
  obtain ⟨hr',hs'⟩ := mem_product.mp (show y ∈ box N from hy)
  obtain ⟨pr,_,_,ur⟩ := facts hn hr
  obtain ⟨pr',_,_,_⟩ := facts hn hr'
  obtain ⟨ps',_,ls',_⟩ := facts hn hs'
  change x.1*x.2 = y.1*y.2 at eq
  have hne : x.1 ≠ y.2 := fun h => by rw [h] at ur; linarith only [ur,ls']
  have hd : x.1 ∣ y.1 := ((Nat.coprime_primes pr ps').mpr hne).dvd_of_dvd_mul_right
    (show x.1 ∣ y.1*y.2 by rw [← eq]; exact dvd_mul_right _ _)
  have he := ((Nat.dvd_prime pr').mp hd).resolve_left pr.ne_one
  rw [← he] at eq
  exact Prod.ext he (Nat.mul_left_cancel pr.pos eq)

private theorem region (hn : threshold ≤ N) (hx : x ∈ box N) :
    0 < d x ∧ (d x).Coprime N ∧ Ideal53.separated N (d x) 0.105 ∧
    size N (d x) = size N x.1 + size N x.2 ∧
    0.2395 ≤ size N (d x) ∧ size N (d x) ≤ 0.30125 := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨pr,cr,lr,ur⟩ := facts hn hr
  obtain ⟨ps,cs,ls,us⟩ := facts hn hs
  have he : size N (d x) = size N x.1 + size N x.2 := by
    rw [size,d,Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast ps.ne_zero),add_div]
    rfl
  exact ⟨Nat.mul_pos pr.pos ps.pos,cr.mul_left cs,fun t ht =>
    (V04.coprime_small pr lr t ht).mul_left
      (V04.coprime_small ps (show 0.105 ≤ size N x.2 by linarith only [ls]) t ht),
    he,by linarith only [he,lr,ls],by linarith only [he,ur,us]⟩

private def rad (N m : ℕ) := (N:ℝ)^(0.499899-size N m)
private def main (N : ℕ) (x : ℕ × ℕ) :=
  Ideal53.price false N (d x) 0.105 (rad N (d x)) (T09.X N)
private def delta (N m : ℕ) := |Kernel53.test false N m 0.105 (rad N m) (Kernel53.realAP N) -
    Ideal53.price false N m 0.105 (rad N m) (T09.X N)|

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, delta N (d x)) ≤ 1.000000000001 * localErr N 0.1345 0.185 := by
  rw [← sum_image (inj hn), show (1.000000000001:ℝ) = 1 + 0.000000000001 by norm_num]
  refine error_at hn false (by norm_num : (0.1345:ℝ) ≤ 0.185) (by norm_num : (0:ℝ) < 0.105) (by norm_num) _ (rad N) (by norm_num) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    obtain ⟨pr,_,_,hr⟩ := facts hn h₁
    obtain ⟨pq,_,hq,hu⟩ := facts hn h₂
    refine ⟨⟨x.2,pq,dvd_mul_left _ _,hq⟩,?_⟩
    rintro ⟨v,hv,hd,hf⟩
    rcases hv.dvd_mul.mp hd with h|h
    · have he := ((Nat.dvd_prime pr).mp h).resolve_left hv.ne_one
      rw [he] at hf
      linarith only [hr,hf]
    have he := ((Nat.dvd_prime pq).mp h).resolve_left hv.ne_one
    rw [he] at hf
    linarith only [hu,hf]
  · intro m _
    refine (Ux04.beta_small hn he (by norm_num [ordinary] : ordinary ≤ 0.105) _).trans ?_
    have hpow : (10:ℝ)^15 ≤ 10^10000 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hc,hs,_⟩ := region hn hx
    exact ⟨hp,hc,hs⟩
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  obtain ⟨hp,_,_,_,_,hu⟩ := region hn hx
  have hq : (N:ℝ)^size N (d x) = d x := by
    rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
      exp_log (by exact_mod_cast hp)]
  rw [Kernel53.level,Core53.z,rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show 0.105 ≤ 0.499899 - size N (d x) by linarith only [hu]))]
  calc
    _ = (N:ℝ)^size N (d x) * (N:ℝ)^(0.499899 - size N (d x)) := by rw [hq]
    _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]

private theorem stage_eq (N : ℕ) : stage N = A78N02.stage N := by
  ext p
  simp only [stage,A78N02.stage,mem_filter,V20.survivors]
  rw [show (0.105:ℝ) = 21 / 200 by norm_num]
  constructor
  · rintro ⟨⟨hp,hr⟩,hz⟩
    have h : (V20.low N (N-p)).count 0 = 0 :=
      (BN01.band_card (mem_filter.mpr ⟨hp,hr⟩ : p ∈ V20.survivors N) (by decide : 0 < 16)).symm.trans hz
    have hh : 0 ∉ Tables.marks N (N-p) := by simpa [V20.low,List.count_eq_zero] using h
    exact ⟨hp,(root_iff hp _).mp ((Q01.roughNext_iff N (N-p)).mpr ⟨hr,hh⟩)⟩
  rintro ⟨hp,h⟩
  obtain ⟨hr,hh⟩ := (Q01.roughNext_iff N (N-p)).mp ((root_iff hp _).mpr h)
  refine ⟨⟨hp,hr⟩,(BN01.band_card (mem_filter.mpr ⟨hp,hr⟩ : p ∈ V20.survivors N)
    (by decide : 0 < 16)).trans ?_⟩
  simp [V20.low,List.count_eq_zero,hh]

#print axioms discrepancy

private def cnt (N p : ℕ) (a b : ℝ) := ((strip N a b).filter fun q => q ∣ N-p).card

private theorem cut (hn : threshold ≤ N) (p : ℕ) {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) :
    cnt N p a c = cnt N p a b + cnt N p b c := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  have eq : strip N a c = strip N a b ∪ strip N b c := by
    ext q
    have h1 : q ∈ primes (Cut.z N a) → q ∈ primes (Cut.z N b) := fun h => hpr (hz ha) h
    have h2 : q ∈ primes (Cut.z N b) → q ∈ primes (Cut.z N c) := fun h => hpr (hz hb) h
    simp only [Article169.Next75A19.strip,mem_filter,mem_union,mem_sdiff]
    constructor
    · rintro ⟨⟨h,h'⟩,hd⟩
      by_cases hb : q ∈ primes (Cut.z N b)
      · exact Or.inl ⟨⟨hb,h'⟩,hd⟩
      exact Or.inr ⟨⟨h,hb⟩,hd⟩
    rintro (⟨⟨h,h'⟩,hd⟩|⟨⟨h,h'⟩,hd⟩)
    · exact ⟨⟨h2 h,h'⟩,hd⟩
    exact ⟨⟨h,fun ha => h' (h1 ha)⟩,hd⟩
  unfold cnt
  rw [eq,filter_union,card_union_of_disjoint]
  refine disjoint_filter_filter (disjoint_left.mpr ?_)
  intro q h₁ h₂
  exact (mem_sdiff.mp (mem_filter.mp h₂).1).2 (mem_sdiff.mp (mem_filter.mp h₁).1).1

private theorem bin (hn : threshold ≤ N) (p : ℕ) {a b : ℝ} {i : ℕ}
    (hi : i < 16) (ha : Range52.edge i = a) (hb : Range52.edge (i+1) = b) :
    cnt N p a b = countAt N p i := by
  rw [countAt,BD11.band_eq hn hi,ha,hb]
  rfl

private theorem side_cnt (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    cnt N p 0.105 0.1345 = Base60.b N p := by
  rw [cut hn p (b:=0.1195) (by norm_num) (by norm_num),Article169.BQ16.side_eq hp]
  exact congrArg₂ Nat.add (bin hn p (by decide : 1 < 16) (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num [Range52.edge,Tables.edges,List.getD]))
    (bin hn p (by decide : 2 < 16) (by norm_num [Range52.edge,Tables.edges,List.getD])
      (by norm_num [Range52.edge,Tables.edges,List.getD]))

private theorem mid_cnt (hn : threshold ≤ N) (p : ℕ) :
    cnt N p 0.1345 0.16675 = u N p := by
  rw [cut hn p (b:=0.15175) (by norm_num) (by norm_num),
    cut hn p (b:=0.14275) (by norm_num) (by norm_num)]
  unfold u
  refine congrArg₂ Nat.add (congrArg₂ Nat.add (bin hn p (by decide : 3 < 16) ?_ ?_)
    (bin hn p (by decide : 4 < 16) ?_ ?_)) (bin hn p (by decide : 5 < 16) ?_ ?_) <;>
    norm_num [Range52.edge,Tables.edges,List.getD]

theorem transpose (hn : threshold ≤ N) :
    actual N = ∑ x ∈ box N, V04.restricted N 0.105 (fun _ => 1) (d x) := by
  have h (m : ℕ) : V04.restricted N 0.105 (fun _ => 1) m =
      ∑ p ∈ stage N, if m ∣ N-p then (1:ℝ) else 0 := by
    rw [← V04.sift_mark,expand _ _ _ (is_prime _ _),stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  simp only [h]
  rw [sum_comm,actual]
  refine sum_congr rfl fun p hp => ?_
  have eq : ((box N).filter fun x => d x ∣ N-p) =
      ((left N).filter fun q => q ∣ N-p) ×ˢ ((right N).filter fun q => q ∣ N-p) := by
    refine Finset.ext fun x => ?_
    constructor
    · intro hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hr,dvd_trans (dvd_mul_right _ _) hm⟩,
        mem_filter.mpr ⟨hq,dvd_trans (dvd_mul_left _ _) hm⟩⟩
    intro hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hr,hd⟩ := mem_filter.mp ha
    obtain ⟨hq,he⟩ := mem_filter.mp hb
    have hne : x.1 ≠ x.2 := by
      intro h
      have hr' := (facts hn hr).2.2.2
      rw [h] at hr'
      exact hr'.not_ge (facts hn hq).2.2.1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,
      ((Nat.coprime_primes (facts hn hr).1 (facts hn hq).1).mpr hne).mul_dvd_of_dvd_of_dvd hd he⟩
  rw [sum_boole,eq,card_product,Nat.cast_mul,hits,← side_cnt hn (mem_filter.mp hp).1,← mid_cnt hn]
  rfl

theorem transfer (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, main N x) ≤ actual N + 1.000000000001 * localErr N 0.1345 0.185 := by
  rw [transpose hn]
  refine le_trans ?_ (add_le_add le_rfl (discrepancy hn he))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (d x) (rad N (d x))).1
  have ht := neg_le_abs (Kernel53.test false N (d x) 0.105 (rad N (d x)) (Kernel53.realAP N) - main N x)
  change main N x ≤ _ + |Kernel53.test false N (d x) 0.105 (rad N (d x)) (Kernel53.realAP N) - main N x|
  linarith only [ht,h]

#print axioms transpose
#print axioms transfer

/- Integrate a lower line on the full rectangle.  This version of
A80N18.moment and line uses both variable endpoints and s ≤ 2.48. -/
open private Article169.A77N01.log_down from A77N01
private theorem moment (hn : threshold ≤ N) {a b : ℝ} (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ q ∈ strip N a b, (log q / log N) / ((q:ℝ)-1)) ≤ b-a + 1/10^12 := by
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : a * log N ≤ log l + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have sub : strip N a b ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ strip N a b, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private theorem line {v : ℝ} (hv : v ≤ 2.48) :
    1.158 * (v-2) ≤ buchstabf cBuchstab v := by
  by_cases h : 2 ≤ v
  · have hv0 : 0 < v := by linarith only [h]
    have ha : 0 ≤ (v-2)/v := div_nonneg (sub_nonneg.mpr h) hv0.le
    have hb : (v-2)/v < 1 := (div_lt_one hv0).mpr (by linarith)
    have hl := sum_range_le_log_div ha hb 1
    rw [show (1+(v-2)/v)/(1-(v-2)/v) = v-1 by
      rw [div_eq_iff (by linarith only [hb] : 1-(v-2)/v ≠ 0)]
      field_simp; ring] at hl
    norm_num [sum_range_succ] at hl
    have hx : 0 ≤ log (v-1) := log_nonneg (by linarith only [h])
    have hg : 1.158 * v^2 ≤ 2 * 3.56214474 := by
      linarith only [pow_le_pow_left₀ hv0.le hv 2]
    rw [buchstabf_eq_on_2_4 _ h (by linarith only [hv]),le_div_iff₀ hv0]
    apply le_of_mul_le_mul_right _ hv0
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower hx) hv0.le
    have hm : 2 * (v-2) ≤ log (v-1) * v :=
      (div_le_iff₀ hv0).mp (by rw [mul_div_assoc]; linarith only [hl])
    linarith only [hu,hm,mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr h)]
  rw [buchstabf_le_two _ (le_of_not_ge h)]
  linarith only [le_of_not_ge h]

private def X (N : ℕ) := T09.X N * Q11.density (small N 0.105)
private theorem base_lower (hn : threshold ≤ N) (he : Even N) :
    10.694466 * H N ≤ X N := by
  have h := mul_le_mul_of_nonneg_left (Article169.BE11.shifted_ratio hn he) (BL01.mass_nonneg N)
  rw [show shifted = (0.105:ℝ) by norm_num [shifted]] at h
  unfold X
  linarith only [h,BG08.base_lower hn he,P13.hpos (above hn)]

private theorem row_price (hn : threshold ≤ N) (he : Even N) (hx : x ∈ box N) :
    X N * (11.0285 * (0.289898 - size N x.1 - size N x.2) *
      (Z13.a x.1 * Z13.a x.2)) ≤ main N x := by
  obtain ⟨_,_,_,hs,hl,hu⟩ := region hn hx
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hv : log (Kernel53.level N 0.105 (rad N (d x))) / log (Core53.z N 0.105) =
      (0.499899-size N (d x))/0.105 := by
    rw [Kernel53.level,Core53.z,rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899-size N (d x) by linarith only [hu])),
      log_rpow hp,log_rpow hp]
    field_simp [(log_pos hN).ne']
  have hf : 11.0285 * (0.289898-size N x.1-size N x.2) ≤
      Kernel53.factor false N 0.105 (rad N (d x)) := by
    simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hv]
    have hm : (0.499899-size N (d x))/0.105 ≤ 2.48 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.105)]
      linarith only [hl]
    have hc := line hm
    rw [show (0.499899-size N (d x))/0.105 = (0.499899-size N (d x))*(200/21) by ring] at hc ⊢
    linarith only [hc,hs,hu,Positive54.eps_small]
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  obtain ⟨pr,_,_,hr⟩ := facts hn h₁
  obtain ⟨pq,_,hq,_⟩ := facts hn h₂
  have hne : x.1 ≠ x.2 := fun h => by rw [h] at hr; exact hr.not_ge hq
  have ht : 1/((d x).totient:ℝ) = Z13.a x.1 * Z13.a x.2 := by
    rw [show d x = modulus {x.1,x.2} by rw [modulus,prod_pair hne]; rfl]
    have hh : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by simp [pr,pq]
    rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (base_lower hn he)
  rw [← ht]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity :
    (0:ℝ) ≤ 1/((d x).totient:ℝ))) hX).trans_eq ?_
  unfold X main Ideal53.price
  ring

private def mass (s : Finset ℕ) := ∑ q ∈ s, Z13.a q
private def mlog (N : ℕ) (s : Finset ℕ) := ∑ q ∈ s, size N q * Z13.a q

private theorem rectangle (hn : threshold ≤ N) :
    0.001102 ≤ 0.289898 * (mass (left N)*mass (right N)) -
      mlog N (left N)*mass (right N) - mass (left N)*mlog N (right N) := by
  have h1 : 0.247603848 ≤ mass (left N) := by
    have h : 0.2476038488 ≤ log (0.1345/0.105) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.105) (by norm_num : (0.105:ℝ) ≤ 0.1345) (by norm_num))
  have h2 : 0.214931485 ≤ mass (right N) := by
    have h : 0.2149314857 ≤ log (0.16675/0.1345) := by
      apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675) (by norm_num))
  have hx : mlog N (left N) ≤ 0.1345-0.105 + 1/10^12 := by
    simpa only [mlog,left,size,Z13.a,mul_one_div] using
      moment hn (by norm_num : (0.01:ℝ) ≤ 0.105) (by norm_num : (0.105:ℝ) ≤ 0.1345)
  have hy : mlog N (right N) ≤ 0.16675-0.1345 + 1/10^12 := by
    simpa only [mlog,right,size,Z13.a,mul_one_div] using
      moment hn (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675)
  linarith only [h1,h2,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
    mul_le_mul_of_nonneg_right hx ((by norm_num : (0:ℝ) ≤ 0.214931485).trans h2),
    mul_le_mul_of_nonneg_left hy ((by norm_num : (0:ℝ) ≤ 0.247603848).trans h1)]

theorem incidence_lower (hn : threshold ≤ N) (he : Even N) :
    0.12997419 * H N ≤ actual N + 1.000000000001 * localErr N 0.1345 0.185 := by
  refine le_trans ?_ (transfer hn he)
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (base_lower hn he)
  have hh : 0.12997419 * H N ≤ X N * (11.0285 * (0.289898 * (mass (left N)*mass (right N)) -
      mlog N (left N)*mass (right N) - mass (left N)*mlog N (right N))) := by
    linarith only [base_lower hn he,P13.hpos (above hn),mul_le_mul_of_nonneg_left (rectangle hn) hX]
  refine hh.trans ?_
  have sep (f g : ℕ → ℝ) :
      (∑ r ∈ left N, f r) * (∑ q ∈ right N, g q) =
      ∑ x ∈ box N, f x.1 * g x.2 := by
    simp only [box,sum_product,← mul_sum,← sum_mul]
  simp only [mass,mlog,sep]
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x hx => le_trans ?_ (row_price hn he hx)
  exact le_of_eq (by ring)

#print axioms incidence_lower
open private Article169.A79N07.extra_nn from A79N07
set_option maxHeartbeats 10000000

/- Row settlement. Prices below are integer multiples of 1 / 2000000.
Rows with a large number of marks also obey the strict rank cap. -/
private def bonus (b : ℕ) : ℕ :=
  if b = 1 then 122505 else if b = 2 then 127750 else if b = 3 then 63875 else 0

private theorem table : ∀ x ∈ range 12, ∀ y ∈ range 12, ∀ t ∈ range 12,
    x+y+t ≤ 11 → 0 < x+y → 0 < t →
    let a := 149785*x + 143440*y + 93355*x.choose 3 + 65297*(y*x.choose 2) +
      54440*(x*y.choose 2) + 60785*y.choose 3
    let b := 104368*(x+y).choose 2 + 17202*x.choose 2
    let c := 2*b + (63875*(x+y) + bonus (x+y))*t
    356000 + c ≤ 2*a + 255500*t ∨
    2356000 + c ≤ 2*a + 210000*x + 239000*y + 589000*t := by
  decide +kernel

private theorem length_bound (hs : p ∈ V20.survivors N) :
    Base60.b N p + u N p ≤ (N-p).primeFactorsList.length := by
  have h : countAt N p 0 + countAt N p 1 + countAt N p 2 + countAt N p 3 +
      countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7 ≤
      (V20.low N (N-p)).length := by
    simpa only [countAt, BN01.band_card hs (by decide : 0 < 16),
      BN01.band_card hs (by decide : 1 < 16),BN01.band_card hs (by decide : 2 < 16),
      BN01.band_card hs (by decide : 3 < 16),BN01.band_card hs (by decide : 4 < 16),
      BN01.band_card hs (by decide : 5 < 16),BN01.band_card hs (by decide : 6 < 16),
      BN01.band_card hs (by decide : 7 < 16)] using Article169.Clip76.counts (V20.low N (N-p))
  have ht : (V20.low N (N-p)).length ≤ (N-p).primeFactorsList.length := by
    unfold V20.low Tables.marks
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_insertionSort,List.length_map]
    exact List.Sublist.length_le (List.dedup_sublist _)
  rw [Article169.BQ16.side_eq hs,u]
  omega

private theorem small_price (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    Exact78.raw N p + 0.12775 * u N p ≤ 0.178 := by
  have h := Balance78.raw_cap hn hf
  unfold Clip76.tail at h
  unfold u
  push_cast
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (countAt N p 3),Nat.cast_nonneg (α:=ℝ) (countAt N p 4),
    Nat.cast_nonneg (α:=ℝ) (countAt N p 6),Nat.cast_nonneg (α:=ℝ) (countAt N p 7)]

private theorem rank_price (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    Exact78.raw N p + 0.105 * countAt N p 1 + 0.1195 * countAt N p 2 +
      0.2945 * u N p < 1.178 := by
  have hc := Support77.clean hn hf
  have hs := (mem_inter.mp hc).1
  have hl := (Nat.cast_le (α:=ℝ)).mpr (length_bound hs)
  rw [Article169.BQ16.side_eq hs] at hl
  push_cast at hl
  unfold Exact78.raw
  linarith only [BG09.score_rank hc,Exact78.side_cap N p,hl]

def retainedAt (N p : ℕ) : ℝ :=
  if 0 < Base60.b N p ∧ 0 < u N p then
    mark N p + 0.423 * Gap78.extra N p + (bonus (Base60.b N p):ℝ) * u N p / 2000000
  else A80N07.gain N p + multi N p

theorem retainedAt_nn (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0 ≤ retainedAt N p := by
  unfold retainedAt
  split
  · exact add_nonneg (add_nonneg (A80N07.mark_nn _ _)
      (mul_nonneg (by norm_num) (Article169.A79N07.extra_nn hn p))) (by positivity)
  exact add_nonneg (A80N07.gain_nn hn hf) (A80N07.multi_nn hn hf)

theorem row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0.0319375 * hits N p + retainedAt N p ≤
      mark N p + tariff true N p - Exact78.raw N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hz := (mem_filter.mp hf).2
  have he := Article169.BQ16.side_eq hs
  have ht : countAt N p 1 + countAt N p 2 + u N p ≤ 11 := by
    have h := Clip76.cap hs
    unfold u
    omega
  unfold retainedAt
  split
  next hp =>
    have hc := table (countAt N p 1) (mem_range.mpr (by omega))
      (countAt N p 2) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
      ht (by omega) hp.2
    dsimp only at hc
    simp only [hits,tariff,poly,A80N07.coeff,ite_true,hz,he,Nat.choose,Nat.cast_zero]
    push_cast
    rcases hc with hc|hc
    · have h := (Nat.cast_le (α:=ℝ)).mpr hc
      push_cast at h
      linarith only [h,small_price hn hf]
    have h := (Nat.cast_le (α:=ℝ)).mpr hc
    push_cast at h
    linarith only [h,rank_price hn hf]
  next h =>
    have h0 : hits N p = 0 := by
      unfold hits
      rcases (show Base60.b N p = 0 ∨ u N p = 0 by omega) with h|h <;> simp [h]
    rw [h0,mul_zero,zero_add]
    exact A80N07.multi_row hn hf
#print axioms row

def selected (N : ℕ) := stage N ∩ Base57.clean N
def paid (N : ℕ) := ∑ p ∈ selected N, hits N p
def missed (N : ℕ) := selected N \ Unified77.free N

theorem paid_lower (hn : threshold ≤ N) (he : Even N) :
    0.12997418 * H N ≤ paid N + 1.000000000001 * localErr N 0.1345 0.185 := by
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : actual N - paid N ≤ 121 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    rw [actual,paid,← sum_sdiff_eq_sub hs]
    refine (sum_le_sum_of_subset_of_nonneg hex (fun _ _ _ => by unfold hits; positivity)).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hs := (mem_sdiff.mp hp).1
    have h := Clip76.cap hs
    rw [hits,Article169.BQ16.side_eq hs,u]
    exact_mod_cast (show (countAt N p 1 + countAt N p 2) *
      (countAt N p 3 + countAt N p 4 + countAt N p 5) ≤ 121 from
      Nat.mul_le_mul (show countAt N p 1 + countAt N p 2 ≤ 11 by omega)
        (show countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ 11 by omega))
  linarith only [BN09.exceptional_card hn,hb,incidence_lower hn he,P13.hpos (above hn)]

private theorem free_sub (hn : threshold ≤ N) : Unified77.free N ⊆ selected N := by
  intro p hp
  have hc := Support77.clean hn hp
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp hc).1,(mem_filter.mp hp).2⟩,hc⟩

private theorem miss_sub : missed N ⊆ V20.survivors N \ Unified77.free N := by
  intro p hp
  obtain ⟨h,h'⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_inter.mp h).1).1,h'⟩

theorem two_only (hp : p ∈ missed N) : Two (N-p) ∧ Base60.b N p + u N p ≤ 2 := by
  obtain ⟨hs,hf⟩ := mem_sdiff.mp hp
  obtain ⟨hz,hc⟩ := mem_inter.mp hs
  obtain ⟨hv,h0⟩ := mem_filter.mp hz
  have ht : Two (N-p) := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_filter.mpr
      ⟨(mem_inter.mp hc).2,(mem_filter.mp hv).2,h⟩,h0⟩)
  refine ⟨ht,(length_bound hv).trans ?_⟩
  suffices ∀ m : ℕ, Two m → m.primeFactorsList.length ≤ 2 from this _ ht
  rintro m (hm | ⟨a,b,ha,hb,_,rfl⟩)
  · simp [Nat.primeFactorsList_prime hm]
  rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq]
  simp [Nat.primeFactorsList_prime ha,Nat.primeFactorsList_prime hb]

theorem two_price (hn : threshold ≤ N) (hp : p ∈ missed N) :
    0.14344 * hits N p ≤ tariff true N p := by
  have ht := (two_only hp).2
  obtain ⟨hv,hz⟩ := mem_filter.mp (mem_inter.mp (mem_sdiff.mp hp).1).1
  have hs := Article169.BQ16.side_eq hv
  by_cases hb : Base60.b N p = 0 ∨ u N p = 0
  · have h : hits N p = 0 := by rcases hb with h|h <;> simp [hits,h]
    rw [h,mul_zero]
    exact A80N07.tariff_nn hn true hv
  have h1 : Base60.b N p = 1 := by omega
  have h2 : u N p = 1 := by omega
  have h3 : countAt N p 1 ≤ 1 := by omega
  have h4 : countAt N p 2 = 1 - countAt N p 1 := by omega
  simp only [hits,tariff,poly,h1,h2,h4,hz]
  interval_cases (countAt N p 1) <;> norm_num [A80N07.coeff,Nat.choose] <;>
    linarith only [Article169.A79N07.extra_nn hn p]

/-- Exact change after charging each clean pair once. -/
def change (N : ℕ) := netCredit N - 0.0319375 * paid N

/-- A lower bound for change, retaining all unused cells, the balance
on semiprimes, the exact marks of the medium-prime rows, and the R80
angular and multiple-side payments on the complement. -/
def carry (N : ℕ) :=
  (∑ p ∈ A78N01.broad N \ Unified77.free N, mark N p) +
  (∑ p ∈ (V20.survivors N \ Unified77.free N) \ missed N, tariff true N p) +
  0.1115025 * (∑ p ∈ missed N, hits N p) +
  (∑ p ∈ Unified77.free N, retainedAt N p) + 0.0115 * Fine66.cube N 2 + relief N

theorem carry_nn (hn : threshold ≤ N) : 0 ≤ carry N := by
  have ha : 0 ≤ ∑ p ∈ A78N01.broad N \ Unified77.free N, mark N p :=
    sum_nonneg fun _ _ => A80N07.mark_nn _ _
  have hb : 0 ≤ ∑ p ∈ (V20.survivors N \ Unified77.free N) \ missed N, tariff true N p :=
    sum_nonneg fun _ hp => A80N07.tariff_nn hn true (mem_sdiff.mp (mem_sdiff.mp hp).1).1
  have hc : 0 ≤ ∑ p ∈ missed N, hits N p := sum_nonneg fun _ _ => by unfold hits; positivity
  have hd : 0 ≤ ∑ p ∈ Unified77.free N, retainedAt N p :=
    sum_nonneg fun _ hp => retainedAt_nn hn hp
  have he : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold carry
  linarith only [ha,hb,hc,hd,he,A80N07.relief_nn N]

theorem net_floor (hn : threshold ≤ N) : carry N ≤ change N := by
  have ha := sum_le_sum (s:=Unified77.free N) fun _ hp => row hn hp
  have hb := sum_le_sum (s:=missed N) fun _ hp => two_price hn hp
  rw [sum_add_distrib,← mul_sum] at ha
  rw [← mul_sum] at hb
  have h : paid N = (∑ p ∈ missed N, hits N p) + ∑ p ∈ Unified77.free N, hits N p :=
    (sum_sdiff (free_sub hn)).symm
  unfold change netCredit A80N07.refund carry
  rw [sum_sdiff_eq_sub miss_sub,h]
  simp only [ite_true]
  linarith only [ha,hb]

theorem change_nn (hn : threshold ≤ N) : 0 ≤ change N :=
  (carry_nn hn).trans (net_floor hn)

/- Reprice the upper marks with the very same local error. The density
bound here also applies to the two small radii below ordinary. -/
open V04 (band)
open B76N01 (ticket)
open A77N01 (lo)
open A78N01 (broad)
open private Article169.A77N01.e Article169.A77N01.radius Article169.A77N01.price
  Article169.A77N01.scalar Article169.A77N01.stop Article169.A77N01.price_split from A77N01
open private Article169.A78N01.charge Article169.A78N01.count_mark
  Article169.A78N01.projection Article169.A78N01.charge_split from A78N01
open private Article169.BG11.facts from Route57.G11
open private Article169.A80N07.ramp Article169.A80N07.descent
  Article169.A80N07.account from A80N07
local notation "top" => Article169.A77N01.stop 0.423
local notation "price" => Article169.A77N01.price

theorem small_beta (hn : threshold ≤ N) (he : Even N) {c : ℝ}
    (hc : 0.01 ≤ c) (hu : c ≤ 1) (up : Bool) (D : ℝ) :
    |T04.beta up N c D| ≤ 0.000001 := by
  have ht : 0 < c := by linarith
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : 10^12 ≤ √(log N) := Real.le_sqrt_of_sq_le (by linarith only [K15.huge hn])
  have hc' : 1.12291902 / c ≤ 113 := (div_le_iff₀ ht).mpr (by linarith)
  have hm := (BD10.density_upper hn he hc hu).trans
    (mul_le_mul_of_nonneg_right hc' (by linarith only [Sector.cn N] : 0 ≤ CN N))
  refine (Ux06.beta_density hn ht up D).trans ?_
  apply le_of_mul_le_mul_right _ hl
  linarith only [hm,hs,hl,K03.cn_sqrt hn,mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (log N)),
    Real.mul_self_sqrt hl.le]

private theorem panel (hn : threshold ≤ N) (he : Even N)
    {a b c k M : ℝ} (hab : a ≤ b) (hc : 0.01 ≤ c) (hca : c ≤ 0.1165) (hle : c ≤ a) (hcut : c ≤ 0.105 ∨ b ≤ 0.185)
    (hl : c ≤ Article169.A77N01.e-b) (hu : Article169.A77N01.e-a ≤ 3*c)
    (hm : 0 ≤ M) (hw : ∀ x : ℝ, a ≤ x → x < b → ticket k x ≤ M)
    :
    Article169.A78N01.charge N k a b ≤ 4.000506 * H N * Article169.A77N01.price N k a b + M * ((1+0.000001)*localErr N a b) := by
  have hc0 : 0 < c := by linarith only [hc]
  have err := error_at hn true hab hc0 (by norm_num : (0:ℝ) ≤ 0.000001)
    (band N a b) (Article169.A77N01.radius N) hle
    (fun q hq => by
      obtain ⟨pr,_,hq',hqu⟩ := Article169.BG11.facts hq
      refine ⟨⟨q,pr,dvd_refl _,hq'⟩,?_⟩
      rintro ⟨r,hr,hd,hs⟩
      rw [((Nat.dvd_prime pr).mp hd).resolve_left hr.ne_one] at hs
      exact hqu.not_ge hs)
    (fun q _ => small_beta hn he hc (by linarith only [hca]) true _)
    (fun q hq => by
      obtain ⟨pr,cp,hq',_⟩ := Article169.BG11.facts hq
      exact ⟨pr.pos,cp,V04.coprime_small pr (hle.trans hq')⟩)
    (fun q hq => by
      obtain ⟨pr,_,_,hx⟩ := Article169.BG11.facts hq
      have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have h0 := zero_lt_one.trans hN
      have hd : (N:ℝ)^size N q = q := by
        rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
          exp_log (by exact_mod_cast pr.pos)]
      rw [Kernel53.level,Core53.z,Article169.A77N01.radius,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
        (show c ≤ Article169.A77N01.e-size N q by linarith only [hl,hx]))]
      calc
        _ = (N:ℝ)^size N q * (N:ℝ)^(Article169.A77N01.e-size N q) := by rw [hd]
        _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]; exact le_rfl)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left err hm))
  unfold Article169.A77N01.price Article169.A78N01.charge
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,l,u⟩ := Article169.BG11.facts hq
  have h := (Article169.A78N01.count_mark (N:=N) (q:=q) hca (hcut.imp_right (fun h => u.trans_le h))).trans ((Test53.tests hn he hc0 q (Article169.A77N01.radius N q)).2.trans
    (sub_le_iff_le_add'.mp (le_abs_self
      (Kernel53.test true N q c (Article169.A77N01.radius N q) (Kernel53.realAP N) -
        Ideal53.price true N q c (Article169.A77N01.radius N q) (T09.X N)))))
  have ht : 0 ≤ ticket k (size N q) := le_max_left _ _
  refine (mul_le_mul_of_nonneg_left h ht).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hw _ l u) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (Article169.A77N01.scalar hn he hc hca pr (by linarith only [hl,u])
    (by linarith only [hu,l])) ht).trans_eq ?_
  ring

/- The distance adjustment in A79N07.gap_upper uses single side
primes only. Its moduli lie strictly below the new rectangle. -/
open private Article169.A79N07.other_value Article169.A79N07.other_mass from A79N07
open private Article169.A78N17.net_band Article169.A78N17.topY from A78N17
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.A78N02.side_facts from A78N02

theorem gap_local (hn : threshold ≤ N) (he : Even N) :
    Gap78.gross N ≤ 0.0242546334 * H N + 0.015000015 * localErr N 0.105 0.1345 := by
  have heq : Gap78.gross N = ∑ q ∈ Base60.other N, A78N17.net N q * S14.count N q := by
    have hd : Disjoint (J12a.band N 1) (J12a.band N 2) := by
      refine disjoint_left.mpr fun q h₁ h₂ => ?_
      exact (by decide : (1 : ℕ) ≠ 2) ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    simp only [Gap78.gross,Gap78.extra,sum_add_distrib,Gap78.swap,
      Article169.BQ01.other_eq,sum_union hd]
    refine congrArg₂ (· + ·) (sum_congr rfl fun q hq => ?_) (sum_congr rfl fun q hq => ?_)
    · rw [Article169.A78N17.net_band hn (by decide : 1 ≠ 0) hq]
      norm_num [Article169.A78N17.topY,Gap78.distance,Range52.edge,Tables.edges,List.getD]
    · rw [Article169.A78N17.net_band hn (by decide : 2 ≠ 0) hq]
      norm_num [Article169.A78N17.topY,Gap78.distance,Range52.edge,Tables.edges,List.getD]
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have ha : Gap78.gross N ≤ 0.001879861247 * (T09.X N * Q11.density (small N ordinary)) +
      0.015 * ∑ q ∈ Base60.other N, excess N (BL18.radius N) q := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (Article169.A79N07.other_mass hn) hm) le_rfl)
    rw [heq,sum_mul,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨h,hl,hu⟩ := Article169.A79N07.other_value hn hq
    refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he h (BL18.radius N)) hl).trans ?_
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    unfold Charge55.scalar BD19.multiplier
    ring
  have hside : Base60.other N = A78N02.sides N := Article169.BQ01.other_eq N
  have hk := error_at hn true (by norm_num : (0.105:ℝ) ≤ 0.1345)
    (by norm_num [ordinary] : 0 < ordinary) (by norm_num : (0:ℝ) ≤ 0.000001)
    (Base60.other N) (BL18.radius N) (by norm_num [ordinary])
    (fun q hq => by
      obtain ⟨pr,_,hl,hu⟩ := Article169.A78N02.side_facts hn (hside ▸ hq : q ∈ A78N02.sides N)
      refine ⟨⟨q,pr,dvd_refl _,hl⟩,?_⟩
      rintro ⟨r,hr,hd,h⟩
      rw [((Nat.dvd_prime pr).mp hd).resolve_left hr.ne_one] at h
      exact hu.not_ge h)
    (fun _ _ => small_beta hn he (by norm_num [ordinary]) (by norm_num [ordinary]) true _)
    (fun q hq => by
      obtain ⟨pr,cp,hl,_⟩ := Article169.A78N02.side_facts hn (hside ▸ hq : q ∈ A78N02.sides N)
      exact ⟨pr.pos,cp,V04.coprime_small pr ((by norm_num [ordinary] : ordinary ≤ 0.105).trans hl)⟩)
    (fun q hq => BD19.admissible hn q (Article169.A79N07.other_value hn hq).1)
  unfold excess at ha
  linarith only [ha,hk,Integrated56.product hn he,P13.hpos (above hn)]

#print axioms gap_local

theorem kernel_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ broad N, mark N p) ≤ 0.9022281 * H N + 0.07576008 * totalErr N -
      0.06318 * localErr N 0.1345 0.185 - 0.07576008 * localErr N 0.105 0.1345 := by
  have ha := panel (a:=lo) (b:=0.185) (k:=0.423) (c:=0.1165)
    (M:=0.012579) hn he (by norm_num [lo]) (by norm_num) (by norm_num) (by norm_num [lo]) (Or.inr le_rfl)
    (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e,lo]) (by norm_num) (by
      intro x _ hx
      unfold ticket y
      exact max_le (by norm_num) (by linarith only [hx,le_max_right (0:ℝ) (0.2945-x)]))
  have hb := panel (a:=0.185) (b:=0.3948) (k:=0.423) (c:=0.105)
    (M:=0.075760) hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl le_rfl)
    (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e]) (by norm_num) (by
      intro x _ _
      unfold ticket y
      exact max_le (by norm_num) (by linarith only [le_max_left (0:ℝ) (0.2945-x),le_max_right (0:ℝ) (0.2945-x)]))
  have hc := panel (a:=0.3948) (b:=0.43) (k:=0.423) (c:=0.06)
    (M:=0.033333) hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e]) (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
  have hd := panel (a:=0.43) (b:=top) (k:=0.423) (c:=0.026)
    (M:=0.018444) hn he (by norm_num [Article169.A77N01.stop]) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num [Article169.A77N01.e,Article169.A77N01.stop]) (by norm_num [Article169.A77N01.e])
    (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
  have hi : price N 0.423 lo top ≤ 0.22552849 := by
    rw [Article169.A77N01.price_split N _ (by norm_num [lo] : lo ≤ 0.2945)
      (by norm_num [Article169.A77N01.stop])]
    linarith only [Article169.A80N07.ramp hn,Article169.A80N07.descent hn]
  have l : lo ≤ 0.185 := by norm_num [lo]
  have m : (0.185:ℝ) ≤ 0.3948 := by norm_num
  have r : (0.3948:ℝ) ≤ 0.43 := by norm_num
  have s : 0.43 ≤ top := by norm_num [Article169.A77N01.stop]
  rw [Article169.A77N01.price_split N _ ((l.trans m).trans r) s,
    Article169.A77N01.price_split N _ (l.trans m) r,Article169.A77N01.price_split N _ l m] at hi
  refine (Article169.A78N01.projection N (by norm_num : (0:ℝ) < 0.423)).trans ?_
  rw [Article169.A78N01.charge_split N _ ((l.trans m).trans r) s,
    Article169.A78N01.charge_split N _ (l.trans m) r,Article169.A78N01.charge_split N _ l m]
  have hp := (P13.hpos (above hn)).le
  have heq := localErr_le N 0.105 top
  have hx := localErr_nn N (by norm_num [lo] : 0.1345 ≤ lo)
  have hl := localErr_nn N l
  have hm := localErr_nn N m
  have hr := localErr_nn N r
  have hs := localErr_nn N s
  unfold localErr at ha hb hc hd heq hx hl hm hr hs ⊢
  linarith only [ha,hb,hc,hd,hp,heq,hx,hl,hm,hr,hs,Band55.total_nonneg N,
    mul_le_mul_of_nonneg_left hi hp]

#print axioms kernel_price

/-- Retain the amount by which the observed clean incidence exceeds
its lower test, and all unallocated error on the overlapping interval. -/
def excessPaid (N : ℕ) := 0.0319375 *
  (paid N + 1.000000000001 * localErr N 0.1345 0.185 - 0.12997418 * H N)

def balance (N : ℕ) := change N + excessPaid N +
  0.0312424999999680625 * localErr N 0.1345 0.185 + 0.069415 * localErr N 0.105 0.1345

theorem excessPaid_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ excessPaid N :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (paid_lower hn he))

theorem balance_floor (hn : threshold ≤ N) (he : Even N) :
    carry N + 0.0312424999999680625 * localErr N 0.1345 0.185 ≤ balance N :=
  (add_le_add ((net_floor hn).trans (le_add_of_nonneg_right (excessPaid_nn hn he))) le_rfl).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (localErr_nn N (by norm_num))))

theorem balance_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ balance N :=
  le_trans (add_nonneg (carry_nn hn) (mul_nonneg (by norm_num)
    (localErr_nn N (by norm_num)))) (balance_floor hn he)

theorem reconcile (N : ℕ) :
    balance N + 0.00415105037375 * H N =
    netCredit N + 0.06318 * localErr N 0.1345 0.185 + 0.069415 * localErr N 0.105 0.1345 := by
  unfold balance excessPaid change
  ring

/-- Upper estimate for the actual signed expense.  The marked-prime
and side-by-medium estimates share their largest-prime budget. -/
theorem net_upper (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N + balance N + 0.13701137 * (H N / log N) ≤
      1.27786194765625 * H N + 0.281830080001 * totalErr N := by
  have h := Article169.A80N07.account hn true (Subset.refl (Unified77.free N))
  simp only [ite_true] at h
  have hs := Balance78.separate hn
  unfold Exact78.signed at hs
  have hr := reconcile N
  unfold netCredit at hr
  linarith only [h,hs,hr,(A80N07.priced hn he).2,kernel_price hn he,gap_local hn he,
    localErr_nn N (by norm_num : (0.105:ℝ) ≤ 0.1345),
    P13.hpos (above hn),Band55.total_nonneg N]

theorem triple_net (hn : threshold ≤ N) (he : Even N) :
    A79N07.bill N + A79N07.outside N - Balance78.rebate N + balance N +
      0.13701137 * (H N / log N) ≤
      1.27786194765625 * H N + 0.281830080001 * totalErr N := by
  linarith only [net_upper hn he,A79N07.split (N:=N)]

/-- The positive rank-three estimate is a separate choice, without
using a single unit of Balance78.rebate. -/
theorem triple_upper (hn : threshold ≤ N) (he : Even N) :
    A79N07.bill N + A80N07.credit N + 0.13907906 * (H N / log N) +
      0.06318 * localErr N 0.1345 0.185 + 0.069415 * localErr N 0.105 0.1345 ≤
      1.296252275 * H N + 0.281830080001 * totalErr N := by
  have sub : A79N07.triples N ⊆ Unified77.free N :=
    fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have h := Article169.A80N07.account hn false sub
  simp only [Bool.false_eq_true,ite_false] at h
  unfold A79N07.bill A80N07.credit
  linarith only [h,(A80N07.priced hn he).1,kernel_price hn he,gap_local hn he,
    localErr_nn N (by norm_num : (0.105:ℝ) ≤ 0.1345),
    P13.hpos (above hn),Band55.total_nonneg N]

def refunds (N : ℕ) := Select80.refunds N + (500/89) * balance N

theorem refunds_floor (hn : threshold ≤ N) (he : Even N) :
    Select80.refunds N + (500/89) * carry N ≤ refunds N := by
  unfold refunds
  linarith only [balance_floor hn he,localErr_nn N (by norm_num : (0.1345:ℝ) ≤ 0.185)]

theorem window (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N - Select80.refunds N ≤ Pair77.rest N - refunds N +
      (500/89) * (1.27786194765625 * H N + 0.281830080001 * totalErr N -
        0.13701137 * (H N / log N)) := by
  unfold Window78.cost refunds
  linarith only [net_upper hn he]

theorem count (hn : threshold ≤ N) (he : Even N) :
    6.9594372551761 * (H N / log N) + refunds N -
      (6.979619268374 * H N + 1.583315056186 * totalErr N + Pair77.rest N +
        Select80.charge N) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  linarith only [Select80.effective hn he,window hn he,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N),Band55.total_nonneg N]

#print axioms paid_lower
#print axioms two_price
#print axioms net_floor
#print axioms change_nn
#print axioms balance_nn
#print axioms reconcile
#print axioms net_upper
#print axioms triple_net
#print axioms triple_upper
#print axioms refunds_floor
#print axioms window
#print axioms count
end Article169.A81N07
