import Next75A08

/-! Three simultaneous marked side charges for ordered four-prime hits.
The sieve estimates below adapt R70A03 (shared error and reduced cutoff)
to movable rectangles in both coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.A76N08
open Finset Real Filter Sift V04 Base59 Charge55 Side75A20
open GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps
variable {N p r s q : ℕ} {a b u v : ℝ} {x : ℕ × ℕ}

def box (N : ℕ) (a u b v : ℝ) := band N a u ×ˢ band N b v
def mark (x : ℕ × ℕ) := x.1 * x.2
private theorem facts {a u : ℝ} (h : q ∈ band N a u) :
    q.Prime ∧ q.Coprime N ∧ a ≤ size N q ∧ size N q < u := by
  obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp h
  have pr := (mem_filter.mp hp).2
  exact ⟨pr,pr.coprime_iff_not_dvd.mpr hd,hl,hu⟩

private theorem cut {u : ℝ} (hn : threshold ≤ N) (hp : q.Prime) :
    (q:ℝ) < (N:ℝ)^u ↔ size N q < u := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
    log_lt_log_iff (by exact_mod_cast hp.pos) (by positivity)]

open Kernel53 in
/-- The two large marks need not belong to a table key. Separation makes
the enlarged LCM determine the entire base modulus, even for variable radii. -/
private theorem shared_error_at (hn : threshold ≤ N) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (S : Finset ℕ) (L : ℕ → ℝ)
    (hβ : ∀ d ∈ S, |T04.beta true N c (L d)| ≤ B)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d c)
    (hs : ∀ d ∈ S, (d:ℝ) * level N c (L d) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ d ∈ S, |test true N d c (L d) (realAP N) -
      Ideal53.price true N d c (L d) (T09.X N)|) ≤ (1+B) * totalErr N := by
  let P := (modulus (small N c)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff true N c (L x.1) x.2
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
    have hu := (T17.coeff_bounds (D := L d) hn hc true hq).2 hw
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (Ux17.width_le hn (hs d ht))
  have ht : (∑ d ∈ S, |test true N d c (L d) (realAP N) -
      Ux17.center true N d c (L d)|) ≤ totalErr N := by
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
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := L x.1) hn hc true
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ Wider51.slice N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hl : 1 ≤ level N c (L d) :=
      (one_le_rpow hN hc.le).trans (le_max_left _ _)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hf d hd).1,Nat.le_floor
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
        ((hs d hd).trans (rpow_le_rpow_of_exponent_le hN (by norm_num))))⟩,(hf d hd).2.1⟩
  have hj : (∑ d ∈ S, |Ux17.E N d|) ≤ totalErr N :=
    sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => abs_nonneg _
  refine le_trans ?_ ((add_le_add ht (mul_le_mul_of_nonneg_left hj
    hB)).trans (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  refine (abs_sub_le _ (Ux17.center true N d c (L d)) _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hβ d hd) (abs_nonneg _)

private def width (a b : ℝ) := Real.log (b/a) + 1/10^12

private theorem reciprocal {a u : ℝ} (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hau : a ≤ u) :
    ∑ q ∈ band N a u, 1/((q:ℝ)-1) ≤ width a u := by
  refine le_trans ?_ (BL09.interval_sharp hn ha hau)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro q hq
    obtain ⟨pr,_,l,h⟩ := facts hq
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr
      ((cut hn pr).mpr h)),pr⟩,?_⟩
    exact fun e => l.not_gt ((cut hn pr).mp (Nat.lt_ceil.mp
      (mem_range.mp (mem_filter.mp e).1)))
  · intro q hq _
    have pr : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le))

private theorem nn {a u : ℝ} (hq : q ∈ band N a u) :
    0 ≤ 1/((q:ℝ)-1) := div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (facts hq).1.one_le))

private theorem relax {c : ℝ} (hc : c ≤ ordinary) (d : ℕ) :
    S14.count N d ≤ restricted N c (fun _ => 1) d := by
  rw [S14.count,← sum_boole,← V04.sift_mark,expand _ _ _ (is_prime _ _)]
  have hsub : V20.survivors N ⊆ pool N := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine sum_le_sum fun p hp => ?_
    have h : ∀ r ∈ small N c, ¬ r ∣ N-p := fun r hr =>
      (Sift.root_iff (hsub hp) ordinary).mp (mem_filter.mp hp).2 r (U09.small_mono N hc hr)
    rw [indicator,ite_eq_left h,one_mul]
    exact le_rfl
  · intro p _ _
    unfold indicator V04.mark
    split_ifs <;> norm_num

private theorem price_two (hn : threshold ≤ N) (he : Even N) {c : ℝ}
    (hc : 0.01 ≤ c) (hu : c ≤ ordinary) (d : ℕ) :
    Ideal53.price true N d c ((N:ℝ)^(2*c)) (T09.X N) ≤
      4.001/(2*c) * H N * (1/(d.totient:ℝ)) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 : 0 < c := by linarith only [hc]
  have hl := log_pos hN
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hs : log (Kernel53.level N c ((N:ℝ)^(2*c))) / log (Core53.z N c) = 2 := by
    rw [Kernel53.level,Core53.z,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (by linarith : c ≤ 2*c)),log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN),div_eq_iff (mul_pos h0 hl).ne']
    ring
  have hf : Kernel53.factor true N c ((N:ℝ)^(2*c)) ≤ 1.781295 := by
    simp only [Kernel53.factor,ite_true,hs]
    rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num)]
    linarith only [BD07.constant_upper,Positive54.eps_small]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he hc
    (hu.trans (by norm_num [ordinary])))
  have hd0 := (positive_density he c).le
  rw [Ideal53.price,div_mul_eq_mul_div,mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hd0)
    (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul (BL01.mass_le hn) (mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 1.781295))
    (mul_nonneg hd0 (by norm_num)) (by positivity)).trans ?_
  rw [show 1.000001 * N / log N * (1.12291902 / c * CN N / log N * 1.781295) =
    (1.000001 * 1.12291902 * 1.781295 * 2)/(2*c) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    (P13.hpos (above hn)).le


def fee (a b : ℝ) := max 0 (3 - 8/3*a - 8*b - max 0 (0.2945-b) * (1000/283))
def weight (N : ℕ) (x : ℕ × ℕ) := fee (size N x.1) (size N x.2)
def bill (N : ℕ) (a u b v : ℝ) :=
  ∑ x ∈ box N a u b v, weight N x * S14.count N (mark x)

private def unitQ (a u b v : ℚ) :=
  max 0 (3 - 8/3*a - 8*b - max 0 (0.2945-b) * (1000/283)) *
    (4.001 / (0.499899-u-v) * ((u/a-1+1/10^12) * (v/b-1+1/10^12)))

private def left (i : ℕ) : ℚ := (174+i)/2000
private def side (j : ℕ) : ℚ := (500+j)/2000
private def cell (i j : ℕ) := unitQ (left i) (left (i+1)) (side j) (side (j+1))

set_option maxHeartbeats 500000000 in
private theorem numeric :
    (∑ i ∈ range 36, ∑ j ∈ range 192, cell i j) ≤ (0.714712:ℚ) := by
  decide +kernel

private theorem inj (hu : u ≤ 0.105) (hb : 0.25 ≤ b) :
    Set.InjOn mark ↑(box N a u b v) := by
  intro x hx y hy eq
  obtain ⟨hr,hs⟩ := mem_product.mp (show x ∈ box N a u b v from hx)
  obtain ⟨hr',hs'⟩ := mem_product.mp (show y ∈ box N a u b v from hy)
  obtain ⟨pr,_,_,ur⟩ := facts hr
  obtain ⟨pr',_,_,_⟩ := facts hr'
  obtain ⟨ps',_,ls',_⟩ := facts hs'
  change x.1*x.2 = y.1*y.2 at eq
  have hne : x.1 ≠ y.2 := fun h => by rw [h] at ur; linarith only [ur,ls',hu,hb]
  have hd : x.1 ∣ y.1 := ((Nat.coprime_primes pr ps').mpr hne).dvd_of_dvd_mul_right
    (show x.1 ∣ y.1*y.2 by rw [← eq]; exact dvd_mul_right _ _)
  have he := ((Nat.dvd_prime pr').mp hd).resolve_left pr.ne_one
  rw [← he] at eq
  exact Prod.ext he (Nat.mul_left_cancel pr.pos eq)

private def wid (l h : ℝ) := h/l - 1 + 1/10^12

private theorem rec_bound (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hau : a ≤ u) :
    ∑ q ∈ band N a u, 1/((q:ℝ)-1) ≤ wid a u := by
  have hp : 0 < a := by linarith only [ha]
  exact (reciprocal hn ha hau).trans
    (add_le_add (Real.log_le_sub_one_of_pos (div_pos (hp.trans_le hau) hp)) le_rfl)

private theorem mass (hn : threshold ≤ N)
    (ha : 0.087 ≤ a) (hau : a ≤ u) (hu : u ≤ 0.105)
    (hb : 0.25 ≤ b) (hbv : b ≤ v) :
    (∑ x ∈ box N a u b v, 1 / ((mark x).totient:ℝ)) ≤ wid a u * wid b v := by
  have h₁ := rec_bound hn (by linarith only [ha]) hau
  have h₂ := rec_bound hn (by linarith only [hb]) hbv
  refine le_trans ?_ (mul_le_mul h₁ h₂ (sum_nonneg fun _ h => nn h)
    ((sum_nonneg fun _ h => nn h).trans h₁))
  rw [box,sum_product,sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨pr,_,_,ur⟩ := facts hr
  obtain ⟨ps,_,ls,_⟩ := facts hs
  have hne : r ≠ s := by rintro rfl; linarith only [ur,ls,hu,hb]
  change 1 / ((r*s).totient:ℝ) ≤ _
  rw [Nat.totient_mul ((Nat.coprime_primes pr ps).mpr hne),Nat.totient_prime pr,
    Nat.totient_prime ps,Nat.cast_mul,Nat.cast_sub pr.one_le,Nat.cast_sub ps.one_le,Nat.cast_one,
    div_mul_div_comm,one_mul]

private def rad (u v : ℝ) := (0.499899-u-v)/2
private theorem support (hn : threshold ≤ N) (hc : 0 < rad u v)
    (hx : x ∈ box N a u b v) :
    (mark x:ℝ) * Kernel53.level N (rad u v) ((N:ℝ)^(2 * rad u v)) ≤
      (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨pr,_,_,ur⟩ := facts hr
  obtain ⟨ps,_,_,us⟩ := facts hs
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have h : (mark x:ℝ) ≤ (N:ℝ)^(u + v) := by
    rw [mark,Nat.cast_mul,rpow_add h0]
    exact mul_le_mul ((cut hn pr).mpr ur).le ((cut hn ps).mpr us).le
      (Nat.cast_nonneg _) (by positivity)
  rw [Kernel53.level,Core53.z,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show rad u v ≤ 2*rad u v by linarith only [hc]))]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N:ℝ)^(2*rad u v))).trans_eq ?_
  rw [← rpow_add h0]
  unfold rad
  congr 1
  ring

private theorem sieve (hn : threshold ≤ N) (he : Even N)
    (ha : 0.087 ≤ a) (hau : a ≤ u) (hu : u ≤ 0.105)
    (hb : 0.25 ≤ b) (hbv : b ≤ v) (hv : v ≤ 0.346) :
    (∑ x ∈ box N a u b v, S14.count N (mark x)) ≤
      (4.001/(0.499899-u-v) * (wid a u * wid b v)) * H N + 3.9 * totalErr N := by
  have hc : 0.01 ≤ rad u v := by unfold rad; linarith only [hu,hv]
  have ho : rad u v ≤ ordinary := by unfold rad ordinary; linarith only [ha,hau,hb,hbv]
  have h0 : 0 < rad u v := by linarith only [hc]
  let L := fun _ : ℕ ↦ (N:ℝ)^(2 * rad u v)
  have h := shared_error_at hn h0 (by norm_num : (0:ℝ) ≤ 2.9) ((box N a u b v).image mark) L
    (fun _ _ ↦ Ux06.beta_abs hn h0 true _) (by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨hr,hs⟩ := mem_product.mp hx
      obtain ⟨pr,cr,lr,_⟩ := facts hr
      obtain ⟨ps,cs,ls,_⟩ := facts hs
      refine ⟨Nat.mul_pos pr.pos ps.pos,cr.mul_left cs,fun p hp ↦ ?_⟩
      have h₁ : rad u v ≤ size N x.1 := by unfold rad; linarith only [lr,ha,hau,hb,hbv]
      have h₂ : rad u v ≤ size N x.2 := by unfold rad; linarith only [ls,ha,hau,hb,hbv]
      exact (V04.coprime_small pr h₁ p hp).mul_left (V04.coprime_small ps h₂ p hp)) (by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact support hn h0 hx)
  rw [sum_image (inj hu hb),show (1:ℝ)+2.9 = 3.9 by norm_num] at h
  have hm := mul_le_mul_of_nonneg_left (mass hn ha hau hu hb hbv)
    (mul_nonneg (by positivity : 0 ≤ 4.001/(2 * rad u v)) (P13.hpos (above hn)).le)
  rw [show 2 * rad u v = 0.499899-u-v by unfold rad; ring,
    mul_right_comm _ (H N) (wid a u * wid b v)] at hm
  refine le_trans ?_ (add_le_add hm h)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ (relax ho _).trans
    ((Test53.tests hn he h0 (mark x) (L (mark x))).2.trans ?_)
  rw [← show 2 * rad u v = 0.499899-u-v by unfold rad; ring]
  refine le_trans ?_ (add_le_add (price_two hn he hc ho _) le_rfl)
  rw [← sub_le_iff_le_add']
  exact le_abs_self _

private theorem weight_le (hx : x ∈ box N a u b v) : weight N x ≤ fee a b := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  have ha := (facts hr).2.2.1
  have hb := (facts hs).2.2.1
  refine max_le_max le_rfl ?_
  rcases max_choice (0:ℝ) (0.2945-b) with h|h <;> rw [h] <;>
    linarith only [ha,hb, le_max_left (0:ℝ) (0.2945 - size N x.2),
      le_max_right (0:ℝ) (0.2945 - size N x.2)]

private theorem tile (hn : threshold ≤ N) (he : Even N) {i j : ℕ}
    (hi : i < 36) (hj : j < 192) :
    bill N (left i) (left (i+1)) (side j) (side (j+1)) ≤
      (cell i j : ℝ) * H N + 3.9 * totalErr N := by
  have hi' : (i:ℝ) < 36 := by exact_mod_cast hi
  have hj' : (j:ℝ) < 192 := by exact_mod_cast hj
  have h : 0.087 ≤ (left i:ℝ) ∧ (left i:ℝ) ≤ left (i+1) ∧ (left (i+1):ℝ) ≤ 0.105 ∧
      0.25 ≤ (side j:ℝ) ∧ (side j:ℝ) ≤ side (j+1) ∧ (side (j+1):ℝ) ≤ 0.346 := by
    unfold left side
    push_cast
    have h1 : (i:ℝ) ≤ 35 := by exact_mod_cast (show i ≤ 35 by omega)
    have h2 : (j:ℝ) ≤ 191 := by exact_mod_cast (show j ≤ 191 by omega)
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  obtain ⟨ha,hau,hu,hb,hbv,hv⟩ := h
  have hp : 0 ≤ fee (left i) (side j) := le_max_left _ _
  have ht := mul_le_mul_of_nonneg_left (sieve hn he ha hau hu hb hbv hv) hp
  refine le_trans ?_ (ht.trans ?_)
  · rw [mul_sum]
    exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (weight_le hx) (Nat.cast_nonneg _)
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (mul_nonneg (by norm_num) (Band55.total_nonneg N)) ?_)
  · unfold cell unitQ
    push_cast
    unfold wid fee
    exact (mul_assoc _ _ _).symm.le
  have hm := le_max_left (0:ℝ) (0.2945 - (side j:ℝ))
  exact max_le zero_le_one (by linarith only [ha,hb,hm])

#print axioms tile

private theorem bands (N m : ℕ) (f : ℕ → ℝ) (hf : Monotone f) (g : ℕ → ℝ) :
    (∑ q ∈ band N (f 0) (f m), g q) =
    ∑ i ∈ range m, ∑ q ∈ band N (f i) (f (i+1)), g q := by
  unfold band
  rw [sum_sdiff_eq_sub (U09.small_mono N (hf (Nat.zero_le m)))]
  simp_rw [sum_sdiff_eq_sub (U09.small_mono N (hf (Nat.le_succ _)))]
  exact (sum_range_sub (fun i ↦ ∑ q ∈ Sift.small N (f i), g q) m).symm

theorem grid (N : ℕ) :
    bill N 0.087 0.105 0.25 0.346 =
    ∑ i ∈ range 36, ∑ j ∈ range 192, bill N (left i) (left (i+1)) (side j) (side (j+1)) := by
  have hm : Monotone (fun i ↦ (left i:ℝ)) := by
    intro i j h
    unfold left; push_cast; gcongr
  have hn : Monotone (fun j ↦ (side j:ℝ)) := by
    intro i j h
    unfold side; push_cast; gcongr
  rw [show (0.087:ℝ) = left 0 by norm_num [left],
    show (0.105:ℝ) = left 36 by norm_num [left],
    show (0.25:ℝ) = side 0 by norm_num [side],
    show (0.346:ℝ) = side 192 by norm_num [side]]
  simp only [bill,box,sum_product]
  rw [bands N 36 _ hm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm (s := range 192)]
  exact sum_congr rfl fun r _ ↦ bands N 192 _ hn _

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    bill N 0.087 0.105 0.25 0.346 ≤ 0.714712 * H N + 26956.8 * totalErr N := by
  rw [grid]
  have h := sum_le_sum (s := range 36) fun i hi ↦ sum_le_sum (s := range 192) fun j hj ↦
    tile hn he (mem_range.mp hi) (mem_range.mp hj)
  have hq := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at hq
  simp only [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hq (P13.hpos (above hn)).le)
    (by norm_num))

#print axioms analytic

/-- Each incidence leaves a composite cofactor, so prime quotients remain
available at exactly the same pair. -/
def region (N : ℕ) := box N 0.087 0.105 0.25 0.346
def composite (N p : ℕ) (x : ℕ × ℕ) :=
  mark x ∣ N-p ∧ ¬ ((N-p)/mark x).Prime

def amount (N p : ℕ) (x : ℕ × ℕ) :=
  if composite N p x then weight N x else 0

def row (N p : ℕ) := ∑ x ∈ region N, amount N p x
def third (N : ℕ) := ∑ x ∈ region N, weight N x * BP03.orderedActual N x

private theorem nnAmount (N p : ℕ) (x : ℕ × ℕ) : 0 ≤ amount N p x :=
  ite_nonneg (le_max_left _ _) le_rfl

theorem joint (N : ℕ) :
    (∑ p ∈ V20.survivors N, row N p) + third N ≤ bill N 0.087 0.105 0.25 0.346 := by
  unfold row third
  rw [sum_comm,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  have ha := (facts hr).2.2.2
  have hb := (facts hs).2.2.1
  have hne : x.1 ≠ x.2 := by intro h; rw [h] at ha; linarith only [ha,hb]
  let C := (V20.survivors N).filter fun p ↦ composite N p x
  have hd : Disjoint C (BP03.orderedHits N x) := by
    refine disjoint_left.mpr fun p hp hh ↦ ?_
    exact (mem_filter.mp hp).2.2 (mem_filter.mp (mem_filter.mp hh).1).2
  have hs' : C ∪ BP03.orderedHits N x ⊆ (V20.survivors N).filter fun p ↦ mark x ∣ N-p := by
    refine union_subset (fun _ hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩) ?_
    intro p hp
    obtain ⟨hv,hm⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
    rw [modulus,prod_pair hne] at hm
    exact mem_filter.mpr ⟨hv,hm⟩
  have hh := card_le_card hs'
  rw [card_union_of_disjoint hd] at hh
  unfold amount
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (weight N x),← mul_add,BP03.orderedActual,
    ← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (le_max_left _ _)

private theorem mono {a b : ℕ} (ha : a.Prime) (hab : a ≤ b) :
    size N a ≤ size N b :=
  div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast ha.pos)
    (by exact_mod_cast hab)) (Real.log_natCast_nonneg _)

private theorem mark_hit {t w : ℕ} (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hw : w.Prime) (he : N-p = r*s*t*w) : composite N p (r,s) := by
  rw [composite,he,mark]
  dsimp only
  rw [mul_assoc (r*s),Nat.mul_div_cancel_left _ (Nat.mul_pos hr.pos hs.pos)]
  exact ⟨dvd_mul_right _ _,Nat.not_prime_mul ht.ne_one hw.ne_one⟩

private theorem pair_mem (hv : p ∈ V20.survivors N) (hq : q.Prime)
    (hd : q ∣ N-p) (hl : a ≤ size N q) (hu : size N q < b) :
    q ∈ band N a b := by
  obtain ⟨hm,ht⟩ := mem_filter.mp hv
  have hp := (mem_filter.mp (mem_filter.mp hm).1).2
  have hqN := (Nat.le_of_dvd (zero_lt_one.trans ht.1) hd).trans_lt
    (Nat.sub_lt (zero_lt_one.trans (ht.1.trans_le (Nat.sub_le N p))) hp.pos)
  exact mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqN,hq⟩,
    F11.not_dvd_of_hit hm hq hd,hl,hu⟩

private theorem cover (hv : p ∈ V20.survivors N)
    (hr : r ∈ band N 0.087 0.105) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q.Prime ∧ 0.25 ≤ size N q ∧ composite N p (r,q)) :
    (∑ q ∈ S, weight N (r,q)) ≤ row N p := by
  rw [row,region,box,sum_product]
  refine le_trans ?_ (single_le_sum (f := fun r ↦ ∑ q ∈ band N 0.25 0.346, amount N p (r,q))
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ nnAmount _ _ _) hr)
  let T := S.filter fun q ↦ 0 < weight N (r,q)
  have ht : T ⊆ band N 0.25 0.346 := by
    intro q hq
    obtain ⟨h,hpos⟩ := mem_filter.mp hq
    obtain ⟨hp,hl,hh⟩ := hs q h
    have hd := dvd_trans (dvd_mul_left q r) hh.1
    refine pair_mem hv hp hd hl ?_
    have hw := (lt_max_iff.mp hpos).resolve_left (lt_irrefl _)
    change 0 < 3 - 8/3*size N r - 8*size N q - max 0 (0.2945-size N q) * (1000/283) at hw
    linarith only [hw,(facts hr).2.2.1,le_max_left (0:ℝ) (0.2945-size N q)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ ↦ nnAmount _ _ _))
  unfold T
  rw [sum_filter]
  refine sum_le_sum fun q hq ↦ ?_
  rw [amount,ite_eq_left (hs q hq).2.2]
  split
  · exact le_rfl
  exact le_of_not_gt ‹_›

def slice (N : ℕ) := (cells N).filter fun x ↦ ¬ size N x.2.1 < 0.25

def saving (N p : ℕ) (x : Side75A20.Cell) :=
  8 * (1 - size N (N-p) + max 0 (size N ((N-p)/(x.1*x.2.1*x.2.2)) - 0.346))

private theorem log_four {t w : ℕ} (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (hw : w.Prime) (he : N-p = r*s*t*w) :
    size N (N-p) = size N r + size N s + size N t + size N w := by
  have ar : (0:ℝ) < r := by exact_mod_cast hr.pos
  have as' : (0:ℝ) < s := by exact_mod_cast hs.pos
  have at' : (0:ℝ) < t := by exact_mod_cast ht.pos
  have aw : (0:ℝ) < w := by exact_mod_cast hw.pos
  unfold size
  rw [he,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    log_mul (by positivity) aw.ne',log_mul (by positivity) at'.ne',log_mul ar.ne' as'.ne',
    add_div,add_div,add_div]

private theorem price {t : ℕ} (hr : r ∈ J12a.band N 0)
    (hs : 0.25 ≤ size N s) (ht : 0.25 ≤ size N t) :
    0 < toll N (r,s,t) ∧
    toll N (r,s,t) ≤ 1 - (Base57.pay N s + Base57.pay N t) * (1000/283) := by
  obtain ⟨hl,hu⟩ := BM19.band_size hr
  unfold ordinary at hl
  have had : 0 < 0.178 + size N r := by linarith only [hl]
  have a : Base57.pay N s ≤ 0.0445 := max_le (by norm_num)
    (by unfold Base57.y; linarith only [hs])
  have b : Base57.pay N t ≤ 0.0445 := max_le (by norm_num)
    (by unfold Base57.y; linarith only [ht])
  have hp : 0 < (0.178 + size N r - Base57.pay N s - Base57.pay N t) /
      (0.178 + size N r) := div_pos (by linarith only [a,b,hl]) had
  dsimp only [toll,BN11.price]
  rw [max_eq_right hp.le]
  refine ⟨hp,(div_le_iff₀ had).mpr ?_⟩
  have hn : 0 ≤ Base57.pay N s + Base57.pay N t :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  linarith only [mul_le_mul_of_nonneg_right hu.le hn]

private theorem individual (N r q : ℕ) :
    3 - 8/3 * size N r - 8 * size N q - Base57.pay N q * (1000/283) ≤
      weight N (r,q) := le_max_right _ _

theorem point (hn : threshold ≤ N) {t : ℕ} (hx : (r,s,t) ∈ slice N)
    (hh : p ∈ hits N (r,s,t)) (hc : p ∈ Exceptions.clean N) :
    p ∈ V20.survivors N ∧ 0 < saving N p (r,s,t) ∧
      toll N (r,s,t) + saving N p (r,s,t) ≤ row N p := by
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  have hs' : 0.25 ≤ size N s := le_of_not_gt hs
  let w := (N-p)/(r*s*t)
  obtain ⟨pr,ps,pt,pw,_,hst,htw,_⟩ := Next75A08.factors hx hh
  change w.Prime at pw
  change t < w at htw
  have he : N-p = r*s*t*w := (Nat.mul_div_cancel' (mem_filter.mp hh).2.1).symm
  have hr : r ∈ J12a.band N 0 := (mem_product.mp (mem_filter.mp hx).1).1
  have ht' := hs'.trans (mono ps hst.le)
  have hw' := ht'.trans (mono pt htw.le)
  obtain ⟨hp,hprice⟩ := price hr hs' ht'
  obtain ⟨hfree,_,ha⟩ := Next75A08.recover hn hx hh hc
  change Base57.pay N w = 0 at hfree
  have hpos := R64A06.active_positive (ha hp)
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp hpos).1).1).1
  refine ⟨hv,?_,?_⟩
  · exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
      (sub_pos.mpr (BP19.size_lt_one (mem_filter.mp hpos).1)) (le_max_left _ _))
  obtain ⟨hl,hu⟩ := BM19.band_size hr
  unfold ordinary at hl
  have hband : r ∈ band N 0.087 0.105 := pair_mem hv pr
    (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (by linarith only [hl]) hu
  have h := cover hv hband {s,t,w} (by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact ⟨ps,hs',mark_hit pr ps pt pw he⟩
    · exact ⟨pt,ht',mark_hit pr pt ps pw (by rw [he]; ring)⟩
    · exact ⟨pw,hw',mark_hit pr pw ps pt (by rw [he]; ring)⟩)
  rw [sum_insert (by simp [hst.ne,(hst.trans htw).ne]),sum_pair htw.ne] at h
  have hz : 3 - 8/3 * size N r - 8 * size N w + 8 * max 0 (size N w - 0.346) ≤
      weight N (r,w) := by
    have hi := individual N r w
    rw [hfree] at hi
    rcases max_choice (0:ℝ) (size N w - 0.346) with e|e
    · rw [e]; linarith only [hi]
    rw [e]
    have hn' : 0 ≤ weight N (r,w) := le_max_left _ _
    linarith only [hl,hn']
  change toll N (r,s,t) + 8 * (1 - size N (N-p) + max 0 (size N w - 0.346)) ≤ _
  linarith only [h,individual N r s,individual N r t,hz,log_four pr ps pt pw he,hprice]

#print axioms point

def gain (N : ℕ) :=
  ∑ p ∈ Exceptions.clean N, ∑ x ∈ slice N, if p ∈ hits N x then saving N p x else 0

theorem gain_nonneg (hn : threshold ≤ N) : 0 ≤ gain N := by
  refine sum_nonneg fun p hp ↦ sum_nonneg fun x hx ↦ ?_
  split
  · rename_i hh
    exact (point hn hx hh hp).2.1.le
  exact le_rfl

theorem third_nonneg (N : ℕ) : 0 ≤ third N :=
  sum_nonneg fun _ _ ↦ mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

theorem transfer (hn : threshold ≤ N) :
    Next75A08.large N 0.25 + gain N + third N ≤
      bill N 0.087 0.105 0.25 0.346 + H N / 10^107 := by
  let F := fun p ↦ ∑ x ∈ slice N, if p ∈ hits N x then toll N x else 0
  have eq : Next75A08.large N 0.25 = ∑ p ∈ primes N, F p := by
    unfold Next75A08.large F
    rw [sum_comm (s := primes N)]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact congrArg (fun z : Finset ℕ ↦ (z.card:ℝ)*toll N x) (by
      ext p
      rw [mem_filter]
      exact ⟨fun h ↦ ⟨(mem_filter.mp h).1,h⟩,fun h ↦ h.2⟩)
  have ho : (∑ p ∈ primes N \ Exceptions.clean N, F p) ≤ H N / 10^107 := by
    have h : ∀ p, F p ≤ Next75A08.row N p := fun p ↦
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ ↦ ite_nonneg (le_max_left _ _) le_rfl)
    have he := Next75A08.upper hn
    rw [Next75A08.exact_gap hn] at he
    exact (sum_le_sum fun p _ ↦ h p).trans (le_of_add_le_add_left he)
  have hm : (∑ p ∈ Exceptions.clean N, F p) + gain N ≤
      ∑ p ∈ V20.survivors N, row N p := by
    have ht : (∑ p ∈ Exceptions.clean N,
        if p ∈ V20.survivors N then row N p else 0) ≤
        ∑ p ∈ V20.survivors N, row N p := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ nnAmount _ _ _)
    rw [gain,← sum_add_distrib]
    refine le_trans (sum_le_sum fun p hp ↦ ?_) ht
    unfold F
    rw [← sum_add_distrib]
    by_cases h : ∃ x ∈ slice N, p ∈ hits N x
    · obtain ⟨x,hx,hh⟩ := h
      obtain ⟨hv,_,hb⟩ := point hn hx hh hp
      rw [sum_eq_single_of_mem _ hx,ite_eq_left hh,ite_eq_left hh,ite_eq_left hv]
      · exact hb
      intro y hy hne
      have hk : p ∉ hits N y := fun h ↦ hne
        (Next75A08.unique (mem_filter.mp hy).1 h (mem_filter.mp hx).1 hh)
      rw [ite_eq_right hk,ite_eq_right hk,add_zero]
    rw [sum_eq_zero]
    · exact ite_nonneg (sum_nonneg fun _ _ ↦ nnAmount _ _ _) le_rfl
    intro x hx
    have hh : p ∉ hits N x := fun hk ↦ h ⟨x,hx,hk⟩
    rw [ite_eq_right hh,ite_eq_right hh,add_zero]
  rw [eq,← sum_sdiff (show Exceptions.clean N ⊆ primes N from sdiff_subset)]
  linarith only [ho,hm,joint N]

/-- A simultaneous bound, charging each ordered four-prime hit once at
its original weight and retaining both the rank-three and product savings. -/
theorem finite (hn : threshold ≤ N) (he : Even N) :
    Next75A08.large N 0.25 + gain N + third N ≤
      0.714712 * H N + 26956.8 * totalErr N + H N / 10^107 :=
  (transfer hn).trans (add_le_add (analytic hn he) le_rfl)

theorem upper (hn : threshold ≤ N) (he : Even N) :
    Next75A08.large N 0.25 ≤
      0.714712 * H N + 26956.8 * totalErr N + H N / 10^107 := by
  linarith only [finite hn he,gain_nonneg hn,third_nonneg N]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Next75A08.large N 0.25 + gain N + third N < 0.714712000001 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [finite hn he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms transfer
#print axioms upper
#print axioms eventual
#print axioms finite
end Article169.A76N08
