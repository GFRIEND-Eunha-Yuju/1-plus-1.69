import Count96
import A96N20

/-! Re-evaluate the two high cross columns at the wide radius.
The original quadrature tiles remain disjoint in each column.  The
increase is proved for the ideal price before a single transfer on
the union of the tiles of each column. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.A97N20
open Finset Real Sift Charge55 Duo55 GoldbachBelowTwo.Sieve
open V04 (size)
open A95N06.Edge (Side pts ok box area axis)
open A94N09 (step envelope scale scale_ge)
open A92N11 (rad)
open A96N06.Triangle (Admissible)
open private Article169.A95N06.Edge.ker Article169.A95N06.Edge.cert
  Article169.A95N06.Edge.total Article169.A95N06.Edge.separate from A95N06
open private Article169.A96N06.Triangle.cross_eq Article169.A96N06.Triangle.cert
  Article169.A96N06.Triangle.total from A96N06
open private Article169.R66A14.X Article169.R66A14.x0 Article169.R66A14.level
  Article169.R66A14.ps Article169.R66A14.ap from R66A14
open private Article169.R66A17.bounds from R66A17
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.acts
  Article169.BQ16.apart from Route60.Q16
open private Article169.BP08.eps_le from Route59.P08
open private Article169.R70A12.pre_bound from R70A12
open private Article169.B90N11.transport from B90N11
open private Article169.BQ11.product_eq from Route60.Q11
open private Article169.BQ11.poly_le from Route60.Q11
local notation "X" => Article169.R66A14.X
local notation "ker" => Article169.A95N06.Edge.ker
variable {N p q j : ℕ} {t : Finset ℕ}
attribute [local irreducible] Mertens52.eps

def line (u : ℝ) := 0.00001642998 - 0.000029505118 * (u-2.1)
def arg (r s : Side) : ℚ := (0.499899999999-(r.a+s.a))*11.49
def rate (r s : Side) : ℚ := 0.00001642998 - 0.000029505118 * (arg r s-2.1)
def bump (r s : Side) : ℚ := rate r s * ((r.u+r.v)*(s.u+s.v))

theorem tangent {u : ℝ} (hl : 2 ≤ u) (hu : u ≤ 2.23) :
    0 ≤ line u ∧ line u * u ≤ 3.5621448359457 * (step / (u-1) - envelope u * step) := by
  have hs : 0 < step := by norm_num [step]
  have hp : 0 < u-1 := by linarith
  have hp' : 0 < u := by linarith
  have h1 : step * ((220 - (u-1)*100)/121) ≤ step / (u-1) := by
    rw [le_div_iff₀ hp]
    linarith only [mul_nonneg hs.le (sq_nonneg (u-2.1))]
  have h2 : 1.2612 * ((420-u*100)/441) ≤ 1.2612/u := by
    rw [le_div_iff₀ hp']
    linarith only [sq_nonneg (u-2.1)]
  have he : envelope u ≤ 2/3 - 1.2612/u :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  unfold step at h1 ⊢
  unfold line
  constructor
  · linarith only [hu]
  linarith only [h1,h2,he,sq_nonneg (u-2.1),hl,hu]

theorem radius_level {v : ℝ} (hn : threshold ≤ N)
    (hm : (N:ℝ)^v = modulus t) (hv : v ≤ 0.325834) :
    Kernel53.level N ordinary (rad N t) = rad N t ∧
    log (Kernel53.level N ordinary (rad N t)) / log (Core53.z N ordinary) =
      (0.499899 - v)*11.49 + step := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have hd : ordinary ≤ 0.499899999999 - v := by unfold ordinary at *; linarith only [hv]
  rw [Kernel53.level,rad,R70A12.wide,← hm,← rpow_sub h0,Core53.z,
    max_eq_right (rpow_le_rpow_of_exponent_le hN.le hd),log_rpow h0,log_rpow h0]
  refine ⟨rfl,?_⟩
  rw [div_eq_iff (mul_pos (by norm_num [ordinary]) (log_pos hN)).ne',ordinary,step]
  ring

theorem price_gain {v u : ℝ} (hn : threshold ≤ N) (hm : (N:ℝ)^v = modulus t)
    (hv : v ≤ 0.325834) (hb : (0.499899-v)*11.49 + step ≤ u) (hu : u ≤ 2.23) :
    Kernel53.factor false N ordinary (BE07.radius N t) + line u ≤
      Kernel53.factor false N ordinary (rad N t) := by
  have hl : 2 ≤ (0.499899-v)*11.49 := by linarith only [hv]
  have gl := tangent (show 2 ≤ u by unfold step at hb; linarith only [hl,hb]) hu
  have h := (Article169.R66A14.level hn hm rfl (one_le_two.trans hl)).2
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,h,(radius_level hn hm hv).2]
  linarith only [A94N09.slope hl hb (by linarith only [hu]) gl.1 gl.2]

def bill (N : ℕ) (t : Finset ℕ) :=
  Article169.BQ16.acts N t + BG08.loss N (rad N) t
def cost (N : ℕ) (z : ℕ × ℕ) := bill N {z.1,z.2}

theorem support (hn : threshold ≤ N) (ht : Admissible N t) :
    (modulus t:ℝ) * T04.width N ordinary (rad N t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
    (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
  obtain ⟨_,_,v,hm,hv⟩ := ht
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : 0 < (modulus t:ℝ) := hm ▸ rpow_pos_of_pos (zero_lt_one.trans hN) v
  refine ⟨?_,hm.ge.trans (rpow_le_rpow_of_exponent_le hN.le (by linarith only [hv]))⟩
  change (modulus t:ℝ) * (T17.pre N ordinary * Kernel53.level N ordinary (rad N t)) ≤ _

  rw [(radius_level hn hm hv).1,rad,R70A12.wide,mul_left_comm,mul_div_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_right (Article169.R70A12.pre_bound hn) (by positivity)).trans_eq ?_
  rw [← rpow_add (zero_lt_one.trans hN)]
  norm_num

theorem transfer {S : Finset (Finset ℕ)}
    (hn : threshold ≤ N) (he : Even N) (hs : ∀ t ∈ S, Admissible N t) :
    (∑ t ∈ S, BG08.loss N (rad N) t) ≤ 4.902e-12 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hb (t : Finset ℕ) (_ : t ∈ S) :
      |T04.beta false N ordinary (rad N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have hh := Article169.B90N11.transport (s := S) (D := rad N)
    a hn he (fun t ht => (support hn (hs t ht)).1)
    (fun t ht => by rw [(hs t ht).1]; decide)
    (fun t ht => (hs t ht).2.1)
    (fun t ht => (support hn (hs t ht)).2)
    (fun _ => false) hb
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  refine hh.trans ?_
  linarith only [ha,hm,P13.hpos (above hn)]

def outside (N j : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∑ t ∈ Article169.BQ16.keys N 0 j \ S.image (fun z ↦ ({z.1,z.2} : Finset ℕ)),
    Article169.BQ16.acts N t

theorem outside_nn (N j : ℕ) (S : Finset (ℕ × ℕ)) : 0 ≤ outside N j S := by
  refine sum_nonneg fun t _ => ?_
  unfold Article169.BQ16.acts
  rw [← Prime55.count_eq]
  exact Nat.cast_nonneg _

theorem paid (hj : j = 11 ∨ j = 12) (hn : threshold ≤ N) (he : Even N) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ J12a.band N 0 ×ˢ J12a.band N j)
    (hc : ∀ z ∈ S, size N z.1 + size N z.2 ≤ 0.325834) :
    (∑ z ∈ S, cost N z) + outside N j S ≤ BQ16.cross N 0 j + 4.902e-12 * H N := by
  let f := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hi : Set.InjOn f ↑S := (Article169.BQ16.inject (by omega : 0 ≠ j) N).mono hs
  have hsub : S.image f ⊆ Article169.BQ16.keys N 0 j := image_mono f hs
  have ha : ∀ t ∈ S.image f, Admissible N t := by
    intro t ht
    have hb : t ∈ Anchor57.bag N j := by
      rw [Anchor57.bag,Article169.BQ11.product_eq N (by omega : 1 ≤ j)]
      exact hsub ht
    have hfit := BM06.eligible hn (by omega : j < 16) hb
    obtain ⟨⟨p,q⟩,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp (hs hz)
    have hpq := Article169.BQ16.apart (by omega : 0 ≠ j) hp hq
    have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
    refine ⟨card_eq_two.mpr ⟨p,q,hpq,rfl⟩,⟨_,hfit⟩,size N p + size N q,?_,hc _ hz⟩
    change (N:ℝ) ^ _ = (modulus {p,q}:ℝ)
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hpq,Nat.cast_mul]
  have hact : (∑ t ∈ S.image f, Article169.BQ16.acts N t) + outside N j S = BQ16.cross N 0 j := by
    rw [Article169.A96N06.Triangle.cross_eq hn (by omega : 0 ≠ j),add_comm]
    exact sum_sdiff hsub
  have heq : (∑ t ∈ S.image f, Article169.BQ16.acts N t) +
      (∑ t ∈ S.image f, BG08.loss N (rad N) t) = ∑ z ∈ S, cost N z := by
    rw [← sum_add_distrib,sum_image hi]
    rfl
  linarith only [hact,heq,transfer hn he ha]

#print axioms paid
#print axioms price_gain

theorem mass_side (hn : threshold ≤ N) {s : Side} (hs : ok s) :
    ((s.u+s.v:ℚ):ℝ) ≤ ∑ p ∈ pts N s, Z13.a p := by
  obtain ⟨ha,hab,hb,_,_,hL,_⟩ := hs
  have ha' : 0.08 ≤ (s.a:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr ha
  have hab' : (s.a:ℝ) < s.b := Rat.cast_lt.mpr hab
  have h1 : 2 ≤ ((s.b/s.a+1:ℚ):ℝ) := by
    push_cast
    have h := (one_le_div (by linarith only [ha'] : 0 < (s.a:ℝ))).mpr hab'.le
    linarith only [h]
  have h := (Rat.cast_le (K:=ℝ)).mpr hL |>.trans (Article169.BQ11.poly_le h1)
  push_cast at h
  rw [add_sub_cancel_right] at h
  rw [Rat.cast_add]
  exact (le_sub_iff_add_le.mpr h).trans (BD11.interval_lower hn
    (show 0.01 ≤ (s.a:ℝ) by linarith) hab'.le (by exact_mod_cast hb))

def base (N : ℕ) (z : ℕ × ℕ) :=
  X N * (ker (size N z.1) (size N z.2) * Z13.a z.2 * Z13.a z.1)
def addend (N : ℕ) (r s : Side) (z : ℕ × ℕ) :=
  X N * ((rate r s:ℝ) * (Z13.a z.2 * Z13.a z.1))

theorem tile_base (hn : threshold ≤ N) (he : Even N) {r s : Side}
    (hr : ok r) (hs : ok s) (hh : (r.b:ℝ) + s.b ≤ 0.325834) :
    X N * (area r s:ℝ) ≤ ∑ z ∈ box N r s, base N z := by
  have ha : 0.08 ≤ (r.a:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr.1
  have hb := (Rat.cast_lt (K:=ℝ)).mpr hr.2.1
  have lu := A95N06.Edge.lower hn hs ha (by linarith only [hh,hb])
  have lv := A95N06.Edge.lower hn hs (ha.trans hb.le) hh
  have hu := mul_le_mul_of_nonneg_left lu (Rat.cast_nonneg.mpr hr.2.2.2.1)
  have hv := mul_le_mul_of_nonneg_left lv (Rat.cast_nonneg.mpr hr.2.2.2.2.1)
  unfold area A95N06.Edge.box
  push_cast
  rw [sum_product,sum_comm]
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hv) (Article169.R66A14.x0 he)).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq' := (Article169.R66A17.bounds hn (a:=(s.a:ℝ)) (b:=(s.b:ℝ)) (mem_filter.mp hq).1).2.2
  have hq0 : 0 ≤ Z13.a q := one_div_nonneg.mpr (sub_nonneg.mpr
    (by exact_mod_cast (Article169.R66A17.bounds hn (a:=(s.a:ℝ)) (b:=(s.b:ℝ)) (mem_filter.mp hq).1).1.one_le))
  have ax := mul_le_mul_of_nonneg_right
    (axis hn hr (x:=size N q) (by linarith only [hh,hq'])) hq0
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ax (Article169.R66A14.x0 he)).trans ?_)
  · unfold Article169.A95N06.Edge.ker
    rw [add_comm (r.a:ℝ) (size N q),add_comm (r.b:ℝ) (size N q)]
    ring
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun p hp => ?_
  unfold base Article169.A95N06.Edge.ker
  dsimp only
  rw [add_comm (size N q)]
  exact le_of_eq (by ring)

theorem rate_eq (r s : Side) : (rate r s:ℝ) = line (arg r s) := by
  unfold rate line
  push_cast
  rfl

theorem tile_bump (hn : threshold ≤ N) (he : Even N) {r s : Side}
    (hr : ok r) (hs : ok s) (hu : (arg r s:ℝ) ≤ 2.23) :
    X N * (bump r s:ℝ) ≤ ∑ z ∈ box N r s, addend N r s z := by
  have ha : 0 ≤ (rate r s:ℝ) := by rw [rate_eq,line]; linarith only [hu]
  have h₁ := mass_side hn hr
  have h₂ := mass_side hn hs
  have hr' : 0 ≤ ((r.u+r.v:ℚ):ℝ) := Rat.cast_nonneg.mpr (add_nonneg hr.2.2.2.1 hr.2.2.2.2.1)
  have hs' : 0 ≤ ((s.u+s.v:ℚ):ℝ) := Rat.cast_nonneg.mpr (add_nonneg hs.2.2.2.1 hs.2.2.2.2.1)
  rw [bump,Rat.cast_mul,Rat.cast_mul,A95N06.Edge.box,sum_product]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ hs' (hr'.trans h₁)) ha) (Article169.R66A14.x0 he)).trans_eq ?_
  rw [sum_mul,mul_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum,mul_sum,mul_sum]
  exact sum_congr rfl fun q _ => by unfold addend; dsimp only; ring

theorem point (hn : threshold ≤ N) (he : Even N) {r s : Side}
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N j) (hne : 0 ≠ j)
    (h : size N p + size N q ≤ 0.325834) (hl : (r.a:ℝ) + s.a ≤ size N p + size N q)
    (hu : (arg r s:ℝ) ≤ 2.23) :
    base N (p,q) + addend N r s (p,q) ≤ cost N (p,q) := by
  have hpq := Article169.BQ16.apart hne hp hq
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hm : (N:ℝ)^(size N p + size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,prod_pair hpq,Nat.cast_mul]
  have hd := (Article169.R66A14.level hn hm rfl (by linarith only [h])).2
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hpq]
  have hf : ker (size N p) (size N q) + (rate r s:ℝ) ≤
      Kernel53.factor false N ordinary (rad N {p,q}) := by
    rw [rate_eq]
    refine (add_le_add ?_ le_rfl).trans (price_gain hn hm h ?_ hu)
    · simp only [Article169.A95N06.Edge.ker,Kernel53.factor,Bool.false_eq_true,ite_false,hd]
      exact sub_le_sub le_rfl Article169.BP08.eps_le
    · unfold arg step
      push_cast
      linarith only [hl]
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  have hprice : base N (p,q) + addend N r s (p,q) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (rad N {p,q}) (T09.X N) := by
    refine le_trans (le_of_eq ?_) (hw.trans_eq ?_)
    · unfold base addend; dsimp only; ring
    rw [← hv]
    unfold Article169.R66A14.X Ideal53.price
    ring
  refine hprice.trans (sub_le_iff_le_add.mp (le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus {p,q}) (rad N {p,q})).1))
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

#print axioms point
#print axioms tile_bump
#print axioms tile_base

def window (N n : ℕ) (T : ℕ → Side × Side) :=
  (range n).biUnion fun i => box N (T i).1 (T i).2

def separated (T : ℕ → Side × Side) (i l : ℕ) : Prop :=
  (T i).1.b ≤ (T l).1.a ∨ (T i).2.b ≤ (T l).2.a ∨ (T l).2.b ≤ (T i).2.a

theorem bounds (hn : threshold ≤ N) {r s : Side} {z : ℕ × ℕ} (hz : z ∈ box N r s) :
    (r.a:ℝ)+s.a ≤ size N z.1 + size N z.2 ∧ size N z.1 + size N z.2 ≤ (r.b:ℝ)+s.b := by
  obtain ⟨hp,hq⟩ := mem_product.mp hz
  obtain ⟨_,hl,hu⟩ := Article169.R66A17.bounds hn (a:=(r.a:ℝ)) (b:=(r.b:ℝ)) (mem_filter.mp hp).1
  obtain ⟨_,hl',hu'⟩ := Article169.R66A17.bounds hn (a:=(s.a:ℝ)) (b:=(s.b:ℝ)) (mem_filter.mp hq).1
  exact ⟨add_le_add hl hl',add_le_add hu.le hu'.le⟩

theorem mixed (hn : threshold ≤ N) (he : Even N) (hj : j = 11 ∨ j = 12)
    (n : ℕ) (T : ℕ → Side × Side)
    (hfit : ∀ i ∈ range n, ok (T i).1 ∧ ok (T i).2 ∧
      box N (T i).1 (T i).2 ⊆ J12a.band N 0 ×ˢ J12a.band N j ∧
      0.30675 ≤ (T i).1.a + (T i).2.a ∧ (T i).1.b + (T i).2.b ≤ 0.325834 ∧
      ∀ l ∈ range n, i < l → separated T i l)
    {a b : ℚ} (ha : a ≤ ∑ i ∈ range n, area (T i).1 (T i).2)
    (hb : b ≤ ∑ i ∈ range n, bump (T i).1 (T i).2) :
    ((a+b:ℚ):ℝ) * BE11.base N + outside N j (window N n T) ≤
      BQ16.cross N 0 j + 4.902e-12 * H N := by
  let F := fun i ↦ box N (T i).1 (T i).2
  have aux {i l : ℕ} (hi : i ∈ range n) (hl : l ∈ range n) (h : i < l) :
      Disjoint (F i) (F l) := by
    refine disjoint_left.mpr fun z h1 h2 ↦ ?_
    obtain ⟨p,q⟩ := mem_product.mp h1
    obtain ⟨r,s⟩ := mem_product.mp h2
    rcases (hfit i hi).2.2.2.2.2 l hl h with hx|hy|hy
    · exact Article169.A95N06.Edge.separate hn hx p r
    · exact Article169.A95N06.Edge.separate hn hy q s
    · exact Article169.A95N06.Edge.separate hn hy s q
  have hd : Set.PairwiseDisjoint (↑(range n)) F := by
    intro i hi l hl h
    rcases lt_or_gt_of_ne h with h|h
    · exact aux hi hl h
    · exact (aux hl hi h).symm
  have hsub : window N n T ⊆ J12a.band N 0 ×ˢ J12a.band N j := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact (hfit i hi).2.2.1 hz
  have hh (i : ℕ) (hi : i ∈ range n) : ((T i).1.b:ℝ) + (T i).2.b ≤ 0.325834 := by
    simpa using (Rat.cast_le (K:=ℝ)).mpr (hfit i hi).2.2.2.2.1
  have hc : ∀ z ∈ window N n T, size N z.1 + size N z.2 ≤ 0.325834 := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact (bounds hn hz).2.trans (hh i hi)
  refine le_trans (add_le_add ?_ le_rfl) (paid hj hn he hsub hc)
  have h := (Rat.cast_le (K:=ℝ)).mpr (add_le_add ha hb)
  rw [Rat.cast_add (∑ i ∈ range n, area (T i).1 (T i).2),Rat.cast_sum,Rat.cast_sum,← sum_add_distrib] at h
  rw [window,sum_biUnion hd,mul_comm]
  refine (mul_le_mul_of_nonneg_left h (Article169.R66A14.x0 he)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hr,hs,hb,hl,_,_⟩ := hfit i hi
  have hu : (arg (T i).1 (T i).2:ℝ) ≤ 2.23 := by
    have h1 := (Rat.cast_le (K:=ℝ)).mpr hl
    unfold arg
    push_cast at h1 ⊢
    linarith only [h1]
  rw [mul_add]
  refine (add_le_add (tile_base hn he hr hs (hh i hi)) (tile_bump hn he hr hs hu)).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hp,hq⟩ := mem_product.mp (hb hz)
  exact point hn he hp hq (by omega) ((bounds hn hz).2.trans (hh i hi)) (bounds hn hz).1 hu

local notation "T₁" => A95N06.Edge.tiles
local notation "T₂" => A96N06.Triangle.tiles

set_option maxHeartbeats 80000000 in
theorem bump11 : 0.00000011000013834363820087906 ≤
    ∑ i ∈ range 510, bump (T₁ i).1 (T₁ i).2 := by decide +kernel

set_option maxHeartbeats 80000000 in
theorem bump12 : 0.00000003543890258913247593672 ≤
    ∑ i ∈ range 444, bump (T₂ i).1 (T₂ i).2 := by decide +kernel

#print axioms mixed
#print axioms bump11
#print axioms bump12

def refund11 (N : ℕ) := outside N 11 (window N 510 T₁)
def refund12 (N : ℕ) := outside N 12 (window N 444 T₂)

theorem mix011 (hn : threshold ≤ N) (he : Even N) :
    0.00091540439991342277820087906 * BE11.base N + refund11 N ≤
      BQ16.cross N 0 11 + 4.902e-12 * H N := by
  have h := mixed hn he (j:=11) (by decide) 510 T₁ (by
    intro i hi
    obtain ⟨hr,hs,hf,hd⟩ := Article169.A95N06.Edge.cert i hi
    refine ⟨hr,hs,A95N06.Edge.subset hn hf,?_,hf.2.2.2.2,hd⟩
    linarith only [hf.1,hf.2.2.1]) Article169.A95N06.Edge.total bump11
  rw [show (((0.00091529439977507914 + 0.00000011000013834363820087906:ℚ):ℝ)) =
    0.00091540439991342277820087906 by norm_num] at h
  exact h

theorem mix012 (hn : threshold ≤ N) (he : Even N) :
    0.00011610262173205010247593672 * BE11.base N + refund12 N ≤
      BQ16.cross N 0 12 + 4.902e-12 * H N := by
  have h := mixed hn he (j:=12) (by decide) 444 T₂ (by
    intro i hi
    obtain ⟨hr,hs,hf,hd⟩ := Article169.A96N06.Triangle.cert i hi
    refine ⟨hr,hs,A96N06.Triangle.subset hn hf,?_,hf.2.2.2.2,hd⟩
    linarith only [hf.1,hf.2.2.1]) Article169.A96N06.Triangle.total bump12
  rw [show (((0.00011606718282946097 + 0.00000003543890258913247593672:ℚ):ℝ)) =
    0.00011610262173205010247593672 by norm_num] at h
  exact h

theorem cross_lower (hn : threshold ≤ N) (he : Even N) :
    0.00149799537162131143319 * scale N + refund12 N < BQ16.cross N 0 12 := by
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  linarith only [mix012 hn he,hb,scale_ge hn,P13.hpos (above hn)]

#print axioms mix011
#print axioms mix012
#print axioms cross_lower

open Anchor57
open A90N18 (Y marksAt wing)
open A92N06.Extra (more pairAt)
open A92N08 (liftUnits)
open Clip90 (saved)
open Tail90 (tailT)
open B90N08 (cross crossAt units)
open Union92 (extraAt liftAt liftSum crowded hit)
open BQ16 (countAt)
open Full96 (enlarged budget)
open private Article169.A96N06.occupancy Article169.A96N06.split_band from A96N06

/- Keep the old lift on rows untouched by column 12. On the other
rows charge units at the new occupancy, deducting what was already paid. -/
def energyUnits (a b c : ℕ) :=
  if a = 0 ∨ c = 0 then liftUnits a b
  else units a (b+c) - units a b + liftUnits a (b+c)

def rowEnergy (N p : ℕ) : ℝ :=
  energyUnits (start N p).card (more N p) (countAt N p 12)
def energy (N : ℕ) := ∑ p ∈ V20.survivors N, rowEnergy N p
theorem energy_nn (N : ℕ) : 0 ≤ energy N := sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem table :
    ∀ a ∈ range 12, ∀ b ∈ range 10, ∀ c ∈ range 10, 0 < a → 0 < c →
      100*a+120*(b+c)+100*c ≤ 1148 →
      12*(2*a.choose 2 + a*b) + 12*(a*c) + 2*units a b + 2*energyUnits a b c ≤
        12*(a + 3*(a+(b+c)-2) + 7*a.choose 4 + (if a = 4 ∧ 6 ≤ b then 1 else 0)) := by
  decide +kernel

theorem multi_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    enlarged N p + (if p ∈ wing N Y then (1:ℝ) else 0) + extraAt N p / 6 + rowEnergy N p / 6 ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by

  have old := Union92.multi_row hn hp
  by_cases ha : (start N p).card = 0
  · simpa [enlarged,ha,rowEnergy,energyUnits,liftAt] using old
  by_cases hc : countAt N p 12 = 0
  · simpa [enlarged,hc,rowEnergy,energyUnits,liftAt] using old
  have hb := budget hp
  have ho := Article169.A96N06.occupancy hn hp
  rw [Article169.A96N06.split_band] at hb ho
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) (countAt N p 12) (mem_range.mpr (by omega))
    (by omega) (by omega) hb
  have hw : p ∉ wing N Y := by
    intro hw
    have hh : marksAt N p Y = 1 := (mem_filter.mp hw).2
    omega
  have hx : (start N p).card + (more N p + countAt N p 12) - 2 ≤ Anchor90.excess N p :=
    Nat.sub_le_sub_right ho _
  have hr := (Nat.cast_le (α:=ℝ)).mpr ht
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at hr
  unfold enlarged pairAt extraAt hit rowEnergy
  rw [ite_eq_right hw,ite_eq_right (show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1)]
  linarith only [hr,Nat.cast_le (α:=ℝ) |>.mpr hx]

theorem combined (hn : threshold ≤ N) :
    (A90N08.pairs N + BQ16.cross N 0 11 + 1 * BQ16.cross N 0 12) +
      ((wing N Y).card:ℝ) + cross N / 6 + energy N / 6 ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp ↦ multi_row hn hp
  unfold Anchor90.excess at h
  unfold saved cross crowded energy
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',BM13.count] at h
  have hm : ∑ p ∈ V20.survivors N, B90N08.crossAt N p ≤
      ∑ p ∈ V20.survivors N, (units (start N p).card (more N p):ℝ) := by
    refine sum_le_sum fun p _ => Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 ?_))
    rw [more,sum_range_succ]
    exact Nat.le_add_right _ _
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
  unfold extraAt at h
  exact le_trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hm (by norm_num))) le_rfl) h


#print axioms combined

open A92N18 (scored)
open Reverse92 (score)
open Best93 (anchorCredit reserve credit)
open B90N16 (spare)
open B90N07 (cleanTwo)
open A95N16 (earned)
open A95N17 (higher unusedPrice)
open B95N09 (extra recovered)
open Full96 (savedCredit increment)
open private Article169.Next75A17.fee from Next75A17

/- The wide transfer for column 11 replaces the old cell bound. Its
4.902e-12 loss is charged separately, and the first ten cells are left
at their measured values. -/
theorem pairs (hn : threshold ≤ N) (he : Even N) :
    0.1335124925132254668117 * BE11.base N + 4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N + 6 * earned N + 0.000001419254165516881536 * scale N +
      refund11 N ≤ A90N08.pairs N + BQ16.cross N 0 11 := by
  have h00 : 0.01651472386280223624 * BE11.base N +
      2 * A78N17.plus00 N + A93N09.excess N - Article169.Next75A17.fee N 0 = BQ16.diag N 0 := by
    unfold A93N09.excess A93N09.benchmark BE11.base
    ring
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A90N08.pairs earned
  linarith only [mix011 hn he,hw,h00,A93N09.fee_le N,hb,scale_ge hn,P13.hpos (above hn)]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.52648880220538651360 * H N + 6.52648880221028651460 * (H N / log N + higher N) +
      4/3 * A78N17.plus00 N + anchorCredit N + 2 * unusedPrice N + 2 * earned N +
      (0.000001419254165516881536 * scale N + refund11 N)/3 <
      scored N + BQ16.cross N 0 11 / 3 := by
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh (i : ℕ) : 0 ≤ H N / log N ^ i := by positivity
  unfold scored Best93.anchorCredit unusedPrice higher
  linarith only [A95N17.joint_cut hn he,pairs hn he,B90N06.corrected hn he,
    A93N16.base_six hn he,hp,div_nonneg hp.le hl,hh 2,hh 3,hh 4,hh 5]

def bonus (N : ℕ) := (refund11 N + refund12 N) / 6 + energy N / 36

theorem bonus_nn (N : ℕ) : 0 ≤ bonus N :=
  add_nonneg (div_nonneg (add_nonneg (outside_nn _ _ _) (outside_nn _ _ _)) (by norm_num))
    (div_nonneg (energy_nn N) (by norm_num))

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657999646470980 * H N + reserve N - liftSum N / 36 + earned N + extra N +
      (0.000001419254165516881536 + 0.00149799537162131143319) * scale N / 6 + bonus N) +
      2 * H N / 10^107 < score N := by
  unfold bonus score Best93.reserve Best92.reserve extra recovered A95N17.extra A95N20.gain
  have h := anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh : 0 ≤ higher N := by unfold higher; positivity
  linarith only [h,combined hn,cross_lower hn he,A96N20.switch_total hn he,
    hp,div_nonneg hp.le hl,hh]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470980 * H N + credit N - liftSum N / 36 + earned N + extra N +
      (0.000001419254165516881536 + 0.00149799537162131143319) * scale N / 6 + bonus N <
        (D12 N:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem chen_full (hn : threshold ≤ N) (he : Even N) :
    0.7668319522452052330365 * H N + savedCredit N + bonus N +
      0.0002516678044443906365 * (H N / log N) < (D12 N:ℝ) := by
  have h := signed hn he
  have hc := Full96.credit_floor hn he
  have hearn := A96N16.earned_floor hn he
  unfold scale at h hc hearn
  unfold savedCredit A96N15.remainder
  linarith only [h,hc,hearn,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.7668319522452052330365 * H N + savedCredit N < (D12 N:ℝ) := by
  linarith only [chen_full hn he,bonus_nn N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.7668319522452052330365 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (Full96.saved_nn hn he)) (chen hn he)

theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      ((A95N02.far N).card + B95N09.refund N + savedCredit N + bonus N -
        2.086593895698164064660020357660792 * H N) < (D b170 N:ℝ) := by
  have h := chen_full hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,B95N09.two_price hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms pairs
#print axioms bonus_nn
#print axioms signed
#print axioms chen_full
#print axioms chen
#print axioms d12
#print axioms far_margin

theorem log_cut :
    log ((1-0.4760549399085701146769787)/0.4760549399085701146769787) ≤
      0.0958535641234006538198583 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.4760549399085701146769787) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem log_pos_cut :
    log ((1-0.4760548326782528770327510)/0.4760548326782528770327510) ≤
      0.0958539940306506538208064 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.4760548326782528770327510) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (0.000003439258 + 9.439e-19) * H N +
      A90N09.refund N 0.4760549399085701146769787 / 2 < (D 0.908597057534042195 N:ℝ) := by
  have h : 0.7668319522452052330365 * H N < (D12 N:ℝ) := by
    exact d12 hn he
  rw [P01.split 0.908597057534042195,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908597057534042195)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,hu,P13.hpos (above hn)]

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    9.363e-19 * H N < (D 0.908596666921663796 N:ℝ) := by
  have h : 0.7668319522452052330365 * H N < (D12 N:ℝ) := by
    exact d12 hn he
  rw [P01.split 0.908596666921663796,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.908596666921663796)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_pos_cut
  linarith only [h,hu,P13.hpos (above hn),A90N09.refund_nn hn 0.4760548326782528770327510]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.908597057534042195 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn),
    A90N09.refund_nn hn 0.4760549399085701146769787]

theorem integer_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (Integer91.count 908597057534042195 1000000000000000000 N:ℝ) := by
  rw [← Integer91.count_eq (by decide : 0 < 1000000000000000000),
    show ((908597057534042195:ℕ):ℝ)/((1000000000000000000:ℕ):ℝ) = 0.908597057534042195 by norm_num]
  exact explicit_count N he hn

theorem one_plus_1p908597057534042195 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908597057534042195 N := by
  have h := explicit_count N he hn
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h] at h
  exact Chen89.standard hn (by norm_num) h

theorem one_plus_1p908596666921663796 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.908596666921663796 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms count
#print axioms count_pos
#print axioms explicit_count
#print axioms integer_count
#print axioms one_plus_1p908597057534042195
#print axioms one_plus_1p908596666921663796
end Article169.A97N20
