import Pair77
import A77N16
import A77N13

/-! Five tangent bounds for the lower sieve on 001 and 002.
The weighted incidence, tiles, rank credits and common error set are those of A77N16.
The 003–005 prices use the integrated lower bounds of A77N13. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A78N16
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.R66A14.ap Article169.R66A14.ps Article169.R66A14.valid
  Article169.R66A14.level Article169.R66A14.X Article169.R66A14.x0 from R66A14
open private Article169.BD11.big Article169.BD11.block from Route55.D11
attribute [local irreducible] Mertens52.eps
variable {N p q r i k : ℕ} {t : Finset ℕ}

open Anchor57 Base59 Duo55
open Base60 (b off)
open BQ16 (countAt)
open private Article169.R71A12.family Article169.R71A12.subset from R71A12

open private
  Article169.A77N16.num Article169.A77N16.edge Article169.A77N16.node
  Article169.A77N16.wt Article169.A77N16.tile Article169.A77N16.rate
  Article169.A77N16.grid Article169.A77N16.gridQ Article169.A77N16.table
  Article169.A77N16.tile_sub Article169.A77N16.dis Article169.A77N16.mass
  Article169.A77N16.moment Article169.A77N16.side_bounds Article169.A77N16.lev
  Article169.A77N16.w_bounds Article169.A77N16.w_pos Article169.A77N16.rate_nonneg
  Article169.A77N16.axis Article169.A77N16.low Article169.A77N16.nodes
  Article169.A77N16.inside Article169.A77N16.exchange Article169.A77N16.mono
  Article169.A77N16.amono Article169.A77N16.cost Article169.A77N16.mass_one
  Article169.A77N16.scale Article169.A77N16.scale_pos Article169.A77N16.W
  Article169.A77N16.lineCost Article169.A77N16.loss Article169.A77N16.loss_nn
  Article169.A77N16.sum_cost Article169.A77N16.shared Article169.A77N16.common
  Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16
open private Article169.A76N13.family Article169.A76N13.loss from A76N13
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open A77N16 (mixed incidence incidence_eq gap gap_bounds)

private def poly (t : ℝ) :=
  max (20.331617*t - 201.766422*t*t) (max (20.042774*t - 177.397080*t*t) (max (19.686106*t - 158.594291*t*t) (max (19.266640*t - 142.337909*t*t) (18.738572*t - 126.421532*t*t))))
private def F (e x y z : ℝ) := max (poly (0.325834595 - (x+y+z)) - e) 0
private def value (k : ℕ) := Article169.A77N16.gridQ 0 fun z => Article169.A77N16.gridQ 0 fun y => Article169.A77N16.gridQ k fun x =>
  let t := 0.325834595 - (z+y+x)
  max ((max (20.331617*t - 201.766422*t*t) (max (20.042774*t - 177.397080*t*t) (max (19.686106*t - 158.594291*t*t) (max (19.266640*t - 142.337909*t*t) (18.738572*t - 126.421532*t*t))))) - (0+0.000115+0.000115+0.000115)) 0

set_option maxHeartbeats 260000000 in
private theorem numeric1 : (0.000974742204653101 : ℚ) ≤ value 1 := by decide +kernel

set_option maxHeartbeats 260000000 in
private theorem numeric2 : (0.000370886481367158 : ℚ) ≤ value 2 := by decide +kernel

private theorem factor {s d : ℝ} (hs : s = (0.499899-d)*11.49)
    (hu : s ≤ 2.5374) (hd : d ≤ 0.325834595) :
    poly (0.325834595-d) ≤ buchstabf cBuchstab s - 25000 * Mertens52.eps := by
  have hl : 2 ≤ s := by linarith only [hs,hd]
  have hp : 0 < s := by linarith only [hl]
  let x := (s-2)/s
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) hp.le
  have h1 : x < 1 := (div_lt_one hp).mpr (by linarith)
  have h := sum_range_le_log_div hx h1 2
  have eq : (1+x)/(1-x) = s-1 := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  rw [eq] at h
  norm_num [sum_range_succ] at h
  have hlog : 2 * ((s-2)/s) + (2/3)*((s-2)/s)^3 ≤ log (s-1) := by
    change 2*x + (2/3)*x^3 ≤ _
    linarith only [h]
  have hh := mul_le_mul Article169.BG08.constant_lower hlog
    (by have := sub_nonneg.mpr hl; positivity) cBuchstab_pos.le
  have he : 25000 * Mertens52.eps ≤ 1 / 10^10 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))

  have tangent (a b : ℝ)
      (hc : 0 ≤ 4*s^2 + (4/3)*(s-2)^2 - (a-b*(s-2))*s^4) :
      3.562144/2 * (s-2) * (a-b*(s-2)) ≤ cBuchstab * log (s-1) / s := by
    rw [le_div_iff₀ hp]
    refine le_trans ?_ hh
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hl) hc]
  have shift : s-2 = 11.49*(0.325834595-d)+0.00000001345 := by linarith only [hs]
  rw [buchstabf_eq_on_2_4 _ hl (by linarith only [hu])]
  unfold poly
  simp only [max_le_iff]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hc : 0 ≤ (s-2-0.095)^2 * ((11081472000000/12914277518099)*(s-2)^3 +
        (233780517760000/38742832554297)*(s-2)^2 + (178018085760000/12914277518099)*(s-2) + (446020209280000/38742832554297)) := by
      have h0 := sub_nonneg.mpr hl
      positivity
    have hq := tangent (38491249280000/38742832554297) (11081472000000/12914277518099) (by linarith only [hc])
    rw [shift] at hq
    linarith only [hq,he,hd,sq_nonneg (0.325834595-d)]
  · have hc : 0 ≤ (s-2-0.18)^2 * ((11608000000/15386239549)*(s-2)^3 +
        (81973720000/15386239549)*(s-2)^2 + (187173160000/15386239549)*(s-2) + (469747480000/46158718647)) := by
      have h0 := sub_nonneg.mpr hl
      positivity
    have hq := tangent (15069160000/15386239549) (11608000000/15386239549) (by linarith only [hc])
    rw [shift] at hq
    linarith only [hq,he,hd,sq_nonneg (0.325834595-d)]
  · have hc : 0 ≤ (s-2-0.258)^2 * ((1237188000000000/1834297227456649)*(s-2)^3 +
        (8771366252000000/1834297227456649)*(s-2)^2 + (20019970756000000/1834297227456649)*(s-2) + (50312220268000000/5502891682369947)) := by
      have h0 := sub_nonneg.mpr hl
      positivity
    have hq := tangent (1764526756000000/1834297227456649) (1237188000000000/1834297227456649) (by linarith only [hc])
    rw [shift] at hq
    linarith only [hq,he,hd,sq_nonneg (0.325834595-d)]
  · have hc : 0 ≤ (s-2-0.337)^2 * ((126594208000000000/209129267687686371)*(s-2)^3 +
        (300396676016000000/69709755895895457)*(s-2)^2 + (685393612048000000/69709755895895457)*(s-2) + (1724574212144000000/209129267687686371)) := by
      have h0 := sub_nonneg.mpr hl
      positivity
    have hq := tangent (196888132144000000/209129267687686371) (126594208000000000/209129267687686371) (by linarith only [hc])
    rw [shift] at hq
    linarith only [hq,he,hd,sq_nonneg (0.325834595-d)]
  · have hc : 0 ≤ (s-2-0.428)^2 * ((44304000000000/82403082019807)*(s-2)^3 +
        (950708543000000/247209246059421)*(s-2)^2 + (722822043000000/82403082019807)*(s-2) + (1821042629000000/247209246059421)) := by
      have h0 := sub_nonneg.mpr hl
      positivity
    have hq := tangent (226360129000000/247209246059421) (44304000000000/82403082019807) (by linarith only [hc])
    rw [shift] at hq
    linarith only [hq,he,hd,sq_nonneg (0.325834595-d)]

/-- A supporting quadratic at the chosen node. The same curvature bound
is valid even when another member of the maximum wins at a prime. -/
private theorem support (t : ℝ) :
    ∃ a b : ℝ, poly t = a*t-b*t*t ∧ 0 ≤ b ∧ b ≤ 205 ∧
      0 ≤ a ∧ a ≤ 20.46 ∧ 0.094*b ≤ a ∧ ∀ v : ℝ, a*v-b*v*v ≤ poly v := by
  unfold poly
  rcases max_choice (20.331617*t - 201.766422*t*t) (max (20.042774*t - 177.397080*t*t) (max (19.686106*t - 158.594291*t*t) (max (19.266640*t - 142.337909*t*t) (18.738572*t - 126.421532*t*t)))) with h|h <;> rw [h]
  · refine ⟨20.331617,201.766422,rfl,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,fun v => ?_⟩
    exact le_max_left _ _
  rcases max_choice (20.042774*t - 177.397080*t*t) (max (19.686106*t - 158.594291*t*t) (max (19.266640*t - 142.337909*t*t) (18.738572*t - 126.421532*t*t))) with h|h <;> rw [h]
  · refine ⟨20.042774,177.397080,rfl,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,fun v => ?_⟩
    exact le_max_of_le_right (le_max_left _ _)
  rcases max_choice (19.686106*t - 158.594291*t*t) (max (19.266640*t - 142.337909*t*t) (18.738572*t - 126.421532*t*t)) with h|h <;> rw [h]
  · refine ⟨19.686106,158.594291,rfl,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,fun v => ?_⟩
    exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  rcases max_choice (19.266640*t - 142.337909*t*t) (18.738572*t - 126.421532*t*t) with h|h <;> rw [h]
  · refine ⟨19.266640,142.337909,rfl,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,fun v => ?_⟩
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  refine ⟨18.738572,126.421532,rfl,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,fun v => ?_⟩
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_rfl))))

#print axioms factor
#print axioms support

open private Article169.BQ01.other_eq from Route60.Q01
private theorem integrate (hn : threshold ≤ N) (hk : k = 0 ∨ k = 1 ∨ k = 2)
    (e x y : ℝ) (hxy : 0.279 ≤ x+y+Article169.A77N16.low k) :
    Article169.A77N16.grid k (F (e+0.000115) x y) ≤ Article169.A77N16.axis N k (F e x y) := by
  have hsub : (range (Article169.A77N16.num k)).biUnion (Article169.A77N16.tile N k) ⊆ J12a.band N k := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact Article169.A77N16.tile_sub hn hk hi hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun p =>
    F e x y (V04.size N p) * Z13.a p * A77N16.weight k (V04.size N p)) hsub (fun _ hp _ =>
      mul_nonneg (mul_nonneg (le_max_right _ _) (Article169.R66A14.ap hp)) (Article169.A77N16.w_pos hk hp)))
  rw [sum_biUnion (Article169.A77N16.dis hn k)]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,_,_,_,_,hc,hm⟩ := Article169.A77N16.table hk hi
  have ha (p : ℕ) (hp : p ∈ Article169.A77N16.tile N k i) := Article169.R66A14.ap (Article169.A77N16.tile_sub hn hk hi hp)

  refine le_trans (b := (∑ p ∈ Article169.A77N16.tile N k i, F e x y (V04.size N p) * Z13.a p) * (Article169.A77N16.rate k i:ℝ))
    (mul_le_mul_of_nonneg_right ?_ (Article169.A77N16.rate_nonneg hk hi)) ?_
  swap
  ·
    rw [sum_mul]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (le_max_right _ _) (ha p hp))
    have hu := (Article169.A77N16.inside hn hp).2
    rcases hk with rfl|rfl|rfl <;> norm_num [A77N16.weight,Article169.A77N16.rate] <;> linarith only [hu]
  obtain ⟨hnod,hlo,hhi⟩ := Article169.A77N16.nodes hk hi
  let u := (Article169.A77N16.node k i:ℝ)
  let t := 0.325834595 - (x+y+u)
  let a := poly t - (e+0.000115)
  obtain ⟨a₀,b₀,hval,hb,hb',_,_,hgrad,hlower⟩ := support t
  let m := a₀ - 2*b₀*t
  have hm0 : 0 ≤ m := by
    have ht : t ≤ 0.047 := by unfold t u; linarith only [hxy,hnod]
    unfold m
    linarith only [hgrad,mul_le_mul_of_nonneg_left ht hb]
  change max a 0 * (Article169.A77N16.wt k i:ℝ) ≤ _
  by_cases h : a ≤ 0
  · rw [max_eq_right h,zero_mul]
    exact sum_nonneg fun p hp => mul_nonneg (le_max_right _ _) (ha p hp)
  rw [max_eq_left (le_of_not_ge h)]
  have hu := mul_le_mul_of_nonneg_left ((Article169.A77N16.moment hn hk hi).trans hm) hm0
  have hd := mul_le_mul_of_nonneg_left (Article169.A77N16.mass hn hk hi)
    (show 0 ≤ a+m*u from add_nonneg (le_of_not_ge h) (mul_nonneg hm0 hc))
  refine le_trans (b := ∑ p ∈ Article169.A77N16.tile N k i, (a+m*u-m*V04.size N p) * Z13.a p) ?_ ?_
  · simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    unfold Z13.a at hd ⊢
    unfold V04.size
    simp only [mul_one_div] at hd ⊢
    unfold u at hd ⊢
    linarith only [hu,hd]
  · refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (ha p hp)
    refine le_trans ?_ (le_max_left _ _)
    have hl : u - 0.00074866 ≤ V04.size N p := hlo.trans (Article169.A77N16.inside hn hp).1
    have hr : V04.size N p ≤ u + 0.00074866 := (Article169.A77N16.inside hn hp).2.trans hhi
    have hs := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
    have he' := hlower (0.325834595-(x+y+V04.size N p))
    have hc := mul_nonneg hb hs
    unfold a m
    rw [hval]
    unfold t
    unfold t at hval
    linarith only [he',hc,hb']
private theorem integrated (hn : threshold ≤ N) (hk : k = 1 ∨ k = 2) :
    (value k:ℝ) ≤ Article169.A77N16.axis N k (fun x => Article169.A77N16.axis N 0 (fun y => Article169.A77N16.axis N 0 (F 0 x y))) := by
  have flip (e x y z : ℝ) : F e x y z = F e x z y := by unfold F; rw [add_right_comm]
  have turn (e x y z : ℝ) : F e x y z = F e z y x := by
    unfold F; rw [add_comm (x+y),add_comm x,add_assoc]
  let e : ℝ := 0+0.000115
  let e' := e+0.000115
  have hs (p : ℕ) (hp : p ∈ J12a.band N k) : 0.105 ≤ V04.size N p :=
    (Article169.A77N16.side_bounds hk hp).1
  calc
    (value k:ℝ) = Article169.A77N16.grid 0 (fun z => Article169.A77N16.grid 0 (fun y => Article169.A77N16.grid k (F (e'+0.000115) z y))) := by
      unfold value Article169.A77N16.gridQ Article169.A77N16.grid F poly e' e
      push_cast
      norm_num only [Rat.cast_ofScientific]
    _ ≤ Article169.A77N16.grid 0 (fun z => Article169.A77N16.grid 0 (fun y => Article169.A77N16.axis N k (F e' z y))) :=
      Article169.A77N16.mono fun z hz => Article169.A77N16.mono fun y hy => integrate hn (Or.inr hk) e' z y
        (by rcases hk with rfl|rfl <;> norm_num [Article169.A77N16.low] <;> linarith only [hz,hy])
    _ = Article169.A77N16.axis N k (fun x => Article169.A77N16.grid 0 (fun z => Article169.A77N16.grid 0 (F e' x z))) := by
      simp_rw [Article169.A77N16.exchange N 0 k (F e' _)]
      rw [Article169.A77N16.exchange N 0 k (fun z x => Article169.A77N16.grid 0 (fun y => F e' z y x))]
      have hh (x z : ℝ) : (fun y => F e' z y x) = F e' x z :=
        funext fun y => (turn e' z y x).trans (flip e' x y z)
      simp_rw [hh]
    _ ≤ Article169.A77N16.axis N k (fun x => Article169.A77N16.grid 0 (fun z => Article169.A77N16.axis N 0 (F e x z))) :=
      Article169.A77N16.amono N (Or.inr hk) fun p hp => Article169.A77N16.mono fun z hz => integrate hn (Or.inl rfl) e _ z
        (by norm_num [Article169.A77N16.low]; linarith only [hz,hs p hp])
    _ ≤ _ := by
      refine Article169.A77N16.amono N (Or.inr hk) fun p hp => ?_
      rw [Article169.A77N16.exchange]
      refine Article169.A77N16.amono N (Or.inl rfl) fun q hq => ?_
      rw [show (fun z => F e (V04.size N p) z (V04.size N q)) = F e (V04.size N p)
        (V04.size N q) from funext fun z => flip _ _ _ _]
      refine integrate hn (Or.inl rfl) 0 _ _ ?_
      have h := (BM19.band_size hq).1
      unfold ordinary at h
      norm_num [Article169.A77N16.low]
      linarith only [h,hs p hp]

private def cell (N q : ℕ) (z : ℕ × ℕ) :=
  F 0 (V04.size N q) (V04.size N z.1) (V04.size N z.2) * Z13.a z.2 * Z13.a z.1

private theorem cell_le (hn : threshold ≤ N) (he : Even N) (hk : k = 1 ∨ k = 2) (hq : q ∈ J12a.band N k)
    (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0) (hpr : p ≠ r) :
    Article169.A77N16.scale N * Z13.a q * cell N q (p,r) ≤ Article169.A77N16.cost N {q,p,r} := by
  let d := V04.size N q + V04.size N p + V04.size N r
  by_cases hpos : 0 < poly (0.325834595-d)
  · have hd : d ≤ 0.325834595 := by
      obtain ⟨a,b,ha,hb,_,ha0,_⟩ := support (0.325834595-d)
      by_contra! hh
      linarith only [ha,hpos,mul_nonpos_of_nonneg_of_nonpos ha0 (sub_nonpos.mpr hh.le),
        mul_nonneg hb (sq_nonneg (0.325834595-d))]
    have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : k ≠ 0)) hq
    have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
      have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
        simp [(Prime55.facts hn (mem_filter.mp hq).1).1,(Prime55.facts hn (mem_filter.mp hp).1).1,
          (Prime55.facts hn (mem_filter.mp hr).1).1]
      rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
          show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
    have hu : (0.499899-d)*11.49 ≤ 2.5374 := by
      have h1 := (BM19.band_size hp).1
      have h2 := (BM19.band_size hr).1
      unfold d
      unfold ordinary at h1 h2
      linarith only [h1,h2,(Article169.A77N16.side_bounds hk hq).1]
    have hf : poly (0.325834595-d) ≤ Kernel53.factor false N ordinary
        (BE07.radius N {q,p,r}) := by
      simp only [Kernel53.factor,Bool.false_eq_true,ite_false,(Article169.A77N16.lev hn hk hq hp hr hpr).2]
      exact factor rfl hu hd
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
      (mul_nonneg (Article169.R66A14.ap hq)
        (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hr)))
    refine le_trans (b := Ideal53.price false N (modulus {q,p,r}) ordinary
      (BE07.radius N {q,p,r}) (T09.X N)) ?_ ?_
    · refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
      · change Article169.A77N16.scale N * Z13.a q * (max (poly (0.325834595-d) - 0) 0 * Z13.a r * Z13.a p) = _
        rw [sub_zero,max_eq_left hpos.le,Article169.A77N16.scale]
        ring
      · rw [← hv]
        unfold Article169.R66A14.X Ideal53.price
        ring
    · have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
        (modulus {q,p,r}) (BE07.radius N {q,p,r})).1
      rw [Article169.A77N16.cost,← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
      exact (sub_le_sub_left h _).trans (le_abs_self _)
  · change Article169.A77N16.scale N * Z13.a q * (max (poly (0.325834595-d) - 0) 0 * Z13.a r * Z13.a p) ≤ _
    rw [sub_zero,max_eq_right (le_of_not_gt hpos),zero_mul,zero_mul,mul_zero,Article169.A77N16.cost,
      ← Prime55.count_eq,S14.count]
    exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)


private theorem repeats (hn : threshold ≤ N) (hk : k = 1 ∨ k = 2) (hq : q ∈ J12a.band N k) :
    (∑ p ∈ J12a.band N 0, cell N q (p,p)) ≤ 1/10^28 := by
  refine le_trans (b := (∑ p ∈ J12a.band N 0, Z13.a p) * (1/10^28)) ?_
    (by linarith only [Article169.A77N16.mass_one hn (Or.inl rfl : 0 = 0 ∨ (0:ℕ) = 1 ∨ (0:ℕ) = 2)])
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  have hb := Article169.BD11.big hn (BL09.endpoints (by decide : 0 < 16)).1
    (BL09.band_subset hn (by decide : 0 < 16) hp)
  have hv : Z13.a p ≤ 1/10^28 := one_div_le_one_div_of_le (by norm_num) (by linarith [hb.1])
  have hf : F 0 (V04.size N q) (V04.size N p) (V04.size N p) ≤ 1 := by
    have h := (BM19.band_size hp).1
    unfold ordinary at h
    refine max_le ?_ zero_le_one
    let t := 0.325834595-(V04.size N q + V04.size N p + V04.size N p)
    have ht : t ≤ 0.047 := by unfold t; linarith only [h,(Article169.A77N16.side_bounds hk hq).1]
    obtain ⟨a,b,ha,hb,_,ha0,ha1,_⟩ := support t
    change poly t - 0 ≤ _
    linarith only [ha,mul_le_mul_of_nonneg_left ht ha0,ha1,mul_nonneg hb (sq_nonneg t)]
  have ha := Article169.R66A14.ap hp
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hf ha).trans_eq (one_mul _)) hv ha ha

private theorem square (hn : threshold ≤ N) (heven : Even N) (hk : k = 1 ∨ k = 2) (hr : r ∈ J12a.band N k) :
    Article169.A77N16.scale N * Z13.a r * (∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0, cell N r z) ≤
      2 * (∑ t ∈ (J12a.band N 0).powersetCard 2, Article169.A77N16.cost N (insert r t)) +
        Article169.A77N16.scale N * Z13.a r * (1/10^28) := by
  let S := J12a.band N 0 ×ˢ J12a.band N 0
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have diag : S.filter (fun z ↦ ¬ z.1 ≠ z.2) = (J12a.band N 0).image (fun p ↦ (p,p)) := by
    ext ⟨a,b⟩
    simp only [S,mem_filter,mem_product,mem_image,Prod.mk.injEq,not_not]
    grind
  have hm : ∀ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), g z ∈ (J12a.band N 0).powersetCard 2 := by
    rintro ⟨p,q⟩ h
    obtain ⟨hz,hne⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mem_powersetCard.mpr ⟨by
      intro b hb
      rcases mem_insert.mp hb with h | h
      · rw [h]; exact hp
      · rw [mem_singleton.mp h]; exact hq,card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
  rw [← sum_filter_add_sum_filter_not S (fun z ↦ z.1 ≠ z.2),diag,
    sum_image (show Set.InjOn (fun p : ℕ ↦ (p,p)) ↑(J12a.band N 0) from
      fun a _ b _ h ↦ (Prod.mk.inj h).1),← sum_fiberwise_of_maps_to hm,mul_add, mul_sum]
  conv_rhs => rw [mul_sum]
  refine add_le_add (sum_le_sum ?_) (mul_le_mul_of_nonneg_left (repeats hn hk hr)
    (mul_nonneg (Article169.A77N16.scale_pos heven) (Article169.R66A14.ap hr)))
  intro t ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hp := hs (mem_insert_self _ _)
  have hq := hs (mem_insert_of_mem (mem_singleton_self _))
  have he : (S.filter (fun z ↦ z.1 ≠ z.2)).filter (fun z ↦ g z = {p,q}) = {(p,q),(q,p)} := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq,S,g]
    constructor
    · rintro ⟨⟨_,hne⟩,e⟩
      have ha : a ∈ ({p,q}:Finset ℕ) := e ▸ mem_insert_self _ _
      have hb : b ∈ ({p,q}:Finset ℕ) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert,mem_singleton] at ha hb
      grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨⟨⟨hp,hq⟩,hpq⟩,rfl⟩
      · exact ⟨⟨⟨hq,hp⟩,hpq.symm⟩,pair_comm _ _⟩
  rw [he,sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul,mul_add]
  refine add_le_add (cell_le hn heven hk hr hp hq hpq) ?_
  rw [pair_comm p q]
  exact cell_le hn heven hk hr hq hp hpq.symm


private theorem estimate (hn : threshold ≤ N) (he : Even N) (hk : k = 1 ∨ k = 2) :
    Article169.A77N16.scale N * (value k : ℝ) ≤
      2 * (∑ q ∈ J12a.band N k, Article169.A77N16.lineCost N q) + Article169.A77N16.scale N * (1/10^28) := by
  have hx := Article169.A77N16.scale_pos he
  refine (mul_le_mul_of_nonneg_left (integrated hn hk) hx).trans ?_
  have h : ∀ r ∈ J12a.band N k,
      Article169.A77N16.scale N * (Article169.A77N16.axis N 0 (fun y => Article169.A77N16.axis N 0 (F 0 (V04.size N r) y)) *
        Z13.a r * A77N16.weight k (V04.size N r)) ≤
      2 * Article169.A77N16.lineCost N r + Article169.A77N16.scale N * Z13.a r * (1/10^28) := by
    intro r hr
    have wh : Article169.A77N16.W N r = A77N16.weight k (V04.size N r) := by rw [Article169.A77N16.W,(mem_filter.mp hr).2]
    have hw := Article169.A77N16.w_bounds hk hr
    have hb := mul_le_mul_of_nonneg_right (square hn he hk hr) hw.1
    have h1 := mul_le_mul_of_nonneg_left (show A77N16.weight k (V04.size N r) ≤ 1 by
      linarith only [hw.2]) (mul_nonneg (mul_nonneg hx (Article169.R66A14.ap hr))
        (by norm_num : (0:ℝ) ≤ 1/10^28))

    have hz (x : ℝ) : A77N16.weight 0 x = 1 := by simp [A77N16.weight]
    unfold Article169.A77N16.lineCost
    have eh : Article169.A77N16.axis N 0 (fun y => Article169.A77N16.axis N 0 (F 0 (V04.size N r) y)) =
        ∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0, cell N r z := by
      rw [sum_product]
      simp only [Article169.A77N16.axis,hz,mul_one,cell,sum_mul]
    rw [wh,eh]
    linarith only [h1,hb]
  have hh := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,← mul_sum] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (Article169.A77N16.mass_one hn (Or.inr hk)) hx).trans_eq (mul_one _)) (by norm_num)))

private theorem mixed_exact (hn : threshold ≤ N) (he : Even N) :
    0.00868087869162575 * (H N + 0.99999999999 * (H N / log N)) -
      0.6142 * Article169.A77N16.loss N (Article169.R71A12.family N) ≤ mixed N := by
  have h := Article169.A77N16.sum_cost N
  rw [Article169.BQ01.other_eq,sum_union (Article169.BQ13.bands_disjoint (by decide : 1 ≠ 2))] at h
  have h1 := estimate hn he (Or.inl rfl : (1:ℕ) = 1 ∨ 1 = 2)
  have h2 := estimate hn he (Or.inr rfl : (2:ℕ) = 1 ∨ 2 = 2)
  have n1 := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr numeric1) (Article169.A77N16.scale_pos he)
  have n2 := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr numeric2) (Article169.A77N16.scale_pos he)
  push_cast at n1 n2
  unfold Article169.A77N16.scale Article169.R66A14.X at h1 h2 n1 n2
  have hp := P13.hpos (above hn)
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    h,h1,h2,n1,n2,R66A01.base_lower hn he]

#print axioms mixed_exact

open R70A15
open B76N16 (demand)
open Side75A15 (collisions)
open private Article169.B76N16.sides Article169.B76N16.Y Article169.B76N16.d5
  Article169.B76N16.js Article169.B76N16.limits Article169.B76N16.paid
  Article169.B76N16.panel Article169.B76N16.actual Article169.B76N16.bounds
  Article169.B76N16.mass Article169.B76N16.revenue Article169.B76N16.dense4
  Article169.B76N16.engel from B76N16
open private Article169.A76N16.sides Article169.A76N16.hit Article169.A76N16.d12
  Article169.A76N16.d34 Article169.A76N16.limits Article169.A76N16.pair11
  Article169.A76N16.kept11 Article169.A76N16.choose_cap from A76N16
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.Incidence75.cap Article169.Incidence75.kept
  Article169.Incidence75.bound Article169.Incidence75.separate Article169.Incidence75.margin
  Article169.Incidence75.paid_rows Article169.Incidence75.item Article169.Incidence75.core
  Article169.Incidence75.price from Incidence75
open private Article169.R70A15.budget from R70A15

local notation "sideSet" => Article169.B76N16.sides

open private Article169.A77N16.cover Article169.A77N16.margin
  Article169.A77N16.bonus_cap Article169.A77N16.w_max from A77N16

/-- k anchors, j side hits, and v of those in band one. This return is
additional to the exponent-sensitive prices already paid for all hits. -/
def refund (k j v : ℕ) : ℝ :=
  if k = 2 then 1.06*j else if k = 3 then 0.795*j else if k = 4 then 0.20*v
  else if 6 ≤ k then 0.60*(k.choose 4:ℝ) else 0

def rebate (N : ℕ) : ℝ :=
  ∑ p ∈ Base57.clean N \ single N, refund (start N p).card (sideSet N p).card (countAt N p 1)

theorem rebate_nonneg (N : ℕ) : 0 ≤ rebate N := by
  refine sum_nonneg fun p _ => ?_
  unfold refund
  split_ifs <;> positivity

set_option maxHeartbeats 12000000 in
theorem finite {k j v w u z : ℕ} (hk : 2 ≤ k) (hb : 100*k+120*j ≤ 1148)
    (hc : v+w+u+z ≤ j) (he : ¬ (k = 5 ∧ 4 ≤ j)) :
    0.283 * (demand k j v w u z + refund k j v) ≤ (k:ℝ) *
      (589/1500*j - (0.1345*j - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z)) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * j ≤ 1148 := by exact_mod_cast hb
  have hv : (v:ℝ) + w + u + z ≤ j := by exact_mod_cast hc
  have h0 := Nat.cast_nonneg (α := ℝ) v
  have h3 := Nat.cast_nonneg (α := ℝ) w
  have h4 := Nat.cast_nonneg (α := ℝ) u
  have h5 := Nat.cast_nonneg (α := ℝ) z
  have hf : k = 5 → (j:ℝ) ≤ 3 := fun _ ↦ by exact_mod_cast (show j ≤ 3 by omega)
  have h6 : k = 6 → (j:ℝ) ≤ 4 := fun _ ↦ by exact_mod_cast (show j ≤ 4 by omega)
  have ht := Article169.A76N16.choose_cap (show v ≤ 11 by omega)
  interval_cases k <;> norm_num [demand,refund,Nat.choose] at hu ⊢ <;>
    (first | linarith only [hu,hv,h0,h3,h4,h5,ht] | linarith only [h6 rfl,hv,h0,h3,h4,h5,ht] | linarith only [hf rfl,hv,h0,h3,h4,h5,ht])

private theorem cover (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) :
    demand (start N p).card (sideSet N p).card (countAt N p 1) (countAt N p 3) (countAt N p 4) (countAt N p 5) +
      0.38 * ((start N p).card.choose 2:ℝ) * gap N p +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
      Article169.B76N16.revenue N p := by
  obtain ⟨hb,hy,hm⟩ := Article169.B76N16.bounds hn hp
  have hv := Next75A15.one_le_side hp
  have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ (sideSet N p).card := by
    rw [Article169.B76N16.js hp]; omega
  have hf := Article169.A77N16.margin hp
  obtain ⟨hd,hg⟩ := gap_bounds hp
  by_cases he : (start N p).card = 5 ∧ 4 ≤ (sideSet N p).card
  · have hh := Article169.A77N16.cover hn hp hk
    rw [he.1] at hh ⊢
    simpa only [show ∀ j v, refund 5 j v = 0 from fun _ _ => by norm_num [refund],add_zero] using hh
  · have hm0 : 0 ≤ Article169.B76N16.mass N p := le_trans (by positivity) hm
    have h := sum_le_sum (s := start N p) fun r hr ↦
      div_le_div_of_nonneg_left hm0
        (show 0 < 0.178 + V04.size N r by
          have hh := (BM19.start_size hr).1
          unfold ordinary at hh
          linarith only [hh])
        (show 0.178 + V04.size N r ≤ 0.283 by linarith only [(BM19.start_size hr).2])
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at h
    refine le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)).mpr ?_) h
    rw [mul_comm _ (0.283:ℝ)]
    have h1 := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (start N p).card)
    have h2 := mul_le_mul_of_nonneg_right (Article169.A77N16.bonus_cap (show (start N p).card ≤ 11 by omega)) hd
    unfold Article169.B76N16.mass
    linarith only [h1,h2,finite hk hb hc he]

local notation "pair11" => Article169.A76N16.pair11
private def bill (N p : ℕ) : ℝ := Article169.Incidence75.price N p
local notation "item" => Article169.Incidence75.item

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
      refund (start N p).card (sideSet N p).card (countAt N p 1) ≤
        Recovery67.extra N p + bill N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv,Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 bill Article169.Incidence75.price
  by_cases hk : 2 ≤ (start N p).card
  · have hr := cover hn hv hk
    rw [Article169.B76N16.js hv,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [hr,hi,h,Article169.B76N16.panel hv]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    norm_num [hz,Nat.choose,refund]
    exact add_nonneg (Recovery67.nonnegative hn hc) (Article169.R66A12.row_nonneg _ _ _)

/-- A single charge on each of 001, 002, 003, 004, 005 and 011. The 011 coefficient
on a singleton is 0.106, of which 0.00003 funds the unrestricted moment. -/
theorem aggregate (hn : threshold ≤ N) :
    mixed N - 1210 * (H N / 10^150) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + rebate N ≤
      Finish67.spill N + Panel74.unused N := by
  have hw : mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, incidence N p := by
    refine Article169.Incidence75.kept hn (incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  have hp := Article169.Incidence75.separate N hs
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    point hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold bill at hv
  unfold rebate
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  linarith only [hw,h3,h04,h05,ht,h4,hp,hv,Article169.A76N16.kept11 hn,hs']


#print axioms finite
#print axioms aggregate

theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    0.00868087869162575 * (H N + 0.99999999999 * (H N / log N)) -
      1.8426 * totalErr N ≤ mixed N := by
  have h := Article169.A77N16.common hn he
  unfold Article169.A77N16.shared at h
  linarith only [h,mixed_exact hn he,Article169.A77N16.loss_nn N (Triple67.window N),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5)]

/-- Keep the mixed loss separate until the net triple coefficient is known. -/
private theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / log N) +
      3 * Base58.triples N - (698232547/28300000) * totalErr N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + rebate N <
      ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold Article169.A77N16.shared
  linarith only [ha,aggregate hn,mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / log N) +
      3 * Base58.triples N - (750378127/28300000) * totalErr N -
      Short76.cost N + rebate N < ((Band59.short N).card:ℝ) := by
  linarith only [raw hn he,Article169.A77N16.common hn he,
    Article169.A77N16.loss_nn N (Triple67.window N)]

/-- Recover the mixed loss left over by a net triple coefficient of two. -/
def saved (N : ℕ) := 1.3858 * Article169.A77N16.shared N

theorem saved_nonneg (N : ℕ) : 0 ≤ saved N :=
  mul_nonneg (by norm_num) (Article169.A77N16.shared_nn N)

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.62995472238549234 * H N + 0.63745000412080076 * (H N / log N) -
      (952932547/28300000) * totalErr N - Short76.cost N + rebate N + saved N <
        ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  unfold saved
  linarith only [raw hn he,Article169.A77N16.exact0 hn he,Article169.A77N16.common hn he,
    Article169.A77N16.shared_nn N,hq]

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.62995472238549234 * H N + 0.63745000412080076 * (H N / log N) -
      (952932547/28300000) * totalErr N - Short76.cost N + rebate N + saved N < (D b170 N:ℝ) :=
  (short hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))

/-- Surplus77 consumes one of the three triples. The other two are priced
on the same set of progressions as 001 through 005. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    5.956427641112242 * H N + 5.96392292284229145 * (H N / log N) -
      (97347896683/2518700000) * totalErr N - Surplus77.cost N -
      (OffDiagonal.count N:ℝ) + rebate N + saved N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold Surplus77.cost saved
  linarith only [Surplus77.lower hn he,Unified77.book hn,raw hn he,
    Article169.A77N16.exact0 hn he,Article169.A77N16.common hn he,
    hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem pair_count (hn : threshold ≤ N) (he : Even N) :
    5.27572292400927276 * H N + 5.96392292284229145 * (H N / log N) -
      (116721086183/2518700000) * totalErr N - Pair77.cost N -
      (OffDiagonal.count N:ℝ) + rebate N + saved N < (D b170 N:ℝ) := by
  have h := count hn he
  unfold Surplus77.cost at h
  unfold Pair77.cost
  linarith only [h,Pair77.strip hn he,Pair77.separate hn,Pair77.upper hn he,P13.hpos (above hn)]

open Filter
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.02228451532390345 * H N + 5.96392292284229145 * (H N / log N) -
      Pair77.cost N + A77N09.gain N + rebate N + saved N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [pair_count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms mixed_lower
#print axioms rebate_nonneg
#print axioms saved_nonneg
#print axioms before
#print axioms floor_count
#print axioms count
#print axioms pair_count
#print axioms eventual
end Article169.A78N16
