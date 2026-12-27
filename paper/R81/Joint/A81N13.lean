import Close80

/-! Recover the quadratic remainder of both sieve secants and pay it on
interior subintervals. This works on both branches of each signed side
choice, so the previous unmodified switching credit remains available. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
open scoped Classical
namespace Article169.A81N13
open Finset Real Sift Charge55 BQ16 Duo55 GoldbachBelowTwo.Sieve
open private Article169.A78N13.Grid.segment Article169.A78N13.Grid.ordinary_le
  Article169.A78N13.point Article169.A78N13.twice Article169.A78N13.debit
  Article169.A78N13.same Article169.A78N13.mixed Article169.A78N13.sieve
  Article169.A78N13.nn Article169.A78N13.cube2_local Article169.A78N13.code_nn
  Article169.A78N13.codeErr from A78N13
open private Article169.A79N13.tariff Article169.A79N13.basePrice Article169.A79N13.nonneg
  Article169.A79N13.item Article169.A79N13.marked Article169.A79N13.twice
  Article169.A79N13.sieve Article169.A79N13.weighted_count Article169.A79N13.codes
  Article169.A79N13.local_debits from A79N13
open private Article169.R66A10.edge Article169.R66A10.tile Article169.R66A10.width
  Article169.R66A10.zero Article169.R66A10.first Article169.R66A10.spanQ
  Article169.R66A10.gap Article169.R66A10.gap_bounds Article169.R66A10.tile_lower
  Article169.R66A10.limit Article169.R66A10.endpoints Article169.R66A10.tile_nonneg
  Article169.R66A10.prime Article169.R66A10.moments_bound from R66A10
open private Article169.R70A16.cells Article169.R70A16.cover Article169.R70A16.Cover
  Article169.R70A16.bandId Article169.R70A16.tile_band Article169.R70A16.beginAt
  Article169.R70A16.endAt Article169.R70A16.tri21_local Article169.R70A16.tri12_local from R70A16
open private Article169.A76N18.base_nn from A76N18
open private Article169.BP12.apart from Route59.P12
open private Article169.BQ16.keys Article169.BQ16.cross_eq Article169.BQ16.diag_eq
  Article169.BQ16.apart Article169.BQ16.inject from Route60.Q16
variable {N i j k p q : ℕ}
open private Article169.A80N13.low Article169.A80N13.A Article169.A80N13.B Article169.A80N13.D2 Article169.A80N13.arg from A80N13
open private Article169.A80N13.plane Article169.A80N13.table Article169.A80N13.corner Article169.A80N13.coeffs Article169.A80N13.mass from A80N13
open private Article169.A80N13.edges Article169.A80N13.gaps Article169.A80N13.split_band Article169.A80N13.cells_info Article169.A80N13.lo_moments from A80N13
open private Article169.A80N13.piece Article169.A80N13.rectangle Article169.A80N13.base Article169.A80N13.initial Article169.A80N13.rate from A80N13
open private Article169.A80N13.rate_nn Article169.A80N13.initial_nn Article169.A80N13.diff Article169.A80N13.moment Article169.A80N13.moment_lower from A80N13
open private Article169.A80N13.budget Article169.A80N13.bill Article169.A80N13.total Article169.A80N13.base_eq Article169.A80N13.item from A80N13
open private Article169.A80N13.numeric11 Article169.A80N13.numeric12 Article169.A80N13.numeric22 Article169.A80N13.clipped11 Article169.A80N13.clipped12 from A80N13
open private Article169.A80N13.clipped22 Article169.A80N13.onPair Article169.A80N13.pair_expand Article169.A80N13.cross_expand Article169.A80N13.paid from A80N13
open private Article169.A80N13.clippedPaid Article169.A80N13.localErr Article169.A80N13.discount Article169.A80N13.estimate Article169.A80N13.direction from A80N13
open private Article169.A80N13.residual Article169.A80N13.err Article169.A80N13.fixedErr Article169.A80N13.signed_triples Article169.A80N13.spent_identity from A80N13
open A80N13 (fixedCredit switching)
open A79N13 (sideErr anchorErr)
open private Article169.BQ16.acts from Route60.Q16
open private Article169.BG08.constant_lower from Route57.G08

private def drift (k : ℕ) : ℚ :=
  if k ≤ 127 then
    (3.562144 / (Article169.A80N13.arg k - 2) - 3.5621452 * (Article169.A80N13.arg k - 3) / (Article169.A80N13.arg k - 1)) / (Article169.A80N13.arg k - 1)
  else 0

private def Rising (lo hi w : ℝ) : Prop :=
  ∀ a b : ℝ, lo ≤ a → a ≤ b → b ≤ hi →
    w*(b-a) ≤ buchstabf cBuchstab (b-1) - buchstabf cBuchstab (a-1)

/-- On panels wholly above three the delayed lower function grows at
a uniform positive Article169.A80N13.rate. For a crossing panel we use just monotonicity. -/
private theorem rising (hk : 72 ≤ k) (hk' : k ≤ 188) :
    Rising ((Article169.A80N13.arg k:ℝ)-11.49*0.0005-11.49*0.0005) (Article169.A80N13.arg k) (drift k) := by
  intro a b ha hab hb
  have chk : ∀ j ∈ Icc 72 188, 2 ≤ Article169.A80N13.arg j-11.49*0.0005-11.49*0.0005 ∧
      Article169.A80N13.arg j ≤ 3.34 ∧ (j ≤ 127 → 3 ≤ Article169.A80N13.arg j-11.49*0.0005-11.49*0.0005) := by decide +kernel
  obtain ⟨hl,hu,h3⟩ := chk k (mem_Icc.mpr ⟨hk,hk'⟩)
  have hl' := (Rat.cast_le (K:=ℝ)).mpr hl
  have hu' := (Rat.cast_le (K:=ℝ)).mpr hu
  push_cast at hl' hu'
  by_cases h : k ≤ 127
  · have h3' := (Rat.cast_le (K:=ℝ)).mpr (h3 h)
    push_cast at h3'
    have ha' : 2 ≤ a-1 := by linarith only [h3',ha]
    have hb' : 1 ≤ b-1-1 := by linarith only [ha',hab]
    have hr : 2 ≤ (Article169.A80N13.arg k:ℝ)-1 := by linarith only [ha',hab,hb]
    have hr' : 0 < (Article169.A80N13.arg k:ℝ)-2 := by linarith only [hr]
    have hf : buchstabf cBuchstab (a-1) ≤ 3.5621452 * ((Article169.A80N13.arg k:ℝ)-3) / ((Article169.A80N13.arg k:ℝ)-1) := by
      refine (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr (by linarith only [ha']))
        (Set.mem_Ioi.mpr (by linarith only [hr])) (show a-1 ≤ (Article169.A80N13.arg k:ℝ)-1 by linarith only [hab,hb])).trans ?_
      have hss := (buchstabf_sandwich cBuchstab_pos (le_refl 2) hr).2
      rw [buchstabf_le_two _ (le_refl 2),buchstabF_on_zero_three _ (by norm_num) (by norm_num)] at hss
      norm_num at hss
      rw [le_div_iff₀ (by linarith only [hr])]
      linarith only [hss,mul_le_mul_of_nonneg_right BP15.constant_upper
        (show 0 ≤ (Article169.A80N13.arg k:ℝ)-3 by linarith only [hr])]
    have hF : 3.562144 / ((Article169.A80N13.arg k:ℝ)-2) ≤ buchstabF cBuchstab (b-1-1) := by
      rw [buchstabF_on_zero_three _ (by linarith only [hb']) (by linarith only [hb,hu'])]
      exact div_le_div₀ cBuchstab_pos.le Article169.BG08.constant_lower (by linarith only [hb'])
        (by linarith only [hb])
    have hinc := (buchstabf_sandwich cBuchstab_pos ha' (show a-1 ≤ b-1 by linarith only [hab])).1
    have hdiff := sub_nonneg.mpr (buchstabf_monotoneOn cBuchstab_pos
      (Set.mem_Ioi.mpr (show 0 < a-1 by linarith only [ha']))
      (Set.mem_Ioi.mpr (show 0 < b-1 by linarith only [ha',hab])) (by linarith only [hab]))
    unfold drift
    rw [ite_eq_left h]
    push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith only [hr])]
    linarith only [hinc,mul_le_mul_of_nonneg_right (sub_le_sub hF hf) (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right hb hdiff]
  unfold drift
  rw [ite_eq_right h,Rat.cast_zero,zero_mul]
  exact sub_nonneg.mpr (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr (by linarith only [ha,hl']))
    (Set.mem_Ioi.mpr (by linarith only [ha,hl',hab])) (by linarith only [hab]))

private def Strong (lo hi c : ℝ) : Prop :=
  ∀ a b : ℝ, lo ≤ a → a ≤ b → b ≤ hi →
    a * buchstabF cBuchstab a + (b-a)*buchstabf cBuchstab (a-1) + c*(b-a)^2 ≤
      b * buchstabF cBuchstab b ∧
    b * buchstabF cBuchstab b + c*(b-a)^2 ≤
      a * buchstabF cBuchstab a + (b-a)*buchstabf cBuchstab (b-1)

private theorem dyadic {lo hi w : ℝ} (hl : 2 ≤ lo) (h : Rising lo hi w) (n : ℕ) :
    Strong lo hi ((1-(1/2:ℝ)^n)*w/2) := by
  induction n with
  | zero =>
    intro a b ha hab _
    simpa using buchstabF_sandwich cBuchstab_pos (hl.trans ha) hab
  | succ n ih =>
    intro a b ha hab hb
    let x := (a+b)/2
    have h1 : a ≤ x := by unfold x; linarith
    have h2 : x ≤ b := by unfold x; linarith
    obtain ⟨u,v⟩ := ih a x ha h1 (h2.trans hb)
    obtain ⟨p,q⟩ := ih x b (ha.trans h1) h2 hb
    have t := mul_le_mul_of_nonneg_left (h a x ha h1 (h2.trans hb)) (sub_nonneg.mpr h2)
    have z := mul_le_mul_of_nonneg_left (h x b (ha.trans h1) h2 hb) (sub_nonneg.mpr h1)
    unfold x at u v p q t z
    rw [pow_succ]
    exact ⟨by linarith only [u,p,t],by linarith only [v,q,z]⟩

private def bonus (k : ℕ) : ℚ := 2047/4096 * drift k

private def arc (x : ℝ) := x * (0.0005 - x)

private theorem arc_nn {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.0005) : 0 ≤ arc x :=
  mul_nonneg hx (sub_nonneg.mpr hx')

/-- The two one-sided delay bounds control the chord of s F(s).
After division by s the chord gives back a quadratic term. -/
private theorem segment {m d v r e x l u z : ℝ}
    (h : Strong l u z) (ll : l ≤ r-11.49*0.0005) (uu : r ≤ u)
    (hd : 0 ≤ d) (hm : d*r ≤ 11.49*m + z*11.49^2)
    (hx : 0 ≤ x) (hx' : x ≤ 0.0005) (hr : 2 ≤ r - 11.49*0.0005)
    (hu : buchstabF cBuchstab r + e ≤ v)
    (hl : buchstabF cBuchstab (r-11.49*0.0005) + e ≤ v + m*0.0005) :
    buchstabF cBuchstab (r-11.49*x) + (e + d*arc x) ≤ v + m*x := by
  have h1 : r - 11.49*0.0005 ≤ r-11.49*x := by linarith
  have h2 : r-11.49*x ≤ r := by linarith
  have hs : 0 < r-11.49*x := by linarith only [hr,h1]
  have hc := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h2 hd).trans hm) (arc_nn hx hx')
  apply le_of_mul_le_mul_left _ hs
  unfold arc at hc ⊢
  have left := (h _ _ ll h1 (h2.trans uu)).2
  have right := (h _ _ (ll.trans h1) h2 uu).1
  rcases le_total (11.49 * buchstabf cBuchstab (r-11.49*x-1))
    (11.49*(v-e)+m*(11.49*0.0005-r)+z*11.49^2*(0.0005-2*x)) with h | h
  · linarith only [hc,left,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left hl (show 0 ≤ r-11.49*0.0005 by linarith only [hr])]
  · linarith only [hc,right,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h2),
      mul_le_mul_of_nonneg_left hu (hs.le.trans h2)]

private def bend (k : ℕ) : ℚ :=
  (([2630312015,2665160595,2700469065,2736244659,2772494438,2809225914,2846446286,2884163423,
    2922384744,2961118480,3000372351,3040154614,3080473718,3121338025,3162756237,3204736971,
    3247289403,3290422631,3334145963,3378468779,3423400815,3468952102,3515132319,3561952090,
    3609421624,3657551580,3706352929,3755836666,3806014034,3856896673,3908496188,3960824589,
    4013894151,4067717272,4122306701,4177675316,4233836576,4290803643,4348590633,4407211380,
    4466680389,4527012260,4588221836,4650324586,4713336011,4777272027,4842148972,4907983311,
    4974792172,5042592749,5111402841,5181240402,5252124158,5324072785,5397105594,5471242392,
    1712727807,1736313069,1749071096,1759172193,1769351324,1779609096,1789946349,1800363855,
    1810862236,1821442507,1832105302,1842851493,1853681960,1864597433,1875598648,1886686818,
    1897862299,1909126397,1920479796,1931923343,1943457973,1955084626,1966804251,1978617726,
    1990525932,2002530002,2014630673,2026829093,2039126176,2051522924,2064020429,2076619547,
    2089321550,2102127229,2115037791,2128054451,2141177864,2154409673,2167750546,2181201985,
    2194764674,2208440300,2222229648,2236134093,2250154690,2264292833,2278549679,2292926396,
    2307424327,2322044827,2336789011,2351658255,2366654034,2381777577,2397030127,2412413363,
    2427928293,2443576793,2459359894,2475279239,2491336314] : List ℕ).getD (k-72) 0 : ℚ) / 10^8

private theorem curvature (hk : 72 ≤ k) (hk' : k ≤ 188) :
    0 ≤ (bend k:ℝ) ∧ (bend k:ℝ) * (Article169.A80N13.arg k:ℝ) ≤ 11.49*(Article169.A80N13.B k:ℝ) + (bonus k:ℝ)*11.49^2 ∧
    (bend k:ℝ)*0.0005 ≤ (Article169.A80N13.B k:ℝ) := by
  have h : ∀ l ∈ Icc 72 188, 0 ≤ bend l ∧ bend l * Article169.A80N13.arg l ≤ 11.49 * Article169.A80N13.B l + bonus l * 11.49^2 ∧
      bend l * 0.0005 ≤ Article169.A80N13.B l := by decide +kernel
  obtain ⟨a,b,c⟩ := h k (mem_Icc.mpr ⟨hk,hk'⟩)
  have b' := (Rat.cast_le (K:=ℝ)).mpr b
  have c' := (Rat.cast_le (K:=ℝ)).mpr c
  push_cast at b' c'
  exact ⟨Rat.cast_nonneg.mpr a,b',c'⟩

private def cap (k : ℕ) (x y : ℝ) := Article169.A80N13.plane k x y - (bend k:ℝ)*(arc x + arc y)

private theorem floor_cap (hk : 72 ≤ k) (hk' : k ≤ 188) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (Article169.A80N13.A k:ℝ) ≤ cap k x y := by
  obtain ⟨hd,_,h⟩ := curvature hk hk'
  have hD := (Article169.A80N13.coeffs hk hk').2.2
  unfold cap Article169.A80N13.plane arc
  linarith only [mul_le_mul_of_nonneg_right h (add_nonneg hx hy),
    mul_nonneg hd (sq_nonneg x),mul_nonneg hd (sq_nonneg y),
    mul_nonneg (mul_nonneg hD hx) hy]

private theorem interpolate (hk : 72 ≤ k) (hk' : k ≤ 188) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 0.0005) (hy : 0 ≤ y) (hy' : y ≤ 0.0005) :
    buchstabF cBuchstab ((Article169.A80N13.arg k:ℝ) - 11.49*x - 11.49*y) + 1/10^12 ≤ cap k x y := by
  obtain ⟨_,b,d⟩ := Article169.A80N13.coeffs hk hk'
  have step (l : ℕ) : (Article169.A80N13.arg (l+1):ℝ) = (Article169.A80N13.arg l:ℝ) - 11.49*0.0005 := by
    unfold Article169.A80N13.arg
    push_cast
    ring
  have inc (l : ℕ) : (Article169.A80N13.A (l+1):ℝ) = (Article169.A80N13.A l:ℝ) + (Article169.A80N13.B l:ℝ)*0.0005 := by
    unfold Article169.A80N13.B
    push_cast
    ring
  have slope : (Article169.A80N13.B (k+1):ℝ) = (Article169.A80N13.B k:ℝ) + (Article169.A80N13.D2 k:ℝ)*0.0005 := by
    unfold Article169.A80N13.D2
    push_cast
    ring
  have h₀ := Article169.A80N13.corner hk (by omega)
  have h₁ := Article169.A80N13.corner (k:=k+1) (by omega) (by omega)
  have h₂ := Article169.A80N13.corner (k:=k+1+1) (by omega) (by omega)
  have hr : (2:ℝ) ≤ Article169.A80N13.arg (k+1+1) := by
    exact_mod_cast (Article169.A80N13.table (k+1+1) (mem_Icc.mpr ⟨by omega,by omega⟩)).1
  rw [step,inc] at h₁

  rw [step,step,inc,inc,slope] at h₂
  rw [step,step] at hr

  obtain ⟨hd,hm,_⟩ := curvature hk hk'
  have hh : Strong ((Article169.A80N13.arg k:ℝ)-11.49*0.0005-11.49*0.0005) (Article169.A80N13.arg k) (bonus k) := by
    have f := dyadic hr (rising hk hk') 11
    rw [show (bonus k:ℝ) = (1-(1/2:ℝ)^11)*(drift k:ℝ)/2 by unfold bonus; push_cast; ring]
    exact f
  have a := segment (r:=(Article169.A80N13.arg k:ℝ)) hh (by linarith only) le_rfl hd hm hx hx' (by linarith only [hr]) h₀ h₁
  have z := segment (m:=(Article169.A80N13.B k:ℝ)+(Article169.A80N13.D2 k:ℝ)*0.0005) (r:=(Article169.A80N13.arg k:ℝ)-11.49*0.0005)
    hh le_rfl (by linarith only) hd (by linarith only [hm,hd,d]) hx hx' hr h₁ h₂
  have t := segment (v:=(Article169.A80N13.A k:ℝ)+(Article169.A80N13.B k:ℝ)*x) (e:=1/10^12 + (bend k:ℝ)*arc x)
    (r:=(Article169.A80N13.arg k:ℝ)-11.49*x) (m:=(Article169.A80N13.B k:ℝ)+(Article169.A80N13.D2 k:ℝ)*x)
    hh (by linarith only [hx']) (by linarith only [hx]) hd (by linarith only [hm,mul_nonneg hd hx,mul_nonneg d hx]) hy hy'
    (by linarith only [hr,hx']) a (by rw [sub_right_comm]; linarith only [z])
  unfold cap Article169.A80N13.plane
  linarith only [t]

private theorem factor (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95)
    (hp : p ∈ Article169.R66A10.tile N i) (hq : q ∈ Article169.R66A10.tile N j) (hne : p ≠ q) :
    Kernel53.factor true N ordinary (BE07.radius N {p,q}) ≤
    cap (i+j) (Article169.R66A10.gap N i p) (Article169.R66A10.gap N j q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (Article169.R66A10.prime hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (Article169.R66A10.prime hq).pos
  obtain ⟨hx,hx'⟩ := Article169.A80N13.gaps hn hi hp
  obtain ⟨hy,hy'⟩ := Article169.A80N13.gaps hn hj hq
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  have h := interpolate (k:=i+j) (by omega) (by omega) hx hx' hy hy'
  have hr : (2:ℝ) ≤ Article169.A80N13.arg (i+j) := by
    exact_mod_cast (Article169.A80N13.table (i+j) (mem_Icc.mpr ⟨by omega,by omega⟩)).1
  let t := (Article169.A80N13.arg (i+j):ℝ) - 11.49 * Article169.R66A10.gap N i p - 11.49 * Article169.R66A10.gap N j q
  have ht : 0 < t := by unfold t; linarith only [hx',hy',hr]
  have hd : (N:ℝ)^(0.499899 - (log p/log N + log q/log N)) ≤ BE07.radius N {p,q} := by
    rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul, rpow_sub h0, rpow_add h0,
      rpow_def_of_pos h0 (log p/log N), rpow_def_of_pos h0 (log q/log N),
      mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne', exp_log hp',exp_log hq']
  refine (Article169.A78N13.Grid.ordinary_le hn hd ht ?_ le_rfl).trans h
  unfold t Article169.A80N13.arg Article169.R66A10.gap ordinary
  rw [(Article169.A80N13.edges hi).1,(Article169.A80N13.edges hj).1]
  push_cast
  exact le_of_eq (by ring)

private def finePiece (N i j : ℕ) (x : ℕ × ℕ) :=
  cap (i+j) (Article169.R66A10.gap N i x.1) (Article169.R66A10.gap N j x.2) * Z13.a x.1 * Z13.a x.2

private theorem price_le (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95)
    (hp : p ∈ Article169.R66A10.tile N i) (hq : q ∈ Article169.R66A10.tile N j) :
    Article169.A78N13.point N p q ≤ BE11.base N * finePiece N i j (p,q) := by
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  have hx := Article169.A76N18.base_nn N he
  have hp0 := Article169.R66A10.tile_nonneg hp
  have hq0 := Article169.R66A10.tile_nonneg hq
  unfold Article169.A78N13.point
  split
  · obtain ⟨a,b,d⟩ := Article169.A80N13.coeffs (k:=i+j) (by omega) (by omega)
    have h1 := (Article169.A80N13.gaps hn hi hp).1
    have h2 := (Article169.A80N13.gaps hn hj hq).1
    have hcap := a.trans (floor_cap (k:=i+j) (by omega) (by omega) h1 h2)
    simp only [finePiece]
    exact mul_nonneg hx (mul_nonneg (mul_nonneg hcap hp0) hq0)
  · rename_i hne
    have hv : (1:ℝ) / (modulus {p,q}).totient = Z13.a p * Z13.a q := by
      have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
        intro r hr
        rcases mem_insert.mp hr with rfl | hr
        · exact Article169.R66A10.prime hp
        · rw [mem_singleton.mp hr]
          exact Article169.R66A10.prime hq
      rw [← Z13.rho_eq pr, Y05.rho, prod_pair hne]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (factor hn hi hj hp hq hne) hx) (mul_nonneg hp0 hq0)
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · rw [← hv]
      unfold BG17.main Ideal53.price BE11.base
      ring
    · simp only [finePiece]
      ring

/-- The moving tariff and the sieve slope need not be estimated
separately. Their product pays a mixed first Article169.A80N13.moment even on a diagonal
tile. The point with equal primes has actual price zero. -/
private theorem joint_slope (hk : 72 ≤ k) (hk' : k ≤ 188) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Article169.A80N13.A k:ℝ) * (x+y+4*x*y) ≤ cap k x y * (x+y) := by
  have chk : ∀ l ∈ Icc 72 188, Article169.A80N13.A l ≤ 2 ∧ bend l * 0.0005 + 2 ≤ Article169.A80N13.B l := by decide +kernel
  obtain ⟨a,b⟩ := chk k (mem_Icc.mpr ⟨hk,hk'⟩)
  have ha := (Rat.cast_le (K:=ℝ)).mpr a
  have hb := (Rat.cast_le (K:=ℝ)).mpr b
  push_cast at ha hb
  have hd := (curvature hk hk').1
  have hD := (Article169.A80N13.coeffs hk hk').2.2
  have h : (Article169.A80N13.A k:ℝ) + 2*(x+y) ≤ cap k x y := by
    unfold cap Article169.A80N13.plane arc
    linarith only [mul_le_mul_of_nonneg_right hb (add_nonneg hx hy),
      mul_nonneg hd (sq_nonneg x),mul_nonneg hd (sq_nonneg y),
      mul_nonneg (mul_nonneg hD hx) hy]
  linarith only [mul_le_mul_of_nonneg_right h (add_nonneg hx hy),
    mul_le_mul_of_nonneg_right ha (mul_nonneg hx hy),sq_nonneg (x-y)]

private def jointDiff (N i j p q : ℕ) :=
  Article169.A80N13.diff N i j p q + 4*(Article169.R66A10.gap N i p * Z13.a p) *
    (Article169.R66A10.gap N j q * Z13.a q)

private def jointMoment (i j : ℕ) := Article169.A80N13.moment i j + 4 * Article169.A80N13.low i * Article169.A80N13.low j

private theorem joint_lower (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95) :
    (jointMoment i j:ℝ) ≤
      ∑ q ∈ Article169.R66A10.tile N j, ∑ p ∈ Article169.R66A10.tile N i, jointDiff N i j p q := by
  obtain ⟨_,_,ci,di⟩ := Article169.A80N13.lo_moments hn hi
  obtain ⟨_,_,cj,dj⟩ := Article169.A80N13.lo_moments hn hj
  unfold jointMoment
  push_cast
  have h := mul_le_mul_of_nonneg_left (mul_le_mul di dj cj (ci.trans di)) (by norm_num : (0:ℝ) ≤ 4)
  rw [← mul_assoc,← mul_assoc] at h
  refine (add_le_add (Article169.A80N13.moment_lower hn hi hj) h).trans_eq ?_
  unfold Article169.R66A10.first jointDiff
  rw [mul_sum (s := Article169.R66A10.tile N j),← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum,sum_mul,sum_add_distrib]

private def core (N i : ℕ) (y : ℝ) :=
  (primes (Cut.z N ((Article169.R66A10.edge (i+1):ℝ) - y)) \
    primes (Cut.z N ((Article169.R66A10.edge i:ℝ) + y))).filter fun p => ¬ p ∣ N

private theorem width_eq (hi : i ∈ Ico 36 95) :
    (Article169.R66A10.edge (i+1):ℝ) - Article169.R66A10.edge i = 0.0005 := by
  have eq := congrArg (fun t : ℚ => (t:ℝ)) (Article169.A80N13.edges hi).2.1
  unfold Article169.R66A10.spanQ at eq
  push_cast at eq
  exact eq

private theorem core_mem (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) {y : ℝ} (hy : 0 ≤ y)
    (hp : p ∈ core N i y) :
    p ∈ Article169.R66A10.tile N i ∧ arc y ≤ arc (Article169.R66A10.gap N i p) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hpr := (mem_filter.mp hr).2
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  have hp0 : Cut.z N ((Article169.R66A10.edge i:ℝ)+y) ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  have hp1 := mem_range.mp (mem_filter.mp hr).1
  have lower : (Article169.R66A10.edge i:ℝ) + y ≤ log p / log N := by
    rw [le_div_iff₀ hl,← log_rpow h0]
    exact log_le_log (by positivity) (Nat.ceil_le.mp hp0)
  have upper : log p / log N ≤ (Article169.R66A10.edge (i+1):ℝ) - y := by
    rw [div_le_iff₀ hl,← log_rpow h0]
    exact log_le_log hp' (Nat.lt_ceil.mp hp1).le
  have mono {a b : ℝ} (h : a ≤ b) : Cut.z N a ≤ Cut.z N b :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN.le h)
  refine ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (hp1.trans_le (mono (sub_le_self _ hy))),hpr⟩,?_⟩,(mem_filter.mp hp).2⟩,?_⟩
  · exact fun h => ((mono (le_add_of_nonneg_right hy)).trans hp0).not_gt
      (mem_range.mp (mem_filter.mp h).1)
  have a : y ≤ Article169.R66A10.gap N i p := by
    unfold Article169.R66A10.gap
    linarith only [lower]
  have b : Article169.R66A10.gap N i p ≤ 0.0005-y := by
    unfold Article169.R66A10.gap
    linarith only [upper,width_eq hi]
  unfold arc
  linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]

private theorem core_mass (hn : threshold ≤ N) (hi : i ∈ Ico 36 95)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 0.00025) :
    0.0005-2*y-1/10^11 ≤ (Article169.R66A10.edge (i+1):ℝ) *
      ∑ p ∈ core N i y, Z13.a p := by
  have hl := (Article169.R66A10.endpoints (mem_Ico.mp hi).2).1
  have hw := width_eq hi
  have hh : 0.0005-2*y-1/10^11 ≤
      ∑ p ∈ core N i y, (log p/log N)*Z13.a p := by
    have h := BG03.interval_lower hn (hl.trans (le_add_of_nonneg_right hy))
      (show (Article169.R66A10.edge i:ℝ)+y ≤ (Article169.R66A10.edge (i+1):ℝ)-y by
        linarith only [hy',hw])
    simp only [Z13.a,mul_one_div]
    simp_rw [div_right_comm (log _) (log N) _]
    rw [← sum_div,le_div_iff₀ (show 0 < log N by linarith only [K15.huge hn])]
    unfold core
    linarith only [h,K15.huge hn,congrArg (fun r : ℝ => r * log N) hw]
  rw [mul_sum]
  refine hh.trans (sum_le_sum fun p hp ↦ ?_)
  have ht := (core_mem hn hi hy hp).1
  have hg := (Article169.A80N13.gaps hn hi ht).2
  unfold Article169.R66A10.gap at hg
  exact mul_le_mul_of_nonneg_right (by linarith only [hg,hw]) (Article169.R66A10.tile_nonneg ht)

private def layer (N i : ℕ) (y : ℝ) :=
  ∑ p ∈ Article169.R66A10.tile N i, min (arc y) (arc (Article169.R66A10.gap N i p)) * Z13.a p

private theorem layer_step (hn : threshold ≤ N) (hi : i ∈ Ico 36 95)
    {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 0.00025) :
    (arc y - arc x) * (0.0005 - 2*y - 1/10^11) ≤ (Article169.R66A10.edge (i+1):ℝ) *
      (layer N i y - layer N i x) := by
  have hy0 := hx.trans h
  have hd : arc x ≤ arc y := by
    unfold arc
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 0.0005-y-x by linarith only [h,hy])]
  have hl := (Article169.R66A10.endpoints (mem_Ico.mp hi).2).1
  refine (mul_le_mul_of_nonneg_left (core_mass hn hi hy0 hy) (sub_nonneg.mpr hd)).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hl,width_eq hi])
  unfold layer
  rw [mul_sum,← sum_sub_distrib]
  have sub : core N i y ⊆ Article169.R66A10.tile N i := fun _ hp => (core_mem hn hi hy0 hp).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · refine sum_le_sum fun p hp => ?_
    have ha := (core_mem hn hi hy0 hp).2
    rw [min_eq_left ha,min_eq_left (hd.trans ha),sub_mul]
  · intro p hp _
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (min_le_min_right _ hd)
      (Article169.R66A10.tile_nonneg hp))

private def primitive (x : ℝ) :=
  0.0005^2*x - 2*0.0005*x^2 + 4*x^3/3 - (2*0.0000000001+1/10^11)*arc x

private theorem progress (hn : threshold ≤ N) (hi : i ∈ Ico 36 95)
    (n : ℕ) (hb : (n:ℝ)*0.0000000001 ≤ 0.00025) :
    primitive ((n:ℝ)*0.0000000001) ≤ (Article169.R66A10.edge (i+1):ℝ) *
      layer N i ((n:ℝ)*0.0000000001) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,show primitive 0 = 0 by norm_num [primitive,arc]]
    unfold layer
    rw [sum_eq_zero, mul_zero]
    · intro p hp
      have ha := arc_nn (Article169.A80N13.gaps hn hi hp).1 (Article169.A80N13.gaps hn hi hp).2
      rw [show arc 0 = 0 by norm_num [arc],min_eq_left ha,zero_mul]
  | succ n ih =>
    push_cast at hb ⊢
    have hh := layer_step hn hi (x:=(n:ℝ)*0.0000000001) (by positivity) (by linarith) hb
    have ih' := ih (by linarith only [hb])
    unfold primitive arc at ih' hh ⊢
    linarith only [hb,hh,ih']

private def areaBound (i : ℕ) : ℚ :=
  (([1974722274,1965407547,1956180281,1947039252,1937983255,1929011111,1920121658,1911313761,
    1902586301,1893938181,1885368325,1876875675,1868459192,1860117857,1851850666,1843656637,
    1835534801,1827484210,1819503930,1811593043,1803750649,1795975862,1788267811,1780625641,
    1773048510,1765535593,1758086075,1750699159,1743374058,1736110000,1728906224,1721761983,
    1714676543,1707649180,1700679183,1693765853,1686908502,1680106451,1673359036,1666665600,
    1660025498,1653438095,1646902766,1640418897,1633985882,1627603125,1621270038,1614986046,
    1608750579,1602563076,1596422988,1590329770,1584282889,1578281818,1572326037,1566415037,
    1560548314,1554725373,1548945724] : List ℕ).getD (i-36) 0 : ℚ) / 10^19

private theorem area_bound (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) :
    0 ≤ (areaBound i:ℝ) ∧ (areaBound i:ℝ) ≤
      ∑ p ∈ Article169.R66A10.tile N i, arc (Article169.R66A10.gap N i p) * Z13.a p := by
  have hc : ∀ l ∈ Ico 36 95, 0 ≤ areaBound l ∧
      Article169.R66A10.edge (l+1) * areaBound l ≤ 0.00000000002083332 := by decide +kernel
  obtain ⟨hnn,h⟩ := hc i hi
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hh
  have hl := (Article169.R66A10.endpoints (mem_Ico.mp hi).2).1
  have hp : 0 < (Article169.R66A10.edge (i+1):ℝ) := by linarith only [hl,width_eq hi]
  have hs := progress hn hi 2500000 (by norm_num)
  refine ⟨Rat.cast_nonneg.mpr hnn,le_of_mul_le_mul_left ?_ hp⟩
  refine hh.trans (le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_left ?_ hp.le)))
  · norm_num [primitive,arc]
  · exact sum_le_sum fun p h => mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Article169.R66A10.tile_nonneg h)

/-- At a tariff crossing, the upper affine interpolation loses at least
1000 times the two arcs. This applies only at half Article169.A80N13.rate. -/
private def cross (i j : ℕ) : ℚ := if Article169.A80N13.rate i j = 1/2 then 2000 else 0

private theorem cross_nn (i j : ℕ) : 0 ≤ (cross i j:ℝ) := by
  exact Rat.cast_nonneg.mpr (by unfold cross; split <;> norm_num)

private theorem wedge (i j : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 0.0005) (hy : 0 ≤ y) (hy' : y ≤ 0.0005) :
    (Article169.A80N13.rate i j:ℝ) * (x+y+(cross i j:ℝ)*(arc x + arc y)) ≤ (Article169.A80N13.rate i j:ℝ)*0.001 ∧
    (Article169.A80N13.rate i j:ℝ) * (x+y+(cross i j:ℝ)*(arc x + arc y)) ≤ x+y := by
  unfold cross
  split
  · rename_i h
    rw [h]
    push_cast
    unfold arc
    constructor
    · linarith only [sq_nonneg (0.0005-x),sq_nonneg (0.0005-y)]
    · linarith only [sq_nonneg x,sq_nonneg y]
  · rw [Rat.cast_zero,zero_mul,add_zero]
    have h := (Rat.cast_le (K:=ℝ)).mpr (show Article169.A80N13.rate i j ≤ 1 from min_le_left _ _)
    rw [Rat.cast_one] at h
    exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hx',hy']) (Article169.A80N13.rate_nn i j),
      mul_le_of_le_one_left (add_nonneg hx hy) h⟩

private def cornerDiff (N i j p q : ℕ) :=
  jointDiff N i j p q + (cross i j:ℝ) *
    ((arc (Article169.R66A10.gap N i p) + arc (Article169.R66A10.gap N j q)) * Z13.a p * Z13.a q)

private def cornerMoment (i j : ℕ) :=
  jointMoment i j + cross i j * (areaBound i * Article169.A80N13.mass j + Article169.A80N13.mass i * areaBound j)

private theorem corner_lower (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95) :
    (cornerMoment i j:ℝ) ≤
      ∑ q ∈ Article169.R66A10.tile N j, ∑ p ∈ Article169.R66A10.tile N i, cornerDiff N i j p q := by
  obtain ⟨ai,bi,_⟩ := Article169.A80N13.lo_moments hn hi
  obtain ⟨aj,bj,_⟩ := Article169.A80N13.lo_moments hn hj
  obtain ⟨ci,di⟩ := area_bound hn hi
  obtain ⟨cj,dj⟩ := area_bound hn hj
  have h := add_le_add (mul_le_mul di bj aj (ci.trans di)) (mul_le_mul bi dj cj (ai.trans bi))
  unfold cornerMoment
  push_cast
  refine (add_le_add (joint_lower hn hi hj) (mul_le_mul_of_nonneg_left h (cross_nn i j))).trans_eq ?_
  unfold Article169.R66A10.zero
  rw [mul_sum (s := Article169.R66A10.tile N j),mul_sum (s := Article169.R66A10.tile N j),← sum_add_distrib,
    mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [sum_mul,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold cornerDiff
  ring

private theorem weighted (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95)
    (hp : p ∈ Article169.R66A10.tile N i) (hq : q ∈ Article169.R66A10.tile N j) :
    Article169.A79N13.item N p q ≤ BE11.base N *
      ((Article169.A80N13.initial i j:ℝ) * finePiece N i j (p,q) - (Article169.A80N13.rate i j:ℝ) * (Article169.A80N13.A (i+j):ℝ) * cornerDiff N i j p q) := by
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  obtain ⟨a,b,d⟩ := Article169.A80N13.coeffs (k:=i+j) (by omega) (by omega)
  have hx := (Article169.A80N13.gaps hn hi hp).1
  have hy := (Article169.A80N13.gaps hn hj hq).1
  have hp0 := Article169.R66A10.tile_nonneg hp
  have hq0 := Article169.R66A10.tile_nonneg hq
  have hmin : (Article169.A80N13.A (i+j):ℝ) ≤
      cap (i+j) (Article169.R66A10.gap N i p) (Article169.R66A10.gap N j q) := by
    exact floor_cap (by omega) (by omega) hx hy
  let w := max ((Article169.A80N13.base i j):ℝ) (0.2945 - (V04.size N p + V04.size N q))
  have hw : 0 ≤ w := by
    refine le_trans ?_ (le_max_left _ _)
    exact Rat.cast_nonneg.mpr (by unfold Article169.A80N13.base; split_ifs <;> norm_num)
  have eq : Article169.A79N13.item N p q = w * Article169.A78N13.point N p q := by
    by_cases h : p = q
    · simp [Article169.A79N13.item,Article169.A78N13.point,h]
    rw [Article169.A79N13.item,Article169.A78N13.point,ite_eq_right h,ite_eq_right h,
      Article169.A79N13.marked,Article169.A79N13.tariff,sum_pair h,Article169.A80N13.base_eq hn hi hj hp hq]
  obtain ⟨wl,wr⟩ := wedge i j hx (Article169.A80N13.gaps hn hi hp).2 hy (Article169.A80N13.gaps hn hj hq).2
  have hc : w ≤ (Article169.A80N13.initial i j:ℝ) - (Article169.A80N13.rate i j:ℝ) *
      (Article169.R66A10.gap N i p + Article169.R66A10.gap N j q + (cross i j:ℝ)*(arc (Article169.R66A10.gap N i p) + arc (Article169.R66A10.gap N j q))) := by
    have hh : Article169.A80N13.rate i j ≤ 1 ∧ Article169.A80N13.rate i j ≤ (Article169.A80N13.initial i j - Article169.A80N13.base i j)*1000 :=
      ⟨min_le_left _ _,min_le_right _ _⟩
    have ha := (Rat.cast_le (K:=ℝ)).mpr hh.1
    have hb := (Rat.cast_le (K:=ℝ)).mpr hh.2
    have hc := (Rat.cast_le (K:=ℝ)).mpr (show 0.2945 - Article169.R66A10.edge i -
      Article169.R66A10.edge j ≤ Article169.A80N13.initial i j from le_max_right _ _)
    push_cast at ha hb hc
    refine max_le ?_ ?_
    · linarith only [hb,wl]
    have e (r k : ℕ) : (Article169.R66A10.edge k:ℝ) + Article169.R66A10.gap N k r =
        V04.size N r := by unfold Article169.R66A10.gap V04.size; ring
    rw [← e p i,← e q j]
    linarith only [hc,wr]
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (price_le hn he hi hj hp hq) hw).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Article169.A76N18.base_nn N he)
  have h := mul_le_mul_of_nonneg_right hc (a.trans hmin)
  have h' := mul_le_mul_of_nonneg_left
    (joint_slope (k:=i+j) (by omega) (by omega) hx hy) (Article169.A80N13.rate_nn i j)
  have hh := mul_le_mul_of_nonneg_left hmin
    (mul_nonneg (mul_nonneg (Article169.A80N13.rate_nn i j) (cross_nn i j))
      (add_nonneg (arc_nn hx (Article169.A80N13.gaps hn hi hp).2) (arc_nn hy (Article169.A80N13.gaps hn hj hq).2)))
  simp only [finePiece,cornerDiff,jointDiff,Article169.A80N13.diff]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hp0) hq0,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' hp0) hq0,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hp0) hq0]

private def recovered (i j : ℕ) :=
  bend (i+j) * (areaBound i * Article169.A80N13.mass j + Article169.A80N13.mass i * areaBound j)

private theorem fineRectangle (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95) :
    (∑ q ∈ Article169.R66A10.tile N j, ∑ p ∈ Article169.R66A10.tile N i,
      finePiece N i j (p,q)) ≤ (Article169.A80N13.budget i j:ℝ) - (recovered i j:ℝ) := by
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  obtain ⟨ai,bi,_⟩ := Article169.A80N13.lo_moments hn hi
  obtain ⟨aj,bj,_⟩ := Article169.A80N13.lo_moments hn hj
  obtain ⟨ci,di⟩ := area_bound hn hi
  obtain ⟨cj,dj⟩ := area_bound hn hj
  have h := add_le_add (mul_le_mul di bj aj (ci.trans di)) (mul_le_mul bi dj cj (ai.trans bi))
  have hd := (curvature (k:=i+j) (by omega) (by omega)).1
  unfold recovered
  push_cast
  refine le_trans (le_of_eq ?_) (sub_le_sub (Article169.A80N13.rectangle hn hi hj) (mul_le_mul_of_nonneg_left h hd))
  unfold Article169.R66A10.zero
  rw [mul_sum (s := Article169.R66A10.tile N j),mul_sum (s := Article169.R66A10.tile N j),← sum_add_distrib,
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [sum_mul,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [finePiece,cap,Article169.A80N13.piece]
  ring

private def newBill (b : Bool) (i j : ℕ) : ℚ :=
  if b then Article169.A80N13.initial i j * (Article169.A80N13.budget i j - recovered i j) - Article169.A80N13.rate i j * Article169.A80N13.A (i+j) * cornerMoment i j
  else Article169.A80N13.budget i j - recovered i j

private def newTotal (b : Bool) (u v : ℕ) :=
  ∑ j ∈ Article169.R70A16.cells v, ∑ i ∈ Article169.R70A16.cells u, newBill b i j

private theorem one (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95) (b : Bool) :
    (∑ q ∈ Article169.R66A10.tile N j, ∑ p ∈ Article169.R66A10.tile N i, Article169.A80N13.item b N p q) ≤
      BE11.base N * (newBill b i j:ℝ) := by
  cases b
  · change _ ≤ BE11.base N * (Article169.A80N13.budget i j - recovered i j:ℚ)
    rw [Rat.cast_sub]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fineRectangle hn hi hj) (Article169.A76N18.base_nn N he))
    simp only [mul_sum]
    exact sum_le_sum fun _ hq ↦ sum_le_sum fun _ hp ↦ price_le hn he hi hj hp hq
  change _ ≤ BE11.base N * ((Article169.A80N13.initial i j * (Article169.A80N13.budget i j - recovered i j) - Article169.A80N13.rate i j * Article169.A80N13.A (i+j) * cornerMoment i j:ℚ):ℝ)
  push_cast
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  have hr := mul_nonneg (Article169.A80N13.rate_nn i j) (Article169.A80N13.coeffs (k:=i+j) (by omega) (by omega)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (fineRectangle hn hi hj) (Article169.A80N13.initial_nn i j))
      (mul_le_mul_of_nonneg_left (corner_lower hn hi hj) hr)) (Article169.A76N18.base_nn N he))
  simp only [mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun _ hq ↦ sum_le_sum fun _ hp ↦ weighted hn he hi hj hp hq

private theorem ordered (hn : threshold ≤ N) (he : Even N) (b : Bool) {a c : ℕ}
    (ha : a = 1 ∨ a = 2) (hc : c = 1 ∨ c = 2) :
    (∑ q ∈ J12a.band N c, ∑ p ∈ J12a.band N a, Article169.A80N13.item b N p q) ≤
      BE11.base N * (newTotal b a c:ℝ) := by
  rw [Article169.A80N13.split_band hn hc]
  simp_rw [Article169.A80N13.split_band hn ha]
  simp only [newTotal,Rat.cast_sum,mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [sum_comm]
  exact sum_le_sum fun i hi ↦ one hn he (Article169.A80N13.cells_info ha hi).1 (Article169.A80N13.cells_info hc hj).1 b

private theorem cert011 : 0 ≤ newTotal false 1 1 ∧
    12.902339539813 * newTotal false 1 1 / 2 ≤ 0.12229558493764149 := by decide +kernel

private theorem cert012 : 0 ≤ newTotal false 1 2 ∧
    12.902339539813 * newTotal false 1 2 ≤ 0.234711285534009131 := by decide +kernel

private theorem cert022 : 0 ≤ newTotal false 2 2 ∧
    12.902339539813 * newTotal false 2 2 / 2 ≤ 0.113659859950814815 := by decide +kernel

private theorem cert111 : 0 ≤ newTotal true 1 1 ∧
    12.902339539813 * newTotal true 1 1 / 2 ≤ 0.008653690431512845 := by decide +kernel

private theorem cert112 : 0 ≤ newTotal true 1 2 ∧
    12.902339539813 * newTotal true 1 2 ≤ 0.013538104489437802 := by decide +kernel

private theorem cert122 : 0 ≤ newTotal true 2 2 ∧
    12.902339539813 * newTotal true 2 2 / 2 ≤ 0.004896070657204736 := by decide +kernel

private theorem normalized (hn : threshold ≤ N) (he : Even N) (b : Bool) {a c : ℕ}
    (ha : a = 1 ∨ a = 2) (hc : c = 1 ∨ c = 2) {r : ℚ}
    (h : 0 ≤ newTotal b a c ∧ 12.902339539813 * newTotal b a c ≤ r) :
    (∑ q ∈ J12a.band N c, ∑ p ∈ J12a.band N a, Article169.A80N13.item b N p q) ≤ (r:ℝ) * H N := by
  have hr := (Rat.cast_le (K:=ℝ)).mpr h.2
  push_cast at hr
  have hh : 0 ≤ (newTotal b a c:ℝ) := Rat.cast_nonneg.mpr h.1
  have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  refine (ordered hn he b ha hc).trans ((mul_le_mul_of_nonneg_right hs hh).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hr (P13.hpos (above hn)).le

private theorem twice_bound (hn : threshold ≤ N) (he : Even N) (b : Bool) {a : ℕ}
    (ha : a = 1 ∨ a = 2) {r : ℚ}
    (h : 0 ≤ newTotal b a a ∧ 12.902339539813 * newTotal b a a / 2 ≤ r) :
    (∑ q ∈ J12a.band N a, ∑ p ∈ J12a.band N a, Article169.A80N13.item b N p q) ≤ 2 * (r:ℝ) * H N := by
  have hh := normalized hn he b ha ha (r:=2*r) ⟨h.1,by linarith only [h.2]⟩
  push_cast at hh
  exact hh

theorem values (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Article169.A78N13.same N 1, BG17.main N t) ≤ 0.12229558493764149 * H N ∧
    (∑ t ∈ Article169.A78N13.mixed N, BG17.main N t) ≤ 0.234711285534009131 * H N ∧
    (∑ t ∈ Article169.A78N13.same N 2, BG17.main N t) ≤ 0.113659859950814815 * H N := by
  have a := twice_bound hn he false (Or.inl rfl) cert011
  have b := normalized hn he false (Or.inl rfl) (Or.inr rfl) cert012
  have c := twice_bound hn he false (Or.inr rfl) cert022
  simp only [Article169.A80N13.item,Bool.false_eq_true,ite_false] at a b c
  rw [Article169.A78N13.twice] at a c
  push_cast at a b c
  refine ⟨by linarith only [a],?_,by linarith only [c]⟩
  rw [Article169.A78N13.mixed,Article169.BQ16.keys,sum_image (Article169.BQ16.inject (by decide : 1 ≠ 2) N),
    sum_product,sum_comm]
  refine le_trans (le_of_eq ?_) b
  refine sum_congr rfl fun q hq ↦ sum_congr rfl fun p hp ↦ ?_
  simp only [Article169.A78N13.point,ite_eq_right (Article169.BQ16.apart (by decide : 1 ≠ 2) hp hq)]
theorem clipped_values (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Article169.A78N13.same N 1, Article169.A79N13.marked N t) ≤ 0.008653690431512845 * H N ∧
    (∑ t ∈ Article169.A78N13.mixed N, Article169.A79N13.marked N t) ≤ 0.013538104489437802 * H N ∧
    (∑ t ∈ Article169.A78N13.same N 2, Article169.A79N13.marked N t) ≤ 0.004896070657204736 * H N := by
  have a := twice_bound hn he true (Or.inl rfl) cert111
  have b := normalized hn he true (Or.inl rfl) (Or.inr rfl) cert112
  have c := twice_bound hn he true (Or.inr rfl) cert122
  have h (p q : ℕ) : Article169.A80N13.item true N p q = Article169.A80N13.onPair (Article169.A79N13.marked N) p q := rfl
  simp only [h] at a b c
  rw [Article169.A80N13.pair_expand] at a c
  push_cast at a b c
  rw [Article169.A80N13.cross_expand]
  unfold Article169.A78N13.same
  exact ⟨by linarith only [a],b,by linarith only [c]⟩

private def current (N : ℕ) :=
  max 0 (Article169.A80N13.discount N (Article169.A78N13.same N 1) 0.0845 0.12229558493764149 0.008653690431512845) +
  max 0 (Article169.A80N13.discount N (Article169.A78N13.mixed N) 0.070 0.234711285534009131 0.013538104489437802) +
  max 0 (Article169.A80N13.discount N (Article169.A78N13.same N 2) 0.0555 0.113659859950814815 0.004896070657204736)

/-- Additional credit, in final count units. Each pair class chooses
independently and keeps the old signed residual exactly once. -/
def extra (N : ℕ) := (500/89) * (current N - switching N)

theorem extra_nonneg (hn : threshold ≤ N) : 0 ≤ extra N := by
  unfold extra
  refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
  unfold current switching Article169.A80N13.discount
  have hp := P13.hpos (above hn)
  exact add_le_add (add_le_add (max_le_max le_rfl (by linarith only [hp]))
    (max_le_max le_rfl (by linarith only [hp]))) (max_le_max le_rfl (by linarith only [hp]))

open private Article169.A80N13.select_price from A80N13
private theorem net (hn : threshold ≤ N) (he : Even N) :
    Balance78.spent N + fixedCredit N + current N ≤ 0.03317853093070608 * H N +
      0.0845 * sideErr N + 0.0115 * (Next75A17.tripleErr N - anchorErr N) := by
  obtain ⟨h1,h2,h3⟩ := values hn he
  obtain ⟨g1,g2,g3⟩ := clipped_values hn he
  have a := Article169.A80N13.select_price hn he (w:=0.0845) (by norm_num) h1 g1
  have b := Article169.A80N13.select_price hn he (w:=0.070) (by norm_num) h2 g2
  have c := Article169.A80N13.select_price hn he (w:=0.0555) (by norm_num) h3 g3
  rw [Article169.A80N13.spent_identity]
  unfold fixedCredit Article169.A80N13.fixedErr current
  linarith only [a,b,c,(Article169.A80N13.signed_triples hn he).2.2,P13.hpos (above hn)]

theorem original_fine (hn : threshold ≤ N) (he : Even N) :
    Balance78.spent N + fixedCredit N + switching N ≤ 0.03317853093070608 * H N +
      0.0845 * sideErr N + 0.0115 * (Next75A17.tripleErr N - anchorErr N) := by
  have h := extra_nonneg hn
  unfold extra at h
  linarith only [h,net hn he]

open Window78
open Select80 (charge refunds)
open private Article169.A80N14.settle from A80N14
open private Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tailFee from A77N04
open private Article169.A80N16.before Article169.A80N16.floor from A80N16
theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9564588043477938966 * H N + 0.98963733527751033925 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N) -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold Window79.extra A80N13.uplift A79N13.returned
  linarith only [A80N20.net_lower hn he,A79N04.reserve_identity hn,original_fine hn he,hh,hp]

theorem balance_extra (hn : threshold ≤ N) (he : Even N) :
    0.9564588043477938966 * H N + 0.98963733527751033925 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N + extra N) -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold extra Window79.extra A80N13.uplift A79N13.returned
  linarith only [A80N20.net_lower hn he,A79N04.reserve_identity hn,net hn he,hh,hp]

theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.1993808563856716556 * H N + 6.18971045742329664 * (H N / log N) -
      4.00000000000005 * totalErr N - cost N + refunds N + extra N + A80N14.bonus N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold refunds cost credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [balance_extra hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,A80N19.off_diagonal hn he,hp,hh]

theorem tilted (hn : threshold ≤ N) (he : Even N) :
    0.1989058718190516556 * H N + 6.18971045742329664 * (H N / log N) -
      (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N) - cost N + refunds N + extra N <
      (D b170 N:ℝ) := by
  have h := Article169.A80N16.before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  have hr := le_max_right (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  unfold refunds A80N16.pairErr A80N16.pairBill cost credit shortCredit A78N16.saved
  unfold Window79.pairGain
  rcases max_choice (0.277 * A79N16.orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + A79N16.orient N + A79N08.returned N + A79N08.choice N -
      1.812721 * totalErr N) with hh'|hh' <;> rw [hh']
  · linarith only [balance_extra hn he,A79N04.book hn,Balance78.separate hn,h,
      A79N16.lower_error hn he,A80N16.adaptive_pair hn he,A80N16.fixed_bill hn he,hl,hp,hh,
      A79N08.choice_nonneg N,A80N19.off_diagonal hn he]
  · linarith only [balance_extra hn he,A79N04.book hn,Balance78.separate hn,h,
      A79N16.lower_error hn he,A80N16.adaptive_pair hn he,A80N16.moving_bill hn he,hr,hp,hh,
      Band55.total_nonneg N,A80N19.off_diagonal hn he]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.1993808563856716556 * H N + 6.18971045742329664 * (H N / log N) -
      charge N - cost N + refunds N + extra N < (D b170 N:ℝ) := by
  unfold charge
  rcases min_choice (4.00000000000005 * totalErr N - A80N14.bonus N)
    (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N + 0.00047498456662 * H N)
      with h|h <;> rw [h]
  · linarith only [excluded hn he]
  linarith only [tilted hn he]

#print axioms extra_nonneg
#print axioms original_fine
#print axioms balance
#print axioms effective
end Article169.A81N13
