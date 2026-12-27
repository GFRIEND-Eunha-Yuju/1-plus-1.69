import Bridge65
import Finish64

/-! First-band diagonal for Article169. Reuse the BQ08 product-radius majorant and
Rect64 price, with 64 equal intervals on [100/1149, 0.105]. The width estimates
adapt BP08, and the one-dimensional secant argument adapts BQ08. Values of the
majorant at the 4225 grid vertices need just 129 distinct rational certificates.
All table entries are checked below. Theorem main00 isolates the effect on the
diagonal. Theorem main includes the two mixed pairs using the same refined axis. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.R66A08
open Finset Filter Real Sift Duo55 Charge55
open private Article169.BM17.in_early from Route57.M17
open private Article169.BF15.local_nonneg from Route56.F15
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.axis Article169.BP17.size_bounds from Route59.P17
open private Article169.BQ08.band Article169.BQ08.D Article169.BQ08.arg Article169.BQ08.nonneg
  Article169.BQ08.secant Article169.BQ08.cap Article169.BQ08.cap_le Article169.BQ08.delta
  Article169.BQ08.F Article169.BQ08.weight Article169.BQ08.point from Route60.Q08
open private Article169.BQ11.early from Route60.Q11
open private Article169.Rect64.quad Article169.Rect64.quadQ Article169.Rect64.cast_quad
  Article169.Rect64.axis_bound from Rect64
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.cross_eq Article169.BQ16.diag_eq Article169.BQ16.acts from Route60.Q16
open private Article169.Rect64.price Article169.Rect64.rectangle from Rect64
variable {N i j p : ℕ} {x : ℝ}

/-- Direct use of the three Rect64 slots is a regression on band 0. -/
theorem coarse :
    0.21303715825340 ≤ (12.9023388 : ℚ) *
      (0.9999999999 * 0.0176122969 - Article169.Rect64.rectangle 0 0 / 2) ∧
    (12.9023388 : ℚ) * (0.9999999999 * 0.0176122969 -
      Article169.Rect64.rectangle 0 0 / 2) < 0.21303715825341 := by
  decide +kernel

private def edge (i : ℕ) : ℚ := 100/1149 + i * ((0.105 - 100/1149) / 64)
private def spanQ (i : ℕ) := edge (i+1) - edge i
private def width (i : ℕ) : ℚ :=
  (([
    3220589581,3210250672,3199977932,3189770727,3179628433,3169550432,3159536115,
    3149584879,3139696132,3129869285,3120103760,3110398985,3100754394,3091169429,
    3081643539,3072176180,3062766813,3053414908,3044119940,3034881390,3025698746,
    3016571502,3007499159,2998481223,2989517205,2980606623,2971749002,2962943870,
    2954190762,2945489219,2936838786,2928239014,2919689459,2911189683,2902739253,
    2894337739,2885984719,2877679773,2869422488,2861212455,2853049270,2844932532,
    2836861846,2828836821,2820857071,2812922215,2805031873,2797185673,2789383245,
    2781624224,2773908249,2766234962,2758604010,2751015044,2743467718,2735961691,
    2728496624,2721072183,2713688038,2706343860,2699039327,2691774119,2684547918,
    2677360411
  ] : List ℕ).getD i 0 : ℚ) / 10^12

private def limit (i : ℕ) : ℚ :=
  spanQ i + 1/10^12 - edge i * (width i - 4/10^12)
private def hiWt (i : ℕ) := limit i / spanQ i
private def loWt (i : ℕ) := width i - hiWt i
private def node (i : ℕ) : ℝ := edge i
private def quad (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range 64, ((loWt i : ℝ) * f (node i) + (hiWt i : ℝ) * f (node (i+1)))
private def quadQ (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ range 64, (loWt i * f i + hiWt i * f (i+1))

private def vertex (k : ℕ) : ℚ :=
  (([
    396276271191,399196460590,402134895264,405091653660,408066814612,411060457333,
    414072661426,417103506880,420153074076,423221443787,426308697181,429414915824,
    432540181680,435684577118,438848184908,442031088227,445233370663,448455116214,
    451696409289,454957334718,458237977745,461538424037,464858759684,468199071201,
    471559445531,474939970050,478340732563,481761821313,485203324983,488665332693,
    492147934009,495651218941,499175277950,502720201945,506286082292,509873010809,
    513481079779,517110381941,520761010503,524433059137,528126621987,531841793669,
    535578669275,539337344373,543117915016,546920477738,550745129562,554591967999,
    558461091053,562352597225,566266585513,570203155417,574162406941,578144440598,
    582149357410,586177258913,590228247160,594302424724,598399894700,602520760708,
    606665126901,610833097960,615024779103,619240276088,623479695215,627743143326,
    632030727816,636342556628,640678738263,645039381780,649424596798,653834493504,
    658269182653,662728775570,667213384160,671723120903,676258098865,680818431697,
    685404233639,690015619525,694652704789,699315605461,704004438180,708719320190,
    713460369349,718227704129,723021443622,727841707546,732688616242,737562290685,
    742462852483,747390423885,752345127782,757327087711,762336427860,767373273074,
    772437748854,777529981366,782650097444,787798224590,792974490985,798179025489,
    803411957646,808673417687,813963536537,819282445818,824630277854,830007165674,
    835413243017,840848644337,846313504808,851807960328,857332147522,862886203748,
    868470267105,874084476430,879728971310,885403892083,891109379843,896845576446,
    902612624515,908410667443,914239849400,920100315337,925992210992,931915682891,
    937870878361,943857945526,949877033320
  ] : List ℕ).getD k 0 : ℚ) / 10^13

private theorem vertices : ∀ k ∈ range 129,
    Article169.BQ08.cap (edge 0) (edge k) ≤ vertex k := by
  decide +kernel

private theorem cap_bound (hi : i ≤ 64) (hj : j ≤ 64) :
    Article169.BQ08.cap (edge i) (edge j) ≤ vertex (i+j) := by
  have h := vertices (i+j) (mem_range.mpr (by omega))
  have he : edge i + edge j = edge 0 + edge (i+j) := by unfold edge; push_cast; ring
  unfold Article169.BQ08.cap at h ⊢
  rw [he]
  exact h

private def cost := quadQ fun i ↦ quadQ fun j ↦ vertex (i+j)

private theorem numeric : cost ≤ (0.002195160806282 : ℚ) := by
  decide +kernel

private def tile (N i : ℕ) :=
  (primes (Cut.z N (edge (i+1))) \ primes (Cut.z N (edge i))).filter fun p => ¬ p ∣ N

private theorem endpoints (hi : i < 64) :
    0.01 ≤ (edge i : ℝ) ∧ (edge i : ℝ) ≤ edge (i+1) ∧ (edge (i+1) : ℝ) ≤ 1 ∧
    Range52.edge 0 ≤ edge i ∧ (edge (i+1) : ℝ) ≤ Range52.edge (0+1) := by
  have h : ∀ i ∈ range 64, (0.01:ℚ) ≤ edge i ∧ edge i ≤ edge (i+1) ∧ edge (i+1) ≤ 1 ∧
      Tables.edges.getD 0 0 ≤ edge i ∧ edge (i+1) ≤ Tables.edges.getD (0+1) 0 := by
    decide +kernel
  have t := h _ (mem_range.mpr hi)
  unfold Range52.edge
  rw [show (0.01:ℝ) = ((0.01:ℚ):ℝ) by norm_num]
  exact_mod_cast t

private theorem tile_band (hn : threshold ≤ N) (hi : i < 64) :
    tile N i ⊆ J12a.band N 0 := by
  rw [BD11.band_eq hn (by decide : 0 < 16)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  obtain ⟨_,_,_,hl,hu⟩ := endpoints hi
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr (hz hu) h,fun h' => g (hpr (hz hl) h')⟩,hd⟩

private theorem tile_early (hn : threshold ≤ N) (hi : i < 64) :
    tile N i ⊆ Duo55.early N := by
  intro p hp
  exact Article169.BM17.in_early (tile_band hn hi hp)

private theorem covers (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) :
    ∃ i ∈ range 64, p ∈ tile N i := by
  rw [BD11.band_eq hn (by decide)] at hp
  rw [show Range52.edge 0 = (edge 0:ℝ) by norm_num [Range52.edge,Tables.edges,edge,List.getD]] at hp
  obtain ⟨hh,hd⟩ := mem_filter.mp hp
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hh
  have aux (k : ℕ) (hk : p ∈ primes (Cut.z N (edge k))) : ∃ i ∈ range k, p ∈ tile N i := by
    induction k with
    | zero => exact (hl hk).elim
    | succ k ih =>
      by_cases h : p ∈ primes (Cut.z N (edge k))
      · obtain ⟨i,hi,hp'⟩ := ih h
        exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hp'⟩
      · exact ⟨k,mem_range.mpr (Nat.lt_succ_self _),mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk,h⟩,hd⟩⟩
  rw [show Range52.edge (0+1) = (edge 64:ℝ) by
    norm_num [Range52.edge,Tables.edges,edge,List.getD]] at hu
  exact aux 64 hu

private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (hi : i < 64) (hp : p ∈ tile N i) :
    0 ≤ gap N i p ∧ gap N i p ≤ spanQ i := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hpr := (BD05.early_prime N p (tile_early hn hi hp))
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hp0 : Cut.z N ((edge i)) ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold gap spanQ
  rw [Rat.cast_sub, sub_le_sub_iff_right,sub_nonneg,le_div_iff₀ hl,div_le_iff₀ hl,
    ← log_rpow h0, ← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hp0),
    log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le⟩

/-- The first logarithmic moment has the length of the band as its main term. -/
private theorem moment (hn : threshold ≤ N) (hi : i < 64) :
    (∑ q ∈ tile N i, (log q / log N) / ((q:ℝ)-1)) ≤
      (edge (i+1) : ℝ) - edge i + 1/10^12 := by
  let a : ℝ := edge i
  let b : ℝ := edge (i+1)
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  obtain ⟨ha,hab,_⟩ := endpoints hi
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
  have sub : tile N i ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ tile N i, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private def minor (x : ℚ) : ℚ := ∑ j ∈ range 10, x^j / (j.factorial : ℚ)

private theorem certified : ∀ j ∈ range 64, 0 ≤ width j - 1/10^12 ∧
    edge (j+1) / edge j ≤ minor (width j - 1/10^12) := by
  decide +kernel

/-- Each rational upper bound is certified by a lower Taylor bound for exp. -/
private theorem tile_upper (hn : threshold ≤ N) (hi : i < 64) :
    (∑ q ∈ tile N i, 1 / ((q : ℝ) - 1)) ≤ (width i : ℝ) := by
  obtain ⟨ha, hb,_⟩ := endpoints hi
  have ha0 : 0 < (edge i:ℝ) := by linarith only [ha]
  obtain ⟨hx, hy⟩ := certified i (mem_range.mpr hi)
  have hx' := (Rat.cast_le (K := ℝ)).mpr hx
  have hy' := (Rat.cast_le (K := ℝ)).mpr hy
  unfold minor at hy'
  push_cast at hx' hy'
  refine le_trans ?_ ((BL09.interval_sharp hn ha hb).trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => ?_
    have hp : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  rw [← le_sub_iff_add_le, log_le_iff_le_exp (div_pos (ha0.trans_le hb) ha0)]
  exact hy'.trans (Real.sum_le_exp_of_nonneg hx' 10)

private def major (x : ℚ) : ℚ :=
  (∑ j ∈ range 10, x^j / (j.factorial : ℚ)) +
    x^10 * ((10:ℕ)+1:ℚ) / (((10:ℕ).factorial:ℚ) * 10)

private theorem certificate : ∀ j ∈ range 64,
    let x := width j - 4/10^12 + 2/10^12
    0 ≤ x ∧ x ≤ 1 ∧ major x ≤ edge (j+1) / edge j := by
  decide +kernel

/-- The upper and lower numerical estimates use the same table, with
a gap of four trillionths in every band. -/
private theorem tile_lower (hn : threshold ≤ N) (hi : i < 64) :
    (width i:ℝ) - 4/10^12 ≤ ∑ p ∈ tile N i, 1/((p:ℝ)-1) := by
  obtain ⟨l,u,h⟩ := certificate i (mem_range.mpr hi)
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  unfold major at h'
  push_cast at l' u' h'
  obtain ⟨ha,hb,hc,_⟩ := endpoints hi
  have ha0 : 0 < (edge i:ℝ) := by linarith
  refine le_trans ?_ (BD11.interval_lower hn ha hb hc)
  rw [le_sub_iff_add_le,le_log_iff_exp_le (div_pos (ha0.trans_le hb) ha0)]
  exact (Real.exp_bound' l' u' (n:=10) (by decide)).trans h'

private def first (N i : ℕ) := ∑ p ∈ tile N i, gap N i p * Z13.a p
private def zero (N i : ℕ) := ∑ p ∈ tile N i, Z13.a p

private theorem moments_bound (hn : threshold ≤ N) (hi : i < 64) :
    0 ≤ zero N i ∧ zero N i ≤ (width i : ℝ) ∧
    0 ≤ first N i ∧ first N i ≤ (limit i : ℝ) := by
  have h0 : ∀ p ∈ tile N i, 0 ≤ Z13.a p := fun p hp =>
    Article169.BF15.local_nonneg (tile_early hn hi hp)
  refine ⟨sum_nonneg h0, tile_upper hn hi, sum_nonneg fun p hp =>
    mul_nonneg (gap_bounds hn hi hp).1 (h0 p hp), ?_⟩
  have h : 0 ≤ (edge i:ℝ) := le_trans (by norm_num : (0:ℝ) ≤ 0.01) (endpoints hi).1
  have ht := sub_le_sub (moment hn hi)
    (mul_le_mul_of_nonneg_left (tile_lower hn hi) h)
  unfold first gap Z13.a limit spanQ
  push_cast
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [mul_one_div]
  exact ht

private theorem weights (hi : i < 64) :
    0 < (spanQ i : ℝ) ∧ 0 ≤ (loWt i : ℝ) ∧ 0 ≤ (hiWt i : ℝ) := by
  have h : ∀ k ∈ range 64, 0 < spanQ k ∧ 0 ≤ loWt k ∧ 0 ≤ hiWt k := by decide +kernel
  exact_mod_cast h i (mem_range.mpr hi)

private theorem nodes (hi : i ≤ 64) : Article169.BQ08.band (node i) := by
  have h : ∀ k ∈ range 65, 100/1149 ≤ edge k ∧ edge k ≤ 0.1345 := by decide +kernel
  unfold Article169.BQ08.band node ordinary
  rw [show (0.1345:ℝ) = ((0.1345:ℚ):ℝ) by norm_num,
    show (100:ℝ)/1149 = ((100/1149:ℚ):ℝ) by norm_num]
  exact_mod_cast h i (mem_range.mpr (by omega))

private theorem window (hn : threshold ≤ N) (hi : i < 64) (hx : Article169.BQ08.band x) :
    Article169.BP17.axis N (tile N i) (Article169.BQ08.D x) ≤
      (loWt i : ℝ) * Article169.BQ08.D x (node i) + (hiWt i : ℝ) * Article169.BQ08.D x (node (i+1)) := by
  have hs := (weights hi).1
  have ha := nodes hi.le
  have hb := nodes (Nat.succ_le_of_lt hi)
  have sp : (spanQ i : ℝ) = node (i+1) - node i := by
    simp only [spanQ,node,Rat.cast_sub]
  obtain ⟨m,hm,he,h⟩ := Article169.BQ08.secant hx ha hb (sub_pos.mp (sp ▸ hs))
  obtain ⟨_,h0,_,h1⟩ := moments_bound hn hi
  calc
    _ ≤ Article169.BQ08.D x (node i) * zero N i + m * first N i := by
      unfold Article169.BP17.axis zero first
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl,hu⟩ := gap_bounds hn hi hp
      rw [sp] at hu
      change 0 ≤ V04.size N p - node i at hl
      change V04.size N p - node i ≤ _ at hu
      rw [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right
        (h _ (sub_nonneg.mp hl) (by linarith only [hu]))
        (Article169.BN17.ap_nonneg (tile_early hn hi hp))
    _ ≤ Article169.BQ08.D x (node i) * (width i:ℝ) + m * (limit i:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (Article169.BQ08.nonneg hx ha))
        (mul_le_mul_of_nonneg_left h1 hm)
    _ = _ := by
      rw [he,← sp]
      unfold loWt hiWt
      push_cast
      field_simp
      ring

private theorem axis_le (hn : threshold ≤ N) (hx : Article169.BQ08.band x) :
    Article169.BP17.axis N (J12a.band N 0) (Article169.BQ08.D x) ≤ quad (Article169.BQ08.D x) := by
  let g (p : ℕ) := Article169.BQ08.D x (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ J12a.band N 0) : 0 ≤ g p :=
    mul_nonneg
      (Article169.BQ08.nonneg hx (Article169.BP17.size_bounds hn (Article169.BM17.in_early hp)))
      (Article169.BN17.ap_nonneg (Article169.BM17.in_early hp))
  refine le_trans (b := ∑ i ∈ range 64, ∑ p ∈ tile N i, g p) ?_
    (sum_le_sum fun _ hi ↦ window hn (mem_range.mp hi) hx)
  have e (i : ℕ) (hi : i ∈ range 64) :
      ∑ p ∈ tile N i, g p =
        ∑ p ∈ J12a.band N 0, if p ∈ tile N i then g p else 0 := by
    rw [← sum_filter, show (J12a.band N 0).filter (· ∈ tile N i) =
        tile N i by
      ext p
      rw [mem_filter, and_iff_right_of_imp (fun h ↦ tile_band hn (mem_range.mp hi) h)]]
  rw [sum_congr rfl e,sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨j,hj,ht⟩ := covers hn hp
  refine le_trans ?_ (single_le_sum (f := fun i ↦
    if p ∈ tile N i then g p else 0)
    (fun _ _ ↦ ite_nonneg (hg p hp) le_rfl) hj)
  rw [ite_eq_left ht]

private theorem cast_quad {f : ℝ → ℝ} {g : ℕ → ℚ}
    (h : ∀ k ≤ 64, f (node k) ≤ (g k : ℝ)) : quad f ≤ (quadQ g : ℝ) := by
  unfold quad quadQ
  push_cast
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨_,hl,hr⟩ := weights (mem_range.mp hk)
  exact add_le_add (mul_le_mul_of_nonneg_left (h k (mem_range.mp hk).le) hl)
    (mul_le_mul_of_nonneg_left (h (k+1) (Nat.succ_le_of_lt (mem_range.mp hk))) hr)

private theorem box (hn : threshold ≤ N) :
    (∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0, Article169.BQ08.weight N z) ≤ (cost:ℝ) := by
  rw [sum_product]
  simp only [Article169.BQ08.weight, ← sum_mul]
  refine le_trans (b := Article169.BP17.axis N (J12a.band N 0)
    (fun x ↦ quad (Article169.BQ08.D x))) (sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_right
        (axis_le hn (Article169.BP17.size_bounds hn (Article169.BM17.in_early hp)))
        (Article169.BN17.ap_nonneg (Article169.BM17.in_early hp))) ?_
  have exch (f : ℝ → ℝ → ℝ) :
      Article169.BP17.axis N (J12a.band N 0) (fun x ↦ quad (f x)) =
        quad (fun y ↦ Article169.BP17.axis N (J12a.band N 0) (fun x ↦ f x y)) := by
    unfold Article169.BP17.axis quad
    simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
    rw [sum_comm]
  rw [exch,cost]
  refine cast_quad fun v hv ↦ ?_
  rw [show (fun t ↦ Article169.BQ08.D t (node v)) = Article169.BQ08.D (node v) by
    funext t; unfold Article169.BQ08.D Article169.BQ08.arg; rw [add_comm t]]
  refine (axis_le hn (nodes hv)).trans (cast_quad fun u hu ↦ ?_)
  exact (Article169.BQ08.cap_le (nodes hv) (nodes hu)).trans
    ((Rat.cast_le (K := ℝ)).mpr (cap_bound hv hu))

private theorem ordered (hn : threshold ≤ N) :
    2 * (∑ t ∈ (J12a.band N 0).powersetCard 2, Article169.BQ08.delta N t) ≤ (cost:ℝ) := by
  let S := J12a.band N 0 ×ˢ J12a.band N 0
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hz : ∀ z ∈ S, 0 ≤ Article169.BQ08.weight N z := by
    rintro ⟨p,q⟩ hw
    obtain ⟨hp,hq⟩ := mem_product.mp hw
    have ep := Article169.BM17.in_early hp
    have eq := Article169.BM17.in_early hq
    exact mul_nonneg (mul_nonneg (Article169.BQ08.nonneg (Article169.BP17.size_bounds hn ep)
      (Article169.BP17.size_bounds hn eq)) (Article169.BN17.ap_nonneg eq))
      (Article169.BN17.ap_nonneg ep)
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ (J12a.band N 0).powersetCard 2,
    ∑ z ∈ S with g z = t, Article169.BQ08.weight N z) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun z ↦ g z = {p,q}) := by
      intro z hz'
      rcases mem_insert.mp hz' with rfl | hz'
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hz']
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Article169.BQ08.weight N) sub
      (fun z h _ ↦ hz z (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]), two_mul]
    refine add_le_add (Article169.BQ08.point hn (Article169.BM17.in_early hp) (Article169.BM17.in_early hq) hpq) ?_
    rw [pair_comm p q]
    exact Article169.BQ08.point hn (Article169.BM17.in_early hq) (Article169.BM17.in_early hp) hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z h _ ↦ hz z h)).trans ?_
    exact box hn

/-- The exact band endpoints allow a sharper elementary mass than BD11.band0. -/
private theorem mass (hn : threshold ≤ N) :
    0.187682163034 ≤ Z10.mass (J12a.band N 0) := by
  rw [Z10.mass, BD11.band_eq hn (by decide : 0 < 16),
    show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine le_trans ?_ (BD11.interval_lower hn (by norm_num) (by norm_num) (by norm_num))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=10) (by decide)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

theorem pair_mass (hn : threshold ≤ N) :
    0.01761229716056047 ≤ Z10.layer (J12a.band N 0) 2 :=
  le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num) (mass hn))

/-- Ideal main term in the normalization of BP08.main00, before AP transfer. -/
theorem ideal00 (hn : threshold ≤ N) (he : Even N) :
    0.213078470767539 * H N ≤ ∑ t ∈ (J12a.band N 0).powersetCard 2,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
  have hl := pair_mass hn
  unfold Z10.layer at hl
  have hv : (cost:ℝ) ≤ 0.002195160806282 := by
    rw [show (0.002195160806282:ℝ) = ((0.002195160806282:ℚ):ℝ) by norm_num]
    exact (Rat.cast_le (K := ℝ)).mpr numeric
  have hd := (ordered hn).trans hv
  simp only [Article169.BQ08.delta, Article169.BQ08.F, sub_mul, sum_sub_distrib, ← mul_sum] at hd
  have hm : 0.01651471675565824 ≤ ∑ t ∈ (J12a.band N 0).powersetCard 2,
      Kernel53.factor false N ordinary (BE07.radius N t) * (1 / ((modulus t).totient:ℝ)) := by
    linarith only [hl, hd]
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num :
    (0.213078470767539 : ℝ) ≤ 12.9023388 * 0.01651471675565824) (P13.hpos (above hn)).le) ?_
  rw [mul_right_comm]
  refine (mul_le_mul (BG08.base_lower hn he) hm (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring

/-- A lower bound for the same binomial moment as BP08.explicit_lower.
The minus sign in front of the error is unchanged. -/
theorem pair00 (hn : threshold ≤ N) (he : Even N) :
    0.213078470767539 * H N - 3 * totalErr N ≤ BQ16.diag N 0 := by
  rw [Article169.BQ16.diag_eq N (by decide : 0 < 3)]
  have h := (Rat.cast_le (K := ℝ)).mpr numeric
  rw [show (0.213078470767539:ℝ) = ((0.213078470767539:ℚ):ℝ) by norm_num]
  refine Article169.Rect64.price hn he (L := 0.01761229716056047)
    (U := 0.002195160806282/2) ?_ ?_ ?_ (by norm_num)
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BM17.in_early (hs hx),hc⟩
  · exact le_trans (by norm_num) (pair_mass hn)
  · rw [Rat.cast_div,Rat.cast_ofNat]
    linarith only [ordered hn,h]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    (0.21307395496 + 0.000004515807539) * H N - 3 * totalErr N ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  rw [show (0.21307395496 : ℝ) + 0.000004515807539 = 0.213078470767539 by norm_num]
  exact pair00 hn he

/-- The part of the original BP16 credit not spent by the pointwise A02 lower bound.
This is measured in the same real units as the sieve. -/
def surplus (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N,
    let s := V20.low N (N-p)
    ((BP16.credit s : ℝ) -
      (R64A02.gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) : ℝ)) / 10^7

theorem surplus_nonneg (N : ℕ) : 0 ≤ surplus N := by
  refine sum_nonneg fun p hp ↦ ?_
  exact div_nonneg (sub_nonneg.mpr ((Int.cast_le (R := ℝ)).mpr (R64A02.point hp)))
    (by norm_num)

/-- Subtract the original prices before applying the analytic estimates.
In particular a unit of the 00 moment earns 16.9811322 - 5.3207549. -/
theorem exact_net (hn : threshold ≤ N) :
    BP16.refund N - Base58.weighted N =
      11.6603773 * BQ16.diag N 0 + 10.4678303 * BQ16.cross N 0 1 +
      10.0754717 * BQ16.cross N 0 2 + 10.0754717 * BQ16.diag N 1 +
      9.2830189 * BQ16.cross N 1 2 + 8.4905660 * BQ16.diag N 2 -
      12.9961327 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      5.6983482 * Base58.triples N + surplus N := by
  rw [R64A01.price hn]
  simp only [BQ16.diag, BQ16.cross, Base58.triples, BP16.refund, surplus, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  simp only [BQ16.countAt, BN01.card hn hp, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16), BN01.band_card hp (by decide : 2 < 16),
    R64A02.gain]
  push_cast
  ring

/-- The 01 and 02 pair errors share a single allowance by BQ11.explicit_lower. -/
theorem diag_net (hn : threshold ≤ N) (he : Even N) :
    6.6715494183527468363647 * H N - 206.0152353 * totalErr N + surplus N ≤
      BP16.refund N - Base58.weighted N := by
  rw [exact_net hn, Pool64.first_cross, Pool60.second]
  linarith only [pair00 hn he, BQ11.explicit_one hn he, BQ11.explicit_lower hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    BP17.explicit000 hn he, BP17.explicit_all hn he]

/-- Separate the actual gains in the two ledgers. -/
theorem diag_full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.14715718067133563 * H N + 5.3207547 * Third58.refund N + surplus N < Budget64.S N := by
  rw [Budget64.S, ← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb, diag_net hn he,
    BE15.singles_of_density hn he (by norm_num) (BD10.density hn he),
    BP17.explicit000 hn he, Band55.small_error hn hb, P13.hpos (above hn)]

/-- Isolated gain when all the other five pair bounds are kept unchanged. -/
theorem main00 : ∀ᶠ N : ℕ in atTop, Even N →
    (62.147104524651 + 0.00005265602033563) * H N +
      5.3207547 * Third58.refund N + surplus N < Budget64.S N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  linarith only [diag_full hn he hb]

/-! Reuse the refined axis once for the 01 and 02 rectangles. The other
axis is exactly Rect64. Rounding every vertex upwards keeps a fixed denominator. -/

private def roundCap (x y : ℚ) : ℚ :=
  (⌈10^14 * Article169.BQ08.cap x y⌉ : ℤ) / (10^14 : ℚ)

private theorem round_le (a b : ℚ) :
    Article169.BQ08.cap a b ≤ roundCap a b := by
  unfold roundCap
  rw [le_div_iff₀ (by norm_num), mul_comm]
  exact Int.le_ceil _

private def mixedCost (j : ℕ) : ℚ :=
  Article169.Rect64.quadQ j (fun y ↦ quadQ (fun k ↦ roundCap y (edge k)))

private theorem numeric01 : mixedCost 1 ≤ 0.00221830147698 := by decide +kernel
private theorem numeric02 : mixedCost 2 ≤ 0.00281373314996 := by decide +kernel

private theorem mixedBox (hn : threshold ≤ N) (hj : j < 3) :
    (∑ z ∈ J12a.band N 0 ×ˢ J12a.band N j, Article169.BQ08.weight N z) ≤
      (mixedCost j:ℝ) := by
  rw [sum_product]
  simp only [Article169.BQ08.weight, ← sum_mul]
  refine le_trans (b := Article169.BP17.axis N (J12a.band N 0)
    (fun x ↦ Article169.Rect64.quad j (Article169.BQ08.D x))) (sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_right
        (Article169.Rect64.axis_bound hn hj
          (Article169.BP17.size_bounds hn (Article169.BM17.in_early hp)))
        (Article169.BN17.ap_nonneg (Article169.BM17.in_early hp))) ?_
  have exch (f : ℝ → ℝ → ℝ) :
      Article169.BP17.axis N (J12a.band N 0) (fun x ↦ Article169.Rect64.quad j (f x)) =
        Article169.Rect64.quad j (fun y ↦
          Article169.BP17.axis N (J12a.band N 0) (fun x ↦ f x y)) := by
    unfold Article169.BP17.axis Article169.Rect64.quad
    simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
    rw [sum_comm]
  rw [exch, mixedCost]
  refine Article169.Rect64.cast_quad fun y hy ↦ ?_
  rw [show (fun t ↦ Article169.BQ08.D t y) = Article169.BQ08.D y by
    funext t; unfold Article169.BQ08.D Article169.BQ08.arg; rw [add_comm t]]
  refine (axis_le hn hy).trans (cast_quad fun u hu ↦ ?_)
  exact (Article169.BQ08.cap_le hy (nodes hu)).trans
    ((Rat.cast_le (K := ℝ)).mpr (round_le y (edge u)))

private theorem mixedPrice (hn : threshold ≤ N) (he : Even N)
    (hj : j < 3) (hne : 0 ≠ j) {L U B : ℚ}
    (hm : (L:ℝ) ≤ Z10.mass (J12a.band N j)) (hu : mixedCost j ≤ U)
    (hc : 0 ≤ L ∧ 0 ≤ 0.9999999999 * (0.187682163034 * L) - U ∧
      B ≤ 12.9023388 * (0.9999999999 * (0.187682163034 * L) - U)) :
    (B:ℝ) * H N - 3 * totalErr N ≤ BQ16.cross N 0 j := by
  rw [Article169.BQ16.cross_eq (by decide : 0 < 3) hj hne]
  refine Article169.Rect64.price hn he ?_ ?_ ?_ hc.2
  · intro t ht
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine mem_powersetCard.mpr ⟨?_, card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h | h
    · rw [h]; exact Article169.BM17.in_early hp
    · rw [mem_singleton.mp h]; exact Article169.BQ11.early hj hq
  · rw [Article169.BQ16.keys, sum_image (Article169.BQ16.inject hne N), sum_product,
      Rat.cast_mul, show ((0.187682163034:ℚ):ℝ) = 0.187682163034 by norm_num]
    refine (mul_le_mul (mass hn) hm ((Rat.cast_nonneg (K := ℝ)).mpr hc.1)
      ((by norm_num : (0:ℝ) ≤ 0.187682163034).trans (mass hn))).trans_eq ?_
    rw [← BD11.cross N hne]
    refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_
    dsimp only
    rw [modulus, prod_pair (Article169.BQ16.apart hne hp hq)]
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
    refine le_trans (sum_le_sum ?_) ((mixedBox hn hj).trans ((Rat.cast_le (K := ℝ)).mpr hu))
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    exact Article169.BQ08.point hn (Article169.BM17.in_early hp) (Article169.BQ11.early hj hq)
      (Article169.BQ16.apart hne hp hq)

theorem pair01 (hn : threshold ≤ N) (he : Even N) :
    0.28461935413932 * H N - 3 * totalErr N ≤ BQ16.cross N 0 1 := by
  rw [show (0.28461935413932:ℝ) = ((0.28461935413932:ℚ):ℝ) by norm_num]
  refine mixedPrice hn he (by decide) (by decide) (L := 0.129356021212) ?_
    numeric01 (by norm_num)
  rw [show ((0.129356021212:ℚ):ℝ) = 0.129356021212 by norm_num,
    Z10.mass, BD11.band_eq hn (by decide : 1 < 16),
    show Range52.edge 1 = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (1+1) = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine le_trans ?_ (BD11.interval_lower hn (by norm_num) (by norm_num) (by norm_num))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=10) (by decide)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

theorem pair02 (hn : threshold ≤ N) (he : Even N) :
    0.25003797069841 * H N - 3 * totalErr N ≤ BQ16.cross N 0 2 := by
  rw [show (0.25003797069841:ℝ) = ((0.25003797069841:ℚ):ℝ) by norm_num]
  refine mixedPrice hn he (by decide) (by decide) (L := 0.118247827668) ?_
    numeric02 (by norm_num)
  rw [show ((0.118247827668:ℚ):ℝ) = 0.118247827668 by norm_num,
    Z10.mass, BD11.band_eq hn (by decide : 2 < 16),
    show Range52.edge 2 = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (2+1) = 0.1345 by norm_num [Range52.edge,Tables.edges,List.getD]]
  refine le_trans ?_ (BD11.interval_lower hn (by norm_num) (by norm_num) (by norm_num))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (by norm_num)]
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=10) (by decide)).trans ?_
  norm_num [sum_range_succ, Nat.factorial]

/-- Use the three refined lower bounds, with 3 totalErr charged on each pair. -/
theorem net (hn : threshold ≤ N) (he : Even N) :
    6.6723764606930704197577 * H N - 236.2416504 * totalErr N + surplus N ≤
      BP16.refund N - Base58.weighted N := by
  rw [exact_net hn]
  linarith only [pair00 hn he, pair01 hn he, pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    BP17.explicit000 hn he, BP17.explicit_all hn he]

/-- Separate the actual gains in the two ledgers. -/
theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.14798422301165921355 * H N + 5.3207547 * Third58.refund N + surplus N < Budget64.S N := by
  rw [Budget64.S, ← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb, net hn he,
    BE15.singles_of_density hn he (by norm_num) (BD10.density hn he),
    BP17.explicit000 hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.788800835937165 := by
  have ht : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower, ← Budget64.S]
  unfold R
  linarith only [full hn he hb, P13.hpos (above hn), surplus_nonneg N, ht]

theorem more (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Budget64.available N + 0.000048872131147734 + surplus N / H N / 18 <
      Budget64.balance N := by
  have hp := P13.hpos (above hn)
  have hh : 62.14798422301165921355 + 5.3207547 * Third58.refund N / H N +
      surplus N / H N < Budget64.S N / H N := by
    rw [lt_div_iff₀ hp, add_mul, add_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
    exact full hn he hb
  unfold Budget64.available Budget64.balance Budget64.rowFee
  linarith only [hh]

/-- The increase is relative to the certified Pool64 coefficient.
No extra payment condition is used in this eventual statement. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    (62.147104524651 + 0.00087969836065921355) +
        (5.3207547 * Third58.refund N + surplus N) / H N < Budget64.S N / H N ∧
    0 ≤ surplus N ∧ Joint.Pooled N 1.788800835937165 ∧
    Budget64.available N + 0.000048872131147734 + surplus N / H N / 18 <
      Budget64.balance N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  refine ⟨?_, surplus_nonneg N, pooled hn he hb, more hn he hb⟩
  have hp := P13.hpos (above hn)
  rw [lt_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [full hn he hb]

/-- A sufficient condition only. The bill has not been bounded unconditionally. -/
theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N - surplus N ≤
      62.14792231636765921354 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hs := full hn he hb
  unfold Budget64.S at hs
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,hs,P13.hpos (above hn)]) (Sharp54.account hn)


#print axioms coarse
#print axioms ideal00
#print axioms pair00
#print axioms exact_net
#print axioms main00
#print axioms pair01
#print axioms pair02
#print axioms net
#print axioms main
#print axioms count
end Article169.R66A08
