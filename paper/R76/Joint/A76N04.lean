import Rank75

/-! Subdivide the first eight ordinary columns, retaining each delayed numerator
through the crossing at three. Each supporting line is integrated against both
prime moments before averaging over the anchors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 50000000
open scoped Classical
namespace Article169.A76N04
open Finset Filter Real Sift Anchor57 BM19 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN15.local_pos from Route58.N15
open private Article169.BD11.inside from Route55.D11
open private Article169.BQ15.e Article169.BQ15.blend Article169.BQ15.t
  Article169.BQ15.amount Article169.BQ15.cell Article169.BQ15.value
  Article169.BQ15.F Article169.BQ15.fee Article169.BQ15.special Article169.BQ15.label
  Article169.BQ15.column Article169.BQ15.interpolate Article169.BQ15.location
  Article169.BQ15.bounds Article169.BQ15.atSize Article169.BQ15.parent from Route60.Q15
open private Article169.R66A11.outer Article169.R66A11.tail
  Article169.R66A11.model Article169.R66A11.cost Article169.R66A11.fee_bounds from R66A11
open private Article169.R70A13.partition_tail Article169.R70A13.model_zero
  Article169.R70A13.shared_error Article169.R70A13.compare_unit from R70A13
open private Article169.Side75A14.tile Article169.Side75A14.tile_band
  Article169.Side75A14.edge Article169.Side75A14.gap_bounds Article169.Side75A14.gap
  Article169.Side75A14.moment Article169.Side75A14.tile_upper Article169.Side75A14.mid
  Article169.Side75A14.covers Article169.Side75A14.tangent Article169.Side75A14.width
  Article169.Side75A14.spanQ from Side75A14
attribute [local irreducible] Mertens52.eps
variable {N i j p k : ℕ}

open private Article169.BE15.J Article169.BE15.panel from Route56.E15
open private Article169.R66A03.point Article169.R66A03.area Article169.R66A03.integral_cap from R66A03
open private Article169.Next75A14.price Article169.Next75A14.repriced from Next75A14
private def knot (i k : ℕ) : ℚ :=
  Article169.BQ15.e i + k * (Article169.BQ15.e (i+1) - Article169.BQ15.e i) / 4
private def block (N i k : ℕ) :=
  (primes (Cut.z N (knot i (k+1))) \ primes (Cut.z N (knot i k))).filter (fun p => ¬p ∣ N)
private def wt (i k : ℕ) : ℚ :=
  (([
    1183445764801,1169603976420,1156082240208,1142869582463,1129955525494,1117330059913,1104983618759,1092907053320,973506877176,964121019339,
    954914418086,945881986633,1040592116212,1029875220158,1019376819055,1009090298297,999009307609,989127747975,979439759329,969939708972,
    960622180644,951481964234,942514046059,933713599694,1521818624902,1499006038163,1476867299742,1455372987017,1563889388546,1539808011213,
    1516457030005,1493803710987
  ] : List ℕ).getD ((i-3)*4+k) 0 : ℚ) / 10^14
private def lev (j : ℕ) := 0.499899 - Article169.BQ15.e j
private def arg (j i k : ℕ) := (lev j - knot i k) * 11.49
private def idx (j i k : ℕ) :=
  ([
    108,105,102,99,96,96,93,90,87,84,
    84,82,79,76,74,74,71,68,65,62,
    62,60,57,54,51,51,48,45,42,39,
    39,35,30,25,20,20,15,10,5,0,
    94,91,88,85,82,82,79,76,73,71,
    71,68,65,63,60,60,57,54,52,49,
    49,46,43,40,37,37,34,31,29,26,
    26,21,16,11,7,7,1,0,0,0,
    80,77,74,71,68,68,65,62,60,57,
    57,54,52,49,46,46,44,41,38,35,
    35,32,29,26,23,23,21,17,15,12,
    12,7,2,0,0,0,0,0,0,0,
    66,63,60,57,54,54,52,49,46,43,
    43,40,38,35,33,33,30,27,24,21,
    21,18,15,12,9,9,7,4,1,0,
    0,0,0,0,0,0,0,0,0,0
  ] : List ℕ).getD ((j*8+(i-3))*5+k) 0
private def height (j i k : ℕ) :=
  (([
    4292104091,4196066094,4099096817,4005359869,3906514324,3906514324,3815758591,3715011479,3613239031,3511502432,
    3511502432,3430488741,3330911776,3230333273,3146999749,3146999749,3039247017,2930320561,2820194529,2708842205,
    2708842205,2615500950,2501832691,2386857515,2270545019,2270545019,2152863727,2033781038,1913676096,1791693107,
    1791693107,1607354082,1397837990,1183838088,969642705,969642705,736172675,497121251,252215023,1159986,
    3834807197,3743395347,3641912827,3540469010,3436895295,3436895295,3332237592,3226472971,3119577765,3030009572,
    3030009572,2926342667,2821589811,2734764376,2627974479,2627974479,2514448723,2399619345,2303332517,2186038709,
    2186038709,2067352772,1947652786,1826086076,1703023314,1703023314,1578427219,1452259098,1346353546,1217203944,
    1217203944,999260538,781031020,553259667,344362139,344362139,70846002,0,0,0,
    3360405438,3254939888,3148350173,3040612069,2931700562,2931700562,2821589811,2710253110,2616925085,2503273105,
    2503273105,2393968562,2303332517,2191808184,2079026042,2079026042,1979586661,1858825094,1736167046,1611985796,
    1611985796,1486243036,1358898995,1229912364,1099240214,1099240214,989508268,837203265,724541460,587049030,
    587049030,354763974,116954709,0,0,0,0,0,0,0,
    2851231215,2740225879,2627974479,2514448723,2399619345,2399619345,2303332517,2186038709,2067352772,1947652786,
    1947652786,1832066945,1736167046,1618096056,1520111874,1520111874,1393201147,1264659061,1134443129,1002509182,
    1002509182,873339132,737891227,600583489,461364131,461364131,344362139,201503662,56574716,0,
    0,0,0,0,0,0,0,0,0,0
  ] : List ℕ).getD ((j*8+(i-3))*5+k) 0 : ℚ) / 10000000000
private def num (j i k : ℕ) :=
  (([
    32639444066319,32564582222460,32490962059653,32418613823920,32347568568500,32347568568500,32277858251192,32209515660449,32142574567472,32077069678023,
    32077069678023,32019372705799,31962894637178,31907662956538,31853705717790,31853705717790,31795283142198,31738510363556,31683429291342,31630083083843,
    31630083083843,31578516191810,31528774381869,31480904870820,31434956299850,31434956299850,31390978814916,31349024125454,31309145568206,31271398161318,
    31271398161318,31213925959096,31162677156023,31117932370453,31079987699107,31079987699107,31046716784353,31022341112056,31007318056332,31002134446745,
    32293477788954,32224823534660,32157563033558,32091730819046,32027362334150,32027362334150,31964494065940,31903163541989,31843409378146,31785271317617,
    31785271317617,31734362575104,31684826686584,31636695099002,31590000135119,31590000135119,31539842228293,31491545848204,31445159292738,31400732344676,
    31400732344676,31358316374954,31317964350054,31279730896270,31243672396950,31243672396950,31209847042314,31178314908522,31149138019828,31122380436428,
    31122380436428,31083696767289,31052091758759,31027893829518,31011450496795,31011450496795,31002789049896,31002134029591,31002134029591,31002134029591,
    31976945929594,31915304793702,31855232202493,31796767670451,31739951872491,31739951872491,31684826686584,31631435238325,31579821924571,31530032511329,
    31530032511329,31486820419519,31445159292738,31405085386093,31366636176247,31366636176247,31325867070779,31287205447564,31250707350313,31216430606319,
    31216430606319,31184434907988,31154781895434,31127535237297,31102760715703,31102760715703,31080526315711,31060902299234,31043961336557,31029778588708,
    31029778588708,31012615342622,31003540172828,31002134029591,31002134029591,31002134029591,31002134029591,31002134029591,31002134029591,31002134029591,
    31695714418860,31641972695254,31590000135119,31539842228293,31491545848204,31491545848204,31445159292738,31400732344676,31358316374954,31317964350054,
    31317964350054,31283457324041,31250707350313,31219756626239,31190648666882,31190648666882,31160522079548,31132788941295,31107514604025,31084766604274,
    31084766604274,31064614789978,31047131270931,31032390760592,31020470517324,31020470517324,31011450496795,31005413431340,31002445103913,31002134029591,
    31002134029591,31002134029591,31002134029591,31002134029591,31002134029591,31002134029591,31002134029591,31002134029591,31002134029591,31002134029591
  ] : List ℕ).getD ((j*8+(i-3))*5+k) 0 : ℚ) / 100000000000000
private def left (j i k : ℕ) := Article169.R66A03.point (idx j i k)
private def mid (j i k : ℕ) := (left j i k + (arg j i k - 1))/2
private def area (j i k : ℕ) :=
  Article169.R66A03.area (idx j i k) + (arg j i k - 1 - left j i k)*(height j i k/mid j i k)
private def poly (y : ℚ) := ∑ n ∈ range 10, y^n / (n.factorial:ℚ)

private theorem nodes : ∀ j ∈ range 4, ∀ i ∈ range 11, 3 ≤ i → ∀ k ∈ range 5,
    2 ≤ arg j i k ∧ arg j i k ≤ 5 ∧ 3.5621452 ≤ 11.49 * num j i k ∧
    (3 < arg j i k → idx j i k ≤ 354 ∧ 0 ≤ area j i k ∧ 2 ≤ left j i k ∧
      left j i k ≤ arg j i k - 1 ∧ 0 ≤ height j i k ∧
      height j i k * (mid j i k - 1) ≤ mid j i k ∧ mid j i k - 1 ≤ poly (height j i k) ∧
      3.5621452 * (1 + area j i k) ≤ 11.49 * num j i k) := by
  decide +kernel

private def span (i k : ℕ) := knot i (k+1) - knot i k
private def center (i k : ℕ) := span i k / wt i k
private def K (j i k : ℕ) := (num j i k - num j i (k+1)) / span i k
private def V (j i k : ℕ) := num j i k + K j i k * knot i k
private def g (j i k : ℕ) := (V j i k - lev j * K j i k)*(lev j - 0.2945)/(lev j - center i k)^2
private def slope (j i k : ℕ) := K j i k + g j i k
private def intercept (j i k : ℕ) :=
  0.2945*K j i k + V j i k - slope j i k * lev j + 2*g j i k*center i k
private def budget (j i k : ℕ) :=
  (intercept j i k + 1/10^10) * wt i k - slope j i k * (span i k - 1/10^12)
private def price (j i : ℕ) :=
  if i < 11 then ∑ k ∈ range 4, budget j i k else Article169.Next75A14.price j i
private def outer (j : ℕ) : ℚ :=
  ([0.1445247924039,0.1478024132909,0.1513836977204,0.1552697795803] : List ℚ).getD j 0
private theorem row (hj : j < 4) :
    (∑ i ∈ range 19, price j (3+i)) ≤ outer j := by
  have h : ∀ j ∈ range 4, (∑ i ∈ range 19, price j (3+i)) ≤ outer j := by decide +kernel
  exact h j (mem_range.mpr hj)
private theorem data : ∀ i ∈ range 11, 3 ≤ i → ∀ k ∈ range 4,
    0.105 ≤ knot i k ∧ knot i k ≤ knot i (k+1) ∧ knot i (k+1) ≤ 0.2945 ∧
    0 ≤ wt i k - 1/10^12 ∧
    knot i (k+1) / knot i k ≤ ∑ n ∈ range 10, (wt i k - 1/10^12)^n / (n.factorial:ℚ) := by
  decide +kernel

private theorem limits (hi : i < 11) (hi' : 3 ≤ i) (hk : k < 4) :
    0.105 ≤ (knot i k : ℝ) ∧ (knot i k:ℝ) ≤ knot i (k+1) ∧ (knot i (k+1):ℝ) ≤ 0.2945 := by
  obtain ⟨a,b,c,_⟩ := data i (mem_range.mpr hi) hi' k (mem_range.mpr hk)
  have t := And.intro ((Rat.cast_le (K:=ℝ)).mpr a) ((Rat.cast_le (K:=ℝ)).mpr c)
  push_cast at t
  exact ⟨t.1,by exact_mod_cast b,t.2⟩

private theorem partition (hn : threshold ≤ N) (hi : i < 11) (hi' : 3 ≤ i)
    (f : ℕ → ℝ) :
    (∑ p ∈ Article169.BQ15.cell N i, f p) = ∑ k ∈ range 4, ∑ p ∈ block N i k, f p := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  let S (x : ℝ) := primes (Cut.z N x)
  have sub {x y : ℝ} (h : x ≤ y) : S x ⊆ S y := by
    intro p hp
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))),hp⟩
  let T := fun k ↦ ∑ p ∈ S (knot i k), if ¬p ∣ N then f p else 0
  have eq (k : ℕ) (hk : k ∈ range 4) :
      (∑ p ∈ block N i k, f p) = T (k+1) - T k := by
    rw [block,sum_filter]
    exact sum_sdiff_eq_sub (sub (limits hi hi' (mem_range.mp hk)).2.1)
  rw [sum_congr rfl eq,sum_range_sub,Article169.BQ15.cell,sum_filter]
  unfold T
  rw [show knot i 0 = Article169.BQ15.e i by unfold knot; push_cast; ring,
      show knot i 4 = Article169.BQ15.e (i+1) by unfold knot; push_cast; ring]
  exact sum_sdiff_eq_sub (sub (Article169.BQ15.bounds (show i < 22 by omega)).2.1.le)

private theorem moments (hn : threshold ≤ N) (hi : i < 11) (hi' : 3 ≤ i) (hk : k < 4) :
    (∑ q ∈ block N i k, Z13.a q) ≤ (wt i k : ℝ) ∧
    (span i k:ℝ) - 1/10^12 ≤ (∑ q ∈ block N i k, V04.size N q * Z13.a q) := by
  obtain ⟨ha,hb,_⟩ := limits hi hi' hk
  have ha' : 0.01 ≤ (knot i k:ℝ) := by linarith
  have ha0 : 0 < (knot i k:ℝ) := by linarith
  obtain ⟨_,_,_,hx,hy⟩ := data i (mem_range.mpr hi) hi' k (mem_range.mpr hk)
  have hx' := (Rat.cast_le (K := ℝ)).mpr hx
  have hy' := (Rat.cast_le (K := ℝ)).mpr hy
  push_cast at hx' hy'
  constructor
  · refine le_trans ?_ ((BL09.interval_sharp hn ha' hb).trans ?_)
    · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => ?_
      have hp : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
      exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
    rw [← le_sub_iff_add_le, log_le_iff_le_exp (div_pos (ha0.trans_le hb) ha0)]
    exact hy'.trans (Real.sum_le_exp_of_nonneg hx' 10)
  · have h := BG03.interval_lower hn ha' hb
    simp only [Z13.a,mul_one_div,V04.size,span,Rat.cast_sub]
    simp_rw [div_right_comm (log _) (log N) _]
    rw [← sum_div,le_div_iff₀ (show (0:ℝ) < log N by linarith only [K15.huge hn])]
    unfold block
    linarith only [h,K15.huge hn]

private theorem signs : ∀ j ∈ range 4, ∀ i ∈ range 11, 3 ≤ i → ∀ k ∈ range 4,
    0 ≤ intercept j i k ∧ 0 ≤ slope j i k ∧
    num j i (k+1) = V j i k - K j i k * knot i (k+1) ∧
    0 ≤ g j i k ∧
    g j i k * (lev j - center i k)^2 = (V j i k - lev j * K j i k)*(lev j - 0.2945) := by
  decide +kernel

/-- Evaluate both branches at the actual subcell endpoints. -/
private theorem node (hj : j < 4) (hi : i < 11) (hl : 3 ≤ i) (hk : k ≤ 4) :
    (arg j i k:ℝ) * buchstabF cBuchstab (arg j i k) ≤ 11.49 * (num j i k:ℝ) := by
  obtain ⟨ha,hb,hc,ht⟩ := nodes j (mem_range.mpr hj) i (mem_range.mpr hi) hl
    k (mem_range.mpr (by omega))
  have hp : (0:ℝ) < arg j i k := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ) < 2) ha
  by_cases h : 3 < arg j i k
  · obtain ⟨hj',hn,hlo,hr,hy,hv,hu,hg⟩ := ht h
    have hn' : (0:ℝ) ≤ area j i k := by exact_mod_cast hn
    have hJ : Article169.BE15.J ((arg j i k:ℝ)-1) ≤ (area j i k:ℝ) := by
      have ha' : Article169.BE15.J (left j i k) ≤ (Article169.R66A03.area (idx j i k):ℝ) :=
        Article169.R66A03.integral_cap _ hj'
      have hl' : (2:ℝ) ≤ left j i k := by exact_mod_cast hlo
      have hr' := (Rat.cast_le (K := ℝ)).mpr hr
      have hy' : (0:ℝ) ≤ height j i k := by exact_mod_cast hy
      have hv' := (Rat.cast_le (K := ℝ)).mpr hv
      have hu' := (Rat.cast_le (K := ℝ)).mpr hu
      unfold area
      unfold mid at hv' hu' ⊢
      unfold poly at hu'
      push_cast at hr' hv' hu' ⊢
      have ht' := (log_le_iff_le_exp (by linarith only [hl',hr'] :
        (0:ℝ) < ((left j i k:ℝ) + ((arg j i k:ℝ)-1))/2-1)).mpr
        (hu'.trans (sum_le_exp_of_nonneg hy' 10))
      exact (Article169.BE15.panel hl' hr' ht' hv').trans (add_le_add ha' le_rfl)
    rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast h.le) (by exact_mod_cast hb),
      ← mul_assoc, mul_div_cancel₀ _ hp.ne']
    have hg' := (Rat.cast_le (K := ℝ)).mpr hg
    push_cast at hg'
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ) cBuchstab_pos.le).trans
      ((mul_le_mul_of_nonneg_right BP15.constant_upper (by positivity)).trans hg')
  · rw [buchstabF_on_zero_three _ hp (by exact_mod_cast le_of_not_gt h),mul_div_cancel₀ _ hp.ne']
    have hc' := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at hc'
    exact BP15.constant_upper.trans hc'

/-- BQ15.numerator controls a whole crossing without assuming C/s above three. -/
private theorem affine {x : ℝ} (hj : j < 4) (hi : i < 11) (hi' : 3 ≤ i) (hk : k < 4)
    (hl : (knot i k:ℝ) ≤ x) (hu : x ≤ (knot i (k+1):ℝ)) :
    ((lev j:ℝ) - x) * Article169.BQ15.F (Article169.BQ15.e j) x ≤
      (V j i k:ℝ) - (K j i k:ℝ)*x := by
  have h := (nodes j (mem_range.mpr hj) i (mem_range.mpr hi) hi' (k+1)
    (mem_range.mpr (by omega))).1
  have ht : (2:ℝ) ≤ arg j i (k+1) := by exact_mod_cast h
  have ha := node hj hi hi' (show k ≤ 4 by omega)
  have hb := node hj hi hi' (show k+1 ≤ 4 by omega)
  have he := congrArg (fun v : ℚ => (v:ℝ))
    (signs j (mem_range.mpr hj) i (mem_range.mpr hi) hi' k (mem_range.mpr hk)).2.2.1
  push_cast at he
  have he' : (num j i k:ℝ) = (V j i k:ℝ) - (K j i k:ℝ) * knot i k := by
    unfold V
    push_cast
    ring
  have out := BQ15.numerator (l := (arg j i (k+1):ℝ)) (u := (arg j i k:ℝ))
    (x := ((lev j:ℝ)-x)*11.49)
    (A := ((V j i k:ℝ) - K j i k * (lev j:ℝ))*11.49) (B := (K j i k:ℝ))
    (by linarith only [ht]) (by unfold arg; push_cast; linarith only [hu])
    (by unfold arg; push_cast; linarith only [hl]) (Or.inl ht)
    (hb.trans (by rw [he]; unfold arg; push_cast; exact le_of_eq (by ring)))
    (ha.trans (by rw [he']; unfold arg; push_cast; exact le_of_eq (by ring)))
  rw [Article169.BQ15.F,← show (lev j:ℝ) = 0.499899 - (Article169.BQ15.e j:ℝ) by
    unfold lev; push_cast; rfl]
  linarith only [out]

private theorem tangent_bound {x : ℝ} (hj : j < 4) (hi : i < 11)
    (hi' : 3 ≤ i) (hk : k < 4) (hl : (knot i k:ℝ) ≤ x) (hu : x ≤ knot i (k+1)) :
    Article169.BQ15.value true j i x ≤
      ((intercept j i k:ℝ) + 1/10^10) - (slope j i k:ℝ)*x := by
  obtain ⟨_,_,_,hg,he⟩ := signs j (mem_range.mpr hj) i (mem_range.mpr hi) hi' k (mem_range.mpr hk)
  have hg' : 0 ≤ (g j i k:ℝ) := by exact_mod_cast hg
  have he' := congrArg (fun z : ℚ => (z:ℝ)) he
  push_cast at he'
  have hx := hu.trans (limits hi hi' hk).2.2
  have hy := (limits hi hi' hk).1.trans hl
  have hr := (Rat.cast_le (K := ℝ)).mpr (nodes j (mem_range.mpr hj) i
    (mem_range.mpr hi) hi' (k+1) (mem_range.mpr (by omega))).1
  unfold arg at hr
  push_cast at hr
  have hp : 0 < (lev j:ℝ)-x := by linarith only [hr,hu]
  have main : (0.2945-x)*Article169.BQ15.F (Article169.BQ15.e j) x ≤
      (intercept j i k:ℝ) - (slope j i k:ℝ)*x := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,mul_comm (Article169.BQ15.F _ _)]
    refine (mul_le_mul_of_nonneg_left (affine hj hi hi' hk hl hu) (sub_nonneg.mpr hx)).trans ?_
    unfold intercept slope
    push_cast
    linarith only [he',mul_nonneg hg' (sq_nonneg (x-(center i k:ℝ)))]
  simp only [Article169.BQ15.value,Article169.BQ15.fee,Article169.BQ15.special,
    show ¬ i < 3 by omega,decide_false,Bool.true_and,Bool.false_eq_true,ite_false]
  linarith only [main,hy]

private theorem repriced (hn : threshold ≤ N) (hj : j < 4) (h22 : i < 22) (hi' : 3 ≤ i) :
    (∑ q ∈ Article169.BQ15.cell N i, Article169.BQ15.value true j i (V04.size N q) * Z13.a q) ≤
      (price j i:ℝ) := by
  unfold price
  split
  · rename_i hi
    rw [partition hn hi hi',Rat.cast_sum]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hw,hm⟩ := moments hn hi hi' (mem_range.mp hk)
    obtain ⟨ha,hd,_⟩ := signs j (mem_range.mpr hj) i (mem_range.mpr hi) hi' k hk
    have ha' : 0 ≤ (intercept j i k:ℝ) := by exact_mod_cast ha
    have hd' : 0 ≤ (slope j i k:ℝ) := by exact_mod_cast hd
    unfold budget
    push_cast
    refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hw (by positivity))
      (mul_le_mul_of_nonneg_left hm hd'))
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun q hq => ?_
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    obtain ⟨hp,hl,hu⟩ := Article169.BD11.inside (N:=N)
      (a:=(knot i k:ℝ)) (b:=(knot i (k+1):ℝ)) (mem_filter.mp hq).1
    have loc : (knot i k:ℝ) ≤ V04.size N q ∧ V04.size N q ≤ knot i (k+1) := by
      rw [V04.size,le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),
        ← log_rpow (zero_lt_one.trans hN),← log_rpow (zero_lt_one.trans hN)]
      exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hl),
        log_le_log (by exact_mod_cast hp.pos) (Nat.lt_ceil.mp hu).le⟩
    have hq0 : 0 ≤ Z13.a q :=
      div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
    rw [← mul_assoc,← sub_mul]
    exact mul_le_mul_of_nonneg_right (tangent_bound hj hi hi' (mem_range.mp hk)
      loc.1 loc.2) hq0
  · exact Article169.Next75A14.repriced hn hj h22

private def part (j i : ℕ) (x : ℝ) := (price j i:ℝ)/(0.178+x)

private theorem row_tail (hj : j < 4) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i ∈ range 19, part j (3+i) x) ≤ (outer j:ℝ)/(0.178+x) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (row hj)
  rw [Rat.cast_sum] at h
  simpa only [part,sum_div] using div_le_div_of_nonneg_right h
    (show 0 ≤ 0.178+x by positivity)

variable {r : ℕ}
private theorem column (hn : threshold ≤ N) (hj : j < 3) (hi : i < 22) (h : ¬ i < 3)
    (hr : r ∈ J12a.band N 0) (hl : (Article169.BQ15.e j:ℝ) ≤ V04.size N r)
    (hu : V04.size N r ≤ (Article169.BQ15.e (j+1):ℝ)) :
    (∑ q ∈ Article169.BQ15.cell N i, Article169.R66A11.cost N (Article169.BQ15.label i) r q) ≤
      Article169.BQ15.t j (V04.size N r) * part j i (V04.size N r) +
      (1-Article169.BQ15.t j (V04.size N r)) * part (j+1) i (V04.size N r) := by
  obtain ⟨ht,hv,_⟩ := Article169.BQ15.blend hj hl hu
  have hr0 : 0 ≤ V04.size N r := le_trans (by norm_num [ordinary]) (band_size hr).1
  have h0 := div_le_div_of_nonneg_right (repriced hn (show j < 4 by omega) hi (by omega))
    (show 0 ≤ 0.178 + V04.size N r by positivity)
  have h1 := div_le_div_of_nonneg_right (repriced hn (show j+1 < 4 by omega) hi (by omega))
    (show 0 ≤ 0.178 + V04.size N r by positivity)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h0 ht)
    (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hv)))
  rw [sum_div,sum_div,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hq' := Article169.BQ15.parent hn hi hq
  have hx := (Article169.BQ15.location hn hq).2.trans (Article169.BQ15.bounds hi).2.2.1
  have hq0 := Article169.BN15.local_pos hn hq'
  have eq : Article169.BQ15.label i = 0 ↔ i < 3 := by unfold Article169.BQ15.label; split <;> omega
  have hne := mt eq.mp h
  have hp := BG01.pay_nonneg N q
  have hf := mul_le_mul_of_nonneg_left (Article169.BQ15.atSize hn hr hq') hp
  have he : Base57.pay N q = Article169.BQ15.fee true i (V04.size N r) (V04.size N q) := by
    simp [Article169.BQ15.fee,Article169.BQ15.special,h,BG01.pay_eq hn (mem_filter.mp hq').1,Base57.y]
  conv_rhs at hf => rw [he]
  have hs := mul_le_mul_of_nonneg_right (hf.trans (Article169.BQ15.interpolate true hj hi hl hu hx)) hq0
  rw [Article169.R66A11.cost,R66A11.fee,ite_eq_right hne]
  simp only [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hs
    (by positivity : 0 ≤ 0.178 + V04.size N r)).trans_eq (by ring)

-- On row j the fractional majorant equals b - d / (0.178+x).
-- The tangent at v leaves the explicit nonnegative remainder m*(x-v)^2
-- after the positive denominator has been cleared.
private def grad (j : ℕ) :=
  (outer (j+1) - outer j) /
    (Article169.BQ15.e (j+1) - Article169.BQ15.e j)
private def m (i : ℕ) : ℚ :=
  let j := i / 16
  (grad j * (0.178 + Article169.BQ15.e j) - outer j) /
    (0.178 + Article169.Side75A14.mid i)^2
private def c (i : ℕ) : ℚ := grad (i/16) - m i * (0.178 + 2 * Article169.Side75A14.mid i)
private def tangentNum (i k : ℕ) :=
  let x := Article169.BQ15.e k
  (0.178 + x) * (c i + m i*x) - m i*(x-Article169.Side75A14.mid i)^2

private theorem mesh : ∀ i ∈ range 48,
    Article169.BQ15.e (i/16) ≤ Article169.Side75A14.edge i ∧ Article169.Side75A14.edge (i+1) ≤ Article169.BQ15.e (i/16+1) ∧
    0 ≤ c i ∧ 0 ≤ m i ∧
    outer (i/16) = tangentNum i (i/16) ∧
    outer (i/16+1) = tangentNum i (i/16+1) := by
  decide +kernel

private def costQ (i : ℕ) : ℚ := c i * Article169.Side75A14.width i + m i * (Article169.Side75A14.spanQ i + 1/10^12)

private theorem tail_numeric : (∑ i ∈ range 48, costQ i) ≤ 0.102521612236 := by
  decide +kernel

private theorem partner (hn : threshold ≤ N) (hi : i < 48) {r : ℕ}
    (hr : r ∈ Article169.Side75A14.tile N i) :
    (∑ k ∈ range 15, ∑ q ∈ J12a.band N (1+k), Article169.R66A11.cost N (1+k) r q) ≤
      (c i:ℝ) + (m i:ℝ) * V04.size N r := by
  let j := i / 16
  have hj : j < 3 := by unfold j; omega
  have h0 := Article169.Side75A14.tile_band hn hi hr
  obtain ⟨l,u,_,hm,hy,hz⟩ := mesh i (mem_range.mpr hi)
  obtain ⟨l',u'⟩ := Article169.Side75A14.gap_bounds hn hi hr
  unfold Article169.Side75A14.gap at l' u'
  unfold Article169.Side75A14.spanQ at u'
  rw [Rat.cast_sub] at u'
  have hl : (Article169.BQ15.e j:ℝ) ≤ V04.size N r :=
    ((Rat.cast_le (K := ℝ)).mpr l).trans (sub_nonneg.mp l')
  have hu : V04.size N r ≤ (Article169.BQ15.e (j+1):ℝ) :=
    (sub_le_sub_iff_right _ |>.mp u').trans ((Rat.cast_le (K := ℝ)).mpr u)
  obtain ⟨ht,hv,_⟩ := Article169.BQ15.blend hj hl hu
  have hx : 0 ≤ V04.size N r := le_trans (by norm_num [ordinary]) (band_size h0).1
  rw [Article169.R70A13.partition_tail hn (fun i q => Article169.R66A11.cost N i r q)]
  refine le_trans (sum_le_sum fun i hi => column hn hj
    (show 3+i < 22 by have := mem_range.mp hi; omega) (by omega) h0 hl hu) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (row_tail (show j < 4 by omega) hx) ht)
    (mul_le_mul_of_nonneg_left (row_tail (show j+1 < 4 by omega) hx) (sub_nonneg.mpr hv))).trans ?_
  simp only [← mul_div_assoc,← add_div]
  have h₁ := congrArg (fun z : ℚ => (z : ℝ)) hy
  have h₂ := congrArg (fun z : ℚ => (z : ℝ)) hz
  simp only [tangentNum] at h₁ h₂
  push_cast at h₁ h₂
  exact Article169.Side75A14.tangent ((Rat.cast_le (K := ℝ)).mpr hm) (by positivity)
    (Article169.BQ15.blend hj hl hu).2.2 h₁ h₂

private theorem tile_price (hn : threshold ≤ N) (hi : i < 48) :
    (∑ r ∈ Article169.Side75A14.tile N i, Z13.a r *
      ∑ k ∈ range 15, ∑ q ∈ J12a.band N (1+k), Article169.R66A11.cost N (1+k) r q) ≤
      (costQ i : ℝ) := by
  obtain ⟨_,_,hc,hm,_⟩ := mesh i (mem_range.mpr hi)
  have hc' : (0:ℝ) ≤ c i := by exact_mod_cast hc
  have hm' : (0:ℝ) ≤ m i := by exact_mod_cast hm
  have h1 : (∑ r ∈ Article169.Side75A14.tile N i, V04.size N r * Z13.a r) ≤ (Article169.Side75A14.spanQ i:ℝ) + 1/10^12 := by
    simpa only [V04.size,Z13.a,mul_one_div,Article169.Side75A14.spanQ,Rat.cast_sub] using Article169.Side75A14.moment hn hi
  unfold costQ
  push_cast
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (Article169.Side75A14.tile_upper hn hi) hc')
    (mul_le_mul_of_nonneg_left h1 hm'))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  refine (mul_le_mul_of_nonneg_left (partner hn hi hr)
    (Article169.BN15.local_pos hn (Article169.Side75A14.tile_band hn hi hr))).trans_eq ?_
  unfold Z13.a
  ring

private theorem model_tail (hn : threshold ≤ N) :
    (∑ i ∈ range 15, ∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤ 0.102521612236 := by
  let G (r : ℕ) := Z13.a r * ∑ i ∈ range 15, ∑ q ∈ J12a.band N (1+i), Article169.R66A11.cost N (1+i) r q
  have hh : (∑ i ∈ range 15, ∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤
      ∑ r ∈ J12a.band N 0, G r := by
    unfold G
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    have h : (∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤
        ∑ x ∈ J12a.band N 0 ×ˢ J12a.band N (1+i), Article169.R66A11.model N (1+i) x := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => ?_
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mul_nonneg (Article169.BN15.local_pos hn hr)
        (mul_nonneg (mul_nonneg (Article169.R66A11.fee_bounds (1+i) x.2 hr).1
          (BN15.factor hn (show 1+i < 16 by have := mem_range.mp hi; omega) hr hq).1) (Article169.BN15.local_pos hn hq))
    rw [sum_product] at h
    exact h
  have hg (r : ℕ) (hr : r ∈ J12a.band N 0) : 0 ≤ G r := by
    refine mul_nonneg (Article169.BN15.local_pos hn hr) (sum_nonneg fun i hi =>
      sum_nonneg fun q hq => ?_)
    exact mul_nonneg (mul_nonneg (Article169.R66A11.fee_bounds (1+i) q hr).1
      (BN15.factor hn (show 1+i < 16 by have := mem_range.mp hi; omega) hr hq).1)
      (Article169.BN15.local_pos hn hq)
  have hb := (Rat.cast_le (K := ℝ)).mpr tail_numeric
  rw [Rat.cast_ofScientific,Rat.cast_sum] at hb
  refine hh.trans (le_trans (b := ∑ i ∈ range 48, ∑ r ∈ Article169.Side75A14.tile N i, G r) ?_
    ((sum_le_sum fun _ hi => tile_price hn (mem_range.mp hi)).trans hb))
  have e (i : ℕ) (hi : i ∈ range 48) :
      ∑ p ∈ Article169.Side75A14.tile N i, G p =
        ∑ p ∈ J12a.band N 0, if p ∈ Article169.Side75A14.tile N i then G p else 0 := by
    rw [← sum_filter, show (J12a.band N 0).filter (· ∈ Article169.Side75A14.tile N i) =
        Article169.Side75A14.tile N i by
      ext p
      rw [mem_filter, and_iff_right_of_imp (fun h ↦ Article169.Side75A14.tile_band hn (mem_range.mp hi) h)]]
  rw [sum_congr rfl e,sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨j,hj,ht⟩ := Article169.Side75A14.covers hn hp
  refine le_trans ?_ (single_le_sum (f := fun i ↦
    if p ∈ Article169.Side75A14.tile N i then G p else 0)
    (fun _ _ ↦ ite_nonneg (hg p hp) le_rfl) hj)
  rw [ite_eq_left ht]

private theorem combined_model (hn : threshold ≤ N) :
    (∑ i ∈ range 16, ∑ z ∈ pairs N i, Article169.R66A11.model N i z) ≤ 0.139869777641510 := by
  rw [show 16 = 1+15 by decide,sum_range_add,sum_range_one]
  exact (add_le_add (Article169.R70A13.model_zero hn) (model_tail hn)).trans (by norm_num)

theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, R66A11.debit N i) ≤
      BE11.base N * 0.139869777641510 + 6 * totalErr N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (sum_le_sum fun i hi ↦ Article169.R70A13.compare_unit hn he (mem_range.mp hi)) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (combined_model hn) hb) (Article169.R70A13.shared_error hn he)

open Base59 Finish67
open private Article169.Recovery67.active_extra from Recovery67
theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04697083843134451 * BE11.base N - 9 * Charge55.totalErr N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,R70A14.anchors hn he,pair_bound hn he,BN09.exceptional_card hn]

/-- Use the full lower mass after debiting the pairs, retaining the
logarithmic contribution from R71A08. -/
theorem normalized_lower (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) -
      9 * totalErr N + 198 * (H N / 10^150) <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) ≤ BE11.base N :=
    R71A08.base_tight hn he
  have hp := P13.hpos (above hn)
  linarith only [clean_lower hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) + 0.6 * Base58.triples N - 9 * totalErr N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower hn he,R66A11.accounting N]

theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.606033677347326 * H N + 0.606033677346720 * (H N / log N) + 0.6 * Base58.triples N - 9 * totalErr N - Finish67.charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [Finish67.charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.6060227930271707 * H N + 0.606033677346720 * (H N / Real.log N) +
      3 * Base58.triples N - (32426499581/1195675000) * totalErr N -
      Reduction74.cost N + Rank75.credit N < ((Band59.short N).card:ℝ) := by
  have hd := Side75A15.collision_refund hn
  have ha := short_raw hn he
  unfold Finish67.charge at ha
  unfold Rank75.credit
  linarith only [ha,Incidence75.aggregate hn,R71A12.mixed_lower hn he,
    Moment75.mixed_lower hn he,Next75A13.mixed_lower hn he,Next75A02.lower004 hn he,
    QuarticEnvelope74.bound hn he,hd,Rank75.priced hn he,P13.hpos (above hn)]

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.6285223647633407 * H N + 0.628533249082665 * (H N / Real.log N) -
      (32426499581/1195675000 + 9) * totalErr N - Reduction74.cost N + Rank75.credit N <
      (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]

theorem rank_bound (hn : threshold ≤ N) (he : Even N) :
    0.6259118510935601 * H N + 0.628533249082665 * (H N / Real.log N) -
      (49144/1415) * totalErr N - Rank70.debit N < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Rank70.debit
  linarith only [short_raw hn he,Side75A16.mixed hn,R71A12.mixed_lower hn he,
    QuarticEnvelope74.bound hn he,R71A13.triples_with_log_finer hn he,hp,hq]


#print axioms pair_bound
#print axioms normalized_lower
#print axioms before
#print axioms floor_count
#print axioms rank_bound

/- A lower envelope for the *model*, independent of the upper estimate above.
It measures the possible effect of better quadrature at the same sieve level.
The actual pair debit is not asserted to be at least the model. -/
open MeasureTheory intervalIntegral
open private Article169.BE15.integrable from Route56.E15
open private Article169.BN15.param from Route58.N15

private theorem log_lb {x : ℝ} (hx : 0 ≤ x) : 2*x/(2+x) ≤ log (1+x) := by
  have h := sum_range_le_log_div (div_nonneg hx (by positivity : 0 ≤ 2+x))
    ((div_lt_one (by positivity)).mpr (by linarith : x < 2+x)) 1
  rw [show (1+x/(2+x))/(1-x/(2+x)) = 1+x by
    have : 0 < 2+x := by positivity
    field_simp
    ring] at h
  simp only [sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at h
  rw [mul_div_assoc]
  linarith only [h]


private theorem delay_lower {u : ℝ} (hu : 2 ≤ u) :
    (u - 2)^2 / u^2 ≤ Article169.BE15.J u := by
  have h0 : 0 < u := by linarith only [hu]
  have hint : IntervalIntegrable (fun t : ℝ => (t-2)*(2/u^2)) volume 2 u :=
    (intervalIntegrable_id.sub intervalIntegrable_const).mul_const _
  have h := integral_mono_on hu hint (Article169.BE15.integrable le_rfl hu) (by
    intro t ht
    have ht0 : 0 < t := by linarith only [ht.1]
    have ht2 := sub_nonneg.mpr ht.1
    have hlog := log_lb ht2
    rw [show 2+(t-2) = t by ring,show 1+(t-2) = t-1 by ring] at hlog
    refine le_trans ?_ (div_le_div_of_nonneg_right hlog ht0.le)
    have hcomp := div_le_div_of_nonneg_left (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ht2)
      (mul_pos ht0 ht0) (mul_self_le_mul_self ht0.le ht.2)
    rw [← mul_div_assoc,mul_comm (t-2),pow_two]
    exact hcomp.trans_eq (by ring))
  unfold Article169.BE15.J
  refine le_trans ?_ h
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub
    intervalIntegrable_id intervalIntegrable_const,integral_id,intervalIntegral.integral_const,
    smul_eq_mul]
  exact le_of_eq (by ring)

def envelope (s : ℝ) := 3.56214483591081 / s *
  (1 + if 3 ≤ s then (s-3)^2/(s-1)^2 else 0)

theorem envelope_le {s : ℝ} (hs : 0 < s) (hu : s ≤ 5) :
    envelope s ≤ buchstabF cBuchstab s := by
  unfold envelope
  split
  · rename_i h
    rw [buchstabF_eq_on_3_5 _ h hu]
    have hh := delay_lower (u := s-1) (by linarith only [h])
    rw [show s-1-2 = s-3 by ring] at hh
    exact mul_le_mul (div_le_div_of_nonneg_right R70A14.buchstab_constant hs.le)
      (add_le_add le_rfl hh) (by positivity) (div_nonneg cBuchstab_pos.le hs.le)
  · rename_i h
    rw [buchstabF_on_zero_three _ hs (le_of_not_ge h),add_zero,mul_one]
    exact div_le_div_of_nonneg_right R70A14.buchstab_constant hs.le

private theorem actual_lower (hn : threshold ≤ N) {q : ℕ}
    (hr : r ∈ J12a.band N 0) (hq : q ∈ J12a.band N i) :
    Article169.BQ15.F (V04.size N r) (V04.size N q) ≤ BN15.actual N r q := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hr' : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  have hx : V04.size N q < 0.2945 :=
    (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).2
  let u := 0.499899 - V04.size N r - V04.size N q
  have hu : ordinary ≤ u := by unfold u ordinary; linarith only [hx,(BM19.band_size hr).2]
  have pow (p : ℕ) (h : (0:ℝ) < p) : (N:ℝ)^V04.size N p = p := by
    rw [V04.size,rpow_def_of_pos hp,mul_div_cancel₀ _ (log_pos hN).ne',exp_log h]
  have he : (N:ℝ)^u = (N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q) := by
    unfold u
    rw [rpow_sub hp,rpow_sub hp,pow r hr',pow q hq',div_div]
  rw [BN15.actual,← he,Article169.BN15.param hn hu]
  exact le_add_of_nonneg_right (by rw [S12.preGen_error]; positivity)

theorem kernel_floor (hn : threshold ≤ N) {q : ℕ} (hi : i ≠ 0)
    (hr : r ∈ J12a.band N 0) (hq : q ∈ J12a.band N i)
    {l u a b : ℝ} (hl : 0.08 ≤ l) (ha : 0.105 ≤ a)
    (hrl : l ≤ V04.size N r) (hru : V04.size N r ≤ u)
    (hqa : a ≤ V04.size N q) (hqb : V04.size N q ≤ b) (hb : b ≤ 0.2945) :
    (0.2945-b)/(0.178+u) * envelope ((0.499899-l-a)*11.49) ≤
      R66A11.fee N i r q * BN15.actual N r q := by
  have hu := (band_size hr).2
  have ht : 0 < (0.499899 - V04.size N r - V04.size N q)*11.49 := by
    linarith only [hu,hqb,hb]
  have hs : (0.499899 - V04.size N r - V04.size N q)*11.49 ≤ (0.499899-l-a)*11.49 := by
    linarith only [hrl,hqa]
  have ht' := ht.trans_le hs
  have hF := (envelope_le ht' (by linarith only [hl,ha])).trans
    ((buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr ht') hs).trans
      (actual_lower hn hr hq))
  have hd : 0 < 0.178 + V04.size N r := by linarith only [hl,hrl]
  refine mul_le_mul ?_ hF ?_ (Article169.R66A11.fee_bounds i q hr).1
  · rw [R66A11.fee,ite_eq_right hi]
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr hb) hd (add_le_add le_rfl hru)).trans ?_
    exact div_le_div_of_nonneg_right (le_max_of_le_right (sub_le_sub_left hqb _)) hd.le
  · unfold envelope
    split <;> positivity

#print axioms kernel_floor

open private Article169.BP11.cut_iff from Route59.P11
def window (N : ℕ) (l u : ℝ) :=
  (primes (Cut.z N u) \ primes (Cut.z N l)).filter fun p => ¬ p ∣ N

private theorem in_window (hn : threshold ≤ N) {l u : ℝ} (hp : p ∈ window N l u) :
    l ≤ V04.size N p ∧ V04.size N p ≤ u ∧ 0 ≤ Z13.a p := by
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hp' := (mem_filter.mp hr).2
  refine ⟨le_of_not_gt fun h => ho (mem_filter.mpr ⟨mem_range.mpr
    ((Article169.BP11.cut_iff hn hp').mpr h),hp'⟩),?_,?_⟩
  · exact ((Article169.BP11.cut_iff hn hp').mp (mem_range.mp (mem_filter.mp hr).1)).le
  · exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp'.one_le))

private theorem mass_floor (hn : threshold ≤ N) {l u : ℝ}
    (hl : 0.01 ≤ l) (h : l ≤ u) (hu : u ≤ 1) :
    (u-l)/u - 2/10^12 ≤ ∑ p ∈ window N l u, Z13.a p := by
  have hl' : 0 < l := by linarith only [hl]
  have hu' := hl'.trans_le h
  refine le_trans (sub_le_sub ?_ le_rfl) (BD11.interval_lower hn hl h hu)
  have hh := log_le_sub_one_of_pos (div_pos hl' hu')
  rw [log_div hl'.ne' hu'.ne'] at hh
  rw [log_div hu'.ne' hl'.ne',sub_div,div_self hu'.ne']
  linarith only [hh]

/-- A cell can intersect several nonzero labels. Charge their union only
once to the lower mass. The grid arithmetic is separate in check_floor.py. -/
theorem rectangle_floor (hn : threshold ≤ N) {l u a b : ℝ}
    (hl : 0.08 ≤ l) (hlu : l ≤ u) (hu : u ≤ 0.105)
    (ha : 0.105 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.2945)
    (hml : 0 ≤ (u-l)/u - 2/10^12) (hma : 0 ≤ (b-a)/b - 2/10^12)
    (hr : window N l u ⊆ J12a.band N 0) (label : ℕ → ℕ)
    (hq : ∀ q ∈ window N a b, label q ≠ 0 ∧ q ∈ J12a.band N (label q)) :
    ((0.2945-b)/(0.178+u) * envelope ((0.499899-l-a)*11.49)) *
      (((u-l)/u - 2/10^12) * ((b-a)/b - 2/10^12)) ≤
    ∑ r ∈ window N l u, ∑ q ∈ window N a b,
      Z13.a r * (R66A11.fee N (label q) r q * BN15.actual N r q * Z13.a q) := by
  have h1 := mass_floor hn (by linarith only [hl] : 0.01 ≤ l) hlu (by linarith only [hu])
  have h2 := mass_floor hn (by linarith only [ha] : 0.01 ≤ a) hab (by linarith only [hb])
  have hs : 0 < (0.499899-l-a)*11.49 := by linarith only [hlu,hu,hab,hb]
  have he : 0 ≤ envelope ((0.499899-l-a)*11.49) := by
    unfold envelope
    split <;> positivity
  have hf := mul_nonneg (div_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ 0.178+u by linarith only [hl,hlu])) he
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hma (hml.trans h1)) hf).trans ?_
  rw [sum_mul_sum,mul_sum]
  refine sum_le_sum fun r h => ?_
  rw [mul_sum]
  refine sum_le_sum fun q h' => ?_
  obtain ⟨h₁,h₂,h₃⟩ := in_window hn h
  obtain ⟨h₄,h₅,h₆⟩ := in_window hn h'
  have hk := kernel_floor hn (hq q h').1 (hr h) (hq q h').2 hl ha h₁ h₂ h₄ h₅ hb
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk h₆) h₃

/-- Conditional only on a lower bound for the model cost of labels 1 through 15.
This constrains the fixed certificate, not the true net. -/
theorem fixed_ceiling {tail : ℝ} (ht : 0.1023585116929242741312 ≤ tail) :
    12.9023389317 * (0.18684061607285451 - 0.037348165405510 - tail) <
      0.608138055834035 := by
  linarith only [ht]

#print axioms rectangle_floor
#print axioms fixed_ceiling
end Article169.A76N04
