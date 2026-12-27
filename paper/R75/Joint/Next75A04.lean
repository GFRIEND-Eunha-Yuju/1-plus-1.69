import Side75A04
import Side75A14

/-! Integrate the moving side cutoff first. On each of 512 anchor intervals
interpolate the two unnormalized side moments, then take a tangent to the
resulting linear fractional upper bound. The constant coefficient is negative,
so its mass estimate must be a lower bound. Only the final sieve pays an error. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
open scoped Classical
namespace Article169.Next75A04
open Finset Real Sift Charge55 R70A01
open private Article169.BP11.rect Article169.BP11.partners Article169.BP11.cut_iff
  Article169.BP11.rect_sub Article169.BP11.partner_iff from Route59.P11
open private Article169.R66A03.block Article169.R66A03.moment from R66A03
open private Article169.R70A01.injective_sieve Article169.R70A01.low_subset
  Article169.R70A01.rect_cap from R70A01
open private Article169.Side75A04.mean Article169.Side75A04.ann from Side75A04
open private Article169.Side75A14.tangent from Side75A14
variable {N p i : ℕ}

private def edge (i : ℕ) : ℚ := 589/6000 + i * (41/3072000)
private def cut (i : ℕ) : ℚ := 161/750 - edge i
private def poly (x : ℚ) := x - x^2/2 + x^3/3 - x^4/4 + x^5/5 - x^6/6 + x^7/7 - x^8/8
private def lower (a b : ℚ) := poly ((b-a)/a) - 2/10^12
private def node (i : ℕ) := 0.1165 - cut i + 1/10^12 - cut i * lower (cut i) 0.1165
private def spanQ (i : ℕ) := edge (i+1) - edge i
private def mid (i : ℕ) := (edge i + edge (i+1))/2
private def grad (i : ℕ) := (node (i+1) - node i) / spanQ i
private def m (i : ℕ) := (grad i * (0.178 + edge i) - node i) / (0.178 + mid i)^2
private def c (i : ℕ) := grad i - m i * (0.178 + 2 * mid i)
private def tangentNum (i j : ℕ) :=
  (0.178 + edge j) * (c i + m i * edge j) - m i * (edge j - mid i)^2
private def cost (i : ℕ) := c i * lower (edge i) (edge (i+1)) + m i * (spanQ i + 1/10^12)
private def bucket (i : ℕ) : ℚ :=
  (([
    189018,942029,2447253,4704362,7713026,11472915,15983701,21245056,
    27256650,34018156,41529245,49789590,58798862,68556735,79062881,90316974,
    102318685,115067689,128563659,142806269,157795192,173530104,190010677,207236588,
    225207510,243923118,263383088,283587095,304534815,326225922,348660094,371837006,
    395756335,420417757,445820949,471965588,498851351,526477915,554844958,583952158,
    613799192,644385739,675711478,707776085,740579241,774120624,808399914,843416789,
    879170929,915662014,952889724,990853739,1029553739,1068989404,1109160416,1150066455,
    1191707203,1234082340,1277191549,1321034510,1365610906,1410920419,1456962731,1503737524,
    1551244481,1599483285,1648453620,1698155167,1748587612,1799750636,1851643925,1904267162,
    1957620031,2011702217,2066513405,2122053279,2178321523,2235317825,2293041868,2351493338,
    2410671921,2470577303,2531209171,2592567210,2654651107,2717460548,2780995222,2845254814,
    2910239012,2975947504,3042379977,3109536119,3177415618,3246018163,3315343442,3385391143,
    3456160956,3527652569,3599865672,3672799953,3746455104,3820830813,3895926770,3971742666,
    4048278190,4125533034,4203506889,4282199444,4361610392,4441739423,4522586229,4604150502,
    4686431934,4769430216,4853145042,4937576102,5022723091,5108585700,5195163624,5282456554,
    5370464184,5459186209,5548622321,5638772215,5729635585,5821212125,5913501530,6006503494,
    6100217712,6194643879,6289781691,6385630843,6482191030,6579461949,6677443296,6776134766,
    6875536055,6975646862,7076466882,7177995812,7280233349,7383179191,7486833035,7591194579,
    7696263521,7802039558,7908522389,8015711713,8123607228,8232208632,8341515625,8451527906,
    8562245174,8673667129,8785793470,8898623897,9012158111,9126395812,9241336699,9356980474,
    9473326838,9590375491,9708126135,9826578471,9945732201,10065587025,10186142647,10307398768,
    10429355091,10552011317,10675367151,10799422293,10924176448,11049629318,11175780608,11302630020,
    11430177258,11558422026,11687364028,11817002969,11947338553,12078370484,12210098467,12342522208,
    12475641411,12609455782,12743965026,12879168849,13015066957,13151659056,13288944852,13426924052,
    13565596363,13704961490,13845019141,13985769023,14127210844,14269344311,14412169131,14555685013,
    14699891664,14844788793,14990376108,15136653318,15283620131,15431276257,15579621404,15728655282,
    15878377600,16028788068,16179886395,16331672292,16484145469,16637305636,16791152504,16945685783,
    17100905184,17256810419,17413401198,17570677233,17728638235,17887283917,18046613990,18206628166,
    18367326157,18528707677,18690772437,18853520151,19016950531,19181063291,19345858144,19511334803,
    19677492983,19844332396,20011852757,20180053781,20348935181,20518496672,20688737970,20859658788,
    21031258841,21203537846,21376495518,21550131572,21724445723,21899437688,22075107184,22251453926,
    22428477630,22606178014,22784554794,22963607687,23143336410,23323740681,23504820217,23686574736,
    23869003956,24052107594,24235885369,24420337000,24605462204,24791260700,24977732208,25164876446,
    25352693134,25541181991,25730342736,25920175090,26110678771,26301853501,26493699000,26686214987,
    26879401184,27073257311,27267783089,27462978239,27658842483,27855375541,28052577136,28250446990,
    28448984824,28648190360,28848063320,29048603428,29249810405,29451683975,29654223860,29857429784,
    30061301469,30265838640,30471041020,30676908332,30883440302,31090636651,31298497107,31507021391,
    31716209230,31926060348,32136574470,32347751320,32559590626,32772092111,32985255502,33199080524,
    33413566903,33628714366,33844522639,34060991447,34278120519,34495909581,34714358359,34933466580,
    35153233973,35373660265,35594745182,35816488454,36038889807,36261948971,36485665673,36710039642,
    36935070606,37160758295,37387102437,37614102761,37841758997,38070070874,38299038122,38528660470,
    38758937648,38989869387,39221455417,39453695468,39686589271,39920136557,40154337056,40389190499,
    40624696619,40860855146,41097665812,41335128348,41573242487,41812007961,42051424501,42291491841,
    42532209712,42773577848,43015595981,43258263845,43501581172,43745547696,43990163151,44235427271,
    44481339788,44727900437,44975108953,45222965069,45471468521,45720619042,45970416368,46220860233,
    46471950373,46723686524,46976068419,47229095796,47482768390,47737085937,47992048173,48247654834,
    48503905656,48760800377,49018338734,49276520462,49535345299,49794812982,50054923249,50315675837,
    50577070484,50839106928,51101784906,51365104158,51629064420,51893665433,52158906934,52424788662,
    52691310357,52958471757,53226272602,53494712631,53763791583,54033509200,54303865219,54574859383,
    54846491430,55118761101,55391668137,55665212278,55939393266,56214210841,56489664745,56765754718,
    57042480503,57319841841,57597838474,57876470144,58155736592,58435637562,58716172796,58997342036,
    59279145025,59561581505,59844651221,60128353915,60412689331,60697657212,60983257302,61269489344,
    61556353083,61843848263,62131974628,62420731922,62710119891,63000138279,63290786830,63582065291,
    63873973406,64166510920,64459677580,64753473130,65047897318,65342949888,65638630587,65934939161,
    66231875356,66529438920,66827629600,67126447141,67425891291,67725961797,68026658408,68327980869,
    68629928930,68932502337,69235700839,69539524184,69843972121,70149044397,70454740761,70761060963,
    71068004751,71375571874,71683762081,71992575121,72302010745,72612068702,72922748742,73234050614,
    73545974070,73858518858,74171684730,74485471436,74799878727,75114906354,75430554067,75746821619,
    76063708759,76381215241,76699340815,77018085234,77337448249,77657429612,77978029075,78299246392,
    78621081314,78943533594,79266602985,79590289240,79914592112,80239511355,80565046722,80891197966,
    81217964841,81545347102,81873344502,82201956795,82531183735,82861025078,83191480578,83522549989,
    83854233066,84186529566,84519439242,84852961850,85187097146,85521844885,85857204823,86193176717,
    86529760322,86866955394,87204761691,87543178968,87882206982,88221845490,88562094249,88902953016,
    89244421549,89586499605,89929186942,90272483316,90616388487,90960902212,91306024249,91651754357
    ] : List ℕ).getD i 0 : ℚ) / 10^18

/-- Each upward rounding in the table is checked against its rational cell integral. -/
private theorem mesh : ∀ i ∈ range 512,
    c i ≤ 0 ∧ 0 ≤ m i ∧ node i = tangentNum i i ∧ node (i+1) = tangentNum i (i+1) ∧
    cost i ≤ bucket i := by
  decide +kernel

private theorem numeric : 15.321936 * (∑ i ∈ range 512, bucket i) ≤ 0.000244380801652 := by
  decide +kernel

private theorem endpoints (hi : i < 512) :
    0.01 ≤ (edge i:ℝ) ∧ (edge i:ℝ) < edge (i+1) ∧ (edge (i+1):ℝ) ≤ 0.105 ∧
    Range52.edge 0 ≤ edge i ∧ (edge (i+1):ℝ) ≤ Range52.edge (0+1) := by
  have h : ∀ i ∈ range 512, (0.01:ℚ) ≤ edge i ∧ edge i < edge (i+1) ∧ edge (i+1) ≤ 0.105 ∧
      Tables.edges.getD 0 0 ≤ edge i ∧ edge (i+1) ≤ Tables.edges.getD (0+1) 0 := by
    decide +kernel
  have t := h _ (mem_range.mpr hi)
  unfold Range52.edge
  rw [show (0.01:ℝ) = ((0.01:ℚ):ℝ) by norm_num,
    show (0.105:ℝ) = ((0.105:ℚ):ℝ) by norm_num]
  exact_mod_cast t
-- Derivative comparison as in R70A05.minorant.
private theorem minorant (F G : ℝ → ℝ) (hz : F 0 = 0)
    (hd : ∀ t, HasDerivAt F (G t) t) (hb : ∀ t : ℝ, G t * (1+t) ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) : F x ≤ log (1+x) := by
  let f (t : ℝ) := log (1+t) - F t
  have hdf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f ((1+t)⁻¹ - G t) t := by
    have h := ((hasDerivAt_id' t).const_add 1).log (show 1 + t ≠ 0 by positivity)
    simpa only [f, one_div] using! h.sub (hd t)
  have hs (t : ℝ) (ht : 0 ≤ t) : G t ≤ (1+t)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact hb t
  have h : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t ht ↦ (hdf t ht).continuousAt.continuousWithinAt)
      (f' := fun t ↦ (1+t)⁻¹ - G t)
      (fun t ht ↦ (hdf t (interior_subset ht)).hasDerivWithinAt)
      (fun _ ht ↦ sub_nonneg.mpr (hs _ (interior_subset ht)))
  have h0 : f 0 = 0 := by simp [f,hz]
  exact sub_nonneg.mp (h0.ge.trans (h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx))


/-- A uniform logarithm lower bound with derivative deficit t^8/(1+t). -/
private theorem log_low {a b : ℚ} (ha : 0.01 ≤ (a:ℝ)) (hab : (a:ℝ) ≤ b) :
    (lower a b:ℝ) ≤ log ((b:ℝ)/a) - 2/10^12 := by
  let F (x : ℝ) := x - x^2/2 + x^3/3 - x^4/4 + x^5/5 - x^6/6 + x^7/7 - x^8/8
  let G (x : ℝ) := 1 - x + x^2 - x^3 + x^4 - x^5 + x^6 - x^7
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    have h := hasDerivAt_id' t
    convert (((((((h.sub ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).sub
      ((h.pow 4).div_const 4)).add ((h.pow 5).div_const 5)).sub ((h.pow 6).div_const 6)).add
      ((h.pow 7).div_const 7)).sub ((h.pow 8).div_const 8)) using 1
    · norm_num [G]
  have hg (t : ℝ) : G t * (1+t) ≤ 1 := by
    unfold G
    linarith only [sq_nonneg (t^4)]
  have ha' : 0 < (a:ℝ) := by linarith only [ha]
  have h := minorant F G (by norm_num [F]) hd hg (div_nonneg (sub_nonneg.mpr hab) ha'.le)
  rw [show 1 + ((b:ℝ)-a)/a = (b:ℝ)/a by field_simp; ring] at h
  unfold lower poly
  push_cast
  exact sub_le_sub h le_rfl

private def tile (N i : ℕ) := Article169.R66A03.block N (edge i) (edge (i+1))

private theorem node_upper (hn : threshold ≤ N) (hi : i ≤ 512) :
    (∑ q ∈ Article169.BP11.partners N, Side75A04.ramp N (cut i) q) ≤ (node i:ℝ) := by
  have hh : ∀ j ∈ range 513, 0.01 ≤ cut j ∧ cut j ≤ 0.1165 := by decide +kernel
  have ha : 0.01 ≤ (cut i:ℝ) ∧ (cut i:ℝ) ≤ 0.1165 := by
    have h := hh i (mem_range.mpr (by omega))
    have h' := And.intro ((Rat.cast_le (K := ℝ)).mpr h.1) ((Rat.cast_le (K := ℝ)).mpr h.2)
    push_cast at h'
    exact h'
  have h := Article169.Side75A04.mean (S := Article169.BP11.partners N)
    hn ha.1 ha.2 (by norm_num)
    (fun _ h => ⟨(mem_filter.mp ((Article169.BP11.partner_iff hn).mp h).1).1,
      ((Article169.BP11.partner_iff hn).mp h).2⟩)
  have hl := log_low (b := 0.1165) ha.1 (by push_cast; exact ha.2)
  rw [Rat.cast_ofScientific] at hl
  unfold node
  push_cast
  exact h.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hl (by linarith only [ha.1])))

private theorem tile_band (hn : threshold ≤ N) (hi : i < 512) :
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

private theorem located (hn : threshold ≤ N) (hp : p ∈ tile N i) :
    (edge i:ℝ) ≤ V04.size N p ∧ V04.size N p ≤ edge (i+1) := by
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hp' := (mem_filter.mp hr).2
  refine ⟨le_of_not_gt fun h => ho (mem_filter.mpr ⟨mem_range.mpr
    ((Article169.BP11.cut_iff hn hp').mpr h),hp'⟩),?_⟩
  exact ((Article169.BP11.cut_iff hn hp').mp (mem_range.mp (mem_filter.mp hr).1)).le

private def row (N p : ℕ) :=
  (∑ q ∈ Article169.BP11.partners N, Side75A04.ramp N (161/750 - V04.size N p) q) /
    (0.178 + V04.size N p)

private theorem blend {x l u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (h : l < u) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*l+(1-t)*u=x := by
  have hp := sub_pos.mpr h
  refine ⟨(u-x)/(u-l), div_nonneg (sub_nonneg.mpr hu) hp.le,
    (div_le_one hp).mpr (by linarith only [hl]),?_⟩
  field_simp
  ring

private theorem chord {t l u x y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : t*l+(1-t)*u=x) :
    max 0 (y - (161/750 - x)) ≤
    t * max 0 (y - (161/750 - l)) + (1-t) * max 0 (y - (161/750 - u)) := by
  refine max_le (add_nonneg (mul_nonneg ht (le_max_left _ _))
    (mul_nonneg (sub_nonneg.mpr ht') (le_max_left _ _))) ?_
  linarith only [he,
    mul_le_mul_of_nonneg_left (le_max_right 0 (y - (161/750 - l))) ht,
    mul_le_mul_of_nonneg_left (le_max_right 0 (y - (161/750 - u))) (sub_nonneg.mpr ht')]

private theorem row_upper (hn : threshold ≤ N) (hi : i < 512) (hp : p ∈ tile N i) :
    row N p ≤ (c i:ℝ) + (m i:ℝ) * V04.size N p := by
  obtain ⟨hl,hu⟩ := located hn hp
  obtain ⟨ha,hab,_⟩ := endpoints hi
  obtain ⟨t,ht,ht',he⟩ := blend hl hu hab
  have hd : 0 < 0.178 + V04.size N p := by linarith only [hl,ha]
  obtain ⟨_,hm,hy,hz,_⟩ := mesh i (mem_range.mpr hi)
  have h₁ := congrArg (fun z : ℚ => (z : ℝ)) hy
  have h₂ := congrArg (fun z : ℚ => (z : ℝ)) hz
  simp only [tangentNum] at h₁ h₂
  push_cast at h₁ h₂
  refine le_trans ?_ (Article169.Side75A14.tangent ((Rat.cast_le (K := ℝ)).mpr hm)
    hd he h₁ h₂)
  unfold row
  refine div_le_div_of_nonneg_right (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (node_upper hn hi.le) ht)
    (mul_le_mul_of_nonneg_left (node_upper hn (Nat.succ_le_of_lt hi)) (sub_nonneg.mpr ht')))) hd.le
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hnq := Article169.Side75A04.ann hn (mem_filter.mp ((Article169.BP11.partner_iff hn).mp hq).1).1
  unfold Side75A04.ramp cut
  push_cast
  rw [← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (chord ht ht' he) hnq

private theorem cell_price (hn : threshold ≤ N) (hi : i < 512) :
    (∑ p ∈ tile N i, Z13.a p * row N p) ≤ (bucket i:ℝ) := by
  obtain ⟨ha,hab,hb,_⟩ := endpoints hi
  obtain ⟨hc,hm,_,_,hk⟩ := mesh i (mem_range.mpr hi)
  have hc' : (c i:ℝ) ≤ 0 := by exact_mod_cast hc
  have hm' : (0:ℝ) ≤ m i := by exact_mod_cast hm
  have h0 : (lower (edge i) (edge (i+1)):ℝ) ≤ ∑ p ∈ tile N i, Z13.a p :=
    (log_low ha hab.le).trans (BD11.interval_lower hn ha hab.le (by linarith only [hb]))
  have h1 : (∑ p ∈ tile N i, V04.size N p * Z13.a p) ≤ (spanQ i:ℝ) + 1/10^12 := by
    simpa only [V04.size,Z13.a,mul_one_div,spanQ,Rat.cast_sub,tile] using
      Article169.R66A03.moment hn ha hab.le
  refine le_trans ?_ ((Rat.cast_le (K := ℝ)).mpr hk)
  unfold cost
  push_cast
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonpos_left h0 hc')
    (mul_le_mul_of_nonneg_left h1 hm'))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  refine (mul_le_mul_of_nonneg_left (row_upper hn hi hp)
    (Article169.Side75A04.ann hn (mem_filter.mp (tile_band hn hi hp)).1)).trans_eq ?_
  ring

private theorem covers (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0)
    (ha : 589/6000 ≤ V04.size N p) : ∃ i ∈ range 512, p ∈ tile N i := by
  have hd := (mem_filter.mp (mem_filter.mp hp).1).2
  have hpr := (Prime55.facts hn (mem_filter.mp hp).1).1
  have hl : p ∉ primes (Cut.z N (edge 0)) := by
    intro h
    have h' := (Article169.BP11.cut_iff hn hpr).mp (mem_range.mp (mem_filter.mp h).1)
    rw [show (edge 0:ℝ) = 589/6000 by norm_num [edge]] at h'
    exact ha.not_gt h'
  have hu : p ∈ primes (Cut.z N (edge 512)) := by
    rw [show (edge 512:ℝ) = 0.105 by norm_num [edge]]
    exact mem_filter.mpr ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hpr).mpr
      (BM19.band_size hp).2),hpr⟩
  have aux (k : ℕ) (hk : p ∈ primes (Cut.z N (edge k))) : ∃ i ∈ range k, p ∈ tile N i := by
    induction k with
    | zero => exact (hl hk).elim
    | succ k ih =>
      by_cases h : p ∈ primes (Cut.z N (edge k))
      · obtain ⟨i,hi,hp'⟩ := ih h
        exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hp'⟩
      · exact ⟨k,mem_range.mpr (Nat.lt_succ_self _),mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk,h⟩,hd⟩⟩
  exact aux 512 hu

private theorem denom (hp : p ∈ J12a.band N 0) : 0 < 0.178 + V04.size N p := by
  have h := (BM19.band_size hp).1
  unfold ordinary at h
  linarith only [h]

private theorem ramp_nn (hn : threshold ≤ N) {q : ℕ} (hq : q ∈ Article169.BP11.partners N)
    (a : ℝ) : 0 ≤ Side75A04.ramp N a q :=
  mul_nonneg (le_max_left _ _) (Article169.Side75A04.ann hn
    (mem_filter.mp ((Article169.BP11.partner_iff hn).mp hq).1).1)

private theorem integrated (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 0, Z13.a p * row N p) ≤ ∑ i ∈ range 512, (bucket i:ℝ) := by
  let G (p : ℕ) := Z13.a p * row N p
  have hg (p : ℕ) (hp : p ∈ J12a.band N 0) : 0 ≤ G p :=
    mul_nonneg (Article169.Side75A04.ann hn (mem_filter.mp hp).1)
      (div_nonneg (sum_nonneg fun _ h => ramp_nn hn h _) (denom hp).le)
  refine le_trans (b := ∑ i ∈ range 512, ∑ p ∈ tile N i, G p) ?_
    (sum_le_sum fun i hi => cell_price hn (mem_range.mp hi))
  have e (i : ℕ) (hi : i ∈ range 512) :
      ∑ p ∈ tile N i, G p =
        ∑ p ∈ J12a.band N 0, if p ∈ tile N i then G p else 0 := by
    rw [← sum_filter, show (J12a.band N 0).filter (· ∈ tile N i) =
        tile N i by
      ext p
      rw [mem_filter, and_iff_right_of_imp (fun h ↦ tile_band hn (mem_range.mp hi) h)]]
  rw [sum_congr rfl e,sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  have nn (i : ℕ) (_ : i ∈ range 512) : 0 ≤ if p ∈ tile N i then G p else 0 :=
    ite_nonneg (hg p hp) le_rfl
  by_cases ha : 589/6000 ≤ V04.size N p
  · obtain ⟨j,hj,ht⟩ := covers hn hp ha
    refine le_trans ?_ (single_le_sum nn hj)
    rw [ite_eq_left ht]
  · have hz : row N p = 0 := by
      unfold row
      rw [sum_eq_zero,zero_div]
      intro q hq
      have hs := ((Article169.BP11.partner_iff hn).mp hq).2
      rw [Side75A04.ramp,max_eq_left (by linarith only [hs,ha]),zero_mul]
    rw [hz,mul_zero]
    exact sum_nonneg nn

private def model (N : ℕ) (x : ℕ × ℕ) := Z13.a x.1 *
  (Side75A04.ramp N (161/750 - V04.size N x.1) x.2 / (0.178 + V04.size N x.1))

private theorem point {x : ℕ × ℕ} (hx : x ∈ panel N) (hs : V04.size N x.2 < 0.1165) :
    Panel74.residue N x * Z13.a x.1 * Z13.a x.2 = model N x := by
  have hd := denom (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  rw [Panel74.residue,R70A01.fee,R70A04.price,← sub_div,model,Side75A04.ramp]
  unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
  rw [max_eq_right (by linarith only [hs] : 0 ≤ 0.2945 - V04.size N x.2),
    max_eq_left (by linarith only [hs] : V04.size N x.2 - 0.2945 ≤ 0),
    max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0)]
  rw [show 0.178 + V04.size N x.1 - (0.2945 - V04.size N x.2) - (0.2945/3 - 0) =
      V04.size N x.2 - (161/750 - V04.size N x.1) by ring]
  rcases le_total 0 (V04.size N x.2 - (161/750 - V04.size N x.1)) with h|h
  · rw [max_eq_right h,max_eq_right (div_nonneg h hd.le)]
    ring
  · rw [max_eq_left h,max_eq_left (div_nonpos_of_nonpos_of_nonneg h hd.le)]
    ring

theorem mass (hn : threshold ≤ N) :
    15.321936 * (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      Panel74.residue N x * Z13.a x.1 * Z13.a x.2) ≤ 0.000244380801652 := by
  have h := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at h
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (integrated hn))
    (by norm_num : (0:ℝ) ≤ 15.321936)) h
  calc
    _ = ∑ x ∈ panel N with V04.size N x.2 < 0.1165, model N x :=
      sum_congr rfl (fun _ hx => point (mem_filter.mp hx).1 (mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ Article169.BP11.rect N, model N x := by
      refine sum_le_sum_of_subset_of_nonneg (Article169.R70A01.low_subset hn) fun x hx _ => ?_
      obtain ⟨hr,hs⟩ := mem_product.mp hx
      exact mul_nonneg (Article169.Side75A04.ann hn (mem_filter.mp hr).1)
        (div_nonneg (ramp_nn hn hs _) (denom hr).le)
    _ = _ := by
      rw [Article169.BP11.rect,sum_product]
      refine sum_congr rfl fun p _ => ?_
      rw [row,sum_div,mul_sum]
      rfl

/-- Low-side cost with the original sharp supremum charge on totalErr. -/
theorem strip (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      Panel74.residue N x * BP03.orderedActual N x) ≤
      0.000244380801652 * H N + (41/566) * totalErr N := by
  let T := (panel N).filter fun x => V04.size N x.2 < 0.1165
  have sub : T ⊆ Anchor57.pairs N 1 :=
    (Article169.R70A01.low_subset hn).trans (Article169.BP11.rect_sub hn)
  have hw : ∀ x ∈ T, 0 ≤ (1698/41) * Panel74.residue N x ∧
      (1698/41) * Panel74.residue N x ≤ 1 := by
    intro x hx
    refine ⟨mul_nonneg (by norm_num) (le_max_left _ _),?_⟩
    have hc := Article169.R70A01.rect_cap hn (Article169.R70A01.low_subset hn hx)
    linarith only [hc,Panel74.small hn (mem_filter.mp hx).1 (mem_filter.mp hx).2]
  have h := Article169.R70A01.injective_sieve hn he sub
    (fun x => (1698/41) * Panel74.residue N x) hw
  have hm := mul_le_mul_of_nonneg_right (mass hn) (P13.hpos (above hn)).le
  simp only [T,mul_assoc,← mul_sum] at h hm
  refine le_trans (b := ∑ x ∈ T, Panel74.residue N x * Anchor57.actual N x) ?_ ?_
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x))
      (le_max_left _ _)
  unfold T
  linarith only [h,hm]

/-- Drop-in version of Panel74.priced retaining its bill, surplus and tail. -/
theorem priced (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N + Panel74.unused N ≤
      R66A12.bill N (R70A04.price N) + 0.000244380801652 * H N +
      (41/566) * totalErr N + Panel74.tail N := by
  have h := Panel74.common hn
  rw [← sum_filter_add_sum_filter_not (panel N) (fun x => V04.size N x.2 < 0.1165)] at h
  unfold Panel74.tail
  linarith only [h,strip hn he]

/-- Improvement on exactly the low strip from Side75A04.strip. -/
theorem saving (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      Panel74.residue N x * BP03.orderedActual N x) + 0.000035482408348 * H N ≤
      0.00027986321 * H N + (41/566) * totalErr N := by
  linarith only [strip hn he]

#print axioms mass
#print axioms saving
#print axioms strip
#print axioms priced
end Article169.Next75A04
