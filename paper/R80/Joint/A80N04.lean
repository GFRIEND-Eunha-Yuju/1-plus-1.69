import Close79

/-! Refine the anchor support separately on the disjoint side intervals.
Include a part of label 12. The paired and collision tests replace the
corresponding R79 tests. Only the residual from the new partition is used.
The interpolation argument adapts R66A14 and A79N04. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 85000000
open scoped Classical
namespace Article169.A80N04
open Finset Sift Base57 BQ16 Anchor57 Charge55 Filter
variable {N p i : ℕ}

open Real Base60 GoldbachBelowTwo.Sieve
open private Article169.R66A14.ps Article169.R66A14.level Article169.R66A14.valid
  Article169.R66A14.chord Article169.R66A14.reciprocal Article169.R66A14.endpt
  from R66A14
open private Article169.BQ11.poly Article169.BQ11.poly_le Article169.BQ11.product_eq
  Article169.BQ11.orientation from Route60.Q11
open private Article169.BP08.c_lower Article169.BP08.eps_le from Route59.P08
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.twice from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
attribute [local irreducible] Mertens52.eps

variable {q r j : ℕ}

def ids := range 33
def bottomA : ℚ := 100/1149
def topA (i : ℕ) : ℚ :=
  if i ∈ ids then ([0.10126, 0.10094, 0.10062, 0.10028, 0.09992, 0.09956, 0.09917, 0.09874, 0.09831, 0.09788, 0.09745, 0.09702, 0.09659, 0.09616, 0.09573, 0.0953, 0.09487, 0.09444, 0.09401, 0.09358, 0.09312, 0.09265, 0.09218, 0.0917, 0.09123, 0.09075, 0.09028, 0.0898, 0.08931, 0.08882, 0.08833, 0.08783, 0.08713] : List ℚ).getD i 0 else 0.105
def tag (i : ℕ) := ([8, 8, 8, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12] : List ℕ).getD i 0
def edge (i : ℕ) := ([0.1953125, 0.196291667, 0.197270833, 0.19825, 0.199333333, 0.200416667, 0.2015, 0.202803571, 0.204107143, 0.205410714, 0.206714286, 0.208017857, 0.209321429, 0.210625, 0.211928571, 0.213232143, 0.214535714, 0.215839286, 0.217142857, 0.218446429, 0.21975, 0.221178571, 0.222607143, 0.224035714, 0.225464286, 0.226892857, 0.228321429, 0.22975, 0.231225, 0.2327, 0.234175, 0.23565, 0.237125, 0.2386] : List ℚ).getD i 0
def box (N : ℕ) (x y : ℚ) :=
  (primes (Cut.z N y) \ primes (Cut.z N x)).filter fun p ↦ ¬ p ∣ N
def zone (N i : ℕ) := box N bottomA (topA i)
def panel (N i : ℕ) := box N (edge i) (edge (i+1))
private def spanA (i : ℕ) := topA i - bottomA
private def gapA (N i p : ℕ) := (topA i:ℝ) - V04.size N p
private def wtA (N i : ℕ) := ∑ p ∈ zone N i, Z13.a p
private def width (i : ℕ) := edge (i+1) - edge i
private def gap (N i q : ℕ) := (edge (i+1) : ℝ) - V04.size N q
private def wt (N i : ℕ) := ∑ q ∈ panel N i, Z13.a q
private def X (N : ℕ) := T09.X N * Q11.density (small N ordinary)

private def upperA (i : ℕ) :=
  (([151413280, 148248094, 145072858, 141688087, 138091679, 134482291, 130557363, 126211946, 121847565, 117464052, 113061239, 108638956, 104197030, 99735284, 95253542, 90751624, 86229347, 81686526, 77122973, 72538499, 67610797, 62550766, 57465001, 52244193, 47105604, 41830287, 36637765, 31306789, 25835277, 20333663, 14801614, 9124941, 1123070] : List ℕ).getD i 0 : ℚ) / 10^9
private def upperQ (i : ℕ) :=
  (([5000811, 4975922, 4951290, 5449604, 5420071, 5390847, 6448499, 6407187, 6366392, 6326122, 6286349, 6247082, 6208293, 6169988, 6132157, 6094778, 6057862, 6021380, 5985345, 5949729, 6479853, 6438139, 6396950, 6356293, 6316142, 6276503, 6237349, 6399502, 6358808, 6318629, 6278955, 6239775, 6201082] : List ℕ).getD i 0 : ℚ) / 10^9
private def avgA (i : ℕ) :=
  (([7293352, 7125651, 6958108, 6780267, 6592158, 6404252, 6200917, 5977003, 5753384, 5530058, 5307030, 5084301, 4861874, 4639748, 4417928, 4196415, 3975211, 3754318, 3533738, 3313474, 3078193, 2838177, 2598547, 2354218, 2115374, 1871856, 1633810, 1391116, 1143797, 896920, 650489, 399488, 48820] : List ℕ).getD i 0 : ℚ) / 10^9
private def avg (i : ℕ) :=
  (([489947, 489935, 489942, 542118, 542089, 542079, 652433, 652427, 652444, 652434, 652434, 652418, 652400, 652402, 652388, 652381, 652404, 652378, 652394, 652383, 715013, 715002, 714998, 714978, 715001, 714996, 714962, 738242, 738213, 738210, 738223, 738195, 738207] : List ℕ).getD i 0 : ℚ) / 10^9
private def A (i : ℕ) :=
  (([431125190, 423722429, 416220136, 407638547, 399162228, 390559829, 379511327, 368750900, 357795020, 346639429, 335279807, 323711663, 311930433, 299931388, 287709664, 275260306, 262578159, 249657979, 236494313, 223081611, 207912179, 192583035, 176931132, 161116571, 144797407, 128305392, 111283723, 93226698, 74950708, 56265211, 37158763, 17820091, 2137921] : List ℕ).getD i 0 : ℚ) / 10^9
private def B (i : ℕ) :=
  (([9714797962, 9872040159, 10032255771, 10214567690, 10398581341, 10586495656, 10822855638, 11060770283, 11304889352, 11555417854, 11812568277, 12076562865, 12347632158, 12626017157, 12911969125, 13205749294, 13507631300, 13817899608, 14136852386, 14464799889, 14836735340, 15218746718, 15612883597, 16017868051, 16437714443, 16869366502, 17317107511, 17796066094, 18289583895, 18800342675, 19329126499, 19874489034, 20392500578] : List ℕ).getD i 0 : ℚ) / 10^9
private def E1 (i : ℕ) :=
  (([11046248358, 11194322595, 11344729474, 11505062995, 11675646752, 11849218151, 12045727914, 12263631434, 12486220394, 12713621500, 12945965690, 13183388318, 13426029325, 13674033291, 13927550200, 14186734795, 14451747369, 14722753841, 14999926010, 15283441795, 15584529850, 15910816903, 16245465393, 16585121582, 16937228486, 17294728663, 17665464986, 18051416621, 18453229671, 18866165885, 19290620619, 19722515206, 20074432916] : List ℕ).getD i 0 : ℚ) / 10^9
private def F1 (i : ℕ) :=
  (([190064442293, 193603121652, 197224447728, 201124228102, 205316992361, 209619764534, 214512290852, 220006378262, 225678243604, 231535045906, 237584295474, 243833874816, 250292060412, 256967543457, 263869467423, 271007436557, 278391557404, 286032466571, 293941364533, 302130051178, 310990090100, 320655889449, 330707845547, 341119348866, 352001471907, 363282132211, 375082089016, 387571840607, 400798964943, 414612954401, 429046977320, 444073454464, 458476479316] : List ℕ).getD i 0 : ℚ) / 10^9
private def C (i : ℕ) :=
  (([3067247606, 3077573413, 3087969008, 3100423101, 3111728427, 3123116471, 3139674277, 3153840133, 3168134365, 3182558792, 3197115135, 3211805278, 3226631008, 3241594244, 3256696942, 3271940993, 3287328459, 3302861303, 3318541668, 3334371592, 3352708063, 3370514414, 3388510878, 3405952151, 3424330067, 3442142994, 3460914621, 3480924624, 3500376838, 3520047681, 3539940859, 3559242830, 3562309768] : List ℕ).getD i 0 : ℚ) / 10^9
private def Dc (i : ℕ) :=
  (([26598830158, 26841807932, 27088208092, 27375966627, 27652401869, 27933153481, 28312588058, 28666151609, 29026550714, 29393968153, 29768590665, 30150613753, 30540237331, 30937670106, 31343128173, 31756833402, 32179018180, 32609920665, 33049790359, 33498883193, 34014084887, 34530543020, 35059212114, 35588952232, 36142997729, 36698432000, 37279555866, 37901311563, 38526306140, 39167433342, 39825271191, 40486520439, 40881806840] : List ℕ).getD i 0 : ℚ) / 10^9
private def G (i : ℕ) :=
  (([30051462393, 30253161095, 30456897287, 30670231979, 30893103018, 31118412235, 31378229413, 31660156908, 31945901194, 32235531487, 32529118567, 32826734845, 33128454384, 33434352619, 33744507779, 34058998855, 34377907057, 34701315487, 35029309227, 35361975362, 35701669098, 36078986472, 36462317309, 36835724518, 37231211694, 37616523453, 38024686471, 38442441151, 38869753902, 39304231410, 39746034751, 40177028864, 40245720993] : List ℕ).getD i 0 : ℚ) / 10^9
private def I (i : ℕ) :=
  (([410656611334, 417564129574, 424631325494, 432817284838, 440964095840, 449322301943, 460251193036, 470989096746, 482072994005, 493517320608, 505337202070, 517548608207, 530168290590, 543213935515, 556704179889, 570658622669, 585098003363, 600044141608, 615520149559, 631550373995, 650016754067, 669018598427, 688793656014, 709152979042, 730591518434, 752686699948, 775973618073, 801214952760, 827325348989, 854628101762, 883194533934, 912787842290, 937284257397] : List ℕ).getD i 0 : ℚ) / 10^9
private def J (i : ℕ) :=
  (([487128719839, 493751064151, 500496824150, 507677314553, 515304280558, 523088822278, 532018903296, 541902261522, 552038409359, 562435682517, 573102755735, 584048660452, 595282801216, 606814966253, 618655382328, 630814681880, 643303961347, 656134794419, 669319258103, 682869957535, 697179862955, 712952276806, 729218810574, 745638509366, 762943671032, 780423017630, 798853736716, 818113718863, 838238414579, 859052165990, 880585685863, 902410098936, 915538670774] : List ℕ).getD i 0 : ℚ) / 10^9
private def K (i : ℕ) :=
  (([10610571632266, 10846336939202, 11088855355788, 11350679920703, 11632869270024, 11924132031115, 12259572529091, 12637410910248, 13030337622365, 13439100753706, 13864493058949, 14307355143066, 14768578820822, 15249110546492, 15749956526520, 16272185328435, 16816933733355, 17385411500546, 17978906959063, 18598792974011, 19271190670239, 20017224508794, 20800971168160, 21615463263021, 22481537186233, 23382778133861, 24342159734678, 25367670653032, 26464568917835, 27623810479942, 28849853328349, 30133838321387, 31207014036334] : List ℕ).getD i 0 : ℚ) / 10^9
private def lo (i : ℕ) := upperQ i - 2/10^9
private def lowerA (i : ℕ) := upperA i - 2/10^9
private def L (i : ℕ) := (0.499899 - topA i - edge (i+1)) * 11.49
private def U (i : ℕ) := (0.499899 - 2 * topA i - edge (i+1)) * 11.49
private def T (i : ℕ) := 2 * spanA i + width i
private def floorPay (i : ℕ) := 0.2945 - edge (i+1)
private def Pmid (i : ℕ) :=
  (([66676431, 66393334, 66081973, 65626497, 65176805, 64686510, 63972578, 63288244, 62536806, 61714555, 60817535, 59841555, 58782240, 57634913, 56394677, 55056274, 53614183, 52062577, 50395248, 48605622, 46439669, 44183647, 41753471, 39049284, 36234589, 33116767, 29866834, 26280634, 22363313, 18155162, 13636450, 8676431, 1117313] : List ℕ).getD i 0 : ℚ) / 10^8
private def Tmid (i : ℕ) :=
  (([117751730, 117413859, 117030679, 116394193, 115792758, 115124186, 114057769, 113096250, 112020700, 110823461, 109496350, 108030590, 106416825, 104644996, 102704347, 100583384, 98269706, 95750057, 93010249, 90034954, 86343611, 82502610, 78313381, 73579812, 68605128, 63013967, 57124711, 50534685, 43249164, 35320034, 26692688, 17090668, 2189313] : List ℕ).getD i 0 : ℚ) / 10^8
private def meanT (i : ℕ) := (0.249:ℚ) * spanA i
private def intercept (i : ℕ) :=
  A i + B i * avgA i + Pmid i * meanT i - upperA i / 2 * (C i - 2 * Tmid i * meanT i - Dc i * (2 * avgA i) + I i * avgA i * avgA i)
private def slope (i : ℕ) := E1 i - F1 i * avgA i +
  upperA i / 2 * (G i - J i * (2 * avgA i) + K i * avgA i * avgA i)
private def mean (i : ℕ) := (floorPay i + avg i) * (intercept i + slope i * avg i)
private def coeff (i : ℕ) := 12.9023389317 * lowerA i * lo i * mean i

private theorem idx (hi : i ∈ ids) : 8 ≤ tag i ∧ tag i < 13 := by
  have h : ∀ j ∈ ids, 8 ≤ tag j ∧ tag j < 13 := by decide +kernel
  exact h i hi

private theorem small (hi : i ∈ ids) : tag i < 16 := (idx hi).2.trans (by decide)
private theorem ap {j : ℕ} (hq : q ∈ J12a.band N j) : 0 ≤ Z13.a q :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by
    exact_mod_cast (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1.one_le))
private theorem x0 (he : Even N) : 0 ≤ X N :=
  mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le

private theorem endpoints (i : ℕ) :
    0.01 ≤ (bottomA:ℝ) ∧ (bottomA:ℝ) ≤ topA i ∧ (topA i:ℝ) ≤ 1 ∧
    Range52.edge 0 ≤ bottomA ∧ (topA i:ℝ) ≤ Range52.edge 1 := by
  have h : ∀ i ∈ ids, bottomA ≤ topA i ∧ topA i ≤ 0.105 := by decide +kernel
  have g : bottomA ≤ topA i ∧ topA i ≤ 0.105 := by
    by_cases hi : i ∈ ids
    · exact h i hi
    norm_num [topA,hi,bottomA]
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr g.1
  have h₂ := (Rat.cast_le (K:=ℝ)).mpr g.2
  norm_num [bottomA,Range52.edge,Tables.edges,List.getD] at h₁ h₂ ⊢
  exact ⟨h₁,by linarith only [h₂],by linarith only [h₂]⟩

private theorem included (hn : threshold ≤ N) {x y : ℚ} (hj : j < 16)
    (hl : Range52.edge j ≤ x) (hu : (y:ℝ) ≤ Range52.edge (j+1)) :
    box N x y ⊆ J12a.band N j := by
  rw [BD11.band_eq hn hj]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr (hz hu) h,fun h' => g (hpr (hz hl) h')⟩,hd⟩

private theorem subset (hn : threshold ≤ N) (i : ℕ) : zone N i ⊆ J12a.band N 0 :=
  included hn (by decide) (endpoints i).2.2.2.1 (endpoints i).2.2.2.2

private theorem subQ (hn : threshold ≤ N) (hi : i ∈ ids) :
    panel N i ⊆ J12a.band N (tag i) := by
  have t : ∀ j ∈ ids, Tables.edges.getD (tag j) 0 ≤ edge j ∧
      edge (j+1) ≤ Tables.edges.getD (tag j+1) 0 := by decide +kernel
  exact included hn (small hi) (Rat.cast_le.mpr (t i hi).1) (Rat.cast_le.mpr (t i hi).2)

private theorem panels_disjoint (hn : threshold ≤ N) :
    (↑ids : Set ℕ).PairwiseDisjoint (panel N) := by
  have t : ∀ a ∈ ids, ∀ b ∈ ids, a < b → edge (a+1) ≤ edge b := by decide +kernel
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have sep (a b : ℕ) (ha : a ∈ ids) (hb : b ∈ ids) (hab : a < b) :
      Disjoint (panel N a) (panel N b) := by
    refine disjoint_left.mpr fun q hq hr ↦ ?_
    have hu := (mem_sdiff.mp (mem_filter.mp hq).1).1
    have hle : Cut.z N (edge (a+1)) ≤ Cut.z N (edge b) :=
      Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN (Rat.cast_le.mpr (t a ha b hb hab)))
    exact (mem_sdiff.mp (mem_filter.mp hr).1).2 (mem_filter.mpr
      ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hu).1).trans_le hle),(mem_filter.mp hu).2⟩)
  intro a ha b hb hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact sep a b ha hb h
  exact (sep b a hb ha h).symm

private theorem bounds (hn : threshold ≤ N) {x y : ℚ} (hp : p ∈ box N x y) :
    0 ≤ (y:ℝ) - V04.size N p ∧ (y:ℝ) - V04.size N p ≤ ((y-x:ℚ):ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hpr := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hp0 : Cut.z N x ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold V04.size
  rw [Rat.cast_sub,sub_le_sub_iff_left,sub_nonneg,div_le_iff₀ (log_pos hN),
    le_div_iff₀ (log_pos hN),← log_rpow h0,← log_rpow h0]
  exact ⟨log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le,
    log_le_log (by positivity) (Nat.ceil_le.mp hp0)⟩

private theorem rangeA (hn : threshold ≤ N) (_hi : i ∈ ids) (hp : p ∈ zone N i) :
    0 ≤ gapA N i p ∧ gapA N i p ≤ (spanA i:ℝ) := bounds hn hp

private theorem range_gap (hn : threshold ≤ N) (_hi : i ∈ ids) (hq : q ∈ panel N i) :
    0 ≤ gap N i q ∧ gap N i q ≤ (width i:ℝ) := bounds hn hq

private theorem moment (hn : threshold ≤ N) {x y : ℚ} (ha : 0.01 ≤ (x:ℝ)) (hab : (x:ℝ) ≤ y) :
    (∑ q ∈ box N x y, (log q / log N) / ((q:ℝ)-1)) ≤ (y:ℝ) - x + 1/10^12 := by
  let a : ℝ := x
  let b : ℝ := y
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
  have sub : box N x y ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ box N x y, log q / ((q:ℝ)-1) / log N)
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

private def major (x : ℚ) : ℚ :=
  (∑ j ∈ range 10, x^j / (j.factorial : ℚ)) +
    x^10 * ((10:ℕ)+1:ℚ) / (((10:ℕ).factorial:ℚ) * 10)

private def certifiedBox (x y v m : ℚ) : Prop :=
  0.01 ≤ x ∧ x ≤ y ∧ y ≤ 1 ∧ 0 ≤ v - 1/10^12 ∧ y/x ≤ minor (v - 1/10^12) ∧
  0 ≤ v - 2/10^9 ∧ 0 ≤ m ∧ m*v ≤ y*(v - 2/10^9) - (y-x+1/10^12) ∧
  let z := v - 2/10^9 + 2/10^12
  0 ≤ z ∧ z ≤ 1 ∧ major z ≤ y/x
private instance (x y v m : ℚ) : Decidable (certifiedBox x y v m) := by
  unfold certifiedBox
  infer_instance

private theorem measureBox (hn : threshold ≤ N) {x y v m : ℚ} (h : certifiedBox x y v m) :
    0 ≤ ((v - 2/10^9:ℚ):ℝ) ∧ ((v - 2/10^9:ℚ):ℝ) ≤ ∑ q ∈ box N x y, Z13.a q ∧
    (∑ q ∈ box N x y, Z13.a q) ≤ (v:ℝ) ∧
    (m:ℝ) * (∑ q ∈ box N x y, Z13.a q) ≤ ∑ q ∈ box N x y, ((y:ℝ) - V04.size N q) * Z13.a q := by
  obtain ⟨h₁,h₂,h₃,hx,hy,h₄,h₅,h₆,l,u,g⟩ := h
  have ha : 0.01 ≤ (x:ℝ) := by
    rw [show (0.01:ℝ) = ((0.01:ℚ):ℝ) by norm_num]
    exact Rat.cast_le.mpr h₁
  have hb : (x:ℝ) ≤ y := Rat.cast_le.mpr h₂
  have hc : (y:ℝ) ≤ 1 := by exact_mod_cast h₃
  have ha0 : 0 < (x:ℝ) := by linarith only [ha]
  have hu : (∑ q ∈ box N x y, 1 / ((q : ℝ) - 1)) ≤ (v : ℝ) := by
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

  have hl : ((v - 2/10^9:ℚ):ℝ) ≤ ∑ p ∈ box N x y, 1/((p:ℝ)-1) := by
    push_cast
    have l' := (Rat.cast_le (K:=ℝ)).mpr l
    have u' := (Rat.cast_le (K:=ℝ)).mpr u
    have h' := (Rat.cast_le (K:=ℝ)).mpr g
    unfold major at h'
    push_cast at l' u' h'
    refine le_trans ?_ (BD11.interval_lower hn ha hb hc)
    rw [le_sub_iff_add_le,le_log_iff_exp_le (div_pos (ha0.trans_le hb) ha0)]
    exact (Real.exp_bound' l' u' (n:=10) (by decide)).trans h'

  have hv := (Rat.cast_le (K := ℝ)).mpr h₆
  push_cast at hv
  refine ⟨Rat.cast_nonneg.mpr h₄,hl,hu,?_⟩
  push_cast at hl
  refine (mul_le_mul_of_nonneg_left hu (Rat.cast_nonneg.mpr h₅)).trans (hv.trans ?_)
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hl (ha0.le.trans hb)) (moment hn ha hb)) ?_
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [Z13.a,V04.size,mul_one_div,le_refl]

private theorem massA (hn : threshold ≤ N) (hi : i ∈ ids) :
    0 ≤ (lowerA i:ℝ) ∧ (lowerA i:ℝ) ≤ wtA N i ∧ wtA N i ≤ (upperA i:ℝ) ∧
    (avgA i:ℝ) * wtA N i ≤ ∑ p ∈ zone N i, gapA N i p * Z13.a p := by
  have t : ∀ i ∈ ids, certifiedBox bottomA (topA i) (upperA i) (avgA i) := by decide +kernel
  exact measureBox hn (t i hi)

private theorem mass (hn : threshold ≤ N) (hi : i ∈ ids) :
    0 ≤ (lo i:ℝ) ∧ (lo i:ℝ) ≤ wt N i ∧ wt N i ≤ (upperQ i:ℝ) ∧
    (avg i:ℝ) * wt N i ≤ ∑ q ∈ panel N i, gap N i q * Z13.a q := by
  have t : ∀ i ∈ ids, certifiedBox (edge i) (edge (i+1)) (upperQ i) (avg i) := by decide +kernel
  exact measureBox hn (t i hi)

private theorem posA (hi : i ∈ ids) : 0 < (spanA i:ℝ) := by
  have h : ∀ i ∈ ids, 0 < spanA i := by decide +kernel
  exact Rat.cast_pos.mpr (h i hi)


/-! On the anchor axis keep the difference between a two-piece affine
interpolant and a single chord. The triangular weight is minorized
by 1024 nested subintervals. -/
private def tri (w x : ℝ) := min x (w-x)

private theorem box_lower (hn : threshold ≤ N) {x y a : ℚ}
    (hx : 0.01 ≤ (x:ℝ)) (hxy : (x:ℝ) ≤ y) (hya : (y:ℝ) ≤ a) (ha : (a:ℝ) ≤ 1) :
    ((y:ℝ)-x) / (((x:ℝ)+y)/2) - 2/10^12 ≤ ∑ p ∈ box N x y, Z13.a p := by
  have h0 : 0 < (x:ℝ) := by linarith only [hx]
  have h1 := h0.trans_le hxy
  let u := ((y:ℝ)-x) / ((x:ℝ)+y)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
  have ht : u < 1 := (div_lt_one (by positivity : 0 < (x:ℝ)+y)).mpr (by linarith only [h0])
  have h := Real.sum_range_le_log_div hu ht 1
  rw [show (1+u)/(1-u) = (y:ℝ)/x by
    rw [div_eq_div_iff (by linarith only [ht]) h0.ne']
    unfold u
    field_simp
    ring] at h
  norm_num [sum_range_succ] at h
  refine le_trans (sub_le_sub ?_ le_rfl) (BD11.interval_lower hn hx hxy (hya.trans ha))
  rw [show ((y:ℝ)-x) / (((x:ℝ)+y)/2) = 2*u by unfold u; field_simp]
  linarith only [h]

private theorem staircase (s : ℕ → Prop) [DecidablePred s] {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ∀ j, s j → ((j:ℝ)+1)*u ≤ v) (n : ℕ) :
    (∑ j ∈ range n, if s j then u else 0) ≤ v ∧
    (∑ j ∈ range n, if s j then u else 0) ≤ (n:ℝ)*u := by
  induction n with
  | zero => simp [hv]
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    by_cases hn : s n
    · rw [ite_eq_left hn]
      constructor <;> linarith only [ih.2,h n hn]
    rw [ite_eq_right hn,add_zero]
    exact ⟨ih.1,by linarith only [ih.2,hu]⟩

private theorem massT (hn : threshold ≤ N) (hi : i ∈ ids) :
    (meanT i:ℝ) * wtA N i ≤ ∑ p ∈ zone N i, tri (spanA i) (gapA N i p) * Z13.a p := by
  let d : ℚ := spanA i / 2048
  let dx (j : ℕ) : ℚ := (j+1:ℚ)*d
  let cut (j : ℕ) := box N (bottomA + dx j) (topA i - dx j)
  have hd : 0 ≤ (d:ℝ) := by unfold d; push_cast; exact div_nonneg (posA hi).le (by norm_num)
  have hdx (j : ℕ) : (dx j:ℝ) = ((j:ℝ)+1)*d := by unfold dx; push_cast; rfl
  have hp (j : ℕ) : 0 ≤ (dx j:ℝ) := by rw [hdx]; positivity
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) := fun _ _ h ↦ Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn1 h)
  have hpr : Monotone primes := fun _ _ h _ hp ↦ mem_filter.mpr ⟨mem_range.mpr
    ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  have sub (j : ℕ) : cut j ⊆ zone N i := by
    intro p hp'
    obtain ⟨hm,hnp⟩ := mem_filter.mp hp'
    obtain ⟨h,g⟩ := mem_sdiff.mp hm
    have hl : (bottomA:ℝ) ≤ ((bottomA + dx j:ℚ):ℝ) := by push_cast; exact le_add_of_nonneg_right (hp j)
    have hr : ((topA i - dx j:ℚ):ℝ) ≤ topA i := by push_cast; exact sub_le_self _ (hp j)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr (hz hr) h,fun h' ↦ g (hpr (hz hl) h')⟩,hnp⟩
  have hs (j : ℕ) (hj : j ∈ range 1024) :
      ((spanA i:ℝ)-2*(dx j:ℝ))/(((bottomA:ℝ)+topA i)/2) - 2/10^12 ≤ ∑ p ∈ cut j, Z13.a p := by
    have h1024 : (j:ℝ)+1 ≤ 1024 := by exact_mod_cast (show j+1 ≤ 1024 from mem_range.mp hj)
    obtain ⟨h₀,_,h₁,_⟩ := endpoints i
    have hle : 2*(dx j:ℝ) ≤ (topA i:ℝ) - bottomA := by
      rw [hdx]
      have he : (2048:ℝ)*d = (topA i:ℝ) - bottomA := by unfold d spanA; push_cast; ring
      linarith only [he,mul_le_mul_of_nonneg_right h1024 hd]
    unfold cut
    refine le_trans (le_of_eq ?_) (box_lower hn (a:=topA i) ?_ ?_ ?_ h₁)
    · unfold spanA
      push_cast
      congr 1
      rw [show (topA i:ℝ)-dx j - ((bottomA:ℝ)+dx j) = (topA i:ℝ)-bottomA - 2*(dx j:ℝ) by ring,
        show (bottomA:ℝ)+dx j + ((topA i:ℝ)-dx j) = (bottomA:ℝ)+topA i by ring]
    · push_cast; linarith only [h₀,hp j]
    · push_cast; linarith only [hle]
    · push_cast; linarith only [hp j]
  have hc : ∀ i ∈ ids, 0 ≤ meanT i ∧ meanT i * upperA i ≤
      spanA i / 2048 * ((1024 * spanA i - 2 * (523776+1024) * (spanA i / 2048))/((bottomA+topA i)/2) - 1024*(2/10^12)) :=
    by decide +kernel
  have hc' := (Rat.cast_le (K:=ℝ)).mpr (hc i hi).2
  push_cast at hc'
  refine (mul_le_mul_of_nonneg_left (massA hn hi).2.2.1
    (Rat.cast_nonneg.mpr (hc i hi).1)).trans (hc'.trans ?_)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (sum_le_sum hs) hd).trans ?_)
  · simp_rw [hdx]
    rw [sum_sub_distrib,← sum_div,sum_sub_distrib,← mul_sum,← sum_mul,sum_add_distrib,
      sum_const,sum_const,sum_const,card_range]
    have hsum : (∑ j ∈ range 1024, (j:ℝ)) = 523776 := by
      have form (k : ℕ) : (∑ j ∈ range k, (j:ℝ)) = (k:ℝ)*((k:ℝ)-1)/2 := by
        induction k with
        | zero => simp
        | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
      rw [form]
      norm_num
    rw [hsum]
    simp only [nsmul_eq_mul,d]
    push_cast
    ring
  have eq (j : ℕ) : (∑ p ∈ cut j, Z13.a p) =
      ∑ p ∈ zone N i, if p ∈ cut j then Z13.a p else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub j)]
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun p hpm ↦ ?_
  have hg := rangeA hn hi hpm
  have h0 : 0 ≤ tri (spanA i) (gapA N i p) := le_min hg.1 (sub_nonneg.mpr hg.2)
  have h (j : ℕ) (hj : p ∈ cut j) : ((j:ℝ)+1)*d ≤ tri (spanA i) (gapA N i p) := by
    rw [← hdx]
    have hr := bounds hn (show p ∈ box N (bottomA + dx j) (topA i - dx j) from hj)
    push_cast at hr
    unfold tri spanA gapA
    push_cast
    apply le_min <;> linarith only [hr.1,hr.2]
  have hu := mul_le_mul_of_nonneg_right
    (staircase (fun j ↦ p ∈ cut j) hd h0 h 1024).1 (ap (subset hn i hpm))
  simp only [mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul] at hu ⊢
  exact hu

private def certified (s v : ℚ) : Prop :=
  2 ≤ s ∧ s ≤ 4 ∧ v + 1/10^10 ≤ 3.5621447 * Article169.BQ11.poly s / s
private instance (s v : ℚ) : Decidable (certified s v) := by unfold certified; infer_instance

private theorem vertex {s v : ℚ} (h : certified s v) :
    (v : ℝ) ≤ buchstabf cBuchstab (s : ℝ) - 1/10^10 := by
  obtain ⟨hl,hu,hv⟩ := h
  have hl' : 2 ≤ (s:ℝ) := by exact_mod_cast hl
  have hu' : (s:ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at h'
  rw [buchstabf_eq_on_2_4 _ hl' hu',le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl')
    (by norm_num : (0:ℝ) ≤ 3.5621447)).trans
    (mul_le_mul_of_nonneg_right Article169.BP08.c_lower (log_nonneg (by linarith only [hl'])))


private def knots (w : ℚ) : Finset ℚ := {0,w/2,w}

private theorem segment {w : ℚ} {x : ℝ} (hw : 0 < (w:ℝ)) (hx : 0 ≤ x) (hu : x ≤ w) :
    ∃ a ∈ knots w, ∃ b ∈ knots w, 0 ≤ (a:ℝ) ∧ (a:ℝ) < b ∧ (a:ℝ) ≤ x ∧ x ≤ b ∧
      ((b:ℝ)-x)*tri w a + (x-a)*tri w b = ((b:ℝ)-a)*tri w x := by
  rcases le_total x ((w:ℝ)/2) with h|h
  · refine ⟨0,by simp [knots],w/2,by simp [knots],?_⟩
    push_cast
    refine ⟨le_rfl,by linarith,hx,h,?_⟩
    unfold tri
    rw [min_eq_left (by linarith : (0:ℝ) ≤ w - 0),
      min_eq_left (by linarith : (w:ℝ)/2 ≤ w - (w:ℝ)/2),
      min_eq_left (by linarith : x ≤ w - x)]
    ring
  · refine ⟨w/2,by simp [knots],w,by simp [knots],?_⟩
    push_cast
    refine ⟨by linarith,by linarith,h,hu,?_⟩
    unfold tri
    rw [min_eq_right (by linarith : (w:ℝ) - (w:ℝ)/2 ≤ (w:ℝ)/2),
      min_eq_right (by linarith : (w:ℝ)-w ≤ w),
      min_eq_right (by linarith : (w:ℝ)-x ≤ x)]
    ring

private theorem pieceLow {w : ℚ} {x s : ℝ} (hs : 2 ≤ s)
    (hw : 0 < (w:ℝ)) (hx : 0 ≤ x) (hu : x ≤ w) (f : ℝ → ℝ)
    (hf : ∀ a b : ℝ, (b-x)*tri w a + (x-a)*tri w b = (b-a)*tri w x →
      (b-x)*f a + (x-a)*f b = (b-a)*f x)
    (he : ∀ a ∈ knots w, f a ≤ buchstabf cBuchstab (s + a*11.49) - 1/10^10) :
    f x ≤ buchstabf cBuchstab (s + x*11.49) - 1/10^10 := by
  obtain ⟨a,ha,b,hb,h0,h1,h2,h3,h⟩ := segment hw hx hu
  have hfin := Article169.R66A14.chord (s:=s+(a:ℝ)*11.49)
    (by linarith only [h0,hs]) (sub_pos.mpr h1) (sub_nonneg.mpr h2)
    (sub_le_sub_right h3 (a:ℝ)) (fun t ↦ f ((a:ℝ)+t)) (by
      simp only [add_zero,add_sub_cancel,sub_sub_sub_cancel_right]
      exact hf _ _ h) (by
      intro z hz
      rcases hz with rfl|rfl
      · simpa only [add_zero,zero_mul] using he a ha
      rw [add_sub_cancel,show s+(a:ℝ)*11.49 + ((b:ℝ)-a)*11.49 = s+(b:ℝ)*11.49 by ring]
      exact he b hb)
  rw [add_sub_cancel,show s+(a:ℝ)*11.49 + (x-a)*11.49 = s+x*11.49 by ring] at hfin
  exact hfin

private theorem pieceHigh {w : ℚ} {x s : ℝ} (hs : 0 < s)
    (hw : 0 < (w:ℝ)) (hx : 0 ≤ x) (hu : x ≤ w) (f : ℝ → ℝ)
    (hf : ∀ a b : ℝ, (b-x)*tri w a + (x-a)*tri w b = (b-a)*tri w x →
      (b-x)*f a + (x-a)*f b = (b-a)*f x)
    (he : ∀ a ∈ knots w, 3.562588 / (s + a*11.49) + 1/10^10 ≤ f a) :
    3.562588 / (s + x*11.49) + 1/10^10 ≤ f x := by
  obtain ⟨a,ha,b,hb,h0,h1,h2,h3,h⟩ := segment hw hx hu
  have hfin := Article169.R66A14.reciprocal (s:=s+(a:ℝ)*11.49)
    (by linarith only [h0,hs]) (sub_pos.mpr h1) (sub_nonneg.mpr h2)
    (sub_le_sub_right h3 (a:ℝ)) (fun t ↦ f ((a:ℝ)+t)) (by
      simp only [add_zero,add_sub_cancel,sub_sub_sub_cancel_right]
      exact hf _ _ h) (by
      intro z hz
      rcases hz with rfl|rfl
      · simpa only [add_zero,zero_mul] using he a ha
      rw [add_sub_cancel,show s+(a:ℝ)*11.49 + ((b:ℝ)-a)*11.49 = s+(b:ℝ)*11.49 by ring]
      exact he b hb)
  rw [add_sub_cancel,show s+(a:ℝ)*11.49 + (x-a)*11.49 = s+x*11.49 by ring] at hfin
  exact hfin

/-- Bilinear pair minorant and trilinear collision majorant in the endpoint gaps. -/
private def pf (i : ℕ) (x y : ℝ) :=
  (A i : ℝ) + B i * x + E1 i * y - F1 i * x * y
private def tf (i : ℕ) (x y z : ℝ) :=
  (C i : ℝ) - Dc i * (x+y) - G i * z + I i * x * y + J i * (x+y) * z - K i * x * y * z


private def px (i : ℕ) (x y : ℝ) := pf i x y + Pmid i * tri (spanA i) x
private def tx (i : ℕ) (x y z : ℝ) := tf i x y z -
    Tmid i * (tri (spanA i) x + tri (spanA i) y)

private theorem tri_cast (w a : ℚ) :
    ((min a (w-a) : ℚ):ℝ) = tri (w:ℝ) a := by
  unfold tri
  rcases le_total a (w-a) with h|h
  · rw [min_eq_left h,min_eq_left (by exact_mod_cast h : (a:ℝ) ≤ (w:ℝ)-a)]
  rw [min_eq_right h,min_eq_right (by exact_mod_cast h : (w:ℝ)-a ≤ a),Rat.cast_sub]

private theorem mid_nonneg (hi : i ∈ ids) : 0 ≤ (Pmid i:ℝ) ∧ 0 ≤ (Tmid i:ℝ) := by
  have h : ∀ i ∈ ids, 0 ≤ Pmid i ∧ 0 ≤ Tmid i := by decide +kernel
  exact_mod_cast h i hi

private theorem posw (hi : i ∈ ids) : 0 < (width i : ℝ) := by
  have h : ∀ j ∈ ids, 0 < width j := by decide +kernel
  exact Rat.cast_pos.mpr (h i hi)

private theorem lower_line (hi : i ∈ ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (width i : ℝ)) :
    px i x y ≤ buchstabf cBuchstab ((L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have ht : ∀ i ∈ ids, 2 ≤ L i ∧ ∀ a ∈ knots (spanA i),
      ∀ b ∈ ({0,width i} : Finset ℚ), certified (L i + (a+b)*11.49)
        (A i + B i * a + E1 i * b - F1 i * a * b + Pmid i * min a (spanA i - a)) := by decide +kernel
  obtain ⟨hl,hh⟩ := ht i hi
  have hl' : 2 ≤ (L i : ℝ) := by exact_mod_cast hl
  rw [show (L i : ℝ) + (x+y)*11.49 = (L i : ℝ) + x*11.49 + y*11.49 by ring]
  refine Article169.R66A14.chord (by linarith only [hl',hx.1]) (posw hi) hy.1 hy.2
    (px i x) (by unfold px pf; ring) ?_
  intro b hb
  obtain ⟨b,hb1,rfl⟩ := Article169.R66A14.endpt hb
  rw [add_right_comm]
  refine pieceLow (by linarith only [hl',show (0:ℝ) ≤ b from
    (by rcases mem_insert.mp hb1 with h|h
        · rw [h]; simp
        · rw [mem_singleton.mp h]; exact (posw hi).le)])
    (posA hi) hx.1 hx.2 (fun a ↦ px i a b) (by
      intro u v h
      unfold px pf
      linear_combination (Pmid i:ℝ) * h) ?_
  intro a ha1
  have h := vertex (hh a ha1 b hb1)
  rw [Rat.cast_add,Rat.cast_mul (Pmid i),tri_cast] at h
  push_cast at h
  rw [show (L i : ℝ) + (b:ℝ)*11.49 + (a:ℝ)*11.49 =
    (L i : ℝ) + ((a:ℝ)+b)*11.49 by ring]
  exact h

private theorem upper_line (hi : i ∈ ids) {x y z : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (spanA i : ℝ))
    (hz : 0 ≤ z ∧ z ≤ (width i : ℝ)) :
    1 ≤ (U i : ℝ) + (x+y+z)*11.49 ∧
    buchstabF cBuchstab ((U i : ℝ) + (x+y+z)*11.49) + 1/10^10 ≤ tx i x y z ∧
    0 ≤ tx i x y z := by
  have ht : ∀ i ∈ ids, 1 ≤ U i ∧ U i + T i * 11.49 ≤ 3 ∧
      ∀ a ∈ knots (spanA i), ∀ b ∈ knots (spanA i),
      ∀ c ∈ ({0,width i} : Finset ℚ), 3.562588 / (U i + (a+b+c)*11.49) + 1/10^10 ≤
        C i - Dc i * (a+b) - G i * c + I i * a * b + J i * (a+b)*c - K i * a*b*c -
          Tmid i * (min a (spanA i - a) + min b (spanA i - b)) := by
    decide +kernel
  obtain ⟨hl,hu,hc⟩ := ht i hi
  have hl' : 1 ≤ (U i : ℝ) := by exact_mod_cast hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  unfold T at hu'
  push_cast at hu'
  have hs : 1 ≤ (U i : ℝ) + (x+y+z)*11.49 := by linarith only [hl',hx.1,hy.1,hz.1]
  have hp := zero_lt_one.trans_le hs
  have h : 3.562588 / ((U i : ℝ) + (x+y+z)*11.49) + 1/10^10 ≤ tx i x y z := by
    have hw := posA hi
    rw [show (U i : ℝ) + (x+y+z)*11.49 = (U i : ℝ) + x*11.49 + y*11.49 + z*11.49 by ring]
    refine Article169.R66A14.reciprocal (by linarith only [hl',hx.1,hy.1]) (posw hi) hz.1 hz.2
      (tx i x y) (by unfold tx tf; ring) ?_
    intro c hc'
    have hc0 : 0 ≤ c := by rcases hc' with rfl|rfl; exact le_rfl; exact (posw hi).le
    rw [add_right_comm _ (y*11.49)]
    refine pieceHigh (by linarith only [hl',hx.1,hc0]) hw hy.1 hy.2
      (fun b ↦ tx i x b c) (by
        intro u v h
        unfold tx tf
        linear_combination -(Tmid i:ℝ) * h) ?_
    intro b hb1
    have hb0 : 0 ≤ (b:ℝ) := by
      simp only [knots,mem_insert,mem_singleton] at hb1
      rcases hb1 with rfl|rfl|rfl
      · simp
      · push_cast; positivity
      exact hw.le
    rw [show (U i : ℝ) + x*11.49 + c*11.49 + (b:ℝ)*11.49 =
      (U i : ℝ) + c*11.49 + (b:ℝ)*11.49 + x*11.49 by ring]
    refine pieceHigh (by linarith only [hl',hb0,hc0]) hw hx.1 hx.2
      (fun a ↦ tx i a b c) (by
        intro u v h
        unfold tx tf
        linear_combination -(Tmid i:ℝ) * h) ?_
    intro a ha1
    rw [show (U i : ℝ) + c*11.49 + (b:ℝ)*11.49 + (a:ℝ)*11.49 = (U i : ℝ) + ((a:ℝ)+(b:ℝ)+c)*11.49 by ring]
    obtain ⟨c,hc1,rfl⟩ := Article169.R66A14.endpt hc'
    have hv := (Rat.cast_le (K := ℝ)).mpr (hc a ha1 b hb1 c hc1)
    rw [Rat.cast_sub,Rat.cast_mul (Tmid i),Rat.cast_add (min a (spanA i - a)),tri_cast,tri_cast] at hv
    push_cast at hv
    exact hv
  refine ⟨hs,?_,le_trans (by positivity) h⟩
  rw [buchstabF_on_zero_three _ hp (by linarith only [hu',hx.2,hy.2,hz.2])]
  exact le_trans (add_le_add (div_le_div_of_nonneg_right BD07.constant_upper hp.le) le_rfl) h

private theorem params (hi : i ∈ ids) :
    0 ≤ (B i : ℝ) ∧ 0 ≤ (Dc i : ℝ) ∧ 0 ≤ (C i : ℝ) - (Dc i : ℝ) * (T i : ℝ) ∧
    0 ≤ (avgA i : ℝ) ∧ (avgA i : ℝ) ≤ (spanA i : ℝ) ∧ 0 ≤ (avg i : ℝ) ∧
    0 ≤ (floorPay i : ℝ) ∧ 0 ≤ (slope i : ℝ) ∧ 0 ≤ (mean i : ℝ) ∧
    0 ≤ (intercept i : ℝ) + (slope i : ℝ) * (floorPay i + 2 * (avg i : ℝ)) := by
  have ht : ∀ i ∈ ids, 0 ≤ B i ∧ 0 ≤ Dc i ∧ 0 ≤ C i - Dc i * T i ∧
      0 ≤ avgA i ∧ avgA i ≤ spanA i ∧ 0 ≤ avg i ∧ 0 ≤ floorPay i ∧
      0 ≤ slope i ∧ 0 ≤ mean i ∧ 0 ≤ intercept i + slope i * (floorPay i + 2 * avg i) := by
    decide +kernel
  exact_mod_cast ht i hi

private theorem numeric : 0.004190080935 ≤ ∑ i ∈ ids, coeff i := by decide +kernel

private theorem pair_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ panel N i) (hp : p ∈ zone N i) :
    X N * Z13.a q * (px i (gapA N i p) (gap N i q) * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hne : p ≠ q := by
    have h := idx hi
    exact fun h' ↦ disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : 0 ≠ tag i))
      (subset hn i hp) (h' ▸ subQ hn hi hq)
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn (subset hn i hp),Article169.R66A14.ps hn (subQ hn hi hq),modulus,prod_pair hne,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := rangeA hn hi hp
  obtain ⟨hq₁,hq₂⟩ := range_gap hn hi hq
  have hf := lower_line hi ⟨hp₁,hp₂⟩ ⟨hq₁,hq₂⟩
  have ht : ∀ i ∈ ids, 1 ≤ L i := by decide +kernel
  have hl : 1 ≤ (L i : ℝ) := by exact_mod_cast ht i hi
  have hd := (Article169.R66A14.level hn hm (s := (L i : ℝ) + (gapA N i p + gap N i q) * 11.49)
    (by unfold L gap gapA; push_cast; ring)
    (by linarith only [hl,hp₁,hq₁])).2
  have hh := hf.trans (sub_le_sub le_rfl Article169.BP08.eps_le)
  rw [← hd] at hh
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp (subset hn i hp)).1).1,(Prime55.facts hn (mem_filter.mp (subQ hn hi hq)).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (x0 he))
    (mul_nonneg (ap (subset hn i hp)) (ap (subQ hn hi hq)))
  refine le_trans (le_of_eq (by ring)) (hh'.trans_eq ?_)
  rw [← hv]
  simp only [X,Ideal53.price,Kernel53.factor,Bool.false_eq_true,ite_false]
  ring

private theorem triple_level (hn : threshold ≤ N) (hi : i ∈ ids)
    (hq : q ∈ panel N i) (hp : p ∈ zone N i) (hr : r ∈ zone N i)
    (hpr : p ≠ r) :
    (modulus {q,p,r}:ℝ) * Kernel53.level N ordinary (BE07.radius N {q,p,r}) ≤
      (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N {q,p,r}) ≤
      tx i (gapA N i p) (gapA N i r) (gap N i q) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have h := idx hi
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : tag i ≠ 0)) (subQ hn hi hq)
  have hm : (N:ℝ)^(V04.size N q + (V04.size N p + V04.size N r)) = modulus {q,p,r} := by
    rw [rpow_add hN,rpow_add hN,Article169.R66A14.ps hn (subset hn i hp),Article169.R66A14.ps hn (subQ hn hi hq),Article169.R66A14.ps hn (subset hn i hr),modulus,
      prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ subset hn i hp),
        show q ≠ r from fun e ↦ hne (e ▸ subset hn i hr)] : q ∉ ({p,r} : Finset ℕ)),
      prod_pair hpr,Nat.cast_mul,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := rangeA hn hi hp
  obtain ⟨hr₁,hr₂⟩ := rangeA hn hi hr
  obtain ⟨hq₁,hq₂⟩ := range_gap hn hi hq
  obtain ⟨hl,hf,_⟩ := upper_line hi ⟨hp₁,hp₂⟩ ⟨hr₁,hr₂⟩ ⟨hq₁,hq₂⟩
  obtain ⟨hs,hd⟩ := Article169.R66A14.level hn hm (by
    unfold U gap gapA; push_cast; ring) hl
  refine ⟨hs,?_⟩
  simp only [Kernel53.factor,ite_true,hd]
  exact (add_le_add le_rfl Article169.BP08.eps_le).trans hf

private def pairsAt (N i q : ℕ) := ∑ p ∈ zone N i, actual N (p,q)
private def lossAt (N i q : ℕ) :=
  ∑ p ∈ zone N i, BG08.loss N (BE07.radius N) {p,q}
private def triplesAt (N i q : ℕ) :=
  ∑ t ∈ (zone N i).powersetCard 2,
    V04.restricted N ordinary (fun _ ↦ 1) (modulus (insert q t))
private def errAt (N i q : ℕ) :=
  ∑ t ∈ (zone N i).powersetCard 2, BG17.err N (insert q t)

private theorem pair_integral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ panel N i) :
    X N * Z13.a q * (wtA N i * (pf i (avgA i) (gap N i q) + Pmid i * (meanT i:ℝ))) ≤
    pairsAt N i q + lossAt N i q := by
  have hm := (massA hn hi).2.2.2
  refine le_trans (b := X N * Z13.a q * ∑ p ∈ zone N i,
    px i (gapA N i p) (gap N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (x0 he) (ap (subQ hn hi hq)))
    simp only [px,add_mul,sum_add_distrib,mul_add]
    refine add_le_add ?_ ?_
    case refine_2 =>
      have h := mul_le_mul_of_nonneg_left (massT hn hi) (mid_nonneg hi).1
      simp only [mul_assoc,← mul_sum]
      linarith only [h]
    have tab : ∀ i ∈ ids, 0 ≤ F1 i ∧ F1 i * width i ≤ B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (B i : ℝ) - F1 i * gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (range_gap hn hi hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : pf i y (gap N i q) = pf i 0 (gap N i q) +
        ((B i : ℝ) - F1 i * gap N i q) * y := by unfold pf; ring
    simp_rw [show ∀ p, pf i (gapA N i p) (gap N i q) = pf i 0 (gap N i q) +
        ((B i : ℝ) - F1 i * gap N i q) * gapA N i p from fun p ↦ eq _]
    rw [eq (avgA i)]
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold wtA at *
    linarith only [mul_le_mul_of_nonneg_left hm h]
  rw [mul_sum,pairsAt,lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (pair_bound hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

private theorem triple_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ panel N i) (hp : p ∈ zone N i) (hr : r ∈ zone N i)
    (hpr : p ≠ r) :
    BG17.main N {q,p,r} ≤ X N * Z13.a q *
      ((tx i (gapA N i p) (gapA N i r) (gap N i q)) * Z13.a p * Z13.a r) := by
  have h := idx hi
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : tag i ≠ 0)) (subQ hn hi hq)
  have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
    have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp (subQ hn hi hq)).1).1,(Prime55.facts hn (mem_filter.mp (subset hn i hp)).1).1,
        (Prime55.facts hn (mem_filter.mp (subset hn i hr)).1).1]
    rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ subset hn i hp),
        show q ≠ r from fun e ↦ hne (e ▸ subset hn i hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (triple_level hn hi hq hp hr hpr).2 (x0 he))
    (mul_nonneg (ap (subQ hn hi hq)) (mul_nonneg (ap (subset hn i hp)) (ap (subset hn i hr))))
  refine le_trans ?_ (ha.trans_eq (by ring))
  rw [← hv]
  unfold X BG17.main Ideal53.price
  exact le_of_eq (by ring)

private theorem t_axis (hn : threshold ≤ N) (hi : i ∈ ids) {x z : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (spanA i : ℝ)) (hz : 0 ≤ z ∧ z ≤ (width i : ℝ)) :
    (∑ r ∈ zone N i, tf i (gapA N i r) x z * Z13.a r) ≤
    wtA N i * tf i (avgA i) x z := by
  have tab : ∀ i ∈ ids, 0 ≤ I i ∧ 0 ≤ J i ∧ 0 ≤ K i ∧
      I i * spanA i + J i * width i ≤ Dc i := by decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tab i hi
  have hh := (Rat.cast_le (K := ℝ)).mpr h₄
  push_cast at hh
  let d := (Dc i : ℝ) - I i * x - J i * z + K i * x * z
  have hd : 0 ≤ d := by
    unfold d
    linarith only [hh,mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left hz.2 (Rat.cast_nonneg.mpr h₂),
      mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr h₃ : (0:ℝ) ≤ K i) hx.1) hz.1]
  have eq (y : ℝ) : tf i y x z = tf i 0 x z - d * y := by unfold tf d; ring
  simp_rw [show ∀ r, tf i (gapA N i r) x z = tf i 0 x z - d * gapA N i r from fun r ↦ eq _]
  rw [eq (avgA i)]
  have hm := mul_le_mul_of_nonneg_left (massA hn hi).2.2.2 hd
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  unfold wtA at *
  linarith only [hm]
private theorem triple_integral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ panel N i) :
    2 * triplesAt N i q ≤ X N * Z13.a q * (wtA N i * ((upperA i : ℝ) *
      (tf i (avgA i) (avgA i) (gap N i q) - 2 * Tmid i * (meanT i:ℝ)))) + 2 * errAt N i q := by
  let f (p r : ℕ) := X N * Z13.a q *
      ((tx i (gapA N i p) (gapA N i r) (gap N i q)) * Z13.a p * Z13.a r)
  have hx := mul_nonneg (x0 he) (ap (subQ hn hi hq))
  have hw : 0 ≤ wtA N i := sum_nonneg (s := zone N i) (fun _ hp ↦ ap (subset hn i hp))
  have hq' := range_gap hn hi hq
  have h0 : 0 ≤ (avgA i : ℝ) ∧ (avgA i : ℝ) ≤ (spanA i : ℝ) :=
    ⟨(params hi).2.2.2.1,(params hi).2.2.2.2.1⟩
  have hf (p : ℕ) (hp : p ∈ zone N i) (r : ℕ) (hr : r ∈ zone N i) :
      0 ≤ f p r := by
    exact mul_nonneg hx (mul_nonneg (mul_nonneg
      (upper_line hi (rangeA hn hi hp) (rangeA hn hi hr) hq').2.2
      (ap (subset hn i hp))) (ap (subset hn i hr)))
  have hs : triplesAt N i q ≤
      (∑ t ∈ (zone N i).powersetCard 2, BG17.main N (insert q t)) + errAt N i q := by
    rw [triplesAt,errAt,← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus (insert q t)) (BE07.radius N (insert q t))).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_add]
  refine add_le_add (le_trans (Article169.BQ14.twice _ (fun t ↦ BG17.main N (insert q t)) f hf
    (fun _ hp _ hr hpr ↦ triple_bound hn he hi hq hp hr hpr)) ?_) le_rfl
  simp only [f,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hx

  have Hbase : (∑ p ∈ zone N i, ∑ r ∈ zone N i,
      tf i (gapA N i p) (gapA N i r) (gap N i q) * Z13.a p * Z13.a r) ≤
      wtA N i * (wtA N i * tf i (avgA i) (avgA i) (gap N i q)) := by
    calc
      _ ≤ ∑ p ∈ zone N i, wtA N i *
          (tf i (gapA N i p) (avgA i) (gap N i q) * Z13.a p) := by
        refine sum_le_sum fun p hp ↦ ?_
        have ht := mul_le_mul_of_nonneg_right (t_axis hn hi (rangeA hn hi hp) hq') (ap (subset hn i hp))
        rw [sum_mul] at ht
        refine le_trans ?_ (ht.trans_eq (by unfold tf; ring))
        exact le_of_eq (sum_congr rfl fun r _ ↦ by unfold tf; ring)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (t_axis hn hi h0 hq') hw
  have Htent := mul_le_mul_of_nonneg_left (massT hn hi)
    (mul_nonneg (mid_nonneg hi).2 hw)
  have Hpos : 0 ≤ tf i (avgA i) (avgA i) (gap N i q) - 2 * Tmid i * (meanT i:ℝ) := by
    have h := (upper_line hi h0 h0 hq').2.2
    have e : (meanT i:ℝ) ≤ tri (spanA i) (avgA i) := by
      have ht : ∀ i ∈ ids, meanT i ≤ avgA i ∧ meanT i ≤ spanA i - avgA i := by decide +kernel
      exact le_min (Rat.cast_le.mpr (ht i hi).1) (by exact_mod_cast (ht i hi).2)
    unfold tx at h
    linarith only [h,mul_le_mul_of_nonneg_left e (mid_nonneg hi).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (massA hn hi).2.2.1 Hpos) hw)
  have e : (∑ p ∈ zone N i, ∑ r ∈ zone N i,
      ((Tmid i:ℝ) * (tri (spanA i) (gapA N i p) + tri (spanA i) (gapA N i r))) * Z13.a p * Z13.a r) =
      2 * ((Tmid i:ℝ) * wtA N i) * ∑ p ∈ zone N i, tri (spanA i) (gapA N i p) * Z13.a p := by
    have g (p r : ℕ) :
        ((Tmid i:ℝ) * (tri (spanA i) (gapA N i p) + tri (spanA i) (gapA N i r))) * Z13.a p * Z13.a r =
        (Tmid i:ℝ) * ((tri (spanA i) (gapA N i p) * Z13.a p) * Z13.a r +
          Z13.a p * (tri (spanA i) (gapA N i r) * Z13.a r)) := by ring
    simp only [wtA,g,sum_add_distrib,← mul_sum,← sum_mul]
    ring
  simp only [tx,sub_mul,sum_sub_distrib]
  rw [e]
  linarith only [Hbase,Htent]

/-- Subtract the actual collision cost before pricing the distinguished prime. -/
private theorem comparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ panel N i) :
    X N * wtA N i * Z13.a q * ((intercept i : ℝ) + (slope i : ℝ) * gap N i q) ≤
      (pairsAt N i q - triplesAt N i q) + (lossAt N i q + errAt N i q) := by
  unfold intercept slope
  push_cast
  have h₁ := pair_integral hn he hi hq
  have h₂ := triple_integral hn he hi hq
  unfold pf at h₁
  unfold tf at h₂
  linarith only [h₁,h₂]

private theorem payment (hn : threshold ≤ N) (hi : i ∈ ids) (hq : q ∈ panel N i) :
    Base57.pay N q = (floorPay i : ℝ) + gap N i q ∧ Base57.pay N q ≤ 1 := by
  have hg := (range_gap hn hi hq).1
  have hv := (params hi).2.2.2.2.2.2.1
  have hq' := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp (subQ hn hi hq)).1).1).1
  have hs : 0 ≤ V04.size N q := div_nonneg
    (log_nonneg (by exact_mod_cast hq'.one_le)) (by
      rcases Nat.eq_zero_or_pos N with h|h
      · simp [h]
      · exact log_nonneg (by exact_mod_cast h))
  unfold Base57.pay Base57.y
  unfold gap at hg ⊢
  unfold floorPay at hv ⊢
  push_cast at hv ⊢
  rw [max_eq_right (by linarith only [hv,hg] : (0:ℝ) ≤ 0.2945 - V04.size N q)]
  exact ⟨by ring,by linarith only [hs]⟩

/-- Tangent at the certified mean gap. The remainder is slope times a square. -/
private theorem tangent (hn : threshold ≤ N) (hi : i ∈ ids) :
    (lo i : ℝ) * (mean i : ℝ) ≤ ∑ q ∈ panel N i,
      Base57.pay N q * ((intercept i : ℝ) + (slope i : ℝ) * gap N i q) * Z13.a q := by
  obtain ⟨_,hl,_,hm⟩ := mass hn hi
  obtain ⟨_,_,_,_,_,_,_,hs,hv,ht⟩ := params hi
  let m := (intercept i : ℝ) + (slope i : ℝ) * (floorPay i + 2 * (avg i : ℝ))
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ m from ht)
  have hd : wt N i * (mean i : ℝ) ≤ ∑ q ∈ panel N i,
      ((mean i : ℝ) + m * (gap N i q - avg i)) * Z13.a q := by
    simp only [add_mul,mul_assoc,sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum]
    unfold wt at *
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right hl hv).trans (hd.trans (sum_le_sum fun q hq ↦ ?_))
  apply mul_le_mul_of_nonneg_right _ (ap (subQ hn hi hq))
  rw [(payment hn hi hq).1]
  unfold m mean
  push_cast
  linarith only [mul_nonneg hs (sq_nonneg (gap N i q - (avg i : ℝ)))]

private def netRow (N i : ℕ) := ∑ q ∈ panel N i,
  pay N q * (pairsAt N i q - triplesAt N i q)
private def rowErr (N i : ℕ) := ∑ q ∈ panel N i, (lossAt N i q + errAt N i q)
def newFee (N : ℕ) := ∑ i ∈ ids, rowErr N i

private theorem rowLower (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids) :
    (coeff i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - 0.0991875 * rowErr N i ≤
      netRow N i := by
  have hm := massA hn hi
  have ha := mass hn hi
  have hv := (params hi).2.2.2.2.2.2.2.2.1
  have h₀ : 0 ≤ wtA N i := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (x0 he))
    (tangent hn hi) (mul_nonneg ha.1 hv) (mul_nonneg (x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (0.0991875 * rowErr N i))) ?_
  · unfold coeff
    push_cast
    ring
  rw [sub_le_iff_le_add,netRow,rowErr,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (comparison hn he hi hq) (BG01.pay_nonneg N q)
  have h₁ : 0 ≤ lossAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ errAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : pay N q ≤ 0.0991875 := by
    rw [(payment hn hi hq).1]
    have c : ∀ i ∈ ids, floorPay i + width i ≤ 0.0991875 := by decide +kernel
    have e := (Rat.cast_le (K := ℝ)).mpr (c i hi)
    push_cast at e
    exact (add_le_add le_rfl (range_gap hn hi hq).2).trans e
  unfold X at h
  linarith only [h,mul_le_mul_of_nonneg_right hk (add_nonneg h₁ h₂)]

def selected (N i p : ℕ) := (zone N i).filter fun r ↦ r ∣ N-p
def hitsA (N i p : ℕ) := (selected N i p).card

def mult (k : ℕ) : ℝ := (k:ℝ) - k.choose 2
def rowPay (N p i : ℕ) := ∑ q ∈ panel N i with q ∣ N-p, pay N q
def signedAt (N p : ℕ) := ∑ i ∈ ids, rowPay N p i * mult (hitsA N i p)
def signedPick (N : ℕ) := ∑ p ∈ V20.survivors N, signedAt N p

private theorem transpose_row (hn : threshold ≤ N) (hi : i ∈ ids) (hq : q ∈ panel N i) :
    pairsAt N i q - triplesAt N i q =
      ∑ p ∈ V20.survivors N, if q ∣ N-p then mult (hitsA N i p) else 0 := by
  have hp (r : ℕ) (hr : r ∈ zone N i) : (r,q) ∈ pairs N (tag i) := by
    rw [Article169.BQ11.product_eq N (by have := idx hi; omega)]
    exact mem_product.mpr ⟨subset hn i hr,subQ hn hi hq⟩
  have pair : pairsAt N i q = ∑ p ∈ V20.survivors N, if q ∣ N-p then (hitsA N i p : ℝ) else 0 := by
    rw [pairsAt,sum_congr rfl (fun r hr ↦ BM13.actual_of_pair (hp r hr)),sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hd : q ∣ N-p <;> simp [hd,hitsA,selected]
  have triple (p : ℕ) :
      ((zone N i).powersetCard 2).filter (fun t ↦ modulus (insert q t) ∣ N-p) =
        if q ∣ N-p then (selected N i p).powersetCard 2 else ∅ := by
    ext t
    rw [mem_filter]
    have hf (ht : t ∈ (zone N i).powersetCard 2) :
        modulus (insert q t) ∣ N-p ↔ q ∣ N-p ∧ ∀ r ∈ t, r ∣ N-p := by
      have hall : ∀ r ∈ insert q t, r.Prime := by
        intro r hr
        rcases mem_insert.mp hr with rfl|hr
        · exact (F18.mem_late.mp (mem_filter.mp (mem_filter.mp (subQ hn hi hq)).1).1).1
        exact (F18.mem_late.mp (mem_filter.mp
          (mem_filter.mp (subset hn i ((mem_powersetCard.mp ht).1 hr))).1).1).1
      exact (Q10.forall_dvd_iff_prod_dvd _ _ hall).symm.trans (by simp)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd]
      conv_rhs => rw [mem_powersetCard]
      constructor
      · rintro ⟨ht,h⟩
        exact ⟨fun r hr ↦ mem_filter.mpr ⟨(mem_powersetCard.mp ht).1 hr,
          ((hf ht).mp h).2 r hr⟩,(mem_powersetCard.mp ht).2⟩
      · rintro ⟨hs,hc⟩
        have ht : t ∈ (zone N i).powersetCard 2 :=
          mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),hc⟩
        exact ⟨ht,(hf ht).mpr ⟨hd,fun _ hr ↦ (mem_filter.mp (hs hr)).2⟩⟩
    · rw [ite_eq_right hd,iff_false_intro (notMem_empty _),iff_false]
      exact fun h ↦ hd ((hf h.1).mp h.2).1
  have tr : triplesAt N i q = ∑ p ∈ V20.survivors N,
      if q ∣ N-p then ((hitsA N i p).choose 2 : ℝ) else 0 := by
    simp only [triplesAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_boole,triple]
    split <;> simp [hitsA]
  rw [pair,tr,← sum_sub_distrib]

  refine sum_congr rfl fun p _ ↦ ?_
  by_cases hd : q ∣ N-p <;> simp [hd,mult]

private theorem collect (hn : threshold ≤ N) : ∑ i ∈ ids, netRow N i = signedPick N := by
  unfold signedPick signedAt
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  unfold netRow
  rw [sum_congr rfl (fun q hq ↦ congrArg (pay N q * ·) (transpose_row hn hi hq))]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [rowPay,sum_mul,sum_filter,ite_mul,zero_mul]

theorem fee_nonneg (N : ℕ) : 0 ≤ newFee N :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ add_nonneg
    (sum_nonneg fun _ _ ↦ abs_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem signed_rows (hn : threshold ≤ N) (he : Even N) :
    0.004190080935 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.0991875 * newFee N ≤ signedPick N := by
  have h := sum_le_sum (s := ids) fun i hi ↦ rowLower hn he hi
  rw [sum_sub_distrib,← sum_mul,← mul_sum] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at ht
  have hc : (0.004190080935 : ℝ) ≤ ∑ i ∈ ids, (coeff i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans_eq (collect hn))

/-! Partition the original label 8..15 refund. For a selected side
prime the residual coefficient is 1 if no selected anchor occurs,
and choose(m-1,2) for m > 0. All other late primes are left intact. -/

def untouched (N : ℕ) :=
  (Ico 8 16).biUnion (J12a.band N) \ ids.biUnion (panel N)

def unusedPay (N p : ℕ) :=
  ∑ q ∈ untouched N with q ∣ N-p, pay N q

theorem partition (hn : threshold ≤ N) (p : ℕ) :
    (∑ i ∈ ids, rowPay N p i) + unusedPay N p = A79N04.latePay N p := by
  have h : ids.biUnion (panel N) ⊆ (Ico 8 16).biUnion (J12a.band N) := by
    intro q hq
    obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hq
    exact mem_biUnion.mpr ⟨tag i,mem_Ico.mpr ⟨(idx hi).1,small hi⟩,subQ hn hi hq⟩
  have hd : (↑(Ico 8 16 : Finset ℕ) : Set ℕ).PairwiseDisjoint (J12a.band N) :=
    fun _ _ _ _ h ↦ Article169.BQ13.bands_disjoint h
  unfold rowPay unusedPay untouched A79N04.latePay
  simp only [sum_filter]
  rw [← sum_biUnion (panels_disjoint hn),← sum_biUnion hd,add_comm,sum_sdiff h]

open A79N04.Estimate (unused)

def reserveAt (N p : ℕ) : ℝ := if countAt N p 0 = 0 then 0 else
  (∑ i ∈ ids, rowPay N p i * unused (hitsA N i p)) +
  unusedPay N p + 0.178 * ((countAt N p 0 - 1).choose 3 : ℝ)

def reserve (N : ℕ) := ∑ p ∈ V20.survivors N, reserveAt N p

theorem reserve_nonneg (N : ℕ) : 0 ≤ reserve N := by
  refine sum_nonneg fun p _ ↦ ?_
  have h (i : ℕ) : 0 ≤ rowPay N p i := sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _
  have hu : 0 ≤ unusedPay N p := sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _
  unfold reserveAt
  split
  · exact le_rfl
  refine add_nonneg (add_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (h i) ?_) hu) (by positivity)
  unfold unused
  split <;> positivity

theorem row_exact (hn : threshold ≤ N) (p : ℕ) :
    signedAt N p + reserveAt N p = A79N04.refundAt N p := by
  unfold reserveAt A79N04.refundAt signedAt
  by_cases h : countAt N p 0 = 0
  · rw [ite_eq_left h,ite_eq_left h,add_zero]
    exact sum_eq_zero fun i _ ↦ by
      have he : hitsA N i p = 0 := Nat.eq_zero_of_le_zero (le_trans (card_le_card
        (filter_subset_filter (fun r ↦ r ∣ N-p) (subset hn i))) h.le)
      simp [he,mult]
  rw [ite_eq_right h,ite_eq_right h,← add_assoc,← add_assoc,← sum_add_distrib]
  have he (m : ℕ) : mult m + unused m = 1 := A79N04.Estimate.mult_unused m
  simp only [← mul_add,he,mul_one,partition hn]

theorem reserve_identity (hn : threshold ≤ N) :
    signedPick N + reserve N = A79N04.refund N := by
  rw [signedPick,reserve,A79N04.refund,← sum_add_distrib]
  exact sum_congr rfl fun p _ ↦ row_exact hn p

theorem transfer (hn : threshold ≤ N) :
    signedPick N - A79N04.Estimate.signedPick N = A79N04.reserve N - reserve N := by
  linarith only [reserve_identity hn,A79N04.reserve_identity hn]

/-! Disjoint support for the reordered two- and three-prime tests.
The first three layers are charged together as in Layers79. -/
open A79N16 (first_three fee)
open A78N17 (singleCost plus00)
open private Article169.A77N04.coreFee Article169.A77N04.tailFee Article169.A77N04.tail_nn
  Article169.A77N04.early_pairs Article169.A77N04.innerRows Article169.A77N04.cell
  Article169.A77N04.cell_key Article169.A77N04.cell_sum Article169.A77N04.support
  Article169.A77N04.up Article169.A77N04.levy Article169.A77N04.mixed
  Article169.A77N04.two Article169.A77N04.three from A77N04
open private Article169.R66A14.ids Article169.R66A14.idx from R66A14
open private Article169.BE15.level_lt from Route56.E15
open private Article169.Next75A17.price00 Article169.Next75A17.fee from Next75A17
open private Article169.A77N17.root_lower from A77N17
section Joint
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BG17.fits from Route57.G17
open private Article169.Next75A17.mixed_abs_sum from Next75A17
local notation "labels" => Article169.R66A14.ids

open private Article169.A79N13.pure00 Article169.A79N13.inner Article169.A79N13.levy
  Article169.A79N13.price00 from A79N13
open private Article169.BP12.sub from Route59.P12
open A79N13 (sideErr)

variable {t : Finset ℕ}

private def paired (N i : ℕ) :=
  (zone N i ×ˢ panel N i).image fun x ↦ ({x.1,x.2} : Finset ℕ)
private def mixed (N i : ℕ) :=
  (Article169.BQ14.rows (panel N i) (zone N i)).image Article169.BQ14.pack
private def cell (N i : ℕ) := paired N i ∪ mixed N i

private theorem subPair (hn : threshold ≤ N) (hi : i ∈ ids) :
    zone N i ×ˢ panel N i ⊆ pairs N (tag i) := by
  have h := idx hi
  rw [Article169.BQ11.product_eq N (by omega)]
  exact fun x hx ↦ mem_product.mpr ⟨subset hn i (mem_product.mp hx).1,
    subQ hn hi (mem_product.mp hx).2⟩

private theorem subBag (hn : threshold ≤ N) (hi : i ∈ ids) :
    paired N i ⊆ bag N (tag i) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨x,subPair hn hi hx,rfl⟩

private theorem two (hn : threshold ≤ N) (hi : i ∈ ids) (h : t ∈ paired N i) : t.card = 2 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (subBag hn hi h)
  exact card_eq_two.mpr ⟨_,_,(mem_filter.mp hx).2,rfl⟩

private theorem three (hn : threshold ≤ N) (hi : i ∈ ids) (h : t ∈ mixed N i) : t.card = 3 := by
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hq,hu⟩ := mem_product.mp hx
  have h := idx hi
  have hn : q ∉ u := fun he ↦ disjoint_left.mp
    (Article169.BQ13.bands_disjoint (by omega : tag i ≠ 0))
      (subQ hn hi hq) (subset hn i ((mem_powersetCard.mp hu).1 he))
  change (insert q u).card = 3
  rw [card_insert_of_notMem hn,(mem_powersetCard.mp hu).2]

private theorem cell_key (hn : threshold ≤ N) (h : t ∈ cell N i) :
    (∃ q ∈ t, q ∈ panel N i) ∧ ∀ p ∈ t, Tables.level N p = 0 ∨ p ∈ panel N i := by
  rcases mem_union.mp h with h|h
  · obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    refine ⟨⟨q,mem_insert_of_mem (mem_singleton_self _),hq⟩,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Or.inl (mem_filter.mp (subset hn i hp)).2
    · exact Or.inr ((mem_singleton.mp hr).symm ▸ hq)
  · obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    refine ⟨⟨q,mem_insert_self _ _,hq⟩,?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Or.inr hq
    exact Or.inl (mem_filter.mp (subset hn i ((mem_powersetCard.mp hu).1 hr))).2

private theorem cell_sum (hn : threshold ≤ N) (hi : i ∈ ids) :
    rowErr N i ≤ ∑ t ∈ cell N i, Article169.A77N04.levy N t := by
  have hl := idx hi
  have hd : Disjoint (paired N i) (mixed N i) := disjoint_left.mpr fun _ ha hb ↦ by
    have := two hn hi ha
    have := three hn hi hb
    omega
  have hd' : Disjoint (panel N i) (zone N i) :=
    Disjoint.mono (subQ hn hi) (subset hn i) (Article169.BQ13.bands_disjoint (by omega))
  rw [cell,sum_union hd,rowErr,sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine le_of_eq (Eq.trans (b := ∑ t ∈ paired N i, BG08.loss N (BE07.radius N) t) ?_ ?_)
    · rw [paired,sum_image (fun _ hx _ hy h ↦
        Article169.BQ11.orientation (by omega : 1 ≤ tag i) (subPair hn hi hx) (subPair hn hi hy) h),
        sum_product,sum_comm]
      rfl
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [Article169.A77N04.levy,show Article169.A77N04.up t = false by
        simp [Article169.A77N04.up,two hn hi ht]]
      rfl
  · refine le_of_eq (Eq.trans (b := ∑ t ∈ mixed N i, BG17.err N t) ?_ ?_)
    · rw [mixed,sum_image (Article169.BQ14.unique hd'),Article169.BQ14.rows,sum_product]
      rfl
    · refine sum_congr rfl fun t ht ↦ ?_
      rw [Article169.A77N04.levy,show Article169.A77N04.up t = true by
        simp [Article169.A77N04.up,three hn hi ht]]
      rfl

private theorem support (hn : threshold ≤ N) (hi : i ∈ ids) (ht : t ∈ cell N i) :
    0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
    (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hi' := small hi
  rcases mem_union.mp ht with h|h
  · exact ⟨by rw [two hn hi h]; decide,⟨[0,tag i],BM06.eligible hn hi' (subBag hn hi h)⟩, BM15.support hn hi' (subBag hn hi h)⟩
  refine ⟨by rw [three hn hi h]; decide,?_,?_⟩
  · obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    refine Article169.R66A14.valid hn fun a ha ↦ ?_
    change a ∈ insert q u at ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨(mem_filter.mp (subQ hn hi hq)).1,((mem_filter.mp (subQ hn hi hq)).2.trans_lt hi')⟩
    have h := mem_filter.mp (subset hn i ((mem_powersetCard.mp hu).1 ha))
    exact ⟨h.1,h.2.trans_lt (by decide)⟩
  · obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hu',hc⟩ := mem_powersetCard.mp hu
    change u.card = 2 at hc
    obtain ⟨p,r,hpr,rfl⟩ := card_eq_two.mp hc
    exact (triple_level hn hi hq (hu' (mem_insert_self _ _))
      (hu' (mem_insert_of_mem (mem_singleton_self _))) hpr).1

theorem joint (hn : threshold ≤ N) (he : Even N) :
    singleCost N + (Article169.A79N13.pure00 N + sideErr N + Next75A17.tripleErr N + Article169.A77N04.tailFee N + newFee N) ≤ 1.00000000000001 * (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3) := by
  let old := Article169.A77N04.innerRows N ∪ (labels).biUnion (Article169.A77N04.cell N)
  let U := old ∪ ids.biUnion (cell N)
  have dp : (↑ids : Set ℕ).PairwiseDisjoint (cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j hj ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hmem⟩ := (cell_key hn ha).1
    have hlev := (mem_filter.mp (subQ hn hi hmem)).2
    have hi' := idx hi
    rcases (cell_key hn hb).2 q hq with h|h
    · omega
    exact Finset.pairwiseDisjoint_iff.mp (panels_disjoint hn) hi hj
      ⟨q,mem_inter.mpr ⟨hmem,h⟩⟩
  have dd : Disjoint old (ids.biUnion (cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hmem⟩ := (cell_key hn ht).1
    have hlev := (mem_filter.mp (subQ hn hi hmem)).2
    have hi' := idx hi
    rcases mem_union.mp ha with h|h
    · have hsub : t ⊆ early N := by
        rcases mem_union.mp h with h|h <;> exact (mem_powersetCard.mp h).1
      have ht' := (mem_filter.mp (hsub hq)).2
      omega
    obtain ⟨j,hj,ha⟩ := mem_biUnion.mp h
    have h := (Article169.A77N04.cell_key ha).2 q hq
    have hj' := Article169.R66A14.idx hj
    omega
  have hd : Disjoint (Article169.A77N04.innerRows N) ((labels).biUnion (Article169.A77N04.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
    have hsub : t ⊆ early N := by
      rcases mem_union.mp ha with h|h <;> exact (mem_powersetCard.mp h).1
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp (hsub hq)).2)
  have hp : (↑labels : Set ℕ).PairwiseDisjoint (Article169.A77N04.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ha).1
    have h := (Article169.A77N04.cell_key hb).2 q hq
    have hi' := Article169.R66A14.idx hi
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
      exact support hn hi hit
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    exact Article169.A77N04.support hn hi hit
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let flag (t : Finset ℕ) := if t.card = 1 then true else if t ∈ (BP12.middle N).powersetCard 2 then true else Article169.A77N04.up t
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with ha|ha
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
      rcases mem_union.mp hit with h|h
      · rw [two hn hi h]; decide
      · rw [three hn hi h]; decide
    rcases mem_union.mp ha with ha|ha
    · rcases mem_union.mp ha with h|h
      · rw [(mem_powersetCard.mp h).2]; decide
      · rw [(mem_powersetCard.mp h).2]; decide
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have jointInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      rw [BE07.radius,show modulus {q} = q by simp [modulus]]
      exact BD19.admissible hn _ hq
    exact info t h
  have sz (t : Finset ℕ) (ht : t ∈ A ∪ U) : 0 < t.card ∧ t.card ≤ 3 := by
    refine ⟨(jointInfo t ht).1,?_⟩
    rcases mem_union.mp ht with ha|ha
    · obtain ⟨q,_,rfl⟩ := mem_image.mp ha
      simp
    rcases mem_union.mp ha with h|h
    case inr =>
      obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
      rcases mem_union.mp hit with h|h
      · rw [two hn hi h]; decide
      · rw [three hn hi h]
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with ht|ht
      · rw [(mem_powersetCard.mp ht).2]; decide
      · rw [(mem_powersetCard.mp ht).2]
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]
  have h := first_three (s := A ∪ U) (D := BE07.radius N) hn he
    (fun t ht ↦ (jointInfo t ht).2.1) sz (fun t ht ↦ (jointInfo t ht).2.2) flag
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, Article169.A79N13.levy N t) ≤
      1.00000000000001 * (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3) := by
    refine le_trans ?_ h
    · refine add_le_add (sum_le_sum fun q _ ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
      · rw [show flag {q} = true by simp [flag],BE07.radius,show modulus {q} = q by simp [modulus]]
        exact le_rfl
      · simp only [flag,ite_eq_right (nd t ht),Article169.A79N13.levy]
        split <;> exact le_rfl
  clear h
  have h := hb'
  have h23 : Disjoint (duo N) ((early N).powersetCard 3) :=
    disjoint_left.mpr fun t h₂ h₃ ↦ by
      have := (mem_powersetCard.mp h₂).2
      have := (mem_powersetCard.mp h₃).2
      omega
  unfold U old at h
  rw [sum_union dd,sum_biUnion dp,sum_union hd,sum_biUnion hp,Article169.A77N04.innerRows,sum_union h23] at h
  refine le_trans (add_le_add le_rfl (add_le_add (add_le_add (add_le_add (Article169.A79N13.inner N) ?_) ?_) ?_)) h
  · refine sum_le_sum fun t ht ↦ ?_
    have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
      have := (mem_powersetCard.mp ht).2
      have := (mem_powersetCard.mp h2).2
      omega
    rw [Article169.A79N13.levy,ite_eq_right hn2,Article169.A77N04.levy,
      show Article169.A77N04.up t = true by simp [Article169.A77N04.up,(mem_powersetCard.mp ht).2]]
    exact le_rfl
  · refine sum_le_sum fun i hi ↦ ?_
    refine le_trans (le_of_eq (Article169.A77N04.cell_sum N hi).symm) (sum_le_sum fun t ht ↦ ?_)
    have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
      obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
      have hearly := (Article169.BP12.sub N) ((mem_powersetCard.mp h2).1 hq)
      exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp hearly).2)
    rw [Article169.A79N13.levy,ite_eq_right hn2]
  refine sum_le_sum fun i hi ↦ ?_
  refine le_trans (cell_sum hn hi) (sum_le_sum fun t ht ↦ ?_)
  have hn2 : t ∉ (BP12.middle N).powersetCard 2 := fun h2 ↦ by
    obtain ⟨q,hq,hmem⟩ := (cell_key hn ht).1
    have hlev := (mem_filter.mp (subQ hn hi hmem)).2
    have hearly := (Article169.BP12.sub N) ((mem_powersetCard.mp h2).1 hq)
    have h1 := idx hi
    have h2 := (mem_filter.mp hearly).2
    omega
  rw [Article169.A79N13.levy,ite_eq_right hn2]
end Joint

section Balance
open private Article169.A79N13.pure00 Article169.A79N13.price00 from A79N13
open Base57 Anchor57
open A78N17 (plus00 singleCost netCost)
theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.9895516938844378766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * newFee N -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤ Exact78.total N + signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    joint hn he,signed_rows hn he,A77N04.gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

end Balance

/-! Restore the window estimate without reusing the old residual. -/
open Window78 (credit shortCredit)
open Window79 (pairGain offGain)
open private Article169.A77N16.exact0 from A77N16
open A79N16 (raw_split orient lower_error settle fee_nn)
def extra (N : ℕ) :=
  A79N13.returned N + A79N13.anchorErr N + A79N13.gain N +
    (500/89) * (reserve N + 0.0788125 * newFee N)

theorem extra_nn (N : ℕ) : 0 ≤ extra N := by
  unfold extra
  linarith only [A79N13.returned_nonneg N,A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,
    reserve_nonneg N,fee_nonneg N]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9563656475748689906 * H N + 0.98955169388344832489 * (H N / Real.log N) +
      0.356 * A78N17.plus00 N + 0.178 * extra N -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold extra A79N13.gain
  rcases max_choice ((500/89) * (0.045 * (Next75A17.tripleErr N - A79N13.anchorErr N)))
    (0.02608133544911825 * H N - A79N13.shift N) with h|h <;> rw [h] <;> unfold A79N13.returned
  · linarith only [net_lower hn he,reserve_identity hn,A79N13.original_fine hn he,hh]
  unfold A79N13.shift
  linarith only [net_lower hn he,reserve_identity hn,A79N13.upper_fine hn he,hp,hh]

private theorem combined_raw (hn : threshold ≤ N) (he : Even N) :
    5.45182092784753946 * H N + 6.18922932599598195 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - Window78.cost N + credit N + extra N - (OffDiagonal.count N:ℝ) +
      pairGain N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Window78.cost credit shortCredit A78N16.saved
  rw [pairGain,add_max]
  apply max_lt
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,settle N,A79N16.pair_price hn he,hp,hh]
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,settle N,A79N08.pair_price hn he,hp,hh,fee_nn N 2]

/-- Select one residual after deducting the explicit increase from the old bound. -/
def bestExtra (N : ℕ) := max (extra N)
    (Window79.extra N - 0.00154344795505617 * H N - 0.00154344795505463 * (H N / Real.log N))

theorem bestExtra_nn (N : ℕ) : 0 ≤ bestExtra N :=
  (extra_nn N).trans (le_max_left _ _)

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.45182092784753946 * H N + 6.18922932599598195 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - Window78.cost N + credit N + bestExtra N - (OffDiagonal.count N:ℝ) +
      pairGain N < (Article169.D b170 N:ℝ) := by
  unfold bestExtra
  rcases max_choice (extra N)
    (Window79.extra N - 0.00154344795505617 * H N - 0.00154344795505463 * (H N / Real.log N)) with h|h <;> rw [h]
  · exact combined_raw hn he
  linarith only [Window79.combined hn he]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.19838251916217016 * H N + 6.18922932599598195 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - Window78.cost N + credit N + bestExtra N + pairGain N +
      offGain N < (Article169.D b170 N:ℝ) := by
  rw [offGain,add_max]
  apply max_lt
  · linarith only [combined hn he,A79N19.optimized hn he,P13.hpos (above hn)]
  · linarith only [combined hn he,A79N19.finite hn he,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.19845056056675016 * H N + 6.18985832599598195 * (H N / Real.log N) -
      Window78.cost N + credit N + bestExtra N + orient N + A79N08.returned N + A79N08.choice N +
      A78N19.improvement N < (Article169.D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A79N19.additive]
    with N hn hb ho he
  have h := combined hn he
  unfold pairGain at h
  linarith only [h,le_max_right (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + A79N08.returned N + A79N08.choice N -
    1.812721 * totalErr N),ho he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : Window78.cost N + 4.00000000000005 * totalErr N ≤
      0.19837907990417016 * H N + 6.18922932599598195 * (H N / Real.log N) +
        credit N + bestExtra N + pairGain N + offGain N) :
    (3439258:ℝ)/10^12 * H N < (Article169.D b170 N:ℝ) := by
  linarith only [effective hn he,h]

open private Article169.Next75A18.limits from Next75A18

/-- The ordinary lower sieve for the anchor-side pair has no positive
factor beyond this cutoff. In particular all of labels 13,14,15 are
on the zero branch of the lower Buchstab function. -/
theorem tail_factor (hn : threshold ≤ N) (hi : i ∈ Ico 12 16)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N i)
    (ht : 13 ≤ i ∨ 0.499899 - 3 * ordinary ≤ V04.size N q) :
    Kernel53.factor false N ordinary (BE07.radius N {p,q}) =
      -(25000 * Mertens52.eps) := by
  obtain ⟨hi0,hi1⟩ := mem_Ico.mp hi
  obtain ⟨hp0,hp1⟩ := BM19.band_size hp
  obtain ⟨hq0,hq1⟩ := Article169.Next75A18.limits hn hi1 hq
  have tab : ∀ j ∈ Ico 12 16, Tables.edges.getD (j+1) 0 ≤ 0.2945 ∧
      (13 ≤ j → 0.24125 ≤ Tables.edges.getD j 0) := by decide +kernel
  have hu := (Rat.cast_le (K:=ℝ)).mpr (tab i hi).1
  push_cast at hu
  have hqMax : V04.size N q < 0.2945 := hq1.trans_le hu
  have hqMin : 0.499899 - 3 * ordinary ≤ V04.size N q := by
    rcases ht with h|h
    · have hl := (Rat.cast_le (K:=ℝ)).mpr ((tab i hi).2 h)
      push_cast at hl
      have hq' : 0.24125 ≤ V04.size N q := hl.trans hq0
      unfold ordinary
      linarith only [hq']
    exact h
  have hne : p ≠ q := fun e ↦ disjoint_left.mp
    (Article169.BQ13.bands_disjoint (by omega : 0 ≠ i)) hp (e ▸ hq)
  have hN : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,
      prod_pair hne,Nat.cast_mul]
  let s := (0.499899 - (V04.size N p + V04.size N q))*11.49
  have hs : 1 ≤ s := by unfold s; linarith only [hp1,hqMax]
  have hs' : s ≤ 2 := by
    unfold ordinary at hp0 hqMin
    unfold s
    linarith only [hp0,hqMin]
  have hd := (Article169.R66A14.level hn hm rfl hs).2
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hd]
  change buchstabf cBuchstab s - 25000 * Mertens52.eps = _
  rw [buchstabf_le_two cBuchstab hs',zero_sub]

#print axioms tail_factor
#print axioms fee_nonneg
#print axioms signed_rows
#print axioms partition
#print axioms reserve_nonneg
#print axioms row_exact
#print axioms reserve_identity
#print axioms transfer
#print axioms joint
#print axioms net_lower
#print axioms extra_nn
#print axioms balance
#print axioms bestExtra_nn
#print axioms combined
#print axioms effective
#print axioms eventual
#print axioms point
end Article169.A80N04
