import Close79

/-!
Side pairs on the 59 panels of R66A10.  The argument of the sieve
function at a corner depends only on the sum of the indices.  The same
kernel bounds both the original charge and the clipped charge. The
discount on the latter is integrated with lower first moments.
We compare the two certificates independently on 11, 12 and 22; the
222 payment is then made once. This recovers at least the previous
global choice, even after the positive shift in the row account.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
open scoped Classical
namespace Article169.A80N13
open Finset Real Sift Charge55 BQ16 Duo55 GoldbachBelowTwo.Sieve
open private Article169.BE15.J Article169.BE15.panel from Route56.E15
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

section Kernel
private def row (j : ℕ) : ℕ × ℕ × ℕ :=
  ([(2000000000, 0, 0),
    (2003474510, 17357479, 3012820),
    (2009219510, 63269527, 21129499),
    (2014964510, 120194859, 55447983),
    (2020709510, 176797974, 105784277),
    (2026454510, 233082501, 171956983),
    (2032199510, 289052005, 253787253),
    (2037944510, 344709993, 351098744),
    (2043689510, 400059914, 463717573),
    (2049434510, 455105160, 591472273),
    (2055179510, 509849065, 734193751),
    (2060924510, 564294912, 891715245),
    (2066669510, 618445928, 1063872286),
    (2072414510, 672305290, 1250502656),
    (2078159510, 725876121, 1451446347),
    (2083904510, 779161498, 1666545528),
    (2089649510, 832164447, 1895644504),
    (2095394510, 884887944, 2138589679),
    (2101139510, 937334922, 2395229521),
    (2106884510, 989508266, 2665414528),
    (2112629510, 1041410816, 2948997193),
    (2118374510, 1093045369, 3245831969),
    (2124119510, 1144414679, 3555775239),
    (2129864510, 1195521456, 3878685280),
    (2135609510, 1246368370, 4214422235),
    (2141354510, 1296958051, 4562848080),
    (2147099510, 1347293087, 4923826594),
    (2152844510, 1397376031, 5297223330),
    (2158589510, 1447209394, 5682905585),
    (2164334510, 1496795651, 6080742373),
    (2170079510, 1546137242, 6490604395),
    (2175824510, 1595236568, 6912364013),
    (2181569510, 1644095997, 7345895223),
    (2187314510, 1692717862, 7791073629),
    (2193059510, 1741104462, 8247776417),
    (2198804510, 1789258062, 8715882330),
    (2204549510, 1837180897, 9195271642),
    (2210294510, 1884875166, 9685826135),
    (2216039510, 1932343041, 10187429075),
    (2221784510, 1979586659, 10699965188),
    (2227529510, 2026608131, 11223320639),
    (2233274510, 2073409535, 11757383007),
    (2239019510, 2119992922, 12302041265),
    (2244764510, 2166360314, 12857185757),
    (2250509510, 2212513704, 13422708178),
    (2256254510, 2258455059, 13998501553),
    (2261999510, 2304186318, 14584460215),
    (2267744510, 2349709393, 15180479788),
    (2273489510, 2395026173, 15786457164),
    (2279234510, 2440138517, 16402290486),
    (2284979510, 2485048263, 17027879129),
    (2290724510, 2529757222, 17663123681),
    (2296469510, 2574267180, 18307925924),
    (2302214510, 2618579903, 18962188817),
    (2307959510, 2662697130, 19625816479),
    (2313704510, 2706620579, 20298714170),
    (2319449510, 2750351944, 20980788276),
    (2325194510, 2793892898, 21671946291),
    (2330939510, 2837245093, 22372096802) ] : List (ℕ × ℕ × ℕ)).getD j (0,0,0)
private def point (j : ℕ) : ℚ := (row j).1 / (10^9 : ℚ)
private def height (j : ℕ) : ℚ := (row j).2.1 / (10^10 : ℚ)
private def area (j : ℕ) : ℚ := (row j).2.2 / (10^12 : ℚ)

private def poly (x : ℚ) := ∑ k ∈ range 10, x^k / (k.factorial : ℚ)
private theorem panels_valid : ∀ j ∈ range 58,
    2 ≤ point j ∧ point j ≤ point (j+1) ∧ 0 ≤ height (j+1) ∧
    height (j+1)*((point j + point (j+1))/2-1) ≤ (point j + point (j+1))/2 ∧
    (point j + point (j+1))/2 - 1 ≤ poly (height (j+1)) ∧
    area j + (point (j+1)-point j)*(height (j+1)/((point j+point (j+1))/2)) ≤ area (j+1) := by
  decide +kernel

private theorem integral_cap (j : ℕ) (hj : j ≤ 58) : Article169.BE15.J (point j) ≤ (area j : ℝ) := by
  induction j with
  | zero =>
    rw [show point 0 = 2 by decide +kernel, show area 0 = 0 by decide +kernel]
    simp [Article169.BE15.J]
  | succ j ih =>
    obtain ⟨ha,hb,hy,hz,hl,hp⟩ := panels_valid j (mem_range.mpr hj)
    have ha' : (2:ℝ) ≤ point j := by exact_mod_cast ha
    have hb' := (Rat.cast_le (K := ℝ)).mpr hb
    have hy' : (0:ℝ) ≤ height (j+1) := by exact_mod_cast hy
    have hz' := (Rat.cast_le (K := ℝ)).mpr hz
    have hl' := (Rat.cast_le (K := ℝ)).mpr hl
    have hp' := (Rat.cast_le (K := ℝ)).mpr hp
    unfold poly at hl'
    push_cast at hl' hp' hz'
    have ht := (log_le_iff_le_exp (by linarith only [ha',hb'] :
      (0:ℝ) < ((point j : ℝ) + point (j+1))/2-1)).mpr
        (hl'.trans (sum_le_exp_of_nonneg hy' 10))
    exact (Article169.BE15.panel ha' hb' ht hz').trans
      ((add_le_add (ih (by omega)) le_rfl).trans hp')

private def A (k : ℕ) : ℚ :=
  (([10933365336,10944754686,10956279960,10967942846,10979745058,10991688332,11003774431,
    11016005139,11028382269,11040907655,11053583162,11066410677,11079392115,11092529420,
    11105824562,11119279540,11132896379,11146677136,11160623897,11174738778,11189023924,
    11203481512,11218113753,11232922885,11247911184,11263080956,11278434541,11293974315,
    11309702688,11325622105,11341735049,11358044038,11374551628,11391260414,11408173029,
    11425292146,11442620477,11460160778,11477915842,11495888509,11514081659,11532498218,
    11551141156,11570013487,11589118274,11608458626,11628037700,11647858703,11667924890,
    11688239569,11708806098,11729627889,11750708406,11772051171,11793659759,11815537802,
    11837688991,11860117076,11882810601,11905627146,11928531480,11951524112,11974605553,
    11997776319,12021036930,12044387908,12067829782,12091363083,12114988347,12138706115,
    12162516931,12186421342,12210419904,12234513171,12258701707,12282986078,12307366854,
    12331844610,12356419926,12381093387,12405865582,12430737104,12455708553,12480780531,
    12505953647,12531228514,12556605750,12582085979,12607669828,12633357932,12659150928,
    12685049460,12711054179,12737165736,12763384794,12789712016,12816148075,12842693644,
    12869349408,12896116053,12922994273,12949984766,12977088238,13004305400,13031636968,
    13059083665,13086646221,13114325370,13142121853,13170036419,13198069822,13226222821,
    13254496185,13282890685,13311407104,13340046227,13368808848,13397695768,13426707795 ] : List ℕ).getD (k-72) 0 : ℚ) / 10^10
private def arg (k : ℕ) : ℚ := (0.325899 - (k:ℚ) * 0.0005)*11.49
private def B (k : ℕ) := (A (k+1) - A k)*2000
private def D2 (k : ℕ) := (B (k+1) - B k)*2000
private theorem table : ∀ k ∈ Icc 72 190, 2 ≤ arg k ∧ arg k ≤ 5 ∧
    0 ≤ area (130-k) ∧ (3 < arg k → point (130-k) = arg k - 1) ∧
    3.5621452 / arg k * (1 + area (130-k)) + 1/10^12 ≤ A k ∧
    0 ≤ A k ∧ (k ≤ 188 → 0 ≤ B k ∧ 0 ≤ D2 k) := by decide +kernel

private theorem corner (hk : 72 ≤ k) (hk' : k ≤ 190) :
    buchstabF cBuchstab (arg k) + 1/10^12 ≤ (A k:ℝ) := by
  obtain ⟨ha,hb,hn,he,hu,_⟩ := table k (mem_Icc.mpr ⟨hk,hk'⟩)
  have ha' : (2:ℝ) ≤ arg k := by exact_mod_cast ha
  have hp : (0:ℝ) < arg k := by linarith only [ha']
  have hy : (0:ℝ) ≤ area (130-k) := by exact_mod_cast hn
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  push_cast at hu'
  refine le_trans (add_le_add ?_ le_rfl) hu'
  by_cases h : arg k ≤ 3
  · rw [buchstabF_on_zero_three _ hp (by exact_mod_cast h)]
    exact (div_le_div_of_nonneg_right BP15.constant_upper hp.le).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hy))
  have h3 := lt_of_not_ge h
  have hJ := integral_cap (130-k) (by omega)
  rw [he h3, Rat.cast_sub, Rat.cast_one] at hJ
  rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast h3.le) (by exact_mod_cast hb)]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
    (div_nonneg cBuchstab_pos.le hp.le)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right BP15.constant_upper hp.le)
        (by positivity))

private def plane (k : ℕ) (x y : ℝ) :=
  (A k:ℝ) + (B k:ℝ)*x + ((B k:ℝ) + (D2 k:ℝ)*x)*y

private theorem coeffs (hk : 72 ≤ k) (hk' : k ≤ 188) :
    0 ≤ (A k:ℝ) ∧ 0 ≤ (B k:ℝ) ∧ 0 ≤ (D2 k:ℝ) := by
  obtain ⟨_,_,_,_,_,a,h⟩ := table k (mem_Icc.mpr ⟨hk,by omega⟩)
  obtain ⟨b,d⟩ := h hk'
  exact ⟨Rat.cast_nonneg.mpr a,Rat.cast_nonneg.mpr b,Rat.cast_nonneg.mpr d⟩

private theorem interpolate (hk : 72 ≤ k) (hk' : k ≤ 188) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 0.0005) (hy : 0 ≤ y) (hy' : y ≤ 0.0005) :
    buchstabF cBuchstab ((arg k:ℝ) - 11.49*x - 11.49*y) + 1/10^12 ≤ plane k x y := by
  obtain ⟨_,b,d⟩ := coeffs hk hk'
  have step (l : ℕ) : (arg (l+1):ℝ) = (arg l:ℝ) - 11.49*0.0005 := by
    unfold arg
    push_cast
    ring
  have inc (l : ℕ) : (A (l+1):ℝ) = (A l:ℝ) + (B l:ℝ)*0.0005 := by
    unfold B
    push_cast
    ring
  have slope : (B (k+1):ℝ) = (B k:ℝ) + (D2 k:ℝ)*0.0005 := by
    unfold D2
    push_cast
    ring
  have h₀ := corner hk (by omega)
  have h₁ := corner (k:=k+1) (by omega) (by omega)
  have h₂ := corner (k:=k+1+1) (by omega) (by omega)
  have hr : (2:ℝ) ≤ arg (k+1+1) := by
    exact_mod_cast (table (k+1+1) (mem_Icc.mpr ⟨by omega,by omega⟩)).1
  rw [step,inc] at h₁
  rw [step,step,inc,inc,slope] at h₂
  rw [step,step] at hr
  have a := Article169.A78N13.Grid.segment b hx hx' (by linarith only [hr]) h₀ h₁
  have z := Article169.A78N13.Grid.segment (m:=(B k:ℝ)+(D2 k:ℝ)*0.0005)
    (by positivity) hx hx' hr h₁ h₂
  unfold plane
  refine Article169.A78N13.Grid.segment (m:=(B k:ℝ)+(D2 k:ℝ)*x)
    (by positivity) hy hy' (by linarith only [hx',hr]) a ?_
  rw [sub_right_comm]
  linarith only [z]

end Kernel

private def base (i j : ℕ) : ℚ :=
  0.055 + (if Article169.R70A16.bandId i = 1 ∧ Article169.R70A16.bandId j = 1 then 0.0095 else 0) -
    (if Article169.R70A16.bandId i = 2 ∧ Article169.R70A16.bandId j = 2 then 0.0145 else 0)
private def initial (i j : ℕ) := max (base i j) (0.2945 - Article169.R66A10.edge i - Article169.R66A10.edge j)
private def rate (i j : ℕ) := min 1 ((initial i j - base i j)*1000)
private def mass (i : ℕ) : ℚ := Article169.R66A10.width i - 2/10^11
private def low (i : ℕ) : ℚ := Article169.R66A10.spanQ i - 1/10^11 -
  Article169.R66A10.edge i * Article169.R66A10.width i
private def budget (i j : ℕ) : ℚ :=
  (A (i+j) * Article169.R66A10.width i + B (i+j) * Article169.R66A10.limit i) * Article169.R66A10.width j +
  (B (i+j) * Article169.R66A10.width i + D2 (i+j) * Article169.R66A10.limit i) * Article169.R66A10.limit j
private def moment (i j : ℕ) := low i * mass j + mass i * low j
private def bill (b : Bool) (i j : ℕ) := if b then
    initial i j * budget i j - rate i j * A (i+j) * moment i j else budget i j
private def total (b : Bool) (u v : ℕ) :=
  ∑ j ∈ Article169.R70A16.cells v, ∑ i ∈ Article169.R70A16.cells u, bill b i j

private theorem numeric11 : 0 ≤ total false 1 1 ∧
    12.902339539813 * total false 1 1 / 2 ≤ 0.122295927803848457 := by decide +kernel

private theorem edges (hi : i ∈ Ico 36 95) :
    Article169.R66A10.edge i = 0.087 + (i:ℚ)*0.0005 ∧ Article169.R66A10.spanQ i = 0.0005 ∧
    0 ≤ mass i ∧ 0 ≤ low i := by
  have h : ∀ k ∈ Ico 36 95, Article169.R66A10.edge k = 0.087 + (k:ℚ)*0.0005 ∧
      Article169.R66A10.spanQ k = 0.0005 ∧ 0 ≤ mass k ∧ 0 ≤ low k := by decide +kernel
  exact h i hi

private theorem cells_info {a : ℕ} (ha : a = 1 ∨ a = 2) (hi : i ∈ Article169.R70A16.cells a) :
    i ∈ Ico 36 95 ∧ Article169.R70A16.bandId i = a := by
  rcases ha with rfl|rfl <;>
    norm_num [Article169.R70A16.cells,Article169.R70A16.beginAt,Article169.R70A16.endAt,
      Article169.R70A16.bandId] at hi ⊢ <;> split_ifs <;> omega

private theorem split_band (hn : threshold ≤ N) {a : ℕ} (ha : a = 1 ∨ a = 2) (f : ℕ → ℝ) :
    (∑ p ∈ J12a.band N a, f p) =
      ∑ i ∈ Article169.R70A16.cells a, ∑ p ∈ Article169.R66A10.tile N i, f p := by
  have eq : J12a.band N a = (Article169.R70A16.cells a).biUnion (Article169.R66A10.tile N) := by
    ext p
    rw [mem_biUnion]
    refine ⟨fun hp ↦ (Article169.R70A16.cover hn (show a < 3 by omega)).2.2 p hp,?_⟩
    rintro ⟨i,hi,hp⟩
    obtain ⟨hr,h⟩ := cells_info ha hi
    rw [← h]
    exact Article169.R70A16.tile_band hn (mem_Ico.mp hr).2 hp
  have apart {i j : ℕ} (hi : i ∈ Article169.R70A16.cells a) (hj : j ∈ Article169.R70A16.cells a)
      (hij : i < j) : Disjoint (Article169.R66A10.tile N i) (Article169.R66A10.tile N j) := by
    have e := edges (cells_info ha hi).1
    have g := edges (cells_info ha hj).1
    have h : Article169.R66A10.edge (i+1) ≤ Article169.R66A10.edge j := by
      have d := e.2.1
      unfold Article169.R66A10.spanQ at d
      have hij' : (i:ℚ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith only [d,e.1,g.1,hij']
    have hh : Cut.z N (Article169.R66A10.edge (i+1)) ≤ Cut.z N (Article169.R66A10.edge j) :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ N from (by have := above hn; omega))) (Rat.cast_le.mpr h))
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    obtain ⟨hl,hpr⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
    exact (mem_sdiff.mp (mem_filter.mp hq).1).2
      (mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hl).trans_le hh),hpr⟩)
  rw [eq,sum_biUnion]
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact apart hi hj h
  exact (apart hj hi h).symm

private theorem lo_moments (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) :
    0 ≤ (mass i:ℝ) ∧ (mass i:ℝ) ≤ Article169.R66A10.zero N i ∧
    0 ≤ (low i:ℝ) ∧ (low i:ℝ) ≤ Article169.R66A10.first N i := by
  have h95 := (mem_Ico.mp hi).2
  obtain ⟨_,_,a,b⟩ := edges hi
  refine ⟨Rat.cast_nonneg.mpr a,?_,Rat.cast_nonneg.mpr b,?_⟩
  · unfold mass
    push_cast
    exact Article169.R66A10.tile_lower hn h95
  obtain ⟨hl,hg,_⟩ := Article169.R66A10.endpoints h95
  have hh : (Article169.R66A10.spanQ i:ℝ) - 1/10^11 ≤
      ∑ p ∈ Article169.R66A10.tile N i, (log p/log N)*Z13.a p := by
    have h := BG03.interval_lower hn hl hg
    simp only [Z13.a,mul_one_div,Article169.R66A10.spanQ,Rat.cast_sub]
    simp_rw [div_right_comm (log _) (log N) _]
    rw [← sum_div,le_div_iff₀ (show 0 < log N by linarith only [K15.huge hn])]
    unfold Article169.R66A10.tile
    linarith only [h,K15.huge hn]
  unfold low Article169.R66A10.first Article169.R66A10.gap
  push_cast
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  exact sub_le_sub hh (mul_le_mul_of_nonneg_left (Article169.R66A10.moments_bound hn h95).2.1
    (by linarith only [hl]))

private theorem gaps (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) (hp : p ∈ Article169.R66A10.tile N i) :
    0 ≤ Article169.R66A10.gap N i p ∧ Article169.R66A10.gap N i p ≤ 0.0005 := by
  have h := Article169.R66A10.gap_bounds hn hp
  rw [(edges hi).2.1] at h
  norm_num at h ⊢
  exact h

private theorem factor (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95)
    (hp : p ∈ Article169.R66A10.tile N i) (hq : q ∈ Article169.R66A10.tile N j) (hne : p ≠ q) :
    Kernel53.factor true N ordinary (BE07.radius N {p,q}) ≤
    plane (i+j) (Article169.R66A10.gap N i p) (Article169.R66A10.gap N j q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (Article169.R66A10.prime hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (Article169.R66A10.prime hq).pos
  obtain ⟨hx,hx'⟩ := gaps hn hi hp
  obtain ⟨hy,hy'⟩ := gaps hn hj hq
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  have h := interpolate (k:=i+j) (by omega) (by omega) hx hx' hy hy'
  have hr : (2:ℝ) ≤ arg (i+j) := by
    exact_mod_cast (table (i+j) (mem_Icc.mpr ⟨by omega,by omega⟩)).1
  let t := (arg (i+j):ℝ) - 11.49 * Article169.R66A10.gap N i p - 11.49 * Article169.R66A10.gap N j q
  have ht : 0 < t := by unfold t; linarith only [hx',hy',hr]
  have hd : (N:ℝ)^(0.499899 - (log p/log N + log q/log N)) ≤ BE07.radius N {p,q} := by
    rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul, rpow_sub h0, rpow_add h0,
      rpow_def_of_pos h0 (log p/log N), rpow_def_of_pos h0 (log q/log N),
      mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne', exp_log hp',exp_log hq']
  refine (Article169.A78N13.Grid.ordinary_le hn hd ht ?_ le_rfl).trans h
  unfold t arg Article169.R66A10.gap ordinary
  rw [(edges hi).1,(edges hj).1]
  push_cast
  exact le_of_eq (by ring)

private def piece (N i j : ℕ) (x : ℕ × ℕ) :=
  plane (i+j) (Article169.R66A10.gap N i x.1) (Article169.R66A10.gap N j x.2) * Z13.a x.1 * Z13.a x.2

private theorem price_le (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95)
    (hp : p ∈ Article169.R66A10.tile N i) (hq : q ∈ Article169.R66A10.tile N j) :
    Article169.A78N13.point N p q ≤ BE11.base N * piece N i j (p,q) := by
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  have hx := Article169.A76N18.base_nn N he
  have hp0 := Article169.R66A10.tile_nonneg hp
  have hq0 := Article169.R66A10.tile_nonneg hq
  unfold Article169.A78N13.point
  split
  · obtain ⟨a,b,d⟩ := coeffs (k:=i+j) (by omega) (by omega)
    have h1 := (gaps hn hi hp).1
    have h2 := (gaps hn hj hq).1
    simp only [piece,plane]
    positivity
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
    · simp only [piece]
      ring

private theorem rectangle (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95) :
    (∑ q ∈ Article169.R66A10.tile N j, ∑ p ∈ Article169.R66A10.tile N i, piece N i j (p,q)) ≤ (budget i j:ℝ) := by
  have he :
      (∑ q ∈ Article169.R66A10.tile N j, ∑ p ∈ Article169.R66A10.tile N i, piece N i j (p,q)) =
      (((A (i+j):ℝ)*Article169.R66A10.zero N i + (B (i+j):ℝ)*Article169.R66A10.first N i)*Article169.R66A10.zero N j +
        ((B (i+j):ℝ)*Article169.R66A10.zero N i + (D2 (i+j):ℝ)*Article169.R66A10.first N i)*Article169.R66A10.first N j) := by
    unfold Article169.R66A10.zero Article169.R66A10.first
    rw [mul_sum (s := Article169.R66A10.tile N j),mul_sum (s := Article169.R66A10.tile N j),← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [mul_sum,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    simp only [piece,plane]
    ring
  rw [he]
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  obtain ⟨ha,hb,hd⟩ := coeffs (k:=i+j) (by omega) (by omega)
  have hc := hb
  obtain ⟨hi0,hiu,hi1,hiv⟩ := Article169.R66A10.moments_bound hn (mem_Ico.mp hi).2
  obtain ⟨hj0,hju,hj1,hjv⟩ := Article169.R66A10.moments_bound hn (mem_Ico.mp hj).2
  unfold budget
  push_cast
  exact (add_le_add
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu ha)
      (mul_le_mul_of_nonneg_left hiv hb)) hju hj0
        (add_nonneg (mul_nonneg ha (hi0.trans hiu)) (mul_nonneg hb (hi1.trans hiv))))
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu hc)
      (mul_le_mul_of_nonneg_left hiv hd)) hjv hj1
        (add_nonneg (mul_nonneg hc (hi0.trans hiu)) (mul_nonneg hd (hi1.trans hiv)))))

private theorem base_eq (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95)
    (hp : p ∈ Article169.R66A10.tile N i) (hq : q ∈ Article169.R66A10.tile N j) :
    Article169.A79N13.basePrice N {p,q} = (base i j:ℝ) := by
  have e (k : ℕ) : ({p,q} : Finset ℕ) ⊆ J12a.band N k ↔ Article169.R70A16.bandId i = k ∧ Article169.R70A16.bandId j = k := by
    have a := Article169.R70A16.tile_band hn (mem_Ico.mp hi).2 hp
    have b := Article169.R70A16.tile_band hn (mem_Ico.mp hj).2 hq
    constructor
    · intro h
      exact ⟨(mem_filter.mp a).2.symm.trans (mem_filter.mp (h (mem_insert_self _ _))).2,
        (mem_filter.mp b).2.symm.trans (mem_filter.mp (h (mem_insert_of_mem (mem_singleton_self _)))).2⟩
    rintro ⟨ha,hb⟩ r hr
    rcases mem_insert.mp hr with h|h
    · rw [h,← ha]; exact a
    rw [mem_singleton.mp h,← hb]; exact b
  simp only [Article169.A79N13.basePrice,base,e,Rat.cast_sub,Rat.cast_add]
  split_ifs <;> norm_num

private theorem rate_nn (i j : ℕ) : 0 ≤ (rate i j:ℝ) := by
  apply Rat.cast_nonneg.mpr
  exact le_min zero_le_one (mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (by norm_num))

private theorem initial_nn (i j : ℕ) : 0 ≤ (initial i j:ℝ) := by
  apply Rat.cast_nonneg.mpr
  refine le_trans ?_ (le_max_left _ _)
  unfold base
  split_ifs <;> norm_num

private def diff (N i j p q : ℕ) :=
  (Article169.R66A10.gap N i p + Article169.R66A10.gap N j q) * Z13.a p * Z13.a q

private theorem moment_lower (hn : threshold ≤ N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95) :
    (moment i j:ℝ) ≤ ∑ q ∈ Article169.R66A10.tile N j, ∑ p ∈ Article169.R66A10.tile N i, diff N i j p q := by
  obtain ⟨ai,bi,ci,di⟩ := lo_moments hn hi
  obtain ⟨aj,bj,cj,dj⟩ := lo_moments hn hj
  unfold moment
  push_cast
  refine (add_le_add (mul_le_mul di bj aj (ci.trans di)) (mul_le_mul bi dj cj (ai.trans bi))).trans_eq ?_
  unfold Article169.R66A10.zero Article169.R66A10.first
  rw [mul_sum (s := Article169.R66A10.tile N j),mul_sum (s := Article169.R66A10.tile N j),← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  simp only [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold diff
  ring

private theorem weighted (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95)
    (hp : p ∈ Article169.R66A10.tile N i) (hq : q ∈ Article169.R66A10.tile N j) :
    Article169.A79N13.item N p q ≤ BE11.base N *
      ((initial i j:ℝ) * piece N i j (p,q) - (rate i j:ℝ) * (A (i+j):ℝ) * diff N i j p q) := by
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  obtain ⟨a,b,d⟩ := coeffs (k:=i+j) (by omega) (by omega)
  have hx := (gaps hn hi hp).1
  have hy := (gaps hn hj hq).1
  have hp0 := Article169.R66A10.tile_nonneg hp
  have hq0 := Article169.R66A10.tile_nonneg hq
  have hmin : (A (i+j):ℝ) ≤
      plane (i+j) (Article169.R66A10.gap N i p) (Article169.R66A10.gap N j q) := by
    unfold plane
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  let w := max ((base i j):ℝ) (0.2945 - (V04.size N p + V04.size N q))
  have hw : 0 ≤ w := by
    refine le_trans ?_ (le_max_left _ _)
    exact Rat.cast_nonneg.mpr (by unfold base; split_ifs <;> norm_num)
  have eq : Article169.A79N13.item N p q = w * Article169.A78N13.point N p q := by
    by_cases h : p = q
    · simp [Article169.A79N13.item,Article169.A78N13.point,h]
    rw [Article169.A79N13.item,Article169.A78N13.point,ite_eq_right h,ite_eq_right h,
      Article169.A79N13.marked,Article169.A79N13.tariff,sum_pair h,base_eq hn hi hj hp hq]
  have hc : w ≤ (initial i j:ℝ) - (rate i j:ℝ) *
      (Article169.R66A10.gap N i p + Article169.R66A10.gap N j q) := by
    have hh : rate i j ≤ 1 ∧ rate i j ≤ (initial i j - base i j)*1000 :=
      ⟨min_le_left _ _,min_le_right _ _⟩
    have ha := (Rat.cast_le (K:=ℝ)).mpr hh.1
    have hb := (Rat.cast_le (K:=ℝ)).mpr hh.2
    have hc := (Rat.cast_le (K:=ℝ)).mpr (show 0.2945 - Article169.R66A10.edge i -
      Article169.R66A10.edge j ≤ initial i j from le_max_right _ _)
    push_cast at ha hb hc
    refine max_le ?_ ?_
    · linarith only [hb,mul_le_mul_of_nonneg_left (add_le_add (gaps hn hi hp).2
        (gaps hn hj hq).2) (rate_nn i j)]
    have e (r k : ℕ) : (Article169.R66A10.edge k:ℝ) + Article169.R66A10.gap N k r =
        V04.size N r := by unfold Article169.R66A10.gap V04.size; ring
    rw [← e p i,← e q j]
    linarith only [hc,mul_le_mul_of_nonneg_right ha (add_nonneg hx hy)]
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (price_le hn he hi hj hp hq) hw).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Article169.A76N18.base_nn N he)
  have h := mul_le_mul_of_nonneg_right hc (a.trans hmin)
  have h' := mul_le_mul_of_nonneg_left hmin (mul_nonneg (rate_nn i j) (add_nonneg hx hy))
  simp only [piece,diff]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hp0) hq0,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' hp0) hq0]

private def item (b : Bool) (N p q : ℕ) :=
  if b then Article169.A79N13.item N p q else Article169.A78N13.point N p q

private theorem one (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 36 95) (hj : j ∈ Ico 36 95) (b : Bool) :
    (∑ q ∈ Article169.R66A10.tile N j, ∑ p ∈ Article169.R66A10.tile N i, item b N p q) ≤
      BE11.base N * (bill b i j:ℝ) := by
  cases b
  · change _ ≤ BE11.base N * (budget i j:ℝ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (rectangle hn hi hj) (Article169.A76N18.base_nn N he))
    simp only [mul_sum]
    exact sum_le_sum fun _ hq ↦ sum_le_sum fun _ hp ↦ price_le hn he hi hj hp hq
  change _ ≤ BE11.base N * ((initial i j * budget i j - rate i j * A (i+j) * moment i j:ℚ):ℝ)
  push_cast
  have hi' := mem_Ico.mp hi
  have hj' := mem_Ico.mp hj
  have hr := mul_nonneg (rate_nn i j) (coeffs (k:=i+j) (by omega) (by omega)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left (rectangle hn hi hj) (initial_nn i j))
      (mul_le_mul_of_nonneg_left (moment_lower hn hi hj) hr)) (Article169.A76N18.base_nn N he))
  simp only [mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun _ hq ↦ sum_le_sum fun _ hp ↦ weighted hn he hi hj hp hq

private theorem ordered (hn : threshold ≤ N) (he : Even N) (b : Bool) {a c : ℕ}
    (ha : a = 1 ∨ a = 2) (hc : c = 1 ∨ c = 2) :
    (∑ q ∈ J12a.band N c, ∑ p ∈ J12a.band N a, item b N p q) ≤
      BE11.base N * (total b a c:ℝ) := by
  rw [split_band hn hc]
  simp_rw [split_band hn ha]
  simp only [total,Rat.cast_sum,mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  rw [sum_comm]
  exact sum_le_sum fun i hi ↦ one hn he (cells_info ha hi).1 (cells_info hc hj).1 b

private theorem numeric12 : 0 ≤ total false 1 2 ∧
    12.902339539813 * total false 1 2 ≤ 0.234711813123273801 := by decide +kernel

private theorem numeric22 : 0 ≤ total false 2 2 ∧
    12.902339539813 * total false 2 2 / 2 ≤ 0.113660015760536233 := by decide +kernel

private theorem clipped11 : 0 ≤ total true 1 1 ∧
    12.902339539813 * total true 1 1 / 2 ≤ 0.008653949434799156 := by decide +kernel

private theorem clipped12 : 0 ≤ total true 1 2 ∧
    12.902339539813 * total true 1 2 ≤ 0.013538814589426897 := by decide +kernel

private theorem clipped22 : 0 ≤ total true 2 2 ∧
    12.902339539813 * total true 2 2 / 2 ≤ 0.004896406091445466 := by decide +kernel

private theorem normalized (hn : threshold ≤ N) (he : Even N) (b : Bool) {a c : ℕ}
    (ha : a = 1 ∨ a = 2) (hc : c = 1 ∨ c = 2) {r : ℚ}
    (h : 0 ≤ total b a c ∧ 12.902339539813 * total b a c ≤ r) :
    (∑ q ∈ J12a.band N c, ∑ p ∈ J12a.band N a, item b N p q) ≤ (r:ℝ) * H N := by
  have hr := (Rat.cast_le (K:=ℝ)).mpr h.2
  push_cast at hr
  have hh : 0 ≤ (total b a c:ℝ) := Rat.cast_nonneg.mpr h.1
  have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  refine (ordered hn he b ha hc).trans ((mul_le_mul_of_nonneg_right hs hh).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hr (P13.hpos (above hn)).le

private theorem twice_bound (hn : threshold ≤ N) (he : Even N) (b : Bool) {a : ℕ}
    (ha : a = 1 ∨ a = 2) {r : ℚ}
    (h : 0 ≤ total b a a ∧ 12.902339539813 * total b a a / 2 ≤ r) :
    (∑ q ∈ J12a.band N a, ∑ p ∈ J12a.band N a, item b N p q) ≤ 2 * (r:ℝ) * H N := by
  have hh := normalized hn he b ha ha (r:=2*r) ⟨h.1,by linarith only [h.2]⟩
  push_cast at hh
  exact hh

private theorem values (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Article169.A78N13.same N 1, BG17.main N t) ≤ 0.122295927803848457 * H N ∧
    (∑ t ∈ Article169.A78N13.mixed N, BG17.main N t) ≤ 0.234711813123273801 * H N ∧
    (∑ t ∈ Article169.A78N13.same N 2, BG17.main N t) ≤ 0.113660015760536233 * H N := by
  have a := twice_bound hn he false (Or.inl rfl) numeric11
  have b := normalized hn he false (Or.inl rfl) (Or.inr rfl) numeric12
  have c := twice_bound hn he false (Or.inr rfl) numeric22
  simp only [item,Bool.false_eq_true,ite_false] at a b c
  rw [Article169.A78N13.twice] at a c
  push_cast at a b c
  refine ⟨by linarith only [a],?_,by linarith only [c]⟩
  rw [Article169.A78N13.mixed,Article169.BQ16.keys,sum_image (Article169.BQ16.inject (by decide : 1 ≠ 2) N),
    sum_product,sum_comm]
  refine le_trans (le_of_eq ?_) b
  refine sum_congr rfl fun q hq ↦ sum_congr rfl fun p hp ↦ ?_
  simp only [Article169.A78N13.point,ite_eq_right (Article169.BQ16.apart (by decide : 1 ≠ 2) hp hq)]

private def onPair (f : Finset ℕ → ℝ) (p q : ℕ) :=
  if p = q then (0:ℝ) else f {p,q}

private theorem pair_expand (V : Finset ℕ) (f : Finset ℕ → ℝ) :
    (∑ q ∈ V, ∑ p ∈ V, onPair f p q) =
      2 * ∑ t ∈ V.powersetCard 2, f t := by
  let S := V ×ˢ V
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hm : ∀ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), g z ∈ (V).powersetCard 2 := by
    rintro ⟨p,q⟩ h
    obtain ⟨hz,hne⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mem_powersetCard.mpr ⟨by
      intro b hb
      rcases mem_insert.mp hb with h | h
      · rw [h]; exact hp
      · rw [mem_singleton.mp h]; exact hq,card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
  have ho : (∑ q ∈ V, ∑ p ∈ V, onPair f p q) =
      ∑ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), f (g z) := by
    rw [sum_comm,sum_filter,sum_product]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
    simp [onPair,g,ite_not]
  rw [ho,← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_congr rfl ?_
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
  rw [he,sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul]
  simp only [g,pair_comm q p]

private theorem cross_expand (N : ℕ) (f : Finset ℕ → ℝ) :
    (∑ t ∈ Article169.A78N13.mixed N, f t) =
      ∑ q ∈ J12a.band N 2, ∑ p ∈ J12a.band N 1, onPair f p q := by
  rw [Article169.A78N13.mixed,Article169.BQ16.keys,sum_image (Article169.BQ16.inject (by decide : 1 ≠ 2) N),
    sum_product,sum_comm]
  refine sum_congr rfl fun q hq ↦ sum_congr rfl fun p hp ↦ ?_
  simp only [onPair,ite_eq_right (Article169.BQ16.apart (by decide : 1 ≠ 2) hp hq)]

private theorem partition (N : ℕ) (f : Finset ℕ → ℝ) :
    (∑ t ∈ (BP12.middle N).powersetCard 2, f t) =
      (∑ t ∈ Article169.A78N13.same N 1, f t) + (∑ t ∈ Article169.A78N13.mixed N, f t) +
      (∑ t ∈ Article169.A78N13.same N 2, f t) := by
  have e : (∑ q ∈ J12a.band N 1, ∑ p ∈ J12a.band N 2, onPair f p q) =
      ∑ q ∈ J12a.band N 2, ∑ p ∈ J12a.band N 1, onPair f p q := by
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ sum_congr rfl fun p _ ↦ ?_
    by_cases h : q = p
    · simp [onPair,h]
    simp [onPair,h,Ne.symm h,pair_comm q p]
  have h := pair_expand (BP12.middle N) f
  rw [BP12.middle,sum_union (Article169.BP12.apart N)] at h
  simp_rw [sum_union (Article169.BP12.apart N),sum_add_distrib] at h
  rw [BP12.middle,cross_expand]
  unfold Article169.A78N13.same
  linarith only [h,e,pair_expand (J12a.band N 1) f,pair_expand (J12a.band N 2) f]

private theorem clipped_values (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Article169.A78N13.same N 1, Article169.A79N13.marked N t) ≤ 0.008653949434799156 * H N ∧
    (∑ t ∈ Article169.A78N13.mixed N, Article169.A79N13.marked N t) ≤ 0.013538814589426897 * H N ∧
    (∑ t ∈ Article169.A78N13.same N 2, Article169.A79N13.marked N t) ≤ 0.004896406091445466 * H N := by
  have a := twice_bound hn he true (Or.inl rfl) clipped11
  have b := normalized hn he true (Or.inl rfl) (Or.inr rfl) clipped12
  have c := twice_bound hn he true (Or.inr rfl) clipped22
  have h (p q : ℕ) : item true N p q = onPair (Article169.A79N13.marked N) p q := rfl
  simp only [h] at a b c
  rw [pair_expand] at a c
  push_cast at a b c
  rw [cross_expand]
  unfold Article169.A78N13.same
  exact ⟨by linarith only [a],b,by linarith only [c]⟩

private theorem clipped_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (BP12.middle N).powersetCard 2, Article169.A79N13.marked N t) ≤
      0.027089170115671519 * H N := by
  obtain ⟨a,b,c⟩ := clipped_values hn he
  rw [partition]
  linarith only [a,b,c]

/- Use the actual signed discrepancy on each support. The test on 00
   is untouched. The three triple supports have codes 2, 1 and 0. -/
open private Article169.BQ16.acts from Route60.Q16
open private Article169.A79N13.tariff_le Article169.A79N13.pairSum from A79N13
open private Article169.R70A16.scaled Article169.R70A16.num12 Article169.R70A16.num21
  Article169.R70A16.loss Article169.R70A16.code Article169.R70A16.code_rows
  Article169.R70A16.code_band Article169.R70A16.main_le from R70A16
open private Article169.A78N13.num22 from A78N13
open private Article169.BQ14.mainSum Article169.BQ14.rows Article169.BQ14.pack
  Article169.BQ14.support Article169.BQ14.transpose Article169.BQ14.moment from Route60.Q14
open private Article169.Fine66.divisors from Fine66Bounds
open A79N13 (sideErr anchorErr shift)

private def err (N : ℕ) (t : Finset ℕ) :=
  Kernel53.test true N (modulus t) ordinary (BE07.radius N t) (Kernel53.realAP N) - BG17.main N t
private def residual (N : ℕ) (S : Finset (Finset ℕ)) := ∑ t ∈ S, err N t

private theorem direction (hn : threshold ≤ N) (he : Even N) (t : Finset ℕ) :
    Article169.BQ16.acts N t ≤ BG17.main N t + err N t := by
  rw [err,add_sub_cancel]
  exact (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (BE07.radius N t)).2

private theorem estimate (hn : threshold ≤ N) (he : Even N) (S : Finset (Finset ℕ)) :
    (∑ t ∈ S, Article169.BQ16.acts N t) ≤ (∑ t ∈ S, BG17.main N t) + residual N S := by
  rw [residual,← sum_add_distrib]
  exact sum_le_sum fun t _ ↦ direction hn he t

private theorem abs_bound (N : ℕ) (S : Finset (Finset ℕ)) :
    residual N S ≤ Article169.A78N13.debit N S :=
  sum_le_sum fun t _ ↦ le_abs_self (err N t)

private def triSet (N a b : ℕ) :=
  (Article169.BQ14.rows (J12a.band N a) (J12a.band N b)).image Article169.BQ14.pack
private def cubeSet (N : ℕ) := (J12a.band N 2).powersetCard 3

private theorem mixed_aux (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 3)
    (hd : Disjoint (J12a.band N i) (J12a.band N j)) :
    Fine66.tri N i j ≤ Article169.BQ14.mainSum N (J12a.band N i) (J12a.band N j) +
      residual N (triSet N i j) := by
  have hs := Article169.R70A16.cover hn hi
  have ht := Article169.R70A16.cover hn hj
  change Article169.BQ14.moment N (J12a.band N i) (J12a.band N j) ≤ _
  rw [Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  exact estimate hn he _

private theorem signed_triples (hn : threshold ≤ N) (he : Even N) :
    Fine66.tri N 2 1 ≤ 0.026649175398349 * H N + residual N (triSet N 2 1) ∧
    Fine66.tri N 1 2 ≤ 0.027059116485093 * H N + residual N (triSet N 1 2) ∧
    Fine66.cube N 2 ≤ 0.00927319902821847 * H N + residual N (cubeSet N) := by
  have hs := Article169.R70A16.cover hn (by decide : 2 < 3)
  have ht := Article169.R70A16.cover hn (by decide : 1 < 3)
  have hd := Article169.BP12.apart N
  refine ⟨(mixed_aux hn he (by decide) (by decide) hd.symm).trans (add_le_add ?_ le_rfl),
    (mixed_aux hn he (by decide) (by decide) hd).trans (add_le_add ?_ le_rfl),?_⟩
  · exact Article169.R70A16.scaled hn he hs ht hd.symm Article169.R70A16.num21
      (by norm_num) (by norm_num)
  · exact Article169.R70A16.scaled hn he ht hs hd Article169.R70A16.num12
      (by norm_num) (by norm_num)
  have heq : Fine66.cube N 2 = ∑ t ∈ cubeSet N, Article169.BQ16.acts N t := by
    simp only [cubeSet,Article169.BQ16.acts,Fine66.cube,countAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm (s := (J12a.band N 2).powersetCard 3)]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_boole,Article169.Fine66.divisors hs.2.1,card_powersetCard]
  rw [heq]
  refine (estimate hn he _).trans (add_le_add ?_ le_rfl)
  refine (Article169.R70A16.main_le hn he hs (K := 0.00431233374363028/6) ?_).trans ?_
  · have h := (Rat.cast_le (K := ℝ)).mpr Article169.A78N13.num22
    norm_num at h ⊢
    exact h
  · refine (mul_le_mul_of_nonneg_left (R66A10.scale hn he) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

private theorem support_le {S : Finset (Finset ℕ)}
    (hs : S ⊆ (early N).powersetCard 3) (hc : ∀ t ∈ S, Article169.R70A16.code N t = k) :
    residual N S ≤ Article169.A78N13.codeErr N k := by
  refine (abs_bound N S).trans ?_
  unfold Article169.A78N13.codeErr Article169.R70A16.loss Article169.A78N13.debit
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun t ht ↦ mem_filter.mpr ⟨hs ht,hc t ht⟩)
      (fun _ _ _ ↦ abs_nonneg _)

private theorem triple_debits (hn : threshold ≤ N) :
    residual N (triSet N 2 1) ≤ Article169.A78N13.codeErr N 2 ∧
    residual N (triSet N 1 2) ≤ Article169.A78N13.codeErr N 1 ∧
    residual N (cubeSet N) ≤ Article169.A78N13.codeErr N 0 := by
  have hs := Article169.R70A16.cover hn (by decide : 2 < 3)
  have ht := Article169.R70A16.cover hn (by decide : 1 < 3)
  have hd := Article169.BP12.apart N
  refine ⟨support_le (Article169.BQ14.support hs.2.1 ht.2.1 hd.symm) (Article169.R70A16.code_rows hd.symm),
    support_le (Article169.BQ14.support ht.2.1 hs.2.1 hd) (Article169.R70A16.code_rows hd),support_le ?_ ?_⟩
  · intro t h
    obtain ⟨l,r⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨l.trans hs.2.1,r⟩
  intro t h
  obtain ⟨l,r⟩ := mem_powersetCard.mp h
  rw [Article169.R70A16.code_band l,r]
  decide

private def fixedErr (N : ℕ) :=
  0.0845 * residual N (Article169.A78N13.same N 1) +
  0.070 * residual N (Article169.A78N13.mixed N) +
  0.0555 * residual N (Article169.A78N13.same N 2)

private def clippedErr (N : ℕ) :=
  ∑ t ∈ (BP12.middle N).powersetCard 2, Article169.A79N13.tariff N t * err N t

private theorem clipped_errors (hn : threshold ≤ N) (he : Even N) :
    clippedErr N ≤ 0.0845 * sideErr N ∧ Article169.A79N13.pairSum N ≤
      0.027089170115671519 * H N + clippedErr N := by
  constructor
  · unfold clippedErr sideErr Article169.A78N13.debit
    rw [mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    refine (mul_le_mul_of_nonneg_left (le_abs_self (err N t)) (Article169.A79N13.nonneg N t)).trans ?_
    exact mul_le_mul_of_nonneg_right (Article169.A79N13.tariff_le hn ht) (abs_nonneg _)
  refine le_trans ?_ (add_le_add (clipped_sum hn he) le_rfl)
  unfold Article169.A79N13.pairSum clippedErr
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  rw [Article169.A79N13.marked,← mul_add]
  exact mul_le_mul_of_nonneg_left (direction hn he t) (Article169.A79N13.nonneg N t)

private theorem fixed_errors (N : ℕ) : fixedErr N ≤ 0.0845 * sideErr N := by
  unfold fixedErr
  linarith only [Article169.A79N13.local_debits N,abs_bound N (Article169.A78N13.same N 1),
    abs_bound N (Article169.A78N13.mixed N),abs_bound N (Article169.A78N13.same N 2),
    Article169.A78N13.nn N (Article169.A78N13.mixed N),Article169.A78N13.nn N (Article169.A78N13.same N 2)]

/-- Savings relative to charging every pair as 11 and every available
    non-anchor triple as 222. The three pair tests are taken with their signs. -/
def fixedCredit (N : ℕ) :=
  0.0845 * sideErr N - fixedErr N +
    0.0115 * (Next75A17.tripleErr N - anchorErr N - residual N (cubeSet N))

/-- Difference between the clipped covering sum and its actual row charge. -/
def overlap (N : ℕ) :=
  Article169.A79N13.pairSum N +
    (0.0035 * Fine66.tri N 2 1 + 0.0275 * Fine66.tri N 1 2 + 0.0565 * Fine66.cube N 2) -
    A79N13.spent N

def clippedCredit (N : ℕ) :=
  0.0845 * sideErr N - clippedErr N + 0.0565 * (Next75A17.tripleErr N - anchorErr N) -
    (0.0035 * residual N (triSet N 2 1) + 0.0275 * residual N (triSet N 1 2) +
      0.0565 * residual N (cubeSet N)) + overlap N

theorem credits (hn : threshold ≤ N) (he : Even N) :
    0 ≤ fixedCredit N ∧ 0 ≤ overlap N ∧ overlap N ≤ clippedCredit N := by
  have ⟨a,b,c⟩ := triple_debits hn
  have d := Article169.A79N13.codes N
  have x := Article169.A78N13.code_nn N 2
  have y := Article169.A78N13.code_nn N 1
  refine ⟨?_,sub_nonneg.mpr (Article169.A79N13.weighted_count hn),?_⟩
  · unfold fixedCredit
    linarith only [c,d,x,y,fixed_errors N]
  unfold clippedCredit
  linarith only [a,b,c,d,x,y,(clipped_errors hn he).1]

/- Optimise separately on each of 11, 12, and 22. The difference in the
   weights is multiplied by the actual restricted count less the signed
   discrepancy. The two prices are never both claimed on a pair. -/
private def paid (N : ℕ) (s : Finset (Finset ℕ)) :=
  ∑ t ∈ s, Article169.BQ16.acts N t
private def clippedPaid (N : ℕ) (s : Finset (Finset ℕ)) :=
  ∑ t ∈ s, Article169.A79N13.tariff N t * Article169.BQ16.acts N t
private def localErr (N : ℕ) (s : Finset (Finset ℕ)) :=
  ∑ t ∈ s, Article169.A79N13.tariff N t * err N t

private def discount (N : ℕ) (s : Finset (Finset ℕ)) (w r z : ℝ) :=
  (w*r - z)*H N - w*(paid N s - residual N s) + (clippedPaid N s - localErr N s)

def switching (N : ℕ) :=
  max 0 (discount N (Article169.A78N13.same N 1) 0.0845 0.122295927803848457 0.008653949434799156) +
  max 0 (discount N (Article169.A78N13.mixed N) 0.070 0.234711813123273801 0.013538814589426897) +
  max 0 (discount N (Article169.A78N13.same N 2) 0.0555 0.113660015760536233 0.004896406091445466)

theorem switching_nonneg (N : ℕ) : 0 ≤ switching N :=
  add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)

private theorem select_price (hn : threshold ≤ N) (he : Even N)
    {s : Finset (Finset ℕ)} {w r z : ℝ} (hw : 0 ≤ w)
    (hr : (∑ t ∈ s, BG17.main N t) ≤ r * H N)
    (hz : (∑ t ∈ s, Article169.A79N13.marked N t) ≤ z * H N) :
    w * paid N s + max 0 (discount N s w r z) ≤ w * (r * H N + residual N s) := by
  rw [add_max]
  refine max_le ?_ ?_
  · rw [add_zero]
    exact mul_le_mul_of_nonneg_left ((estimate hn he s).trans (add_le_add hr le_rfl)) hw
  have hh : clippedPaid N s ≤ z * H N + localErr N s := by
    refine le_trans ?_ (add_le_add hz le_rfl)
    unfold clippedPaid localErr
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ ?_
    rw [Article169.A79N13.marked,← mul_add]
    exact mul_le_mul_of_nonneg_left (direction hn he t) (Article169.A79N13.nonneg N t)
  unfold discount
  linarith only [hh]

private theorem spent_identity (N : ℕ) :
    Balance78.spent N =
      0.0845 * paid N (Article169.A78N13.same N 1) +
      0.070 * paid N (Article169.A78N13.mixed N) +
      0.0555 * paid N (Article169.A78N13.same N 2) + 0.0115 * Fine66.cube N 2 := by
  rw [Balance78.spent_eq,Article169.BQ16.diag_eq N (by decide : 1 < 3),
    Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    Article169.BQ16.diag_eq N (by decide : 2 < 3)]
  rfl

theorem original_fine (hn : threshold ≤ N) (he : Even N) :
    Balance78.spent N + fixedCredit N + switching N ≤ 0.033178605481588635 * H N +
      0.0845 * sideErr N + 0.0115 * (Next75A17.tripleErr N - anchorErr N) := by
  obtain ⟨h1,h2,h3⟩ := values hn he
  obtain ⟨g1,g2,g3⟩ := clipped_values hn he
  have a := select_price hn he (w:=0.0845) (by norm_num) h1 g1
  have b := select_price hn he (w:=0.070) (by norm_num) h2 g2
  have c := select_price hn he (w:=0.0555) (by norm_num) h3 g3
  rw [spent_identity]
  unfold fixedCredit fixedErr switching
  linarith only [a,b,c,(signed_triples hn he).2.2,P13.hpos (above hn)]

private theorem full_switch (N : ℕ) :
    0.005982793577092602618 * H N -
      (Balance78.spent N - 0.0115 * Fine66.cube N 2 - fixedErr N) +
      (Article169.A79N13.pairSum N - clippedErr N) ≤ switching N := by
  have e : Article169.A79N13.pairSum N =
      clippedPaid N (Article169.A78N13.same N 1) + clippedPaid N (Article169.A78N13.mixed N) +
      clippedPaid N (Article169.A78N13.same N 2) := partition N _
  have h : clippedErr N =
      localErr N (Article169.A78N13.same N 1) + localErr N (Article169.A78N13.mixed N) +
      localErr N (Article169.A78N13.same N 2) := partition N _
  rw [e,h,spent_identity]
  unfold switching fixedErr
  refine le_trans (le_of_eq ?_) (add_le_add
    (add_le_add (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  unfold discount
  ring

/-- Comparison with switching all three pairs together, using their exact
    row overcharge and the signed discrepancies on the three extra supports. -/
theorem dominates (hn : threshold ≤ N) (he : Even N) :
    0.02656236968308141 * H N - shift N + (500/89) * clippedCredit N ≤
      (500/89) * (0.045 * (Next75A17.tripleErr N - anchorErr N) + fixedCredit N + switching N) := by
  obtain ⟨a,b,c⟩ := signed_triples hn he
  unfold shift clippedCredit overlap fixedCredit
  linarith only [full_switch N,a,b,c,P13.hpos (above hn)]

theorem upper_fine (hn : threshold ≤ N) (he : Even N) :
    A79N13.spent N + clippedCredit N ≤ 0.028450503678000142 * H N + 0.0845 * sideErr N +
      0.0565 * (Next75A17.tripleErr N - anchorErr N) := by
  obtain ⟨a,b,c⟩ := signed_triples hn he
  unfold clippedCredit overlap
  linarith only [(clipped_errors hn he).2,a,b,c,P13.hpos (above hn)]

/-- The increase of the better branch *after* the common improvement in
    the leading coefficient. Both branches keep the R79 error partition. -/
def uplift (N : ℕ) :=
  (500/89) * (0.045 * (Next75A17.tripleErr N - anchorErr N) + fixedCredit N + switching N) -
    A79N13.gain N

theorem uplift_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ uplift N := by
  obtain ⟨a,b,c⟩ := credits hn he
  unfold uplift A79N13.gain
  refine sub_nonneg.mpr (max_le ?_ ?_)
  · linarith only [a,switching_nonneg N]
  linarith only [dominates hn he,b,c,P13.hpos (above hn)]

open Window78 (cost credit shortCredit)
open Window79 (extra offGain pairGain)
open private Article169.A77N16.exact0 Article169.A77N16.shared_nn from A77N16
open private Article169.A77N04.tailFee from A77N04
open A79N16 (raw_split orient lower_error settle fee_nn)
theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9560983546668492416 * H N + 0.98927696014744859963 * (H N / Real.log N) +
      0.356 * A78N17.plus00 N + 0.178 * (extra N + uplift N) -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold extra uplift
  unfold A79N13.returned
  linarith only [Layers79.net_lower hn he,A79N04.reserve_identity hn,original_fine hn he,hh]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    5.45031928229686672 * H N + 6.18768587804092732 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - cost N + credit N + extra N + uplift N - (OffDiagonal.count N:ℝ) +
      pairGain N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold cost credit shortCredit A78N16.saved
  rw [pairGain,add_max]
  apply max_lt
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,settle N,A79N16.pair_price hn he,hp,hh]
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
      Article169.A77N16.exact0 hn he,lower_error hn he,settle N,A79N08.pair_price hn he,hp,hh,fee_nn N 2]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.19688087361149742 * H N + 6.18768587804092732 * (H N / Real.log N) -
      4.00000000000005 * totalErr N - cost N + credit N + extra N + uplift N + pairGain N +
      offGain N < (Article169.D b170 N:ℝ) := by
  rw [offGain,add_max]
  apply max_lt
  · linarith only [combined hn he,A79N19.optimized hn he,P13.hpos (above hn)]
  · linarith only [combined hn he,A79N19.finite hn he,P13.hpos (above hn)]

#print axioms switching_nonneg
#print axioms dominates
#print axioms credits
#print axioms original_fine
#print axioms upper_fine
#print axioms uplift_nonneg
#print axioms balance
#print axioms combined
#print axioms effective
end Article169.A80N13
