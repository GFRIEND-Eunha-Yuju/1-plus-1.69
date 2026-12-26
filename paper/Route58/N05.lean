import Route58.Base58
import Route58.N04
import Route56.F15

/-! Pair charges for the reduced diagonal tariff. Each of the first three
bands is divided into three windows. A midpoint quadrature certifies the
Buchstab factor at each vertex. Two applications of the secant inequality
then reduce the sum on each rectangle to logarithmic moments. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.BN05
open Finset Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Base58
open Article169.BN04
open BE07 (radius)
open private Article169.BF15.error Article169.BF15.err Article169.BF15.main
  Article169.BF15.local_nonneg Article169.BF15.segment from Route56.F15
open private Article169.BE15.J Article169.BE15.panel from Route56.E15
attribute [local irreducible] Mertens52.eps

variable {N p q i j : ℕ} {t : Finset ℕ}

private def edge (i : ℕ) : ℚ :=
  ([100/1149,0.093,0.099,0.105,0.11,0.115,0.1195,0.1245,0.1295,0.1345] : List ℚ).getD i 0
private def spanQ (i : ℕ) := edge (i+1) - edge i
private def start (i j : ℕ) := (0.499899 - edge i - edge j)*1149/100
private def stepQ (i : ℕ) := (1149/100:ℚ) * spanQ i

-- Right endpoint, midpoint log bound and cumulative area.
private def row (j : ℕ) : ℕ × ℕ × ℕ :=
  ([(2000000000,0,0),
    (2010000000,498755,24876),
    (2020000000,1488862,98765),
    (2030000000,2469262,220704),
    (2040000000,3440143,389753),
    (2049434510,4374629,591603),
    (2059434510,5300462,849605),
    (2060924510,5843825,891870),
    (2070924510,6384251,1200897),
    (2080924510,7318031,1553417),
    (2090924510,8243171,1948598),
    (2100924510,9159831,2385629),
    (2101139510,9624794,2395479),
    (2106884510,9895083,2665665),
    (2116884510,10605634,3167854),
    (2118374510,11120994,3246104),
    (2128374510,11633712,3793992),
    (2129864510,12143814,3878977),
    (2139864510,12651328,4471583),
    (2149864510,13528630,5102329),
    (2158589510,14343087,5683250),
    (2164334510,14967957,6081087),
    (2174334510,15643480,6802206),
    (2175824510,16133582,6912727),
    (2185824510,16621294,7674884),
    (2187314510,17106639,7791455),
    (2197314510,17589639,8593787),
    (2198434510,18054875,8685792),
    (2208434510,18517957,9526206),
    (2216039510,19246743,10187851),
    (2226039510,19970256,11086992),
    (2233274510,20673528,11757827),
    (2243274510,21371889,12712665),
    (2244764510,21834768,12857646),
    (2254764510,22295515,13848662),
    (2255884510,22739412,13961587),
    (2265884510,23181347,14986910),
    (2273489510,23877043,15786954),
    (2283489510,24567932,16865210),
    (2284979510,25016283,17028391),
    (2294979510,25462634,18140307),
    (2302214510,26128446,18962719),
    (2312214510,26789855,20123854),
    (2313334510,27214285,20255644),
    (2323334510,27636921,21447747),
    (2330939510,28302400,22372660),
    (2340939510,28963480,23612568),
    (2342429510,29392593,23799592),
    (2352429510,29819872,25069913),
    (2353919510,30245333,25261423),
    (2363919510,30668991,26561552),
    (2370784510,31287604,27468851),
    (2380784510,31902413,28811667),
    (2390784510,32626642,30179211),
    (2399879510,33313239,31444105),
    (2409879510,33995155,32857696),
    (2411369510,34403253,33070342),
    (2421369510,34809692,34510921),
    (2422489510,35201477,34673708),
    (2432489510,35591732,36139904),
    (2442489510,36289820,37628724),
    (2452489510,36983069,39139786),
    (2462489510,37671545,40672715),
    (2468819510,38230191,41654188),
    (2478819510,38785734,43222037),
    (2479939510,39162276,43398944),
    (2489939510,39537404,44990026),
    (2499939510,40208575,46601632),
    (2509939510,40875271,48233419),
    (2519939510,41537552,49885052),
    (2529939510,42195475,51556200),
    (2537389510,42765998,52813694),
    (2537759510,43020619,52876422),
    (2547759510,43357271,54581549),
    (2557759510,44003368,56305306),
    (2567759510,44645318,58047386),
    (2577759510,45283173,59807488),
    (2587759510,45916985,61585315),
    (2597759510,46546806,63380577),
    (2606329510,47128064,64932770),
    (2606699510,47406694,65000065),
    (2616699510,47728922,66827570),
    (2626699510,48347469,68671698),
    (2636699510,48962212,70532177),
    (2646699510,49573200,72408742),
    (2656699510,50180477,74301132),
    (2666699510,50784089,76209090),
    (2675269510,51341299,77856404),
    (2685269510,51895421,79792606),
    (2695269510,52488800,81743668),
    (2705269510,53078678,83709349),
    (2715269510,53665097,85689414),
    (2725269510,54248098,87683632),
    (2735269510,54827719,89691776),
    (2743839510,55362906,91423664)] : List (ℕ × ℕ × ℕ)).getD j (0,0,0)

private def point (j : ℕ) : ℚ := (row j).1 / (10^9 : ℚ)
private def height (j : ℕ) : ℚ := (row j).2.1 / (10^8 : ℚ)
private def area (j : ℕ) : ℚ := (row j).2.2 / (10^9 : ℚ)

private def poly (x : ℚ) := ∑ k ∈ range 10, x^k / (k.factorial : ℚ)
private theorem panels_valid : ∀ j ∈ range 94,
    2 ≤ point j ∧ point j ≤ point (j+1) ∧ 0 ≤ height (j+1) ∧
    height (j+1)*((point j + point (j+1))/2-1) ≤ (point j + point (j+1))/2 ∧
    (point j + point (j+1))/2 - 1 ≤ poly (height (j+1)) ∧
    area j + (point (j+1)-point j)*(height (j+1)/((point j+point (j+1))/2)) ≤ area (j+1) := by
  decide +kernel

private theorem integral_cap (j : ℕ) (hj : j ≤ 94) : Article169.BE15.J (point j) ≤ (area j : ℝ) := by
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

private def idx (i j : ℕ) := ((
    [[94,87,79,71,65,58,51,43,35,27],
     [87,80,72,63,56,49,41,33,25,17],
     [79,72,63,54,47,39,31,23,15,7],
     [71,63,54,45,37,29,21,13,5,0],
     [65,56,47,37,29,20,13,5,0,0],
     [58,49,39,29,20,12,5,0,0,0],
     [51,41,31,21,13,5,0,0,0,0],
     [43,33,23,13,5,0,0,0,0,0],
     [35,25,15,5,0,0,0,0,0,0],
     [27,17,7,0,0,0,0,0,0,0]] : List (List ℕ)).getD i []).getD j 0

private def A (i j : ℕ) : ℚ := (((
    [[103858528,104481099,105201711,106031439,106818065,107702874,108593462,109700781,110947751,112352937],
     [104481099,105197565,106026666,106981300,107886508,108905041,109930704,111206768,112644953,114267258],
     [105201711,106026666,106981300,108080707,109123603,110297688,111480777,112953924,114615985,116493185],
     [106031439,106981300,108080707,109347405,110549727,111904295,113270439,114973305,116897041,119071171],
     [106818065,107886508,109123603,110549727,111904295,113431588,114973305,116897041,119071171,121402251],
     [107702874,108905041,110297688,111904295,113431588,115155259,116897041,119071171,121402251,123826425],
     [108593462,109930704,111480777,113270439,114973305,116897041,118842978,121165044,123579660,126092471],
     [109700781,111206768,112953924,114973305,116897041,119071171,121165044,123579660,126092471,128709592],
     [110947751,112644953,114615985,116897041,119071171,121402251,123579660,126092471,128709592,131437656],
     [112352937,114267258,116493185,119071171,121402251,123826425,126092471,128709592,131437656,134283869]] : List (List ℕ)).getD i []).getD j 0 : ℚ) / 10^8

private def panelBound (i j : ℕ) := 3.562588 / start i j * (1 + area (idx i j))

private theorem data_valid : ∀ i ∈ range 10, ∀ j ∈ range 10,
    2 ≤ start i j ∧ start i j ≤ 5 ∧ idx i j ≤ 94 ∧ 0 ≤ area (idx i j) ∧
    (3 < start i j → point (idx i j) = start i j - 1) ∧
    panelBound i j + 1/10^6 ≤ A i j ∧ 0 ≤ A i j := by
  decide +kernel

private theorem upper (hi : i < 10) (hj : j < 10) :
    buchstabF cBuchstab (start i j) ≤ (panelBound i j : ℝ) := by
  obtain ⟨ha,hb,hj,hn,he,_⟩ := data_valid i (mem_range.mpr hi) j (mem_range.mpr hj)
  have ha' : (2:ℝ) ≤ start i j := by exact_mod_cast ha
  have hp : (0:ℝ) < start i j := by linarith only [ha']
  have hy : (0:ℝ) ≤ area (idx i j) := by exact_mod_cast hn
  unfold panelBound
  push_cast
  by_cases h : start i j ≤ 3
  · rw [buchstabF_on_zero_three _ hp (by exact_mod_cast h)]
    exact (div_le_div_of_nonneg_right BD07.constant_upper hp.le).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hy))
  · have h3 := lt_of_not_ge h
    have hJ := integral_cap (idx i j) hj
    rw [he h3, Rat.cast_sub, Rat.cast_one] at hJ
    rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast h3.le) (by exact_mod_cast hb)]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
      (div_nonneg cBuchstab_pos.le hp.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right BD07.constant_upper hp.le)
          (by positivity))

private def B (i j : ℕ) := (A (i+1) j - A i j)/spanQ i
private def C (i j : ℕ) := (A i (j+1) - A i j)/spanQ j
private def D (i j : ℕ) :=
  (A (i+1) (j+1) - A (i+1) j - A i (j+1) + A i j)/(spanQ i * spanQ j)
private def fee (i j : ℕ) : ℚ := (tariff [i/3,j/3] : ℚ)/10^7

private def corner (i j : ℕ) (a v : ℚ) : Prop :=
  2 ≤ a ∧ i < 10 ∧ j < 10 ∧ a = start i j ∧ A i j ≤ v
private instance (i j : ℕ) (a v : ℚ) : Decidable (corner i j a v) := by
  unfold corner
  infer_instance

private theorem table : ∀ i ∈ range 9, ∀ j ∈ range 9,
    0 ≤ fee i j ∧ 0 ≤ A i j ∧ 0 ≤ B i j ∧ 0 ≤ C i j ∧ 0 ≤ D i j ∧
    corner i j (start i j) (A i j) ∧
    corner (i+1) j (start i j - stepQ i) (A i j + B i j * spanQ i) ∧
    corner i (j+1) (start i j - stepQ j) (A i j + C i j * spanQ j) ∧
    corner (i+1) (j+1) (start i j - stepQ i - stepQ j)
      (A i j + B i j * spanQ i + (C i j + D i j * spanQ i) * spanQ j) := by
  decide +kernel

private theorem corner_le {a v : ℚ} (h : corner i j a v) :
    buchstabF cBuchstab (a:ℝ) + 1/10^6 ≤ (v:ℝ) := by
  obtain ⟨_,hi,hj,rfl,hv⟩ := h
  have hb := (data_valid i (mem_range.mpr hi) j (mem_range.mpr hj)).2.2.2.2.2.1
  have ht := (Rat.cast_le (K := ℝ)).mpr (hb.trans hv)
  push_cast at ht
  exact (add_le_add (upper hi hj) le_rfl).trans ht

private def plane (i j : ℕ) (x y : ℝ) :=
  (A i j:ℝ) + (B i j:ℝ)*x + ((C i j:ℝ) + (D i j:ℝ)*x)*y

private theorem interpolate (hi : i < 9) (hj : j < 9) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ spanQ i) (hy : 0 ≤ y) (hy' : y ≤ spanQ j) :
    buchstabF cBuchstab ((start i j:ℝ) - 11.49*x - 11.49*y) + 1/10^6 ≤ plane i j x y := by
  obtain ⟨_,_,hb,hc,hd,h00,h10,h01,h11⟩ := table i (mem_range.mpr hi) j (mem_range.mpr hj)
  have b := (Rat.cast_le (K := ℝ)).mpr hb
  have c := (Rat.cast_le (K := ℝ)).mpr hc
  have d := (Rat.cast_le (K := ℝ)).mpr hd
  have h₀ := corner_le h00
  have h₁ := corner_le h10
  have h₂ := corner_le h01
  have h₃ := corner_le h11
  have r₁ := (Rat.cast_le (K := ℝ)).mpr h10.1
  have r₃ := (Rat.cast_le (K := ℝ)).mpr h11.1
  unfold stepQ at h₁ h₂ h₃ r₁ r₃
  push_cast at b c d h₁ h₂ h₃ r₁ r₃
  rw [show (1149:ℝ)/100 = 11.49 by norm_num] at h₁ h₂ h₃ r₁ r₃
  refine Article169.BF15.segment (b := (spanQ j:ℝ)) (m := (C i j:ℝ) + (D i j:ℝ)*x)
    (l := (A i j:ℝ) + (B i j:ℝ)*x) (by positivity) hy hy'
    (by linarith only [r₃,hx']) (Article169.BF15.segment b hx hx' r₁ h₀ h₁) ?_
  have last := Article169.BF15.segment (m := (B i j:ℝ) + (D i j:ℝ)*(spanQ j:ℝ))
    (add_nonneg b (mul_nonneg d (hy.trans hy'))) hx hx' (by linarith only [r₃] :
      2 ≤ (start i j:ℝ) - 11.49*spanQ j - 11.49*spanQ i) h₂
    (by rw [sub_right_comm]; linarith only [h₃])
  rw [sub_right_comm]
  linarith only [last]


private def tile (N i : ℕ) :=
  (primes (Cut.z N (edge (i+1))) \ primes (Cut.z N (edge i))).filter fun p => ¬ p ∣ N

private theorem endpoints (hi : i < 9) :
    0.01 ≤ (edge i : ℝ) ∧ (edge i : ℝ) ≤ edge (i+1) ∧ (edge (i+1) : ℝ) ≤ 1 ∧
    Range52.edge (i/3) ≤ edge i ∧ (edge (i+1) : ℝ) ≤ Range52.edge (i/3+1) := by
  have h : ∀ i ∈ range 9, (0.01:ℚ) ≤ edge i ∧ edge i ≤ edge (i+1) ∧ edge (i+1) ≤ 1 ∧
      Tables.edges.getD (i/3) 0 ≤ edge i ∧ edge (i+1) ≤ Tables.edges.getD (i/3+1) 0 := by
    decide +kernel
  have t := h _ (mem_range.mpr hi)
  unfold Range52.edge
  rw [show (0.01:ℝ) = ((0.01:ℚ):ℝ) by norm_num]
  exact_mod_cast t

private theorem tile_band (hn : threshold ≤ N) (hi : i < 9) :
    tile N i ⊆ J12a.band N (i/3) := by
  rw [BD11.band_eq hn (by omega)]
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

private theorem tile_early (hn : threshold ≤ N) (hi : i < 9) :
    tile N i ⊆ early N := by
  intro p hp
  obtain ⟨ht,he⟩ := mem_filter.mp (tile_band hn hi hp)
  exact mem_filter.mpr ⟨ht,he.trans_lt (by omega)⟩

private theorem covers (hn : threshold ≤ N) (hp : p ∈ early N) :
    ∃ i ∈ range 9, p ∈ tile N i := by
  have hi := (mem_filter.mp hp).2
  let l := Tables.level N p
  change l < 3 at hi
  have h : p ∈ J12a.band N l := mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩
  rw [BD11.band_eq hn (by omega)] at h
  have e : ∀ j ∈ range 4, Tables.edges.getD j 0 = edge (3*j) := by decide +kernel
  unfold Range52.edge at h
  rw [e l (mem_range.mpr (by omega)), e (l+1) (mem_range.mpr (by omega)),
    show 3*(l+1) = 3*l+2+1 by omega] at h
  obtain ⟨hh,hd⟩ := mem_filter.mp h
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hh
  by_cases h1 : p ∈ primes (Cut.z N (edge (3*l+1)))
  · exact ⟨3*l,mem_range.mpr (by omega),mem_filter.mpr ⟨mem_sdiff.mpr ⟨h1,hl⟩,hd⟩⟩
  by_cases h2 : p ∈ primes (Cut.z N (edge (3*l+2)))
  · exact ⟨3*l+1,mem_range.mpr (by omega),mem_filter.mpr ⟨mem_sdiff.mpr ⟨h2,h1⟩,hd⟩⟩
  exact ⟨3*l+2,mem_range.mpr (by omega),mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,h2⟩,hd⟩⟩

private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (hi : i < 9) (hp : p ∈ tile N i) :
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

private theorem factor (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9)
    (hp : p ∈ tile N i) (hq : q ∈ tile N j) (hne : p ≠ q) :
    Kernel53.factor true N ordinary (radius N {p,q}) ≤ plane i j (gap N i p) (gap N j q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (BD05.early_prime N p (tile_early hn hi hp)).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (BD05.early_prime N q (tile_early hn hj hq)).pos
  obtain ⟨hx,hx'⟩ := gap_bounds hn hi hp
  obtain ⟨hy,hy'⟩ := gap_bounds hn hj hq
  have h := interpolate hi hj hx hx' hy hy'
  have hr := (Rat.cast_le (K := ℝ)).mpr
    (table i (mem_range.mpr hi) j (mem_range.mpr hj)).2.2.2.2.2.2.2.2.1
  unfold stepQ at hr
  push_cast at hr
  let t := (start i j:ℝ) - 11.49 * gap N i p - 11.49 * gap N j q
  have ht : 0 < t := by unfold t; linarith only [hx',hy',hr]
  have hd : (N:ℝ)^(0.499899 - (log p/log N + log q/log N)) ≤ radius N {p,q} := by
    rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul, rpow_sub h0, rpow_add h0,
      rpow_def_of_pos h0 (log p/log N), rpow_def_of_pos h0 (log q/log N),
      mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne', exp_log hp',exp_log hq']
  refine (BL07.ordinary_le hn hd ht ?_ le_rfl).trans h
  unfold t start gap ordinary
  push_cast
  exact le_of_eq (by ring)

/-- The first logarithmic moment has the length of the band as its main term. -/
private theorem moment (hn : threshold ≤ N) (hi : i < 9) :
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

private def width (i : ℕ) : ℚ :=
  (([66321307,62520357,58840501,46520016,44451763,38384244,40989345,39375166,37883318] : List ℕ).getD i 0 : ℚ) / 10^9

private def minor (x : ℚ) : ℚ := ∑ j ∈ range 10, x^j / (j.factorial : ℚ)

private theorem certified : ∀ j ∈ range 9, 0 ≤ width j - 1/10^12 ∧
    edge (j+1) / edge j ≤ minor (width j - 1/10^12) := by
  decide +kernel

/-- Each rational upper bound is certified by a lower Taylor bound for exp. -/
private theorem tile_upper (hn : threshold ≤ N) (hi : i < 9) :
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

private theorem certificate : ∀ j ∈ range 9,
    let x := width j - 2/10^9 + 2/10^12
    0 ≤ x ∧ x ≤ 1 ∧ major x ≤ edge (j+1) / edge j := by
  decide +kernel

/-- The upper and lower numerical estimates use the same table, with
a gap of two billionths in every band. -/
private theorem tile_lower (hn : threshold ≤ N) (hi : i < 9) :
    (width i:ℝ) - 2/10^9 ≤ ∑ p ∈ tile N i, 1/((p:ℝ)-1) := by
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
private def limit (i : ℕ) : ℚ :=
  spanQ i + 1/10^12 - edge i * (width i - 2/10^9)

private theorem moments_bound (hn : threshold ≤ N) (hi : i < 9) :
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

private def piece (N i j : ℕ) (x : ℕ × ℕ) :=
  (fee i j:ℝ) * plane i j (gap N i x.1) (gap N j x.2) * Z13.a x.1 * Z13.a x.2

private def grid := range 9 ×ˢ range 9
private def entry (N : ℕ) (x y : ℕ × ℕ) :=
  if x ∈ tile N y.1 ×ˢ tile N y.2 then piece N y.1 y.2 x else 0
private def weight (N : ℕ) (x : ℕ × ℕ) := ∑ y ∈ grid, entry N x y

private theorem coeffs (hi : i < 9) (hj : j < 9) :
    0 ≤ (fee i j:ℝ) ∧ 0 ≤ (A i j:ℝ) ∧ 0 ≤ (B i j:ℝ) ∧
      0 ≤ (C i j:ℝ) ∧ 0 ≤ (D i j:ℝ) := by
  obtain ⟨hf,ha,hb,hc,hd,_⟩ := table i (mem_range.mpr hi) j (mem_range.mpr hj)
  exact ⟨by exact_mod_cast hf, by exact_mod_cast ha, by exact_mod_cast hb,
    by exact_mod_cast hc, by exact_mod_cast hd⟩

private theorem entry_nonneg (hn : threshold ≤ N) (x y : ℕ × ℕ) (hy : y ∈ grid) :
    0 ≤ entry N x y := by
  obtain ⟨hi,hj⟩ := mem_product.mp hy
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  unfold entry
  split
  · rename_i hx
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    have hu := (gap_bounds hn hi hp).1
    have hv := (gap_bounds hn hj hq).1
    obtain ⟨hf,ha,hb,hc,hd⟩ := coeffs hi hj
    refine mul_nonneg (mul_nonneg (mul_nonneg hf ?_)
      (Article169.BF15.local_nonneg (tile_early hn hi hp)))
      (Article169.BF15.local_nonneg (tile_early hn hj hq))
    unfold plane
    positivity
  · exact le_rfl

private theorem pair_point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ early N) (hq : q ∈ early N) (hne : p ≠ q) :
    rate N {p,q} * Article169.BF15.main N {p,q} ≤
      (T09.X N * Q11.density (small N ordinary)) * weight N (p,q) := by
  obtain ⟨i,hi,hp'⟩ := covers hn hp
  obtain ⟨j,hj,hq'⟩ := covers hn hq
  have he' := single_le_sum (entry_nonneg hn (p,q))
    (show (i,j) ∈ grid from mem_product.mpr ⟨hi,hj⟩)
  change (if (p,q) ∈ tile N i ×ˢ tile N j then piece N i j (p,q) else 0) ≤ _ at he'
  rw [ite_eq_left (mem_product.mpr ⟨hp',hq'⟩)] at he'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he'
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le))
  have h := factor hn (mem_range.mp hi) (mem_range.mp hj) hp' hq' hne
  have hprice := mul_le_mul_of_nonneg_left h
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  rw [mul_assoc (T09.X N) _ (Kernel53.factor _ _ _ _)] at hprice
  have hv : (1:ℝ) / (modulus {p,q}).totient = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact BD05.early_prime N _ hp
      · rw [mem_singleton.mp hr]
        exact BD05.early_prime N _ hq
    rw [← Z13.rho_eq pr, Y05.rho, prod_pair hne]
  have hh : Article169.BF15.main N {p,q} = scalar N (radius N {p,q}) * (1 / ((modulus {p,q}).totient:ℝ)) := by
    unfold Article169.BF15.main Ideal53.price scalar
    ring
  rw [hh,hv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprice (mul_nonneg (Article169.BF15.local_nonneg hp)
    (Article169.BF15.local_nonneg hq))) (rate_bounds _ _).1).trans_eq ?_
  rw [BN04.pair hne, (mem_filter.mp (tile_band hn (mem_range.mp hi) hp')).2,
    (mem_filter.mp (tile_band hn (mem_range.mp hj) hq')).2]
  simp only [piece,fee,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  ring

/-- The two orientations of each pair occur in a single fiber. The diagonal
is discarded only after the comparison with nonnegative weights. -/
private theorem ordered (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ t ∈ duo N, rate N t * Article169.BF15.main N t) ≤
      (T09.X N * Q11.density (small N ordinary)) * ∑ x ∈ early N ×ˢ early N, weight N x := by
  let S := early N ×ˢ early N
  let f := fun x : ℕ × ℕ => (T09.X N * Q11.density (small N ordinary)) * weight N x
  let g := fun x : ℕ × ℕ => ({x.1,x.2} : Finset ℕ)
  have hn0 : ∀ x ∈ S, 0 ≤ f x := fun x _ => mul_nonneg
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le) (sum_nonneg (entry_nonneg hn x))
  rw [mul_sum, mul_sum]
  refine le_trans (b := ∑ t ∈ duo N, ∑ x ∈ S with g x = t, f x) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun x => g x = {p,q}) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub
      (fun x h _ => hn0 x (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul]
    refine add_le_add (pair_point hn he hp hq hpq) ?_
    rw [pair_comm p q]
    exact pair_point hn he hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x h _ => hn0 x h

private def budget (i j : ℕ) : ℚ :=
  fee i j * ((A i j * width i + B i j * limit i) * width j +
    (C i j * width i + D i j * limit i) * limit j)

private theorem rectangle (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9) :
    (∑ q ∈ tile N j, ∑ p ∈ tile N i, piece N i j (p,q)) ≤ (budget i j:ℝ) := by
  have he :
      (∑ q ∈ tile N j, ∑ p ∈ tile N i, piece N i j (p,q)) =
      (fee i j:ℝ) * (((A i j:ℝ)*zero N i + (B i j:ℝ)*first N i)*zero N j +
        ((C i j:ℝ)*zero N i + (D i j:ℝ)*first N i)*first N j) := by
    unfold zero first
    rw [mul_sum (s := tile N j),mul_sum (s := tile N j),← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [mul_sum,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    simp only [piece,plane]
    ring
  rw [he]
  obtain ⟨hf,ha,hb,hc,hd⟩ := coeffs hi hj
  obtain ⟨hi0,hiu,hi1,hiv⟩ := moments_bound hn hi
  obtain ⟨hj0,hju,hj1,hjv⟩ := moments_bound hn hj
  unfold budget
  push_cast
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu ha)
      (mul_le_mul_of_nonneg_left hiv hb)) hju hj0
        (add_nonneg (mul_nonneg ha (hi0.trans hiu)) (mul_nonneg hb (hi1.trans hiv))))
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu hc)
      (mul_le_mul_of_nonneg_left hiv hd)) hjv hj1
        (add_nonneg (mul_nonneg hc (hi0.trans hiu)) (mul_nonneg hd (hi1.trans hiv))))) hf

/-- The 81 oriented rectangles cover every unordered pair in both directions. -/
private theorem numeric :
    (∑ i ∈ range 9, ∑ j ∈ range 9, budget i j) ≤ 2 * (0.48823798429 : ℚ) := by
  decide +kernel

private theorem mass (hn : threshold ≤ N) :
    (∑ x ∈ early N ×ˢ early N, weight N x) ≤ 2 * 0.48823798429 := by
  have h := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at h
  norm_num only [Rat.cast_ofScientific] at h ⊢
  unfold weight grid
  rw [sum_comm, sum_product]
  refine le_trans ?_ h
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  change (∑ x ∈ early N ×ˢ early N,
    if x ∈ tile N i ×ˢ tile N j then piece N i j x else 0) ≤ _
  have hs : tile N i ×ˢ tile N j ⊆ early N ×ˢ early N :=
    fun x hx => mem_product.mpr ⟨tile_early hn (mem_range.mp hi) (mem_product.mp hx).1,
      tile_early hn (mem_range.mp hj) (mem_product.mp hx).2⟩
  rw [← sum_filter, show (early N ×ˢ early N).filter (· ∈ tile N i ×ˢ tile N j) =
    tile N i ×ˢ tile N j by
      ext x
      rw [mem_filter, and_iff_right_of_imp (fun h => hs h)], sum_product, sum_comm]
  exact rectangle hn (mem_range.mp hi) (mem_range.mp hj)

theorem main_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ duo N, rate N t * Ideal53.price true N (modulus t) ordinary (radius N t) (T09.X N)) ≤
      0.48823798429 * (T09.X N * Q11.density (small N ordinary)) := by
  have h := mul_le_mul_of_nonneg_right (mass hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  change (∑ t ∈ duo N, rate N t * Article169.BF15.main N t) ≤ _
  linarith only [ordered hn he,h]

/-- All pair prices use the same bound for the distribution error. -/
theorem density_bound (hn : threshold ≤ N) (he : Even N) :
    weighted N ≤ 0.48823798429 * (T09.X N * Q11.density (small N ordinary)) +
      198 * totalErr N := by
  have herr : (∑ t ∈ duo N, rate N t * Article169.BF15.err N t) ≤ 198 * totalErr N := by
    have h := mul_le_mul_of_nonneg_left (Article169.BF15.error hn he) (by norm_num : (0:ℝ) ≤ 11)
    rw [mul_sum] at h
    refine le_trans (sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_right (rate_bounds N t).2 (show 0 ≤ Article169.BF15.err N t from abs_nonneg _)) ?_
    exact h.trans_eq (by ring)
  refine le_trans ?_ (add_le_add (main_bound hn he) herr)
  rw [← sum_add_distrib]
  unfold weighted
  refine sum_le_sum fun t _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (rate_bounds N t).1
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (radius N t)).2.trans ?_
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_abs_self _

/-- Bound the reduced pair tariff using the nine-window grid. -/
theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    Base58.weighted N ≤ 6.29941882132 * H N + 198 * totalErr N := by
  refine (density_bound hn he).trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left (Integrated56.product hn he)
    (by norm_num : (0:ℝ) ≤ 0.48823798429)).trans (by linarith only [P13.hpos (above hn)])

end Article169.BN05
