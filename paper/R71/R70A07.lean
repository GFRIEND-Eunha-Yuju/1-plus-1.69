import Coupled69
import Rows68

/-! Sharpen the ordinary [0,4] observation. The two meshes share a step
except at the left boundary of band zero. Thus the 161 × 81 vertices
require only 321 distinct logarithmic evaluations. R66A04 supplies the
secant estimate and the pointwise comparison at the actual product radius.
All tabulated integers are lower proposals checked by the kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 11000
open scoped Classical

namespace Article169.R70A07
open Finset Real Filter Sift Anchor57 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ11.arg Article169.BQ11.F Article169.BQ11.poly
  Article169.BQ11.poly_le Article169.BQ11.axis Article169.BQ11.neq
  Article169.BQ11.product_eq Article169.BQ11.main Article169.BQ11.ideal from Route60.Q11
open private Article169.BD11.poly from Route55.D11
open private Article169.R66A04.window Article169.R66A04.rate Article169.R66A04.size4
  Article169.R66A04.prime Article169.R66A04.factor from R66A04
attribute [local irreducible] Mertens52.eps
variable {N p q i j : ℕ}

local notation "F" => Article169.BQ11.F
local notation "arg" => Article169.BQ11.arg
local notation "axis" => Article169.BQ11.axis

private def steps (i : ℕ) := if i = 0 then 160 else 80
private def g (i k : ℕ) : ℚ :=
  if i = 0 then (if k = 0 then 100/1149 else 0.087 + k * 0.009/80)
  else 0.14275 + k * 0.009/80
private def node (i k : ℕ) : ℝ := g i k

/-- Round down the log ratio at scale 10¹⁴, reserving 201 units for
the interval error and the exponential remainder. -/
private def mass (i k : ℕ) : ℚ :=
  (((if i = 0 then
      [92219964115, 129060030619, 128893680372, 128727758403, 128562263060,
       128397192700, 128232545688, 128068320398, 127904515211, 127741128517,
       127578158714, 127415604210, 127253463418, 127091734762, 126930416671,
       126769507585, 126609005949, 126448910219, 126289218857, 126129930331,
       125971043121, 125812555710, 125654466593, 125496774270, 125339477248,
       125182574043, 125026063178, 124869943183, 124714212596, 124558869961,
       124403913832, 124249342766, 124095155331, 123941350100, 123787925653,
       123634880579, 123482213472, 123329922933, 123178007572, 123026466003,
       122875296848, 122724498736, 122574070304, 122424010192, 122274317050,
       122124989534, 121976026306, 121827426034, 121679187393, 121531309065,
       121383789738, 121236628106, 121089822869, 120943372735, 120797276416,
       120651532633, 120506140110, 120361097579, 120216403778, 120072057450,
       119928057347, 119784402222, 119641090839, 119498121965, 119355494374,
       119213206844, 119071258161, 118929647117, 118788372508, 118647433136,
       118506827809, 118366555343, 118226614555, 118087004271, 117947723321,
       117808770542, 117670144774, 117531844866, 117393869669, 117256218041,
       117118888845, 116981880950, 116845193229, 116708824561, 116572773831,
       116437039928, 116301621747, 116166518186, 116031728152, 115897250554,
       115763084307, 115629228330, 115495681549, 115362442895, 115229511300,
       115096885706, 114964565057, 114832548302, 114700834396, 114569422298,
       114438310972, 114307499385, 114176986512, 114046771331, 113916852824,
       113787229978, 113657901786, 113528867243, 113400125351, 113271675115,
       113143515546, 113015645657, 112888064468, 112760771002, 112633764287,
       112507043355, 112380607243, 112254454991, 112128585645, 112002998253,
       111877691871, 111752665554, 111627918367, 111503449374, 111379257646,
       111255342259, 111131702290, 111008336822, 110885244943, 110762425743,
       110639878317, 110517601764, 110395595187, 110273857693, 110152388392,
       110031186399, 109910250834, 109789580817, 109669175477, 109549033942,
       109429155347, 109309538830, 109190183531, 109071088597, 108952253177,
       108833676422, 108715357489, 108597295539, 108479489735, 108361939244,
       108244643238, 108127600890, 108010811379, 107894273887, 107777987598,
       107661951702, 107546165389, 107430627857, 107315338304, 107200295932]
    else
      [78778068558, 78716057565, 78654144120, 78592327994, 78530608956,
       78468986780, 78407461236, 78346032098, 78284699139, 78223462133,
       78162320856, 78101275084, 78040324592, 77979469157, 77918708559,
       77858042574, 77797470983, 77736993564, 77676610099, 77616320370,
       77556124156, 77496021243, 77436011412, 77376094447, 77316270133,
       77256538256, 77196898602, 77137350956, 77077895106, 77018530840,
       76959257947, 76900076216, 76840985436, 76781985399, 76723075895,
       76664256716, 76605527654, 76546888503, 76488339056, 76429879108,
       76371508453, 76313226888, 76255034207, 76196930209, 76138914690,
       76080987449, 76023148284, 75965396995, 75907733380, 75850157242,
       75792668381, 75735266599, 75677951697, 75620723479, 75563581749,
       75506526310, 75449556968, 75392673527, 75335875793, 75279163573,
       75222536673, 75165994902, 75109538068, 75053165978, 74996878444,
       74940675274, 74884556279, 74828521270, 74772570058, 74716702457,
       74660918278, 74605217334, 74549599441, 74494064411, 74438612061,
       74383242205, 74327954660, 74272749241, 74217625767, 74162584055] : List ℕ).getD k 0 : ℚ) / 10^14)
private def spanQ (i k : ℕ) := g i (k+1) - g i k
private def limQ (i k : ℕ) := spanQ i k + 1/10^12 - g i k * mass i k
private def rW (i k : ℕ) := limQ i k / spanQ i k
private def lW (i k : ℕ) := mass i k - rW i k
private def top (i : ℕ) : ℚ := if i = 0 then 0.105 else 0.15175

private theorem data : ∀ i ∈ ({0,4} : Finset ℕ), ∀ k ∈ range (steps i),
    0.01 ≤ g i k ∧ g i k < g i (k+1) ∧ g i (k+1) ≤ top i ∧ top i ≤ 1 ∧
    0 ≤ lW i k ∧ 0 ≤ rW i k ∧ 0 ≤ mass i k + 2/10^12 ∧ mass i k + 2/10^12 ≤ 1 ∧
    Article169.BD11.poly (mass i k + 2/10^12) ≤ g i (k+1) / g i k := by
  decide +kernel

variable {k : ℕ}
private theorem endpoints (hi : i ∈ ({0,4} : Finset ℕ)) (hk : k < steps i) :
    0.01 ≤ node i k ∧ node i k < node i (k+1) ∧ node i (k+1) ≤ (top i:ℝ) ∧
      (top i:ℝ) ≤ 1 := by
  obtain ⟨ha,hb,hc,hd,_⟩ := data i hi k (mem_range.mpr hk)
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  push_cast at ha'
  exact ⟨ha',Rat.cast_lt.mpr hb,Rat.cast_le.mpr hc,by exact_mod_cast hd⟩

private def tile (N i k : ℕ) :=
  (primes (Cut.z N (node i (k+1))) \ primes (Cut.z N (node i k))).filter
    (fun p ↦ ¬ p ∣ N)

private theorem tile_lower (hn : threshold ≤ N) (hi : i ∈ ({0,4} : Finset ℕ))
    (hk : k < steps i) : (mass i k:ℝ) ≤ ∑ p ∈ tile N i k, Z13.a p := by
  obtain ⟨_,_,_,_,_,_,l,u,h⟩ := data i hi k (mem_range.mpr hk)
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  unfold Article169.BD11.poly at h'
  push_cast at l' u' h'
  obtain ⟨ha,hb,hc,hd⟩ := endpoints hi hk
  have ha0 : 0 < node i k := by linarith only [ha]
  refine le_trans ?_ (BD11.interval_lower hn ha hb.le (hc.trans hd))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (div_pos (ha0.trans hb) ha0)]
  exact (Real.exp_bound' l' u' (n:=10) (by decide)).trans h'

private theorem location (hn : threshold ≤ N) (hp : p ∈ tile N i k) :
    node i k ≤ V04.size N p ∧ V04.size N p ≤ node i (k+1) ∧ 0 ≤ Z13.a p := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hpr := (mem_filter.mp hr).2
  have hp0 : Cut.z N (node i k) ≤ p := le_of_not_gt fun h ↦
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold V04.size
  rw [le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),← log_rpow h0,← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hp0),
    log_le_log (by exact_mod_cast hpr.pos) (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le,
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hpr.one_le))⟩

/-- The endpoint rounding argument of Route58.N05.moment on either new grid. -/
private theorem moment (hn : threshold ≤ N) (hi : i ∈ ({0,4} : Finset ℕ))
    (hk : k < steps i) :
    (∑ q ∈ tile N i k, (log q / log N) / ((q:ℝ)-1)) ≤
      (node i (k+1) : ℝ) - node i k + 1/10^12 := by
  let a : ℝ := node i k
  let b : ℝ := node i (k+1)
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  obtain ⟨ha,hab,_⟩ := endpoints hi hk
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab.le)) 1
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
  have sub : tile N i k ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ tile N i k, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]


private def initial (N i k : ℕ) :=
  (primes (Cut.z N (node i k))).filter (fun p ↦ ¬ p ∣ N)

private theorem partition (hn : threshold ≤ N) (hi : i ∈ ({0,4} : Finset ℕ))
    (f : ℕ → ℝ) :
    (∑ p ∈ J12a.band N i, f p) = ∑ k ∈ range (steps i), ∑ p ∈ tile N i k, f p := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have sub {l u : ℕ} (h : node i l ≤ node i u) : initial N i l ⊆ initial N i u := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))),hp⟩,hd⟩
  have swap (a b : Finset ℕ) :
      (a \ b).filter (fun p ↦ ¬ p ∣ N) =
      a.filter (fun p ↦ ¬ p ∣ N) \ b.filter (fun p ↦ ¬ p ∣ N) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  have ends : node i 0 = Range52.edge i ∧ node i (steps i) = Range52.edge (i+1) := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [node,g,steps,Range52.edge,Tables.edges,List.getD]
  have hu : i < 16 := by simp only [mem_insert,mem_singleton] at hi; omega
  have all : node i 0 ≤ node i (steps i) := by
    rw [ends.1,ends.2]
    exact (BL09.endpoints hu).2
  let S := fun j ↦ ∑ p ∈ initial N i j, f p
  have eq (k : ℕ) (hk : k ∈ range (steps i)) :
      (∑ p ∈ tile N i k, f p) = S (k+1) - S k := by
    rw [tile,swap]
    exact sum_sdiff_eq_sub (sub (endpoints hi (mem_range.mp hk)).2.1.le)
  rw [sum_congr rfl eq, sum_range_sub, BD11.band_eq hn hu, ← ends.1, ← ends.2, swap]
  exact sum_sdiff_eq_sub (sub all)

private def quad (i : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (steps i), ((lW i k:ℝ) * f k + (rW i k:ℝ) * f (k+1))

private def quadQ (i : ℕ) (f : ℕ → ℚ) :=
  ∑ k ∈ range (steps i), (lW i k * f k + rW i k * f (k+1))

private theorem quad_mono (hi : i ∈ ({0,4} : Finset ℕ)) {f h : ℕ → ℝ}
    (hof : ∀ k, k ≤ steps i → f k ≤ h k) : quad i f ≤ quad i h := by
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨_,_,_,_,hl,hr,_⟩ := data i hi k hk
  exact add_le_add (mul_le_mul_of_nonneg_left (hof k (mem_range.mp hk).le)
    (Rat.cast_nonneg.mpr hl)) (mul_le_mul_of_nonneg_left
    (hof (k+1) (mem_range.mp hk)) (Rat.cast_nonneg.mpr hr))

private theorem quadrature (hn : threshold ≤ N) (hi : i ∈ ({0,4} : Finset ℕ)) {x : ℝ}
    (hx : x + (top i:ℝ) ≤ 0.269) :
    quad i (fun k ↦ F x (node i k)) ≤ axis N i (F x) := by
  rw [Article169.BQ11.axis, partition hn hi]
  refine sum_le_sum fun k h ↦ ?_
  have hk := mem_range.mp h
  obtain ⟨ha,hab,hb,_⟩ := endpoints hi hk
  have h0 := tile_lower hn hi hk
  have h1 : (∑ p ∈ tile N i k, (V04.size N p - node i k) * Z13.a p) ≤ (limQ i k:ℝ) := by
    have hh := sub_le_sub (moment hn hi hk)
      (mul_le_mul_of_nonneg_left h0 (by linarith only [ha] : 0 ≤ node i k))
    unfold limQ spanQ
    push_cast
    simp only [sub_mul,sum_sub_distrib,← mul_sum]
    unfold Z13.a V04.size
    simp only [mul_one_div]
    exact hh
  unfold lW rW
  rw [Rat.cast_sub,Rat.cast_div,show (spanQ i k:ℝ) = node i (k+1)-node i k from Rat.cast_sub _ _]
  exact Article169.R66A04.window hab (by linarith only [hx,hb]) h0 h1 (fun _ hp ↦ location hn hp)

private theorem constant_lower : 3.562144747 ≤ cBuchstab := by
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721564) 13).trans
    (exp_le_exp.mpr BD10.gamma_lower)
  unfold cBuchstab
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  norm_num [Finset.sum_range_succ, Nat.factorial]

-- Keys 0 through 80 use the exact left endpoint. Remaining keys are diagonals.
private def key (i j : ℕ) := if i = 0 then j else 80 + i + j
private def abscissa (k : ℕ) : ℚ :=
  if k ≤ 80 then 100/1149 + 0.14275 + k * 0.009/80
  else 0.22975 + ((k:ℚ) - 80) * 0.009/80
private def param (k : ℕ) : ℚ := (0.499899 - abscissa k)*11.49
private def value (k : ℕ) : ℚ :=
  (([85353292973854, 85318280605330, 85283195623393, 85248037883732, 85212807241693,
       85177503552286, 85142126670177, 85106676449689, 85071152744804, 85035555409156,
       84999884296037, 84964139258391, 84928320148815, 84892426819557, 84856459122517,
       84820416909243, 84784300030933, 84748108338433, 84711841682234, 84675499912475,
       84639082878938, 84602590431050, 84566022417879, 84529378688137, 84492659090175,
       84455863471983, 84418991681193, 84382043565071, 84345018970522, 84307917744084,
       84270739731933, 84233484779877, 84196152733354, 84158743437438, 84121256736830,
       84083692475860, 84046050498490, 84008330648306, 83970532768520, 83932656701970,
       83894702291119, 83856669378052, 83818557804475, 83780367411717, 83742098040723,
       83703749532061, 83665321725913, 83626814462079, 83588227579975, 83549560918631,
       83510814316687, 83471987612399, 83433080643633, 83394093247863, 83355025262173,
       83315876523254, 83276646867405, 83237336130528, 83197944148130, 83158470755321,
       83118915786813, 83079279076920, 83039560459552, 82999759768221, 82959876836035,
       82919911495696, 82879863579505, 82839732919353, 82799519346725, 82759222692698,
       82718842787938, 82678379462701, 82637832546830, 82597201869755, 82556487260492,
       82515688547640, 82474805559382, 82433838123481, 82392786067284, 82351649217714,
       82310427401273, 85328309930530, 85293245748129, 85258108849345, 85222899089624,
       85187616324071, 85152260407452, 85116831194187, 85081328538357, 85045752293694,
       85010102313590, 84974378451087, 84938580558882, 84902708489323, 84866762094410,
       84830741225791, 84794645734766, 84758475472280, 84722230288927, 84685910034946,
       84649514560222, 84613043714283, 84576497346300, 84539875305088, 84503177439099,
       84466403596430, 84429553624813, 84392627371619, 84355624683857, 84318545408171,
       84281389390840, 84244156477776, 84206846514526, 84169459346265, 84131994817803,
       84094452773576, 84056833057652, 84019135513722, 83981359985108, 83943506314755,
       83905574345233, 83867563918734, 83829474877074, 83791307061690, 83753060313636,
       83714734473589, 83676329381841, 83637844878303, 83599280802499, 83560636993570,
       83521913290269, 83483109530961, 83444225553623, 83405261195843, 83366216294816,
       83327090687345, 83287884209843, 83248596698324, 83209227988408, 83169777915321,
       83130246313888, 83090633018536, 83050937863291, 83011160681780, 82971301307226,
       82931359572448, 82891335309861, 82851228351474, 82811038528888, 82770765673298,
       82730409615486, 82689970185827, 82649447214282, 82608840530400, 82568149963313,
       82527375341742, 82486516493988, 82445573247936, 82404545431050, 82363432870375,
       82322235392535, 82280952823730, 82239584989737, 82198131715907, 82156592827164,
       82114968148007, 82073257502503, 82031460714290, 81989577606574, 81947608002131,
       81905551723298, 81863408591981, 81821178429648, 81778861057329, 81736456295615,
       81693963964656, 81651383884162, 81608715873399, 81565959751188, 81523115335906,
       81480182445481, 81437160897395, 81394050508680, 81350851095915, 81307562475229,
       81264184462298, 81220716872340, 81177159520121, 81133512219946, 81089774785663,
       81045947030658, 81002028767858, 80958019809725, 80913919968257, 80869729054986,
       80825446880978, 80781073256829, 80736607992667, 80692050898147, 80647401782452,
       80602660454291, 80557826721898, 80512900393028, 80467881274959, 80422769174491,
       80377563897940, 80332265251140, 80286873039443, 80241387067713, 80195807140328,
       80150133061178, 80104364633662, 80058501660688, 80012543944673, 79966491287537,
       79920343490707, 79874100355109, 79827761681173, 79781327268830, 79734796917506,
       79688170426125, 79641447593107, 79594628216365, 79547712093305, 79500699020822,
       79453588795302, 79406381212617, 79359076068126, 79311673156673, 79264172272583,
       79216573209664, 79168875761205, 79121079719969, 79073184878200, 79025191027614,
       78977097959404, 78928905464231, 78880613332228, 78832221352998, 78783729315608,
       78735137008594, 78686444219952, 78637650737145, 78588756347091, 78539760836171,
       78490663990222, 78441465594536, 78392165433860, 78342763292393, 78293258953784,
       78243652201132, 78193942816982, 78144130583325, 78094215281597, 78044196692674,
       77994074596874, 77943848773955, 77893519003109, 77843085062964, 77792546731585,
       77741903786463, 77691156004525, 77640303162122, 77589345035033, 77538281398463,
       77487112027038, 77435836694807, 77384455175237, 77332967241214, 77281372665040,
       77229671218428, 77177862672508, 77125946797818, 77073923364303, 77021792141317,
       76969552897620, 76917205401373, 76864749420138, 76812184720878, 76759511069953,
       76706728233118, 76653835975524, 76600834061710, 76547722255609, 76494500320539,
       76441168019208, 76387725113704, 76334171365499, 76280506535448, 76226730383781,
       76172842670107, 76118843153407, 76064731592038, 76010507743725, 75956171365563,
       75901722214014, 75847160044905, 75792484613424, 75737695674122, 75682792980907,
       75627776287046, 75572645345158, 75517399907217, 75462039724547, 75406564547820,
       75350974127055, 75295268211617, 75239446550211, 75183508890884, 75127454981022,
       75071284567344, 75014997395907, 74958593212098, 74902071760634, 74845432785561,
       74788676030249, 74731801237393, 74674808149008, 74617696506429, 74560466050309,
       74503116520614] : List ℕ).getD k 0 : ℚ) / 10^14
private def sample (i j : ℕ) := value (key i j)
private def integralQ : ℚ := quadQ 0 fun i ↦ quadQ 4 (sample i)

private theorem vertices : ∀ k ∈ range 321,
    2 ≤ param k ∧ param k ≤ 4 ∧ value k + 1/10^10 ≤
      3.562144747 * Article169.BQ11.poly (param k) / param k := by
  decide +kernel

private theorem numeric : 0.11933475260758 ≤ 12.9023389317 * integralQ := by
  decide +kernel

private theorem sample_le (hi : i ≤ steps 0) (hj : j ≤ steps 4) :
    (sample i j:ℝ) ≤ F (node 0 i) (node 4 j) := by
  change i ≤ 160 at hi
  change j ≤ 80 at hj
  have hk : key i j < 321 := by unfold key; split <;> omega
  have heq : abscissa (key i j) = g 0 i + g 4 j := by
    by_cases h : i = 0
    · subst i
      simp only [key, ite_true, abscissa, ite_eq_left hj, g, Nat.cast_zero]
      norm_num
      ring
    · have ht : ¬ (80+i+j ≤ 80) := by omega
      simp [key, abscissa, h, ht, g]
      ring
  obtain ⟨hl,hu,h⟩ := vertices _ (mem_range.mpr hk)
  unfold sample
  have hl' : 2 ≤ (param (key i j):ℝ) := by exact_mod_cast hl
  have hu' : (param (key i j):ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  rw [Article169.BQ11.F, show arg (node 0 i) (node 4 j) = (param (key i j):ℝ) by
    unfold node Article169.BQ11.arg param
    rw [heq]
    push_cast
    rfl, buchstabf_eq_on_2_4 _ hl' hu', le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl') (by norm_num :
    (0:ℝ) ≤ 3.562144747)).trans (mul_le_mul_of_nonneg_right constant_lower
      (log_nonneg (by linarith only [hl'])))

private theorem integrated (hn : threshold ≤ N) :
    (integralQ:ℝ) ≤ axis N 4 (fun y ↦ axis N 0 (F y)) := by
  have h0 : 0 ∈ ({0,4} : Finset ℕ) := by decide
  have h4 : 4 ∈ ({0,4} : Finset ℕ) := by decide
  have eq : (integralQ:ℝ) =
      quad 0 (fun i ↦ quad 4 (fun j ↦ (sample i j:ℝ))) := by
    simp only [integralQ,quadQ,quad,Rat.cast_sum,Rat.cast_add,Rat.cast_mul]
  rw [eq]
  calc
    _ ≤ quad 0 (fun i ↦ quad 4 (fun j ↦ F (node 0 i) (node 4 j))) :=
      quad_mono h0 fun _ hi ↦ quad_mono h4 fun _ hj ↦ sample_le hi hj
    _ ≤ quad 0 (fun i ↦ axis N 4 (F (node 0 i))) := by
      refine quad_mono h0 fun i hi ↦ quadrature hn h4 ?_
      have cert : ∀ k ∈ range 161, g 0 k + top 4 ≤ 0.269 := by decide +kernel
      change i ≤ 160 at hi
      have h := (Rat.cast_le (K := ℝ)).mpr (cert i (mem_range.mpr (by omega)))
      push_cast at h
      exact h
    _ = axis N 4 (fun y ↦ quad 0 (fun i ↦ F (node 0 i) y)) := by
      unfold Article169.BQ11.axis quad
      simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (Article169.R66A04.rate hq)
      have h := quadrature hn h0 (x := V04.size N q) (by
        norm_num [top]
        linarith only [(Article169.R66A04.size4 hn hq).2])
      have symm (x y : ℝ) : F x y = F y x := by
        rw [Article169.BQ11.F, Article169.BQ11.F, Article169.BQ11.arg,
          Article169.BQ11.arg, add_comm x y]
      simpa only [symm (V04.size N q) (node 0 _)] using h

/-- Preserve the positive second term of the prime mass estimate. -/
theorem main_lower (hn : threshold ≤ N) (he : Even N) :
    0.11933475260758 * (H N + 0.99999999999 * (H N / log N)) ≤ R66A04.productMain N := by
  change _ ≤ Article169.BQ11.ideal N 4
  have hb := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at hc
  have hp := P13.hpos (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hu : 0 ≤ H N + 0.99999999999 * (H N / log N) := by positivity
  refine (mul_le_mul_of_nonneg_right hc hu).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul (R66A01.base_lower hn he) (integrated hn)
    (by linarith only [hc]) hb).trans ?_
  rw [Article169.BQ11.ideal,Article169.BQ11.product_eq N (by decide : 1 ≤ 4),
    sum_product,sum_comm,Article169.BQ11.axis,mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  rw [Article169.BQ11.axis,sum_mul,mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have hpq := Article169.BQ11.neq (by decide : 1 ≤ 4) hp hq
  have hf := mul_le_mul_of_nonneg_left (Article169.R66A04.factor hn hp hq) hb
  have hd : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [Article169.R66A04.prime hp,Article169.R66A04.prime hq]
    rw [← Z13.rho_eq pr,Y05.rho,prod_pair hpq]
  change _ ≤ Article169.BQ11.main N {p,q}
  rw [mul_assoc (F _ _),← hd,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq ?_
  unfold Article169.BQ11.main Ideal53.price
  ring

/-- Use only moduli whose late prime labels recover the row [0,4]. -/
def slice04 (N : ℕ) := (Wider51.slice N).filter fun m ↦
  Core53.labels (Tables.level N)
    (m.primeFactors.filter fun p ↦ ordinary ≤ V04.size N p) = [0,4]

def cost04 (N : ℕ) := ∑ m ∈ slice04 N, |Ux17.E N m|

theorem joint_cost (hn : threshold ≤ N) : cost04 N + R66A05.cost N ≤ totalErr N := by
  have hd : Disjoint (slice04 N) (R66A05.slice24 N) := by
    refine disjoint_left.mpr fun m hm h ↦ ?_
    have hbad : [0,4] = ([2,4] : List ℕ) :=
      (mem_filter.mp hm).2.symm.trans (R66A05.recover hn h)
    contradiction
  rw [cost04,R66A05.cost,← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
    (fun _ _ _ ↦ abs_nonneg _)

private theorem in_slice (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ bag N 4)
    {d : ℕ} (hd : d ∣ modulus (small N ordinary))
    (hu : (modulus t:ℝ) * d ≤ (N:ℝ)^(0.4999:ℝ)) :
    modulus t * d ∈ slice04 N := by
  have he := BM06.eligible hn (by decide : 4 < 16) ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos he hd,
    Nat.le_floor (by rw [Nat.cast_mul]; exact hu)⟩,(T02.coprime_mul he hd).symm⟩, ?_⟩
  rw [T02.recover he hd]
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).2

private theorem base_cost (hn : threshold ≤ N) :
    (∑ t ∈ bag N 4, |Ux17.E N (modulus t)|) ≤ cost04 N := by
  have hi : Set.InjOn modulus ↑(bag N 4) :=
    (T02.modulus_injOn N [0,4]).mono (BM06.eligible hn (by decide : 4 < 16))
  have hsub : (bag N 4).image modulus ⊆ slice04 N := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    rw [← Nat.mul_one (modulus t)]
    apply in_slice hn ht (one_dvd _)
    rw [Nat.cast_one,mul_one]
    have hl : 1 ≤ Kernel53.level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      ((BM15.support hn (by decide : 4 < 16) ht).trans
        (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  exact (sum_image (f := fun m ↦ |Ux17.E N m|) hi).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _))

open Kernel53 Ideal53 in
private theorem centered_cost (hn : threshold ≤ N) :
    (∑ t ∈ bag N 4, |test false N (modulus t) ordinary (BE07.radius N t) (realAP N) -
      Ux17.center false N (modulus t) ordinary (BE07.radius N t)|) ≤ cost04 N := by
  let P := (modulus (small N ordinary)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff false N ordinary (BE07.radius N x.1) x.2
  let lcmMap (x : Finset ℕ × ℕ) := Nat.lcm (modulus x.1) x.2
  let R := (bag N 4 ×ˢ P).filter fun x ↦ w x ≠ 0
  have hinj : Set.InjOn lcmMap (↑R : Set (Finset ℕ × ℕ)) := by
    apply (T02.lcm_injOn N [0,4]).mono
    intro x hx
    obtain ⟨ht,hq⟩ := mem_product.mp (mem_filter.mp (show x ∈ R from hx)).1
    exact mem_product.mpr ⟨BM06.eligible hn (by decide : 4 < 16) ht,hq⟩
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hsub : R.image lcmMap ⊆ slice04 N := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hd := (Nat.mem_divisors.mp hq).1
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd (BM06.eligible hn (by decide : 4 < 16) ht) hd).lcm_eq_mul]
    have hu := (T17.coeff_bounds (D := BE07.radius N t) hn ho false hq).2 hw
    exact in_slice hn ht hd ((mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans
      (Ux17.width_le hn (BM15.support hn (by decide : 4 < 16) ht)))
  calc
    _ ≤ ∑ x ∈ bag N 4 ×ˢ P, |w x * Ux17.E N (lcmMap x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht ↦ ?_
      rw [Ux17.test_eq (T02.eligible_separated (BM06.eligible hn (by decide : 4 < 16) ht))]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Ux17.E N (lcmMap x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx ↦ ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne ↦ hx (mem_filter.mpr ⟨h,ne⟩)),
        zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image lcmMap, |Ux17.E N m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (T17.coeff_bounds (D := BE07.radius N x.1) hn ho false
          (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)

theorem loss_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ bag N 4, BG08.loss N (BE07.radius N) t) ≤ (1 + 2/10^10000) * cost04 N := by
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add (centered_cost hn)
    (mul_le_mul_of_nonneg_left (base_cost hn) (by positivity : (0:ℝ) ≤ 2/10^10000)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (Ux04.beta_small hn he le_rfl _) (abs_nonneg _)

/-- The [0,4] rectangle pays for its own moduli once, regardless of mesh size. -/
theorem transfer (hn : threshold ≤ N) (he : Even N) :
    R66A04.productMain N - (1 + 2/10^10000) * cost04 N ≤
      Book52.obs N R66A04.row04 := by
  have h := BQ11.transfer hn he 4
  rw [ite_eq_right (by decide : (4:ℕ) ≠ 0), one_mul] at h
  exact (sub_le_sub le_rfl (loss_bound hn he)).trans (h.trans_eq (R66A04.block_eq hn))

theorem full_lower (hn : threshold ≤ N) (he : Even N) :
    0.11933475260758 * (H N + 0.99999999999 * (H N / log N)) -
      (1 + 2/10^10000) * cost04 N ≤ Book52.obs N R66A04.row04 :=
  (sub_le_sub (main_lower hn he) le_rfl).trans (transfer hn he)

private theorem round_error {x : ℝ} (hx : 0 ≤ x) :
    (1 + 2/10^10000) * x ≤ 1.000001 * x :=
  mul_le_mul_of_nonneg_right (by norm_num) hx

theorem local_lower (hn : threshold ≤ N) (he : Even N) :
    0.11933475260758 * H N - 1.000001 * cost04 N ≤ Book52.obs N R66A04.row04 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (div_nonneg
      (P13.hpos (above hn)).le hl.le))) (by norm_num)) ?_) (full_lower hn he)
  exact round_error (sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Convenient form for the signed ledger. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.11933475260758 * H N - 1.000001 * totalErr N ≤ Book52.obs N R66A04.row04 := by
  have h : 0 ≤ R66A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [local_lower hn he,joint_cost hn,h]

theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    0.11933475260757 * H N < Book52.obs N R66A04.row04 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [explicit_lower hn he, Band55.small_error hn hb, P13.hpos (above hn)]

/-- Existing [2,4] and [4,6] row estimates, with only [0,4] repriced. -/
theorem reserved (hn : threshold ≤ N) (he : Even N) :
    0.240740637110727 * H N - 5.220132 * totalErr N ≤ Tail66.reserve N := by
  have h : 0 ≤ R66A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have k : 0 ≤ cost04 N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Tail66.reserve
  linarith only [local_lower hn he,R66A05.explicit_lower hn he,R66A06.explicit_lower hn he,
    round_error h,h,k,joint_cost hn,P13.hpos (above hn)]

open Rows68 R64A15 in
/-- Use the original multiplicities, sharing the [0,4] and [2,4] error budget. -/
theorem actual (hn : threshold ≤ N) (he : Even N) (six : Bool) :
    Rows64.deficit N six ≤ remainder N six + 0.676864160191673 * H N + 12.566051 * totalErr N := by
  have h : 0 ≤ R66A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have k : 0 ≤ cost04 N := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [accounting, gap,show basic a = 10169978613197900 by decide,
    show basic b = 6286776744654700 by decide,show basic c = 4672160954549900 by decide,Budget.den]
  push_cast
  unfold a b c
  linarith only [local_lower hn he,R66A05.explicit_lower hn he,R66A06.explicit_lower hn he,
    round_error h,h,k,joint_cost hn,P13.hpos (above hn)]

#print axioms full_lower
#print axioms explicit_lower
#print axioms main
#print axioms joint_cost
#print axioms reserved
#print axioms actual
end Article169.R70A07
