import Coupled69

/-! Diagonal [0,0] at the product radius. Adapt the R66A08 tile and BQ08
secant proofs to 224 intervals. The logarithmic first moment uses a smaller
endpoint allowance. The node bounds use the R64A03 constant and sixteen odd
powers. The two-dimensional sum is evaluated in integer arithmetic after
certifying a common denominator for the endpoint weights. All table bounds
and the integer sum are checked by kernel reduction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.R70A08
open Finset Sift Real Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BM17.in_early from Route57.M17
open private Article169.BF15.local_nonneg from Route56.F15
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.axis Article169.BP17.size_bounds from Route59.P17
open private Article169.BQ16.diag_eq Article169.BQ16.acts from Route60.Q16
open private Article169.BQ08.band Article169.BQ08.D Article169.BQ08.arg
  Article169.BQ08.bounds Article169.BQ08.nonneg Article169.BQ08.secant
  Article169.BQ08.delta Article169.BQ08.F Article169.BQ08.weight
  Article169.BQ08.point from Route60.Q08
variable {N i j p : ℕ} {x : ℝ}

/-- A positive correction to the trapezoidal estimate in BD10. The cubic
Taylor polynomial for exp suffices to verify the step on the entire ray. -/
private theorem log_step (x : ℝ) (hx : 0 < x) :
    log (x+1) - log x ≤ 1 / x / 2 + 1 / (x+1) / 2 +
      1 / (12 * (x+1) * (x+2)) - 1 / (12 * x * (x+1)) := by
  let r := (6*x^2 + 15*x + 5) / (6*x*(x+1)*(x+2))
  have hr : 0 < r := by unfold r; positivity
  have eq : 1 / x / 2 + 1 / (x+1) / 2 +
      1 / (12 * (x+1) * (x+2)) - 1 / (12 * x * (x+1)) = r := by
    unfold r
    field_simp
    ring
  rw [eq, ← log_div (by positivity) hx.ne', log_le_iff_le_exp (by positivity)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg hr.le 4)
  norm_num [sum_range_succ, Nat.factorial]
  unfold r
  field_simp
  ring_nf
  exact le_of_sub_nonneg (by ring_nf; positivity)

private theorem gamma_bound (m : ℕ) :
    eulerMascheroniSeq m + 1 / ((m:ℝ)+1) / 2 +
      1 / (12 * ((m:ℝ)+1) * ((m:ℝ)+2)) ≤ eulerMascheroniConstant := by
  let f (j : ℕ) := eulerMascheroniSeq j + 1 / ((j:ℝ)+1) / 2 +
    1 / (12 * ((j:ℝ)+1) * ((j:ℝ)+2))
  have hmono : Monotone f := by
    refine monotone_nat_of_le_succ fun j ↦ ?_
    have h := log_step (j+1) (by positivity)
    unfold f eulerMascheroniSeq
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    rw [show (j:ℝ)+2 = j+1+1 by ring]
    simp only [one_div] at h ⊢
    linarith only [h]
  have hlim : Filter.Tendsto (fun j : ℕ ↦ eulerMascheroniConstant + 1 / ((j:ℝ)+1))
      Filter.atTop (nhds eulerMascheroniConstant) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add eulerMascheroniConstant
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.eventually_atTop.2 ⟨m,fun j hj ↦ (hmono hj).trans ?_⟩)
  refine add_le_add (BD10.gamma_correction j) (one_div_le_one_div_of_le (by positivity) ?_)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem gamma_tight : 0.5772156648918 ≤ eulerMascheroniConstant := by
  have hh : (82015904905677168 / 10^16 : ℚ) ≤ harmonic 2047 := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hh'
  have hl : log 2 ≤ 0.693147180559946 := by
    rw [log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 17)
    norm_num [sum_range_succ, Nat.factorial]
  have h := gamma_bound 2047
  rw [eulerMascheroniSeq, show (↑(2047:ℕ) : ℝ) + 1 = 2^11 by norm_num, log_pow,
    Nat.cast_ofNat] at h
  linarith only [h, hh', hl]

private theorem c_lower : 3.5621448359457 ≤ cBuchstab := by
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5772156648918) 16).trans
    (exp_le_exp.mpr gamma_tight)
  unfold cBuchstab
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  norm_num [sum_range_succ, Nat.factorial]

private def cap (x y : ℚ) : ℚ :=
  let s := (0.499899 - (x+y)) * 11.49
  1 - 3.5621448359457 * (2 * ∑ j ∈ range 16, ((s-2)/s)^(2*j+1)/(2*(j:ℚ)+1)) / s

private theorem cap_le {u v : ℚ} (hu : Article169.BQ08.band u) (hv : Article169.BQ08.band v) :
    Article169.BQ08.D u v ≤ (cap u v : ℝ) := by
  obtain ⟨hl,hr⟩ := Article169.BQ08.bounds hu hv
  let s := Article169.BQ08.arg u v
  have hs : 0 < s := by unfold s; linarith
  have hx : 0 ≤ (s-2)/s := div_nonneg (sub_nonneg.mpr hl) hs.le
  have h := Real.sum_range_le_log_div hx ((div_lt_one hs).mpr (by linarith)) 16
  rw [show (1+(s-2)/s)/(1-(s-2)/s) = s-1 by
    rw [div_eq_iff (sub_pos.mpr ((div_lt_one hs).mpr (by linarith : s-2 < s))).ne']
    field_simp
    ring] at h
  unfold Article169.BQ08.D cap
  rw [buchstabf_eq_on_2_4 _ hl hr]
  dsimp only
  push_cast
  norm_num only [Rat.cast_ofScientific]
  rw [show (499899:ℝ)/1000000 = 0.499899 by norm_num, show (1149:ℝ)/100 = 11.49 by norm_num,
    show (35621448359457:ℝ)/10000000000000 = 3.5621448359457 by norm_num]
  refine sub_le_sub le_rfl (div_le_div_of_nonneg_right ?_ hs.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right c_lower (log_nonneg (by linarith only [hl])))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold s Article169.BQ08.arg at h
  unfold Article169.BQ08.arg
  linarith only [h]

private def edge (i : ℕ) : ℚ := 100/1149 + i * ((0.105 - 100/1149) / 224)
private def spanQ (i : ℕ) := edge (i+1) - edge i
/- Decode fixed-size integer fields to avoid traversing the full table at each
node. The bounds below certify the decoded values directly. -/
private def massPack : ℕ :=
  ([
    921227327,920379448,919533129,918688364,917845151,
    917003483,916163358,915324771,914487718,913652194,
    912818196,911985719,911154758,910325311,909497373,
    908670939,907846005,907022568,906200624,905380168,
    904561196,903743704,902927689,902113146,901300072,
    900488461,899678311,898869618,898062377,897256584,
    896452236,895649330,894847860,894047823,893249215,
    892452033,891656273,890861930,890069001,889277483,
    888487371,887698662,886911352,886125437,885340914,
    884557779,883776028,882995657,882216664,881439043,
    880662793,879887908,879114386,878342223,877571415,
    876801958,876033850,875267086,874501664,873737579,
    872974828,872213407,871453314,870694544,869937095,
    869180962,868426143,867672633,866920430,866169530,
    865419929,864671625,863924614,863178893,862434457,
    861691305,860949432,860208836,859469513,858731459,
    857994672,857259148,856524884,855791877,855060124,
    854329620,853600364,852872352,852145581,851420047,
    850695747,849972679,849250839,848530224,847810831,
    847092657,846375698,845659952,844945415,844232085,
    843519959,842809032,842099303,841390769,840683425,
    839977270,839272301,838568513,837865905,837164474,
    836464216,835765128,835067208,834370452,833674859,
    832980424,832287145,831595019,830904043,830214215,
    829525531,828837989,828151585,827466318,826782183,
    826099179,825417302,824736551,824056921,823378410,
    822701016,822024735,821349565,820675504,820002548,
    819330694,818659941,817990285,817321724,816654255,
    815987875,815322581,814658372,813995244,813333195,
    812672221,812012321,811353492,810695731,810039036,
    809383404,808728832,808075318,807422860,806771454,
    806121099,805471791,804823528,804176308,803530128,
    802884986,802240879,801597804,800955760,800314743,
    799674751,799035783,798397834,797760904,797124988,
    796490086,795856195,795223311,794591433,793960559,
    793330686,792701811,792073933,791447048,790821155,
    790196251,789572334,788949401,788327451,787706480,
    787086487,786467469,785849424,785232350,784616243,
    784001103,783386927,782773712,782161457,781550159,
    780939815,780330424,779721983,779114490,778507943,
    777902340,777297679,776693956,776091171,775489320,
    774888403,774288415,773689357,773091224,772494016,
    771897729,771302363,770707914,770114381,769521761,
    768930053,768339253,767749361,767160374,766572291,
    765985108,765398823,764813436,764228943
  ] : List ℕ).foldr (fun x acc ↦ x + (acc <<< 36)) 0

private def massNum (i : ℕ) : ℕ := (massPack >>> (36*i)) % (2^36)

private def width (i : ℕ) : ℚ := massNum i / 10^12
private def limit (i : ℕ) : ℚ :=
  spanQ i + 1/10^20 - edge i * (width i - 4/10^12)
private def hiWt (i : ℕ) := limit i / spanQ i
private def loWt (i : ℕ) := width i - hiWt i
private def node (i : ℕ) : ℝ := edge i
private def quad (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range 224, ((loWt i : ℝ) * f (node i) + (hiWt i : ℝ) * f (node (i+1)))
private def quadQ (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ range 224, (loWt i * f i + hiWt i * f (i+1))

private def vertexPack : ℕ :=
  ([
    39627589985411,39710838254438,39794235008691,39877780430193,39961474701220,
    40045318004302,40129310522219,40213452438009,40297743934961,40382185196619,
    40466776406783,40551517749506,40636409409099,40721451570127,40806644417413,
    40891988136036,40977482911334,41063128928901,41148926374588,41234875434508,
    41320976295031,41407229142786,41493634164662,41580191547811,41666901479640,
    41753764147824,41840779740293,41927948445245,42015270451135,42102745946684,
    42190375120876,42278158162958,42366095262442,42454186609102,42542432392981,
    42630832804383,42719388033882,42808098272316,42896963710789,42985984540674,
    43075160953611,43164493141508,43253981296541,43343625611155,43433426278064,
    43523383490254,43613497440978,43703768323762,43794196332403,43884781660967,
    43975524503796,44066425055501,44157483510968,44248700065356,44340074914096,
    44431608252895,44523300277736,44615151184873,44707161170841,44799330432445,
    44891659166772,44984147571183,45076795843317,45169604181091,45262572782700,
    45355701846618,45448991571599,45542442156675,45636053801160,45729826704648,
    45823761067013,45917857088412,46012114969283,46106534910348,46201117112610,
    46295861777358,46390769106161,46485839300876,46581072563643,46676469096888,
    46772029103322,46867752785944,46963640348038,47059691993175,47155907925216,
    47252288348307,47348833466884,47445543485674,47542418609690,47639459044238,
    47736664994913,47834036667602,47931574268483,48029278004025,48127148080992,
    48225184706438,48323388087712,48421758432458,48520295948612,48619000844408,
    48717873328371,48816913609327,48916121896393,49015498398989,49115043326827,
    49214756889919,49314639298577,49414690763408,49514911495322,49615301705528,
    49715861605533,49816591407149,49917491322485,50018561563954,50119802344273,
    50221213876459,50322796373834,50424550050023,50526475118956,50628571794867,
    50730840292298,50833280826094,50935893611407,51038678863698,51141636798732,
    51244767632586,51348071581642,51451548862593,51555199692441,51659024288498,
    51763022868387,51867195650040,51971542851704,52076064691936,52180761389607,
    52285633163898,52390680234308,52495902820648,52601301143043,52706875421935,
    52812625878081,52918552732554,53024656206745,53130936522362,53237393901430,
    53344028566294,53450840739616,53557830644380,53664998503889,53772344541765,
    53879868981955,53987572048723,54095453966660,54203514960676,54311755256007,
    54420175078211,54528774653171,54637554207096,54746513966519,54855654158301,
    54964975009628,55074476748013,55184159601298,55294023797653,55404069565576,
    55514297133896,55624706731771,55735298588689,55846072934469,55957029999263,
    56068170013556,56179493208162,56290999814231,56402690063248,56514564187030,
    56626622417731,56738864987838,56851292130178,56963904077911,57076701064536,
    57189683323891,57302851090151,57416204597830,57529744081783,57643469777203,
    57757381919625,57871480744927,57985766489326,58100239389383,58214899682002,
    58329747604431,58444783394262,58560007289432,58675419528223,58791020349263,
    58906809991528,59022788694339,59138956697367,59255314240629,59371861564495,
    59488598909680,59605526517253,59722644628630,59839953485582,59957453330231,
    60075144405050,60193026952866,60311101216862,60429367440572,60547825867887,
    60666476743054,60785320310674,60904356815708,61023586503473,61143009619643,
    61262626410252,61382437121692,61502442000718,61622641294442,61743035250340,
    61863624116247,61984408140362,62105387571248,62226562657830,62347933649397,
    62469500795606,62591264346475,62713224552392,62835381664110,62957735932749,
    63080287609800,63203036947118,63325984196931,63449129611837,63572473444802,
    63696015949165,63819757378637,63943697987301,64067838029614,64192177760405,
    64316717434880,64441457308619,64566397637576,64691538678085,64816880686854,
    64942423920970,65068168637898,65194115095482,65320263551948,65446614265898,
    65573167496319,65699923502576,65826882544421,65954044881985,66081410775783,
    66208980486717,66336754276072,66464732405519,66592915137115,66721302733304,
    66849895456919,66978693571180,67107697339697,67236907026468,67366322895884,
    67495945212724,67625774242162,67755810249762,67886053501481,68016504263673,
    68147162803082,68278029386850,68409104282515,68540387758010,68671880081667,
    68803581522214,68935492348779,69067612830888,69199943238470,69332483841852,
    69465234911762,69598196719332,69731369536097,69864753633993,69998349285364,
    70132156762955,70266176339920,70400408289817,70534852886612,70669510404679,
    70804381118801,70939465304169,71074763236384,71210275191459,71346001445817,
    71481942276295,71618097960140,71754468775016,71891054998997,72027856910576,
    72164874788661,72302108912573,72439559562056,72577227017266,72715111558783,
    72853213467603,72991533025143,73130070513241,73268826214156,73407800410572,
    73546993385593,73686405422748,73826036805992,73965887819702,74105958748685,
    74246249878173,74386761493824,74527493881729,74668447328403,74809622120795,
    74951018546282,75092636892673,75234477448210,75376540501567,75518826341854,
    75661335258612,75804067541820,75947023481891,76090203369677,76233607496467,
    76377236153986,76521089634401,76665168230318,76809472234783,76954001941286,
    77098757643755,77243739636565,77388948214533,77534383672920,77680046307435,
    77825936414230,77972054289907,78118400231514,78264974536548,78411777502955,
    78558809429132,78706070613927,78853561356640,79001281957022,79149232715278,
    79297413932070,79445825908511,79594468946173,79743343347082,79892449413725,
    80041787449043,80191357756440,80341160639777,80491196403378,80641465352027,
    80791967790973,80942704025924,81093674363056,81244879109007,81396318570884,
    81547993056258,81699902873167,81852048330120,82004429736094,82157047400533,
    82309901633357,82462992744953,82616321046184,82769886848383,82923690463361,
    83077732203400,83232012381261,83386531310181,83541289303873,83696286676531,
    83851523742826,84007000817910,84162718217418,84318676257463,84474875254645,
    84631315526045,84787997389228,84944921162248,85102087163641,85259495712433,
    85417147128136,85575041730754,85733179840778,85891561779190,86050187867464,
    86209058427569,86368173781962,86527534253600,86687140165930,86846991842900,
    87007089608950,87167433789023,87328024708555,87488862693488,87649948070259,
    87811281165810,87972862307583,88134691823526,88296770042090,88459097292229,
    88621673903406,88784500205589,88947576529256,89110903205393,89274480565494,
    89438308941565,89602388666125,89766720072203,89931303493342,90096139263602,
    90261227717555,90426569190292,90592164017418,90758012535059,90924115079859,
    91090471988982,91257083600114,91423950251462,91591072281756,91758450030250,
    91926083836722,92093974041478,92262120985349,92430525009694,92599186456401,
    92768105667886,92937282987099,93106718757519,93276413323158,93446367028562,
    93616580218812,93787053239523,93957786436847,94128780157475,94300034748634,
    94471550558093,94643327934159,94815367225682,94987668782055
  ] : List ℕ).foldr (fun x acc ↦ x + (acc <<< 48)) 0

private def vertexNum (k : ℕ) : ℕ := (vertexPack >>> (48*k)) % (2^48)

private def vertex (k : ℕ) : ℚ := vertexNum k / 10^15
private theorem vertices : ∀ k ∈ range 449,
    cap (edge 0) (edge k) ≤ vertex k := by
  decide +kernel

private theorem cap_bound (hi : i ≤ 224) (hj : j ≤ 224) :
    cap (edge i) (edge j) ≤ vertex (i+j) := by
  have h := vertices (i+j) (mem_range.mpr (by omega))
  have he : edge i + edge j = edge 0 + edge (i+j) := by unfold edge; push_cast; ring
  unfold cap at h ⊢
  rw [he]
  exact h

private def cost := quadQ fun i ↦ quadQ fun j ↦ vertex (i+j)


private def den : ℕ := 4129 * 10^20
private def rightNum (i : ℕ) : ℕ :=
  den + 229800 * 224 - (20000 * 224 + 4129 * i) * (massNum i - 4) * 10^8
private def leftNum (i : ℕ) : ℕ := massNum i * (4129 * 10^8) - rightNum i

private theorem scaled : ∀ i ∈ range 224,
    loWt i = (leftNum i : ℚ) / den ∧ hiWt i = (rightNum i : ℚ) / den := by
  decide +kernel

private def quadNat (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range 224, (leftNum i * f i + rightNum i * f (i+1))

private theorem scale_quad (f : ℕ → ℕ) (d : ℚ) :
    quadQ (fun i ↦ (f i : ℚ) / d) = (quadNat f : ℚ) / (den * d) := by
  unfold quadQ quadNat
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [(scaled i hi).1, (scaled i hi).2, add_div, div_mul_div_comm, div_mul_div_comm]

private theorem integral_sum : quadNat (fun i ↦ quadNat (fun j ↦ vertexNum (i+j))) =
    374242661892793179514786565182755486189211841814575226880000 := by
  decide +kernel

private theorem numeric :
    cost = (374242661892793179514786565182755486189211841814575226880000 : ℚ) / (den * (den * 10^15)) := by
  unfold cost vertex
  simp_rw [show ∀ i : ℕ, quadQ (fun j ↦ (vertexNum (i+j) : ℚ) / 10^15) =
      (quadNat (fun j ↦ vertexNum (i+j)) : ℚ) / (den * 10^15) from
    fun i ↦ scale_quad (fun j ↦ vertexNum (i+j)) _]
  rw [scale_quad (fun i ↦ quadNat (fun j ↦ vertexNum (i+j))), integral_sum]
  norm_num

private def tile (N i : ℕ) :=
  (primes (Cut.z N (edge (i+1))) \ primes (Cut.z N (edge i))).filter fun p => ¬ p ∣ N

private theorem endpoints (hi : i < 224) :
    0.01 ≤ (edge i : ℝ) ∧ (edge i : ℝ) ≤ edge (i+1) ∧ (edge (i+1) : ℝ) ≤ 1 ∧
    Range52.edge 0 ≤ edge i ∧ (edge (i+1) : ℝ) ≤ Range52.edge (0+1) := by
  have h : ∀ i ∈ range 224, (0.01:ℚ) ≤ edge i ∧ edge i ≤ edge (i+1) ∧ edge (i+1) ≤ 1 ∧
      Tables.edges.getD 0 0 ≤ edge i ∧ edge (i+1) ≤ Tables.edges.getD (0+1) 0 := by
    decide +kernel
  have t := h _ (mem_range.mpr hi)
  unfold Range52.edge
  rw [show (0.01:ℝ) = ((0.01:ℚ):ℝ) by norm_num]
  exact_mod_cast t

private theorem tile_band (hn : threshold ≤ N) (hi : i < 224) :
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

private theorem tile_early (hn : threshold ≤ N) (hi : i < 224) :
    tile N i ⊆ Duo55.early N := by
  intro p hp
  exact Article169.BM17.in_early (tile_band hn hi hp)

private theorem covers (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) :
    ∃ i ∈ range 224, p ∈ tile N i := by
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
  rw [show Range52.edge (0+1) = (edge 224:ℝ) by
    norm_num [Range52.edge,Tables.edges,edge,List.getD]] at hu
  exact aux 224 hu

private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (hi : i < 224) (hp : p ∈ tile N i) :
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
private theorem moment (hn : threshold ≤ N) (hi : i < 224) :
    (∑ q ∈ tile N i, (log q / log N) / ((q:ℝ)-1)) ≤
      (edge (i+1) : ℝ) - edge i + 1/10^20 := by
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
    change _ ≤ (b-a+1/10^20)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private def minor (x : ℚ) : ℚ := ∑ j ∈ range 6, x^j / (j.factorial : ℚ)

private theorem certified : ∀ j ∈ range 224, 0 ≤ width j - 1/10^12 ∧
    edge (j+1) / edge j ≤ minor (width j - 1/10^12) := by
  decide +kernel

/-- Each rational upper bound is certified by a lower Taylor bound for exp. -/
private theorem tile_upper (hn : threshold ≤ N) (hi : i < 224) :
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
  exact hy'.trans (Real.sum_le_exp_of_nonneg hx' 6)

private def major (x : ℚ) : ℚ :=
  (∑ j ∈ range 6, x^j / (j.factorial : ℚ)) +
    x^6 * ((6:ℕ)+1:ℚ) / (((6:ℕ).factorial:ℚ) * 6)

private theorem certificate : ∀ j ∈ range 224,
    let x := width j - 4/10^12 + 2/10^12
    0 ≤ x ∧ x ≤ 1 ∧ major x ≤ edge (j+1) / edge j := by
  decide +kernel

/-- The upper and lower numerical estimates use the same table, with
a gap of four trillionths in every band. -/
private theorem tile_lower (hn : threshold ≤ N) (hi : i < 224) :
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
  exact (Real.exp_bound' l' u' (n:=6) (by decide)).trans h'

private def first (N i : ℕ) := ∑ p ∈ tile N i, gap N i p * Z13.a p
private def zero (N i : ℕ) := ∑ p ∈ tile N i, Z13.a p

private theorem moments_bound (hn : threshold ≤ N) (hi : i < 224) :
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

private theorem weights (hi : i < 224) :
    0 < (spanQ i : ℝ) ∧ 0 ≤ (loWt i : ℝ) ∧ 0 ≤ (hiWt i : ℝ) := by
  have h : ∀ k ∈ range 224, 0 < spanQ k ∧ 0 ≤ loWt k ∧ 0 ≤ hiWt k := by decide +kernel
  exact_mod_cast h i (mem_range.mpr hi)

private theorem nodes (hi : i ≤ 224) : Article169.BQ08.band (node i) := by
  have h : ∀ k ∈ range 225, 100/1149 ≤ edge k ∧ edge k ≤ 0.1345 := by decide +kernel
  unfold Article169.BQ08.band node ordinary
  rw [show (0.1345:ℝ) = ((0.1345:ℚ):ℝ) by norm_num,
    show (100:ℝ)/1149 = ((100/1149:ℚ):ℝ) by norm_num]
  exact_mod_cast h i (mem_range.mpr (by omega))

private theorem window (hn : threshold ≤ N) (hi : i < 224) (hx : Article169.BQ08.band x) :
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
  refine le_trans (b := ∑ i ∈ range 224, ∑ p ∈ tile N i, g p) ?_
    (sum_le_sum fun _ hi ↦ window hn (mem_range.mp hi) hx)
  have e (i : ℕ) (hi : i ∈ range 224) :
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
    (h : ∀ k ≤ 224, f (node k) ≤ (g k : ℝ)) : quad f ≤ (quadQ g : ℝ) := by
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
  exact (cap_le (nodes hv) (nodes hu)).trans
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

theorem factor00 (hn : threshold ≤ N) :
    0.01651472386280223624 ≤ ∑ t ∈ (J12a.band N 0).powersetCard 2,
      Kernel53.factor false N ordinary (BE07.radius N t) * (1 / ((modulus t).totient:ℝ)) := by
  have hl := R66A08.pair_mass hn
  unfold Z10.layer at hl
  have hd := ordered hn
  rw [numeric] at hd
  unfold den at hd
  push_cast at hd
  simp only [Article169.BQ08.delta, Article169.BQ08.F, sub_mul, sum_sub_distrib, ← mul_sum] at hd
  linarith only [hl,hd]

/-- Keep the actual density available for combination with signed rows. -/
theorem price00 (hn : threshold ≤ N) (he : Even N) :
    0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) - 3 * totalErr N ≤
      BQ16.diag N 0 := by
  rw [Article169.BQ16.diag_eq N (by decide : 0 < 3)]
  let S := (J12a.band N 0).powersetCard 2
  have hs : S ⊆ Duo55.duo N := by
    intro t ht
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hx ↦ Article169.BM17.in_early (ht hx),hc⟩
  have herr : (∑ t ∈ S, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num]
    exact BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht ↦ BD08.fits_some hn (hs ht))
      (fun _ ht ↦ BE07.support hn (hs ht)) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  have hm : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) ≤
      ∑ t ∈ S, Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    refine (mul_le_mul_of_nonneg_right (factor00 hn)
      (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  refine (sub_le_sub hm herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

theorem anchor_full (hn : threshold ≤ N) (he : Even N) :
    0.213078564641308302 * (H N + 0.99999999999 * (H N / Real.log N)) - 3 * totalErr N ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  change _ ≤ BQ16.diag N 0
  linarith only [hp, div_pos hp hl, price00 hn he, R66A01.base_lower hn he]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    0.213078564641308302 * H N - 3 * totalErr N ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  linarith only [anchor_full hn he, div_pos (P13.hpos (above hn)) hl]

#print axioms c_lower
#print axioms numeric
#print axioms factor00
#print axioms price00
#print axioms anchor_full
#print axioms anchor
end Article169.R70A08
