import Bridge65
import Finish64

/-! Integrate the singleton charges on the refined quadrature mesh (step at most 1/200).
The three last bands and the tail of band 12 use the exact short-range formula.
All endpoints, secant signs, log brackets and charges are checked over ℚ. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.R66A03
open Finset Real Sift Tables GoldbachBelowTwo.Sieve
open BD15 (rate)
open BD19 (multiplier)
open private Article169.BE15.J Article169.BE15.panel
  Article169.BE15.by_level Article169.BE15.rate_upper from Route56.E15
open private Article169.BL01.split_mass from Route55.L01
attribute [local irreducible] Mertens52.eps
variable {N i j : ℕ} {a b : ℝ}

-- Right endpoint in billionths, upper log at midpoint in units of 10⁻¹⁰,
-- cumulative integral bound in units of 10⁻¹³. Split lookup into blocks of 16.
private def row (j : ℕ) : ℕ × ℕ × ℕ :=
  ((([[(2000000000,0,0),(2005000000,24968803,62344078),
      (2010000000,74720150,248446569),(2015000000,124225201,557080609),
      (2020000000,173486385,987034476),(2025000000,222506091,1537111339),
      (2030000000,271286675,2206129034),(2035000000,319830460,2992919834),
      (2040000000,368139733,3896330222),(2045000000,416216748,4915220670),
      (2050000000,464063730,6048465432),(2055000000,511682867,7294952319),
      (2060000000,559076321,8653582504),(2065000000,606246220,10123270311),
      (2070000000,653194663,11702943015),(2075000000,699923720,13391540651)],
    [(2080000000,746435431,15188015816),(2085000000,792731810,17091333488),
      (2090000000,838814841,19100470832),(2095000000,884686481,21214417024),
      (2100000000,930348661,23432173070),(2104012010,971321600,25286093546),
      (2109012010,1012127346,27688470892),(2114012010,1057212597,30191920061),
      (2119012010,1102095492,32795485472),(2124012010,1146777839,35498222562),
      (2129012010,1191261423,38299197627),(2134012010,1235548004,41197487663),
      (2139012010,1279639319,44192180211),(2144012010,1323537083,47282373208),
      (2149012010,1367242988,50467174835),(2154012010,1410758702,53745703367)],
    [(2159012010,1454085876,57117087040),(2164012010,1497226134,60580463897),
      (2169012010,1540181083,64134981657),(2174012010,1582952309,67779797578),
      (2179012010,1625541375,71514078317),(2184012010,1667949828,75336999806),
      (2189012010,1710179192,79247747116),(2194012010,1752230974,83245514334),
      (2199012010,1794106661,87329504435),(2204012010,1835807721,91498929160),
      (2209012010,1877335606,95753008897),(2214012010,1918691747,100090972558),
      (2218912010,1959466540,104422824854),(2223912010,2000075749,108924636630),
      (2228912010,2040928416,113508083914),(2233912010,2081614867,118172428414)],
    [(2238912010,2122136451,122916939805),(2243912010,2162494497,127740895614),
      (2248912010,2202690320,132643581120),(2253912010,2242725219,137624289247),
      (2258912010,2282600478,142682320467),(2263912010,2322317365,147816982693),
      (2268912010,2361877133,153027591185),(2273912010,2401281019,158313468447),
      (2278912010,2440530248,163673944137),(2283912010,2479626029,169108354972),
      (2288912010,2518569557,174616044632),(2293912010,2557362013,180196363671),
      (2298912010,2596004565,185848669429),(2303912010,2634498367,191572325940),
      (2308912010,2672844560,197366703850),(2313912010,2711044271,203231180325)],
    [(2318912010,2749098616,209165138974),(2323912010,2787008696,215167969760),
      (2328912010,2824775601,221239068923),(2333912010,2862400409,227377838898),
      (2338912010,2899884184,233583688234),(2343912010,2937227981,239856031522),
      (2348912010,2974432841,246194289314),(2353912010,3011499793,252597888046),
      (2358912010,3048429857,259066259970),(2363912010,3085224039,265598843073),
      (2368912010,3121883337,272195081015),(2373912010,3158408735,278854423048),
      (2378912010,3194801207,285576323951),(2383912010,3231061719,292360243965),
      (2388912010,3267191223,299205648718),(2393912010,3303190662,306112009162)],
    [(2398912010,3339060970,313078801509),(2403912010,3374803071,320105507166),
      (2408912010,3410417876,327191612667),(2413912010,3445906290,334336609615),
      (2418912010,3481269206,341539994617),(2423912010,3516507509,348801269226),
      (2428604510,3550544137,355668192108),(2433604510,3584465309,363040284288),
      (2438604510,3619342467,370468829435),(2443604510,3654098406,377953348003),
      (2448604510,3688733965,385493365100),(2453604510,3723249976,393088410438),
      (2458604510,3757647262,400738018276),(2463604510,3791926636,408441727364),
      (2465947010,3817021661,412069389315),(2470947010,3842053867,419851719362)],
    [(2475947010,3876045607,427687030957),(2480947010,3909922194,435574878021),
      (2485947010,3943684407,443514818739),(2490947010,3977333014,451506415502),
      (2495947010,4010868778,459549234864),(2499698885,4040126857,465617739827),
      (2504698885,4069299582,473749186945),(2509698885,4102528852,481930685582),
      (2514698885,4135648070,490161817470),(2519698885,4168657961,498442168272),
      (2524698885,4201559245,506771327543),(2529698885,4234352635,515148888685),
      (2534698885,4267038835,523574448898),(2539698885,4299618545,532047609143),
      (2544698885,4332092456,540567974095),(2549698885,4364461252,549135152100)],
    [(2554698885,4396725613,557748755137),(2559698885,4428886209,566408398771),
      (2564698885,4460943706,575113702119),(2569698885,4492898763,583864287805),
      (2574698885,4524752033,592659781924),(2579698885,4556504162,601499814001),
      (2584698885,4588155790,610384016951),(2589698885,4619707552,619312027045),
      (2594698885,4651160075,628283483869),(2599698885,4682513983,637298030291),
      (2604698885,4713769890,646355312418),(2609698885,4744928409,655454979568),
      (2614698885,4775990144,664596684229),(2619698885,4806955695,673780082027),
      (2624698885,4837825655,683004831688),(2629698885,4868600612,692270595007)],
    [(2632552010,4892702353,697576116040),(2637552010,4916746144,706905620971),
      (2642552010,4947279549,716275284013),(2647552010,4977720009,725684777646),
      (2652552010,5008068088,735133777268),(2657552010,5038324345,744621961165),
      (2662552010,5068489334,754149010477),(2667552010,5098563603,763714609167),
      (2672552010,5128547698,773318443997),(2677552010,5158442157,782960204490),
      (2682552010,5188247514,792639582903),(2687552010,5217964299,802356274200),
      (2692552010,5247593038,812109976022),(2697552010,5277134249,821900388655),
      (2702552010,5306588449,831727215008),(2707552010,5335956148,841590160579)],
    [(2712552010,5365237854,851488933434),(2717552010,5394434068,861423244174),
      (2722552010,5423545289,871392805913),(2727552010,5452572009,881397334247),
      (2732552010,5481514718,891436547233),(2737552010,5510373900,901510165358),
      (2742552010,5539150037,911617911519),(2747552010,5567843605,921759510995),
      (2752552010,5596455076,931934691421),(2757552010,5624984920,942143182767),
      (2762552010,5653433599,952384717308),(2767552010,5681801575,962659029608),
      (2772552010,5710089305,972965856492),(2777552010,5738297241,983304937022),
      (2782552010,5766425831,993676012474),(2787552010,5794475522,1004078826320)],
    [(2792552010,5822446754,1014513124199),(2797552010,5850339966,1024978653902),
      (2802552010,5878155591,1035475165342),(2807552010,5905894059,1046002410538),
      (2812552010,5933555798,1056560143593),(2817552010,5961141231,1067148120671),
      (2822552010,5988650778,1077766099980),(2827552010,6016084854,1088413841744),
      (2827882010,6030676527,1089117633265),(2832882010,6045246939,1099796840026),
      (2837882010,6072526398,1110505320183),(2842882010,6099731644,1121242840036),
      (2847882010,6126863077,1132009167819),(2852882010,6153921098,1142804073689),
      (2857882010,6180906103,1153627329705),(2862882010,6207818485,1164478709807)],
    [(2867882010,6234658634,1175357989799),(2872882010,6261426936,1186264947330),
      (2877882010,6288123775,1197199361876),(2882882010,6314749532,1208161014723),
      (2887882010,6341304583,1219149688946),(2892882010,6367789305,1230165169397),
      (2897882010,6394204068,1241207242682),(2902882010,6420549240,1252275697144),
      (2907882010,6446825188,1263370322853),(2912882010,6473032274,1274490911580),
      (2917882010,6499170859,1285637256788),(2922882010,6525241299,1296809153610),
      (2927882010,6551243950,1308006398838),(2932882010,6577179161,1319228790900),
      (2937882010,6603047283,1330476129851),(2942882010,6628848662,1341748217355)],
    [(2947882010,6654583641,1353044856668),(2952882010,6680252561,1364365852625),
      (2957882010,6705855760,1375711011622),(2962882010,6731393575,1387080141607),
      (2967882010,6756866337,1398473052056),(2972882010,6782274378,1409889553966),
      (2977882010,6807618026,1421329459839),(2982882010,6832897606,1432792583666),
      (2987882010,6858113441,1444278740912),(2992882010,6883265853,1455787748507),
      (2997882010,6908355159,1467319424828),(3000232010,6926755745,1472747089573),
      (3005232010,6945122536,1484311762200),(3010232010,6970057319,1495898661060),
      (3015232010,6994930083,1507507609450),(3020232010,7019741135,1519138432055)],
    [(3025232010,7044490780,1530790954933),(3030232010,7069179322,1542465005508),
      (3035232010,7093807061,1554160412550),(3040232010,7118374297,1565877006170),
      (3045232010,7142881326,1577614617801),(3050232010,7167328443,1589373080192),
      (3055232010,7191715939,1601152227388),(3060232010,7216044104,1612951894724),
      (3065232010,7240313227,1624771918813),(3070232010,7264523594,1636612137533),
      (3075232010,7288675488,1648472390013),(3080232010,7312769192,1660352516627),
      (3085232010,7336804984,1672252358975),(3090232010,7360783142,1684171759879),
      (3095232010,7384703943,1696110563370),(3100232010,7408567660,1708068614674)],
    [(3103642010,7428593055,1716234964357),(3108642010,7448578427,1728225044661),
      (3113642010,7472290382,1740233963505),(3118642010,7495946244,1752261570431),
      (3123642010,7519546278,1764307716127),(3128642010,7543090746,1776372252418),
      (3133642010,7566579911,1788455032259),(3138642010,7590014031,1800555909718),
      (3143642010,7613393364,1812674739972),(3148642010,7636718164,1824811379291),
      (3153642010,7659988687,1836965685036),(3158642010,7683205184,1849137515644),
      (3163642010,7706367905,1861326730619),(3168642010,7729477098,1873533190522),
      (3173642010,7752533012,1885756756966),(3178642010,7775535890,1897997292600)],
    [(3183642010,7798485976,1910254661104),(3188642010,7821383512,1922528727181),
      (3193642010,7844228738,1934819356545),(3198434510,7866549462,1946615347466),
      (3203434510,7888820476,1958938030813),(3208434510,7911512333,1971276886003),
      (3213434510,7934152815,1983631782670),(3218434510,7956742153,1996002591417),
      (3223434510,7979280579,2008389183809),(3228434510,8001768321,2020791432361),
      (3233434510,8024205606,2033209210532),(3238434510,8046592661,2045642392719),
      (3243434510,8068929710,2058090854244),(3248434510,8091216975,2070554471348),
      (3253434510,8113454679,2083033121186),(3258434510,8135643041,2095526681816)],
    [(3263434510,8157782280,2108035032191),(3268434510,8179872612,2120558052152),
      (3273434510,8201914253,2133095622422),(3278434510,8223907418,2145647624596),
      (3283434510,8245852319,2158213941135),(3288434510,8267749168,2170794455359),
      (3293434510,8289598174,2183389051437),(3298434510,8311399547,2195997614383),
      (3303434510,8333153493,2208620030048),(3308434510,8354860218,2221256185110),
      (3313434510,8376519927,2233905967070),(3318434510,8398132823,2246569264246),
      (3323434510,8419699108,2259245965763),(3328434510,8441218982,2271935961548),
      (3333434510,8462692646,2284639142323),(3338434510,8484120296,2297355399598)],
    [(3343434510,8505502130,2310084625665),(3348434510,8526838344,2322826713591),
      (3353434510,8548129131,2335581557211),(3358434510,8569374684,2348349051122),
      (3363434510,8590575196,2361129090678),(3368434510,8611730857,2373921571981),
      (3370784510,8627251780,2379938305263),(3375784510,8642748651,2392748888873),
      (3380784510,8663794338,2405571660775),(3385784510,8684795827,2418406519625),
      (3390784510,8705753301,2431253364799),(3395784510,8726666946,2444112096392),
      (3400784510,8747536944,2456982615206),(3405784510,8768363477,2469864822749),
      (3410784510,8789146726,2482758621228),(3415784510,8809886870,2495663913542)],
    [(3420784510,8830584088,2508580603277),(3425784510,8851238556,2521508594699),
      (3430784510,8871850452,2534447792753),(3435784510,8892419951,2547398103054),
      (3440784510,8912947225,2560359431879),(3445784510,8933432449,2573331686166),
      (3450784510,8953875795,2586314773509),(3455784510,8974277432,2599308602147),
      (3460784510,8994637532,2612313080966),(3465784510,9014956262,2625328119488),
      (3470784510,9035233791,2638353627870),(3475784510,9055470286,2651389516897),
      (3480784510,9075665911,2664435697975),(3485784510,9095820833,2677492083130),
      (3490784510,9115935214,2690558585000),(3495784510,9136009217,2703635116830)],
    [(3500784510,9156043005,2716721592471),(3505784510,9176036737,2729817926370),
      (3510784510,9195990575,2742924033570),(3515784510,9215904676,2756039829701),
      (3520784510,9235779199,2769165230977),(3525784510,9255614300,2782300154192),
      (3530784510,9275410136,2795444516714),(3535784510,9295166862,2808598236484),
      (3537389510,9308194808,2812822550102),(3542389510,9321205802,2825988505955),
      (3547389510,9340872347,2839163630766),(3552389510,9360500290,2852347844337),
      (3557389510,9380089783,2865541067019),(3562389510,9399640976,2878743219712),
      (3567389510,9419154018,2891954223857),(3572389510,9438629059,2905174001434)],
    [(3577389510,9458066246,2918402474957),(3582389510,9477465726,2931639567470),
      (3587389510,9496827645,2944885202543),(3592389510,9516152147,2958139304265),
      (3597389510,9535439378,2971401797245),(3602389510,9554689481,2984672606606),
      (3607389510,9573902599,2997951657979),(3612389510,9593078873,3011238877500),
      (3617389510,9612218444,3024534191807),(3622389510,9631321453,3037837528037),
      (3627389510,9650388039,3051148813819),(3632389510,9669418341,3064467977274),
      (3637389510,9688412496,3077794947007),(3642389510,9707370642,3091129652107),
      (3647389510,9726292914,3104472022140),(3652389510,9745179449,3117821987149)],
    [(3657389510,9764030382,3131179477650),(3662389510,9782845845,3144544424623),
      (3667389510,9801625972,3157916759513),(3672389510,9820370897,3171296414228),
      (3677389510,9839080750,3184683321132),(3682389510,9857755662,3198077413041),
      (3687389510,9876395764,3211478623223),(3692389510,9895001186,3224886885394),
      (3697389510,9913572055,3238302133710),(3702389510,9932108501,3251724302770),
      (3707389510,9950610650,3265153327608),(3712389510,9969078630,3278589143693),
      (3717389510,9987512566,3292031686923),(3722389510,10005912583,3305480893622),
      (3727389510,10024278807,3318936700540),(3732389510,10042611360,3332399044845)],
    [(3737389510,10060910367,3345867864124),(3742389510,10079175949,3359343096377),
      (3743839510,10090939575,3363252103795)]] :
    List (List (ℕ × ℕ × ℕ))).getD (j / 16) []).getD (j % 16) (0,0,0))

-- Refine BE15's midpoint proof, reusing its analytic tangent inequality.
private def point (j : ℕ) : ℚ := (row j).1 / (10^9 : ℚ)
private def height (j : ℕ) : ℚ := (row j).2.1 / (10^10 : ℚ)
private def area (j : ℕ) : ℚ := (row j).2.2 / (10^13 : ℚ)

private def expPoly (x : ℚ) := ∑ k ∈ range 13, x^k / (k.factorial : ℚ)
private theorem panels_valid : ∀ j ∈ range 354,
    2 ≤ point j ∧ point j ≤ point (j+1) ∧ 0 ≤ height (j+1) ∧
    height (j+1)*((point j + point (j+1))/2-1) ≤ (point j + point (j+1))/2 ∧
    (point j + point (j+1))/2 - 1 ≤ expPoly (height (j+1)) ∧
    area j + (point (j+1)-point j)*(height (j+1)/((point j+point (j+1))/2)) ≤ area (j+1) := by
  decide +kernel

private theorem integral_cap (j : ℕ) (hj : j ≤ 354) :
    Article169.BE15.J (point j) ≤ (area j : ℝ) := by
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
    unfold expPoly at hl'
    push_cast at hl' hp' hz'
    have ht := (log_le_iff_le_exp (by linarith only [ha',hb'] :
      (0:ℝ) < ((point j : ℝ) + point (j+1))/2-1)).mpr
        (hl'.trans (sum_le_exp_of_nonneg hy' 13))
    exact (Article169.BE15.panel ha' hb' ht hz').trans
      ((add_le_add (ih (by omega)) le_rfl).trans hp')

private def idx (i : ℕ) :=
  ([354,312,278,243,224,203,168,128,101,94,86,44,21,0,0,0,0] : List ℕ).getD i 0

private def pieces (i : ℕ) : ℕ :=
  ([42,34,35,19,21,35,40,27,7,8,42,23,27,34,17,73] : List ℕ).getD i 0

private def node (i j : ℕ) := idx i - j
private def edge (i : ℕ) : ℚ := edges.getD i 0
private def mesh (i j : ℕ) : ℚ :=
  if i < 12 ∨ (i = 12 ∧ j ≤ 21) then
    0.499899 - (1 + point (node i j)) * 100/1149
  else if i = 12 then
    let x := 0.499899 - 300/1149
    x + (edge 13 - x) * (j-21 : ℕ) / 6
  else edge i + (edge (i+1) - edge i) * j / pieces i

private def arg (x : ℚ) := (0.499899 - x)*1149/100
private def value (x : ℚ) (k : ℕ) :=
  3.5621452 / arg x * (1 + area k)
private def cap (i j : ℕ) := value (mesh i j) (node i j)
private def slope (i j : ℕ) :=
  (cap i (j+1) - cap i j) / (mesh i (j+1) - mesh i j)
private def offset (i j : ℕ) := cap i j - slope i j * mesh i j + 1/10^12

-- The width is rounded up with room for the reciprocal-mass error.
private def width (i j : ℕ) : ℚ :=
  ((([[1448949768,4980338002,4955657104,4931219621,4907021969,4883060635,
      4859332175,4835833209,4812560424,4789510571,4766680461,4744066967,
      4721667021,4699477612,4677495785,4655718641,4634143334,4612767073,
      4591587113,4570600765,4549805385,4529198379,4508777198,4488539340,
      4468482347,4448603807,4428901347,4409372639,4390015394,4370827364,
      4351806340,4332950150,4314256662,4295723778,4277349439,4259131617,
      4241068321,4223157595,4205397512,4187786181,4170321739,4153002358],
    [1329465244,4130342786,4113353203,4096502817,4079789922,4063212845,
      4046769935,4030459570,4014280154,3998230117,3982307912,3966512019,
      3950840941,3935293203,3919867356,3904561972,3889375644,3874306990,
      3859354647,3844517273,3829793547,3815182169,3800681858,3786291352,
      3772009409,3757834804,3743766332,3729802805,3715943055,3702185927,
      3688530286,3674975014,3661519008,3648161182],
    [1710048955,3628701173,3615581295,3602555947,3589624111,3576784784,
      3564036978,3551379716,3538812037,3526332995,3513941653,3501637092,
      3489418403,3477284690,3465235069,3453268669,3441384632,3429582109,
      3417860265,3406218276,3394655328,3383170618,3371763357,3360432762,
      3349178064,3337998502,3326893327,3315861798,3304903186,3294016770,
      3283201838,3272457689,3261783631,3251178979,3240643059],
    [3096330251,3220205046,3209868602,3199598303,3189393517,3179253617,
      3169177988,3159166020,3149217112,3139330670,3129506108,3119742846,
      3110040312,3100397941,3090815177,3081291467,3071826267,3062419041,
      3053069256],
    [2076859759,3037471033,3028272735,3019129979,3010042264,3001009093,
      2992029977,2983104432,2974231981,2965412151,2956644475,2947928492,
      2939263747,2930649788,2922086171,2913572455,2905108206,2896692993,
      2888326392,2880007984,2871737351],
    [1346872954,2859665397,2851511025,2843403024,2835341001,2827324567,
      2819353335,2811426924,2803544957,2795707061,2787912868,2780162014,
      2772454137,2764788882,2757165896,2749584829,2742045338,2734547082,
      2727089722,2719672925,2712296362,2704959705,2697662632,2690404823,
      2683185962,2676005737,2668863837,2661759958,2654693796,2647665052,
      2640673430,2633718635,2626800378,2619918371,2613072331],
    [172222812,2605813741,2599041120,2592303613,2585600947,2578932852,
      2572299061,2565699312,2559133342,2552600892,2546101707,2539635533,
      2533202120,2526801218,2520432583,2514095970,2507791139,2501517851,
      2495275871,2489064964,2482884899,2476735447,2470616381,2464527476,
      2458468509,2452439262,2446439514,2440469051,2434527659,2428615126,
      2422731241,2416875798,2411048590,2405249414,2399478068,2393734352,
      2388018068,2382329021,2376667015,2371031860],
    [1350455080,2362234888,2356667883,2351127054,2345612220,2340123196,
      2334659802,2329221858,2323809189,2318421617,2313058969,2307721071,
      2302407754,2297118848,2291854184,2286613597,2281396921,2276203994,
      2271034654,2265888740,2260766093,2255666556,2250589974,2245536190,
      2240505053,2235496410,2230510111],
    [1670457797,2221835552,2216909941,2212006120,2207123947,2202263277,
      2197423969],
    [1027834439,2190355869,2185568694,2180802399,2176056847,2171331903,
      2166627434,2161943307],
    [2024740927,2152920570,2148295459,2143690177,2139104598,2134538595,
      2129992043,2125464818,2120956797,2116467859,2111997881,2107546746,
      2103114332,2098700523,2094305202,2089928253,2085569561,2081229011,
      2076906492,2072601890,2068315095,2064045996,2059794484,2055560450,
      2051343787,2047144389,2042962149,2038796963,2034648726,2030517335,
      2026402687,2022304682,2018223219,2014158197,2010109517,2006077081,
      2002060791,1998060551,1994076265,1990107837,1986155172,1982218178],
    [1938769155,1974468796,1970577950,1966702409,1962842081,1958996878,
      1955166712,1951351493,1947551135,1943765551,1939994655,1936238362,
      1932496587,1928769246,1925056255,1921357533,1917672996,1914002564,
      1910346155,1906703690,1903075089,1899460272,1895859162],
    [1518646338,1889402881,1885839769,1882290070,1878753710,1875230612,
      1871720703,1868223909,1864740156,1861269371,1857811482,1854366418,
      1850934107,1847514479,1844107462,1840712989,1837330989,1833961394,
      1830604136,1827259147,1823926360,1706793024,1703884844,1700986559,
      1698098116,1695219466,1692350560],
    [1766193098,1763079159,1759976181,1756884106,1753802877,1750732437,
      1747672729,1744623697,1741585285,1738557438,1735540101,1732533220,
      1729536739,1726550606,1723574766,1720609166,1717653755,1714708479,
      1711773286,1708848125,1705932944,1703027692,1700132319,1697246774,
      1694371008,1691504970,1688648612,1685801884,1682964738,1680137126,
      1677319000,1674510311,1671711013,1668921059],
    [1608733472,1606149605,1603574025,1601006691,1598447566,1595896608,
      1593353780,1590819041,1588292355,1585773682,1583262985,1580760226,
      1578265366,1575778369,1573299198,1570827815,1568364184],
    [1653936944,1651205953,1648483966,1645770938,1643066826,1640371585,
      1637685172,1635007544,1632338657,1629678470,1627026938,1624384021,
      1621749676,1619123862,1616506537,1613897661,1611297191,1608705089,
      1606121313,1603545823,1600978580,1598419544,1595868676,1593325936,
      1590791287,1588264689,1585746104,1583235494,1580732821,1578238047,
      1575751137,1573272051,1570800753,1568337208,1565881377,1563433226,
      1560992717,1558559816,1556134487,1553716695,1551306403,1548903579,
      1546508186,1544120191,1541739560,1539366257,1537000251,1534641506,
      1532289990,1529945669,1527608510,1525278481,1522955550,1520639682,
      1518330848,1516029014,1513734149,1511446220,1509165198,1506891050,
      1504623745,1502363254,1500109544,1497862585,1495622348,1493388802,
      1491161917,1488941664,1486728012,1484520933,1482320397,1480126375,
      1477938838]] : List (List ℕ)).getD i []).getD j 0 : ℚ) / 10^12

private def budget (i : ℕ) : ℚ :=
  (([188531891621,130299028695,119558667014,60437822979,62314596223,96748989462,
      100941265171,64483661454,15937713181,17446877467,94956665338,50445337968,
      57307372715,71976665812,34786889869,159885728767] : List ℕ).getD i 0 : ℚ) / 10^12

private def cost (i j : ℕ) :=
  offset i j * width i j + slope i j * (mesh i (j+1) - mesh i j + 1/10^12) + 6/10^12

private def poly (x : ℚ) := ∑ k ∈ range 7, x^k / (k.factorial : ℚ)
private def upperPoly (x : ℚ) := poly x + x^7 * ((7:ℕ)+1:ℚ) / (((7:ℕ).factorial:ℚ) * 7)

private theorem geometry : ∀ i ∈ range 16,
    mesh i 0 = edge i ∧ mesh i (pieces i) = edge (i+1) ∧
    ∀ j ∈ range (pieces i), 0.01 ≤ mesh i j ∧ mesh i j ≤ mesh i (j+1) ∧
      mesh i (j+1) ≤ 1 := by decide +kernel

private theorem endpoints : ∀ i ∈ range 16, ∀ j ∈ range (pieces i + 1),
    2 ≤ arg (mesh i j) ∧ arg (mesh i j) ≤ 5 ∧ node i j ≤ 354 ∧
    0 ≤ area (node i j) ∧
    (3 < arg (mesh i j) → point (node i j) = arg (mesh i j) - 1) := by
  decide +kernel

private theorem lines : ∀ i ∈ range 16, ∀ j ∈ range (pieces i),
    0 ≤ slope i j ∧ 0 ≤ offset i j + 1 ∧
    cap i j ≤ offset i j - 1/10^12 + slope i j * mesh i j ∧
    cap i (j+1) ≤ offset i j - 1/10^12 + slope i j * mesh i (j+1) := by
  decide +kernel

private theorem widths : ∀ i ∈ range 16, ∀ j ∈ range (pieces i),
    0 ≤ width i j - 4/10^12 ∧ width i j - 4/10^12 ≤ 1 ∧
    upperPoly (width i j - 4/10^12) ≤ mesh i (j+1) / mesh i j ∧
    mesh i (j+1) / mesh i j ≤ poly (width i j - 1/10^12) := by
  decide +kernel

private theorem totals : ∀ i ∈ range 16,
    ∑ j ∈ range (pieces i), cost i j ≤ budget i := by decide +kernel

private theorem numeric :
    (∑ i ∈ range 16, rate i * (budget i : ℝ)) ≤ 13.674576808893 := by
  have h : (∑ i ∈ range 16, (Duo55.fee i : ℚ) / 10^7 * budget i) ≤
      13674576808893/10^12 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

-- As in BE15.upper, now at every endpoint of the smaller intervals.
private theorem upper (hi : i ∈ range 16) (hj : j ∈ range (pieces i + 1)) :
    buchstabF cBuchstab (arg (mesh i j)) ≤ (cap i j : ℝ) := by
  obtain ⟨ha,hb,hk,hn,he⟩ := endpoints i hi j hj
  have ha' : (2:ℝ) ≤ arg (mesh i j) := by exact_mod_cast ha
  have hp : (0:ℝ) < arg (mesh i j) := by linarith only [ha']
  have hy : (0:ℝ) ≤ area (node i j) := by exact_mod_cast hn
  unfold cap value
  push_cast
  by_cases h : arg (mesh i j) ≤ 3
  · rw [buchstabF_on_zero_three _ hp (by exact_mod_cast h)]
    exact (div_le_div_of_nonneg_right BP15.constant_upper hp.le).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hy))
  · have h3 := lt_of_not_ge h
    have hJ := integral_cap (node i j) hk
    rw [he h3, Rat.cast_sub, Rat.cast_one] at hJ
    rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast h3.le) (by exact_mod_cast hb)]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
      (div_nonneg cBuchstab_pos.le hp.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right BP15.constant_upper hp.le)
          (by positivity))

private def levelAt (x : ℝ) := (0.499899 - x)*1149/100

private theorem level_eq (x : ℚ) : (arg x : ℝ) = levelAt (x : ℝ) := by
  unfold arg levelAt
  push_cast
  rfl

private theorem linear (hi : i ∈ range 16) (hj : j ∈ range (pieces i)) {x : ℝ}
    (hl : (mesh i j:ℝ) ≤ x) (hr : x ≤ (mesh i (j+1):ℝ)) :
    0 < levelAt x ∧ buchstabF cBuchstab (levelAt x) ≤
      (offset i j:ℝ) - 1/10^12 + (slope i j:ℝ) * x := by
  have hj' := mem_range.mp hj
  have h₁ := mem_range.mpr (show j < pieces i + 1 by omega)
  have h₂ := mem_range.mpr (show j+1 < pieces i + 1 by omega)
  have ha : (2:ℝ) ≤ arg (mesh i (j+1)) := by
    exact_mod_cast (endpoints i hi _ h₂).1
  have hl' : (arg (mesh i (j+1)):ℝ) ≤ levelAt x := by
    rw [level_eq]
    unfold levelAt
    linarith only [hr]
  have hr' : levelAt x ≤ (arg (mesh i j):ℝ) := by
    rw [level_eq]
    unfold levelAt
    linarith only [hl]
  obtain ⟨hm,_,hL,hR⟩ := lines i hi j hj
  have hm' : (0:ℝ) ≤ slope i j := by exact_mod_cast hm
  have hL' := (Rat.cast_le (K := ℝ)).mpr hL
  have hR' := (Rat.cast_le (K := ℝ)).mpr hR
  push_cast at hL' hR'
  let u := (slope i j:ℝ) * (100/1149)
  let v := (offset i j:ℝ) - 1/10^12 + (slope i j:ℝ)*0.499899
  have repr (t : ℝ) : (offset i j:ℝ) - 1/10^12 + (slope i j:ℝ)*t =
      v - u * levelAt t := by unfold u v levelAt; ring
  refine ⟨by linarith only [ha,hl'], ?_⟩
  rw [repr]
  apply BE15.secant (by unfold u; positivity) ha hl' hr'
  · rw [level_eq, ← repr, ← level_eq]
    exact (upper hi h₂).trans hR'
  · rw [level_eq, ← repr, ← level_eq]
    exact (upper hi h₁).trans hL'

-- BL07.ordinary_le with the tighter finite error allowed by S12.preGen_error.
private theorem ordinary_le {a s y : ℝ} {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^a ≤ D)
    (hs : 0 < s) (hsa : s * ordinary ≤ a) (hF : buchstabF cBuchstab s ≤ y) :
    Kernel53.factor true N ordinary D ≤ y + 1/10^12 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z, log_rpow hp]
    exact mul_pos (by norm_num [ordinary]) (log_pos hN)
  have hl : s ≤ log (Kernel53.level N ordinary D) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ hz]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp a) (hD.trans (le_max_right _ _)))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsa (log_pos hN).le
  have h := buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le hl)) hl
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  exact add_le_add (h.trans hF) he

private def block (N : ℕ) (a b : ℝ) :=
  (primes (Cut.z N b) \ primes (Cut.z N a)).filter (fun q ↦ ¬ q ∣ N)

private theorem factor (hn : threshold ≤ N) (hi : i ∈ range 16) (hj : j ∈ range (pieces i))
    {q : ℕ} (hq : q ∈ block N (mesh i j) (mesh i (j+1))) :
    multiplier N q ≤ (offset i j:ℝ) + (slope i j:ℝ) * (log q / log N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hq).1
  have hp := (mem_filter.mp hr).2
  have hp' : (0:ℝ) < q := by exact_mod_cast hp.pos
  have hq0 : Cut.z N (mesh i j) ≤ q := le_of_not_gt fun h ↦
    ho (mem_filter.mpr ⟨mem_range.mpr h,hp⟩)
  have hlo : (mesh i j:ℝ) ≤ log q / log N := by
    rw [le_div_iff₀ hl, ← log_rpow h0]
    exact log_le_log (by positivity) (Nat.ceil_le.mp hq0)
  have hhi : log q / log N ≤ (mesh i (j+1):ℝ) := by
    rw [div_le_iff₀ hl, ← log_rpow h0]
    exact log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le
  obtain ⟨ht,hf⟩ := linear hi hj hlo hhi
  have hd : (N:ℝ)^(0.499899 - log q / log N) ≤ BL18.radius N q := by
    rw [BL18.radius, rpow_sub h0, show (N:ℝ) ^ (log q / log N) = q by
      rw [rpow_def_of_pos h0,mul_div_cancel₀ _ hl.ne',exp_log hp']]
  refine (ordinary_le hn hd ht (by unfold levelAt ordinary; exact le_of_eq (by ring)) hf).trans_eq ?_
  ring

-- The same first-moment argument as BE15.moment works on any subinterval.
private theorem moment (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ q ∈ block N a b, (log q / log N) / ((q:ℝ)-1)) ≤ b - a + 1/10^12 := by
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
  have sub : block N a b ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ block N a b, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ ↦ (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ ↦ ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private theorem ordered (hi : i ∈ range 16) (hj : j ∈ range (pieces i)) :
    0.01 ≤ (mesh i j:ℝ) ∧ (mesh i j:ℝ) ≤ mesh i (j+1) ∧ (mesh i (j+1):ℝ) ≤ 1 := by
  obtain ⟨ha,hab,hb⟩ := (geometry i hi).2.2 j hj
  have ha' := (Rat.cast_le (K:=ℝ)).mpr ha
  push_cast at ha'
  exact ⟨ha', by exact_mod_cast hab, by exact_mod_cast hb⟩

/-- Bracket the reciprocal sum on both sides to handle negative intercepts. -/
private theorem bracket (hn : threshold ≤ N) (hi : i ∈ range 16) (hj : j ∈ range (pieces i)) :
    let M := ∑ q ∈ block N (mesh i j) (mesh i (j+1)), 1/((q:ℝ)-1)
    (width i j:ℝ) - 6/10^12 ≤ M ∧ M ≤ (width i j:ℝ) := by
  obtain ⟨ha,hab,hb⟩ := ordered hi hj
  have hp : 0 < (mesh i j:ℝ) := by linarith only [ha]
  have hd := div_pos (hp.trans_le hab) hp
  obtain ⟨hx,hy,hL,hU⟩ := widths i hi j hj
  have hx' := (Rat.cast_le (K:=ℝ)).mpr hx
  have hy' := (Rat.cast_le (K:=ℝ)).mpr hy
  have hL' := (Rat.cast_le (K:=ℝ)).mpr hL
  have hU' := (Rat.cast_le (K:=ℝ)).mpr hU
  unfold upperPoly poly at hL'
  unfold poly at hU'
  push_cast at hx' hy' hL' hU'
  constructor
  · refine le_trans ?_ (BD11.interval_lower hn ha hab hb)
    have hl := (le_log_iff_exp_le hd).mpr
      ((Real.exp_bound' hx' hy' (n:=7) (by decide)).trans hL')
    linarith only [hl]
  · have hx0 : 0 ≤ (width i j:ℝ) - 1/10^12 := by linarith only [hx']
    refine le_trans ?_ ((BL09.interval_sharp hn ha hab).trans ?_)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ ↦
        one_div_nonneg.mpr (sub_nonneg.mpr (by
          exact_mod_cast (mem_filter.mp (mem_sdiff.mp hq).1).2.one_le))
    rw [← le_sub_iff_add_le, log_le_iff_le_exp hd]
    exact hU'.trans (Real.sum_le_exp_of_nonneg hx0 7)

private def mass (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ q ∈ block N a b, multiplier N q / ((q:ℝ)-1)

private theorem cell (hn : threshold ≤ N) (hi : i ∈ range 16) (hj : j ∈ range (pieces i)) :
    mass N (mesh i j) (mesh i (j+1)) ≤ (cost i j:ℝ) := by
  obtain ⟨ha,hab,_⟩ := ordered hi hj
  obtain ⟨hm,hc,_⟩ := lines i hi j hj
  have hm' : (0:ℝ) ≤ slope i j := by exact_mod_cast hm
  have hc' : 0 ≤ (offset i j:ℝ)+1 := by exact_mod_cast hc
  refine le_trans (b := ∑ q ∈ block N (mesh i j) (mesh i (j+1)),
    ((offset i j:ℝ) * (1/((q:ℝ)-1)) + (slope i j:ℝ) * ((log q/log N)/((q:ℝ)-1)))) ?_ ?_
  · refine sum_le_sum fun q hq ↦ ?_
    have hp := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hq).1).1).2.one_le
    exact (div_le_div_of_nonneg_right (factor hn hi hj hq)
      (sub_nonneg.mpr (by exact_mod_cast hp) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold cost
  push_cast
  obtain ⟨hl,hu⟩ := bracket hn hi hj
  linarith only [mul_le_mul_of_nonneg_left (moment hn ha hab) hm', hl,
    mul_le_mul_of_nonneg_left hu hc']

private def cum (N : ℕ) (a : ℝ) : ℝ :=
  ∑ q ∈ primes (Cut.z N a), if ¬ q ∣ N then multiplier N q / ((q:ℝ)-1) else 0

private theorem diff (hn : threshold ≤ N) (hab : a ≤ b) :
    mass N a b = cum N b - cum N a := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hs : primes (Cut.z N a) ⊆ primes (Cut.z N b) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hab))
  unfold mass block cum
  rw [sum_filter, sum_sdiff_eq_sub hs]

/-- The half-open intervals telescope at the integer cutoffs, with the same exclusions. -/
theorem band_mass (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, multiplier N q / ((q:ℝ)-1)) ≤ (budget i:ℝ) := by
  have hi' := mem_range.mpr hi
  have h := (Rat.cast_le (K:=ℝ)).mpr (totals i hi')
  push_cast at h
  have hs : (∑ j ∈ range (pieces i),
      (cum N (mesh i (j+1)) - cum N (mesh i j))) ≤ (budget i:ℝ) := by
    refine le_trans (sum_le_sum fun j hj ↦ ?_) h
    rw [← diff hn (ordered hi' hj).2.1]
    exact cell hn hi' hj
  have ht := sum_range_sub (fun k ↦ cum N (mesh i k)) (pieces i)
  rw [ht, (geometry i hi').1, (geometry i hi').2.1] at hs
  rw [BD11.band_eq hn hi]
  exact (diff hn (BL09.endpoints hi).2).le.trans hs

theorem integrated (hn : threshold ≤ N) :
    (∑ i ∈ range 16, rate i *
      ∑ q ∈ J12a.band N i, multiplier N q / ((q:ℝ)-1)) ≤ 13.674576808893 := by
  refine le_trans (sum_le_sum fun i hi ↦ ?_) numeric
  exact mul_le_mul_of_nonneg_left (band_mass hn (mem_range.mp hi)) (BD19.rate_nonneg i)

-- Transfer the refined estimate through the same single-error accounting as BE15.
theorem prime_mass (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, rate (level N q) * (multiplier N q / ((q:ℝ)-1))) ≤ 13.674576808893 :=
  (Article169.BE15.by_level hn (fun q ↦ multiplier N q / ((q:ℝ)-1))).symm.le.trans (integrated hn)

/-- The density factor is common to all sixteen levels. -/
theorem main_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ G19.late N, rate (level N q) *
      (Charge55.scalar N (BL18.radius N q) / ((q:ℝ)-1))) ≤
      13.674576808893 * (T09.X N * Q11.density (small N ordinary)) := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prime_mass hn) hm)
  rw [sum_mul]
  refine sum_le_sum fun q _ ↦ le_of_eq ?_
  unfold Charge55.scalar multiplier
  ring

/-- The actual singleton loss uses just one progression error budget. -/
theorem singles_upper (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 13.674576808893 * (T09.X N * Q11.density (small N ordinary)) +
      44.4905661 * Charge55.totalErr N := by
  simp only [Duo55.singles, Band55.count_band]
  change (∑ i ∈ range 16, rate i * ∑ q ∈ J12a.band N i, S14.count N q) ≤ _
  rw [Article169.BE15.by_level hn (S14.count N)]
  have herr : (∑ q ∈ G19.late N, rate (level N q) * Charge55.excess N (BL18.radius N) q) ≤
      44.4905661 * Charge55.totalErr N := by
    have h := mul_le_mul_of_nonneg_left (Charge55.error hn he (BD19.admissible hn))
      (by norm_num : (0:ℝ) ≤ 14.8301887)
    rw [mul_sum] at h
    refine le_trans (sum_le_sum fun q hq ↦ ?_) (h.trans_eq (by ring))
    exact mul_le_mul_of_nonneg_right (Article169.BE15.rate_upper _) (abs_nonneg _)
  refine le_trans ?_ (add_le_add (main_upper hn he) herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq _) (BD19.rate_nonneg _)

-- Sharpen the logarithmic cutoff in BL01 for the common mass.
private theorem cutoff (hn : threshold ≤ N) :
    0.9999999999999 * log N ≤ log ((N : ℝ) / (log N)^2) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h := log_le_sub_one_of_pos (show 0 < log N / 100000000000000 by positivity)
  rw [log_div hl.ne' (by norm_num)] at h
  rw [log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat]
  linarith only [h, K15.huge hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100000000000000)]

/-- Explicit upper bound from the project threshold onward. -/
theorem mass_le (hn : threshold ≤ N) :
    T09.X N ≤ 1.000000000001 * (N : ℝ) / log N := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hm : ((N - 2 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [BL01.mass_eq]
  refine (Article169.BL01.split_mass (N - 2) (by positivity) (by positivity) (cutoff hn)).trans ?_
  calc
    _ ≤ (N : ℝ) / (log N)^2 * 2 + N * (1 / (0.9999999999999 * log N)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (by positivity))
    _ = (N : ℝ) / log N * (2 / log N + 1 / 0.9999999999999) := by
      field_simp
    _ ≤ (N : ℝ) / log N * 1.000000000001 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht : 2 / log N ≤ 0.0000000000005 :=
        (div_le_iff₀ hl).mpr (by linarith only [K15.huge hn])
      linarith only [ht]
    _ = _ := by ring

/-- The density parameter is independent of the distribution error. -/
theorem singles_of_density (hn : threshold ≤ N) (he : Even N) {d : ℝ} (hd : 0 ≤ d)
    (hc : Q11.density (small N ordinary) ≤ d * CN N / log N) :
    Duo55.singles N ≤ (13.674576808893 * 1.000000000001 * d) * H N +
      44.4905661 * Charge55.totalErr N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have h := (mul_le_mul_of_nonneg_left hc (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (mass_le hn) (by positivity))
  refine (singles_upper hn he).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 13.674576808893)).trans_eq ?_
  unfold H
  ring

/-- Preserve the extra digits of the BD10 density bound as in BE01.late_sharp. -/
theorem singles_upper_H (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ 176.434033051589 * H N + 44.4905661 * Charge55.totalErr N := by
  have hd : Q11.density (small N ordinary) ≤ 12.9023395398 * CN N / log N := by
    rw [le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < N from above hn)))]
    have h := BD10.density_upper hn he (by norm_num [ordinary] : 0.01 ≤ ordinary)
      (by norm_num [ordinary])
    norm_num [ordinary] at h ⊢
    exact h
  exact (singles_of_density hn he (by norm_num) hd).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le) le_rfl)

/-- Direct saving against the product used in Pool64.full, with the very same error. -/
theorem saving (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N + 0.097929547515 * H N ≤
      (13.6821527 * 1.000001 * 12.90234) * H N + 44.4905661 * Charge55.totalErr N := by
  linarith only [singles_upper_H hn he, P13.hpos (above hn)]

theorem singles (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Duo55.singles N < 176.434033051590 * H N := by
  linarith only [singles_upper_H hn he, Band55.small_error hn hb, P13.hpos (above hn)]

open Filter

/-- Unconditional asymptotic upper bound on all sixteen negative rows. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    Duo55.singles N < 176.434033051590 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact singles hn he hb

open Charge55
open private Article169.R64A10.shared Article169.R64A10.balance from R64A10
open private Article169.BQ12.incl from Route60.Q12

/-- Keep the actual root and all distribution errors free for later improvements. -/
theorem ledger_with_errors (hn : threshold ≤ N) (he : Even N) :
    18 * Book52.sift N ordinary - 169.8730470278333438882 * H N -
      310.4528302 * totalErr N + 5.3207547 * Third58.refund N ≤ Budget64.S N := by
  unfold Budget64.S
  rw [← BP16.ledger hn]
  linarith only [singles_upper_H hn he, Pool64.net hn he, BP17.explicit000 hn he]

-- Pool64's independent net and reserve arguments, each using the new singletons once.
theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.245034072166 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (ledger_with_errors hn he)
  linarith only [Integrated56.root hn he hb, Band55.small_error hn hb, P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.245034072166 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [full hn he hb,h]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.783409177651 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem gap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 110.311971131741 * H N := by
  have hr := sum_le_sum_of_subset_of_nonneg (f := Article169.R64A10.reserve N)
    (Article169.BQ12.incl hn) (fun _ hp _ ↦ Article169.R64A10.reserve_nonneg hp)
  have hm := Article169.R64A10.balance hn
  rw [Pool64.first_cross,Pool60.second] at hm
  rw [← BP16.ledger hn,R64A01.price hn,Pool64.first_cross,Pool60.second]
  linarith only [Article169.R64A10.shared hn he,hr,hm,Integrated56.root hn he hb,
    singles_upper_H hn he,
    BP08.explicit_lower hn he,BQ11.explicit_one hn he,BQ11.explicit_two hn he,
    Rect64.pair11 hn he,Rect64.pair12 hn he,Rect64.pair22 hn he,
    BP17.explicit000 hn he,BP17.explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    62.245034072166 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) ∧
    Joint.Pooled N 1.783409177651 ∧
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) < 110.311971131741 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨full hn he hb, pooled hn he hb, gap hn he hb⟩

/-- Normalized gain, retaining the original refund and exclusion charge. -/
theorem budget_gain (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Budget64.available N + 0.0054405304175 < Budget64.balance N := by
  have hp := P13.hpos (above hn)
  have hh : 62.245034072166 + 5.3207547 * Third58.refund N / H N < Budget64.S N / H N := by
    rw [lt_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    exact full hn he hb
  unfold Budget64.available Budget64.balance Budget64.rowFee
  linarith only [hh]

/-- Conditional entry point for R65. Both payment hypotheses still need verification. -/
theorem paid_of_budget (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ha : 1/10^98 ≤ Budget64.available N + 0.0054405304175)
    (hg : Joint.Groups N (Budget64.available N + 0.0054405304175)) :
    Ledger65.Paid N := by
  have hs := budget_gain hn he hb
  unfold Budget64.balance at hs
  apply Bridge65.from_groups hn ((Budget64.exact_rows hn _).mpr (le_refl (Budget64.rowFee N))) hg
    ((Budget64.exact_edge hn _).mpr (le_refl (Budget64.edgeFee N))) ha
  linarith only [hs]

/-- The remaining bill condition is sufficient, and is not discharged here. -/
theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N ≤ 62.244972165521 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  exact lt_of_lt_of_le (by linarith only [h,full hn he hb,P13.hpos (above hn)])
    (Sharp54.account hn)

#print axioms integrated
#print axioms singles_of_density
#print axioms singles_upper_H
#print axioms saving
#print axioms main
#print axioms ledger_with_errors
#print axioms eventual
#print axioms budget_gain
#print axioms paid_of_budget
#print axioms count
end Article169.R66A03
