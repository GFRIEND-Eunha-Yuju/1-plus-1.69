import Overlap93

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A94N06
open Finset Real Sift V04 Charge55 GoldbachBelowTwo.Sieve
open A90N18 (Y Y_lt M marked joint_product)
open R70A12 (wide mult)
open C89N02 (term splitBand)
open A92N18 (scored)
open Reverse92 (score)
variable {N q i j : ℕ} {a b : ℝ}


/-! The off-diagonal correction has the same moduli and the same five-cell
error as Best93. Only the lower quadrature is changed. -/
open private Article169.R66A14.edge Article169.R66A14.ap Article169.R66A14.x0 from R66A14
open private Article169.A81N17.ker Article169.A81N17.cum Article169.A81N17.diff
  Article169.A81N17.cell Article169.A81N17.vert Article169.A81N17.coeff
  Article169.A81N17.upper Article169.A81N17.pair from A81N17
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11
open private Article169.R66A03.block from R66A03
open private Article169.A80N17.cellErr from A80N17
open private Article169.BQ16.keys Article169.BQ16.inject from Route60.Q16
open private Article169.Next75A17.base Article169.Next75A17.base_id
  Article169.Next75A17.base_pos from Next75A17

namespace Rect
variable {x : ℝ} {k : ℕ}
local notation "ed" => Article169.R66A14.edge
local notation "bl" => Article169.R66A03.block
local notation "sz" => V04.size

private def steps (i : ℕ) := if i = 0 ∨ i = 10 then 64 else if i = 8 ∨ i = 9 then 16 else 48
private def pt (i k : ℕ) : ℚ := ed i + (ed (i+1) - ed i) * k / steps i
private def weights (i k : ℕ) : ℕ × ℕ :=
  match i with
  | 0 => ([(16111549553804,16094346220827),(16059799583297,16042707103681),
           (16008380987447,15991398298611),(15957290592949,15940416647017),
           (15906525268227,15889759029107),(15856081920056,15839422365990),
           (15805957495156,15789403616837),(15756148978448,15739699779393),
           (15706653392846,15690307888981),(15657467798554,15641225018022),
           (15608589292321,15592448275619),(15560015007136,15543974806724),
           (15511742111878,15495801791371),(15463767810102,15447926444791),
           (15416089339373,15400346017001),(15368703972291,15353057790727),
           (15321609014476,15306059082377),(15274801803843,15259347241747),
           (15228279711660,15212919649968),(15182040140276,15166773720791),
           (15136080524523,15120906898227),(15090398329037,15075316658273),
           (15044991049842,15030000506405),(14999856212408,14984955978603),
           (14954991372580,14940180639530),(14910394114501,14895672083724),
           (14866062051659,14851427933691),(14821992825812,14807445840129),
           (14778184105550,14763723482529),(14734633588679,14720258565980),
           (14691338998719,14677048823857),(14648298086427,14634092015513),
           (14605508629016,14591385926282),(14562968428839,14548928368029),
           (14520675314370,14506717177423),(14478627139129,14464750216273),
           (14436821781735,14423025370752),(14395257144746,14381540551843),
           (14353931155146,14340293694155),(14312841762757,14299282756820),
           (14271986942574,14258505720490),(14231364690978,14217960590450),
           (14190973027793,14177645393915),(14150809995174,14137558180498),
           (14110873657599,14097697021588),(14071162101289,14058060010309),
           (14031673433465,14018645261652),(13992405782603,13979450911622),
           (13953357299041,13940475116044),(13914526152788,13901716052169),
           (13875910534321,13863171917310),(13837508653792,13824840929073),
           (13799318742300,13786721323538),(13761339049166,13748811357435),
           (13723567843199,13711109306349),(13686003412999,13673613463894),
           (13648644064844,13636322143305),(13611488124079,13599233675546),
           (13574533933493,13562346410430),(13537779854959,13525658714493),
           (13501224267048,13489168972891),(13464865566410,13452875587548),
           (13428702166320,13416776978139),(13392732497641,13380871580670)] : List (ℕ × ℕ)).getD k (0,0)
  | 1 => ([(14371105306245,14357429960734),(14329917686119,14316321076251),
           (14288965478176,14275446930487),(14248246669882,14234805518568),
           (14207759271458,14194394858506),(14167501315668,14154212990765),
           (14127470858341,14114257977106),(14087665975452,14074527902874),
           (14048084766748,14035020872769),(14008725351470,13995735014509),
           (13969585870779,13956668475818),(13930664486312,13917819425283),
           (13891959380258,13879186051705),(13853468755255,13840766563638),
           (13815190832713,13802559190507),(13777123854696,13764562180186),
           (13739266082556,13726773799824),(13701615795989,13689192336259),
           (13664171294043,13651816094494),(13626930894495,13614643397808),
           (13589892932378,13577672588723),(13553055762481,13540902026017),
           (13516417755600,13504330087977),(13479977301104,13467955169362),
           (13443732805548,13431775682316),(13407682692567,13395790056011),
           (13371825402219,13359996736847),(13336159392488,13324394186505),
           (13300683135851,13288980884930),(13265395122593,13253755326591),
           (13230293858532,13218716022323),(13195377864337,13183861499587),
           (13160645678009,13149190299582),(13126095851110,13114700980599),
           (13091726952056,13080392114336),(13057537562453,13046262289158),
           (13023526280239,13012310106575),(12989691717073,12978534183464),
           (12956032498811,12944933151218),(12922547266433,12911505654451),
           (12889234674385,12878250352287),(12856093390594,12845165917986),
           (12823122097460,12812251037601),(12790319490344,12779504411138),
           (12757684277485,12746924752296),(12725215181395,12714510786738),
           (12692910937067,12682261253546),(12660770291727,12650174905141)] : List (ℕ × ℕ)).getD k (0,0)
  | 2 => ([(13063891429445,13052602893533),(13029847087940,13018617737992),
           (12995979722919,12984809098366),(12962287958101,12951175602868),
           (12928770430585,12917715894740),(12895425793061,12884428629682),
           (12862252710763,12851312478531),(12829249863232,12818366125148),
           (12796415943977,12785588266407),(12763749658440,12752977613881),
           (12731249726540,12720532890966),(12698914880870,12688252834346),
           (12666743866419,12656136193942),(12634735441493,12624181731670),
           (12602888376709,12592388222126),(12571201454454,12560754452812),
           (12539673470450,12529279222266),(12508303231482,12497961342024),
           (12477089556890,12466799634832),(12446031277078,12435792935838),
           (12415127235064,12404940090755),(12384376284295,12374239957754),
           (12353777290378,12343691405455),(12323329129113,12313293314611),
           (12293030688536,12283044575796),(12262880867300,12252944090750),
           (12232878573868,12222990772918),(12203022728622,12193183545084),
           (12173312261538,12163521341432),(12143746113232,12134003106248),
           (12114323235322,12104627793308),(12085042588457,12075394367597),
           (12055903143824,12046301803562),(12026903882375,12017349085643),
           (11998043795531,11988535207334),(11969321883216,11959859172911),
           (11940737155921,11931319995143),(11912288632465,11902916697299),
           (11883975342275,11874648310650),(11855796323392,11846513876238),
           (11827750622522,11818512444608),(11799837295900,11790643074732),
           (11772055408889,11762904834198),(11744404034725,11735296800254),
           (11716882256277,11707818057847),(11689489164457,11680467701007),
           (11662223858828,11653244832041),(11635085447025,11626148561914)] : List (ℕ × ℕ)).getD k (0,0)
  | 3 => ([(6386611454815,6384040983520),(6378463891426,6375900389317),
           (6370337089517,6367780529739),(6362230969054,6359681326446),
           (6354145452054,6351602699854),(6346080460317,6343544571395),
           (6338035914676,6335506864261),(6330011738181,6327489500219),
           (6322007853719,6319492401983),(6314024183181,6311515494041),
           (6306060652147,6303558697971),(6298117182656,6295621939657),
           (6290193700213,6287705142286),(6282290128873,6279808231253),
           (6274406393436,6271931131964),(6266542420030,6264073769249),
           (6258698134279,6256236069187),(6250873461820,6248417958585),
           (6243068329611,6240619363667),(6235282664797,6232840211202),
           (6227516394359,6225080428850),(6219769445527,6217339944745),
           (6212041746175,6209618687096),(6204333225996,6201916583009),
           (6196643812005,6194233562974),(6188973434496,6186569554911),
           (6181322022491,6178924488711),(6173689505616,6171298294358),
           (6166075813525,6163690902500),(6158480877735,6156102242612),
           (6150904627757,6148532246856),(6143346996130,6140980845049),
           (6135807912862,6133447970211),(6128287311239,6125933552759),
           (6120785121396,6118437526924),(6113301277717,6110959823356),
           (6105835712345,6103500375602),(6098388358462,6096059116826),
           (6090959148636,6088635981456),(6083548018076,6081230901929),
           (6076154900466,6073843812848),(6068779728698,6066474650246),
           (6061422439714,6059123346746),(6054082966960,6051789839094),
           (6046761246831,6044474061718),(6039457214369,6037175951021),
           (6032170805543,6029895443100),(6024901957034,6022632473957)] : List (ℕ × ℕ)).getD k (0,0)
  | 4 => ([(6564483469524,6561748979278),(6555876080763,6553149154278),
           (6547291234023,6544571842167),(6538728841266,6536016954259),
           (6530188814885,6527484402360),(6521671065408,6518974101055),
           (6513175508381,6510485960828),(6504702055098,6502019897314),
           (6496250620951,6493575822954),(6487821119151,6485153653260),
           (6479413465177,6476753302366),(6471027573493,6468374686301),
           (6462663359627,6460017720907),(6454320740676,6451682321329),
           (6445999632682,6443368404630),(6437699951836,6435075888583),
           (6429421616436,6426804689710),(6421164544160,6418554726000),
           (6412928652390,6410325916580),(6404713860085,6402118179839),
           (6396520086498,6393931434704),(6388347251416,6385765600395),
           (6380195273811,6377620597767),(6372064074362,6369496346786),
           (6363953573261,6361392768715),(6355863692683,6353309783642),
           (6347794353735,6345247313522),(6339745477290,6337205281339),
           (6331716986387,6329183608704),(6323708803857,6321182218221),
           (6315720852295,6313201033510),(6307753055573,6305239977691),
           (6299805337170,6297298975047),(6291877620837,6289377950355),
           (6283969832836,6281476826645),(6276081896192,6273595530936),
           (6268213736846,6265733988086),(6260365281040,6257892123399),
           (6252536454245,6250069863691),(6244727183265,6242267135184),
           (6236937395119,6234483864618),(6229167016690,6226719979597),
           (6221415975143,6218975408167),(6213684199136,6211250077602),
           (6205971615968,6203543917248),(6198278155148,6195856854954),
           (6190603745491,6188188819968),(6182948316218,6180539741834)] : List (ℕ × ℕ)).getD k (0,0)
  | 5 => ([(10289437982264,10282468039073),(10268306764599,10261365792343),
           (10247262161989,10240349983247),(10226303643155,10219420081607),
           (10205430680565,10198575562160),(10184642752452,10177815902456),
           (10163939338910,10157140586667),(10143319926788,10136549100617),
           (10122784004744,10116040936633),(10102331067634,10095615589081),
           (10081960613000,10075272557788),(10061672142998,10055011346036),
           (10041465163850,10034831461028),(10021339184820,10014732414830),
           (10001293721187,9994713721325),(9981328289272,9974774901098),
           (9961442411980,9954915475828),(9941635613887,9935134973115),
           (9921907424879,9915432922773),(9902257377331,9895808859571),
           (9882685008368,9876262320903),(9863189858165,9856792848412),
           (9843771470327,9837399987539),(9824429392872,9818083286471),
           (9805163176238,9798842298060),(9785972375455,9779676577586),
           (9766856548338,9760585684492),(9747815256841,9741569180965),
           (9728848065455,9722626633468),(9709954542786,9703757611099),
           (9691134259658,9684961687419),(9672386791985,9666238437521),
           (9653711717576,9647587441155),(9635108618238,9629008280566),
           (9616577078403,9610500541802),(9598116685449,9592063814332),
           (9579727031751,9573697688938),(9561407710097,9555401762230),
           (9543158318666,9537175631618),(9524978457294,9519018898980),
           (9506867729661,9500931168421),(9488825741990,9482912047514),
           (9470852104031,9464961146261),(9452946428121,9447078077975),
           (9435108328964,9429262459444),(9417337424664,9411513909845),
           (9399633336909,9393832050506),(9381995689232,9376216506588)] : List (ℕ × ℕ)).getD k (0,0)
  | 6 => ([(10612141935782,10604714677223),(10589665942557,10582270459661),
           (10567284954103,10559921045180),(10544998368804,10537665834897),
           (10522805590767,10515504234310),(10500706028851,10493435654161),
           (10478699096945,10471459510054),(10456784214596,10449575221725),
           (10434960804612,10427782215332),(10413228295801,10406079920621),
           (10391586121285,10384467772509),(10370033719087,10362945210400),
           (10348570531661,10341511678557),(10327196006764,10320166625136),
           (10305909595343,10298909504200),(10284710754177,10277739772989),
           (10263598943605,10256656894095),(10242573629559,10235660333342),
           (10221634280662,10214749562592),(10200780371138,10193924056752),
           (10180011379287,10173183295208),(10159326786889,10152526762333),
           (10138726081538,10131953945072),(10118208752558,10111464336933),
           (10097774296270,10091057432647),(10077422210887,10070732733180),
           (10057151998818,10050489743352),(10036963168009,10030327970418),
           (10016855228819,10010246927106),(9996827696387,9990246129176),
           (9976880088545,9970325097425),(9957011928766,9950483354668),
           (9937222743147,9930720428673),(9917512061438,9911035851059),
           (9897879417137,9891429157127),(9878324348650,9871899884629),
           (9858846396480,9852447576501),(9839445105538,9833071778485),
           (9820120023996,9813772040203),(9800870703747,9794547914628),
           (9781696699936,9775398958483),(9762597571612,9756324731522),
           (9743572881461,9737324796729),(9724622194106,9718398721948),
           (9705745079655,9699546076276),(9686941110183,9680766433509),
           (9668209860955,9662059370857),(9649550911279,9643424468029)] : List (ℕ × ℕ)).getD k (0,0)
  | 7 => ([(6551786023607,6549039057561),(6543211909191,6540472463438),
           (6534660205946,6531928252273),(6526130827548,6523406335029),
           (6517623685705,6514906625548),(6509138693176,6506429037530),
           (6500675764460,6497973483839),(6492234812619,6489539879670),
           (6483815753737,6481128138090),(6475418500577,6472738176367),
           (6467042970850,6464369907706),(6458689078465,6456023249982),
           (6450356740975,6447698118298),(6442045873837,6439394430712),
           (6433756395486,6431112103164),(6425488223065,6422851053735),
           (6417241273557,6414611201511),(6409015467223,6406392463144),
           (6400810720878,6398194759562),(6392626954393,6390018009470),
           (6384464088585,6381862131452),(6376322041497,6373727047681),
           (6368200735613,6365612676708),(6360100090156,6357518941149),
           (6352020027466,6349445761310),(6343960468361,6341393059815),
           (6335921335327,6333360758415),(6327902550956,6325348779543),
           (6319904037929,6317357046326),(6311925718964,6309385482632),
           (6303967519124,6301434010760),(6296029360946,6293502556300),
           (6288111169067,6285591043508),(6280212868479,6277699397044),
           (6272334384326,6269827542170),(6264475642487,6261975404163),
           (6256636568525,6254142909360),(6248817088201,6246329984640),
           (6241017128773,6238536556122),(6233236617055,6230762551099),
           (6225475480664,6223007896788),(6217733646818,6215272521526),
           (6210011044335,6207556352769),(6202307600770,6199859319947),
           (6194623245167,6192181351711),(6186957907556,6184522376431),
           (6179311516011,6176882325130),(6171684000936,6169261127199)] : List (ℕ × ℕ)).getD k (0,0)
  | 8 => ([(4698452258883,4697132487779),(4694041150937,4692724180123),
           (4689638317533,4688324139557),(4685243735891,4683932342367),
           (4680857381090,4679548767152),(4676479233353,4675173387545),
           (4672109266084,4670806184164),(4667747459561,4666447130931),
           (4663393788951,4662096207045),(4659048231584,4657753389714),
           (4654710765663,4653418655443),(4650381367888,4649091982407),
           (4646060016442,4644773347467),(4641746687525,4640462729632),
           (4637441360497,4636160104920),(4633144013321,4631865450910)] : List (ℕ × ℕ)).getD k (0,0)
  | 9 => ([(5121133301992,5119522974910),(5115893306148,5114286594197),
           (5110664023208,5109060913722),(5105445419298,5103845901774),
           (5100237461112,5098641526342),(5095040117252,5093447753775),
           (5089853355636,5088264551370),(5084677142850,5083091888018),
           (5079511447428,5077929730926),(5074356237228,5072778048237),
           (5069211479745,5067636808716),(5064077144394,5062505979468),
           (5058953197876,5057385530566),(5053839610398,5052275428836),
           (5048736350031,5047175643492),(5043643384962,5042086143885)] : List (ℕ × ℕ)).getD k (0,0)
  | 10 => ([(7072452774883,7069218085070),(7062462828251,7059237584401),
           (7052501062151,7049285227013),(7042567359978,7039360891570),
           (7032661601252,7029464461943),(7022783668995,7019595819834),
           (7012933447114,7009754847380),(7003110817716,6999941429825),
           (6993315665493,6990155451132),(6983547874927,6980396796765),
           (6973807332437,6970665351536),(6964093924185,6960961001787),
           (6954407535958,6951283635499),(6944748055892,6941633139563),
           (6935115371379,6932009402860),(6925509371688,6922412313635),
           (6915929946211,6912841761240),(6906376984088,6903297636500),
           (6896850376683,6893779829232),(6887350014223,6884288231593),
           (6877875789627,6874822734248),(6868427593575,6865383231286),
           (6859005319706,6855969615021),(6849608861771,6846581778827),
           (6840238113636,6837219617127),(6830892969977,6827883024691),
           (6821573326196,6818571896712),(6812279076817,6809286130400),
           (6803010119713,6800025620753),(6793766351475,6790790265174),
           (6784547668605,6781579962272),(6775353970143,6772394609231),
           (6766185154358,6763234105107),(6757041120549,6754098349022),
           (6747921767852,6744987241348),(6738826996217,6735900682724),
           (6729756708098,6726838572361),(6720710802660,6717800813820),
           (6711689183323,6708787307471),(6702691751881,6699797956359),
           (6693718410759,6690832663943),(6684769062995,6681891334107),
           (6675843614434,6672973868962),(6666941967635,6664080174924),
           (6658064027721,6655210156865),(6649209700703,6646363719780),
           (6640378891757,6637540770501),(6631571508716,6628741214203),
           (6622787457255,6619964959206),(6614026645065,6611211912800),
           (6605288979968,6602481983121),(6596574370246,6593775078816),
           (6587882724938,6585091108740),(6579213954108,6576429981682),
           (6570567966778,6567791608423),(6561944672629,6559175900031),
           (6553343983679,6550582766179),(6544765810582,6542012118835),
           (6536210064982,6533463869905),(6527676659558,6524937931182),
           (6519165506490,6516434215872),(6510676518956,6507952637093),
           (6502209609523,6499493109476),(6493764693890,6491055545421)] : List (ℕ × ℕ)).getD k (0,0)
  | _ => (0,0)

private def wl (i k : ℕ) : ℚ := (weights i k).1 / (10^16:ℚ)
private def wr (i k : ℕ) : ℚ := (weights i k).2 / (10^16:ℚ)
private def wt (i k : ℕ) := wl i k + if k = 0 then 0 else wr i (k-1)
private def bands : Finset ℕ := range 11
private def quad (i : ℕ) (f : ℚ → ℚ) := ∑ k ∈ range (steps i+1), wt i k * f (pt i k)

/-- Evaluate the 11-term logarithm polynomial with one denominator.
The integer identity avoids repeated fraction normalization at every node. -/
private def packed (x : ℚ) : ℚ :=
  let n := x.num
  let d := (x.den : ℤ)
  ((29099070 * n^1 * d^20 +
    9699690 * n^3 * d^18 +
    5819814 * n^5 * d^16 +
    4157010 * n^7 * d^14 +
    3233230 * n^9 * d^12 +
    2645370 * n^11 * d^10 +
    2238390 * n^13 * d^8 +
    1939938 * n^15 * d^6 +
    1711710 * n^17 * d^4 +
    1531530 * n^19 * d^2 +
    1385670 * n^21 * d^0 : ℤ) : ℚ) / ((14549535 * d^21 : ℤ) : ℚ)

private theorem packed_eq (s : ℚ) :
    packed ((s-2)/s) = Article169.BQ11.poly s := by
  unfold Article169.BQ11.poly
  generalize (s-2)/s = x
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have h : (x.num:ℚ) / x.den = x := Rat.num_div_den x
  conv_rhs => rw [← h]
  unfold packed
  dsimp only
  push_cast
  norm_num [sum_range_succ]
  field_simp
  ring

private def quick (a b : ℚ) : ℚ :=
  let s := (0.499899 - (a+b))*11.49
  (⌊3.5621448359457 * packed ((s-2)/s) / s * 10^10⌋ - 1 : ℤ) / (10^10:ℚ)

private theorem quick_eq (a b : ℚ) : quick a b = Article169.A81N17.coeff a b := by
  unfold quick Article169.A81N17.coeff
  simp only [packed_eq]
private def rate (j : ℕ) := 12.9023388 * quad 0 (fun a ↦ quad j (quick a))

set_option maxHeartbeats 650000000 in
private theorem geometry : ∀ i ∈ bands, pt i 0 = ed i ∧ pt i (steps i) = ed (i+1) ∧
    wl i (steps i) = 0 ∧ (∀ k ∈ range (steps i+1), 0.08 ≤ pt i k ∧
      pt i k ≤ ed (i+1) ∧ pt i k ≤ 1 ∧ 0 ≤ wt i k) ∧
    ∀ k ∈ range (steps i), pt i k < pt i (k+1) ∧
      wl i k + wr i k + 2/10^12 ≤ Article169.BQ11.poly (pt i (k+1) / pt i k + 1) ∧
      (pt i (k+1) - pt i k) + 1/10^12 ≤ pt i k * wl i k + pt i (k+1) * wr i k := by
  decide +kernel

private theorem node (hi : i ∈ bands) (hk : k ∈ range (steps i+1)) :
    0.08 ≤ (pt i k:ℝ) ∧ (pt i k:ℝ) ≤ ed (i+1) ∧ (pt i k:ℝ) ≤ 1 ∧ 0 ≤ (wt i k:ℝ) := by
  obtain ⟨h1,h2,h3,h4⟩ := (geometry i hi).2.2.2.1 k hk
  exact ⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr h1,Rat.cast_le.mpr h2,by exact_mod_cast h3,Rat.cast_nonneg.mpr h4⟩

private theorem oneCell (hn : threshold ≤ N) (hi : i ∈ bands) (hx : x + (ed (i+1):ℝ) ≤ 0.325)
    (hk : k ∈ range (steps i)) :
    (wl i k:ℝ)*Article169.A81N17.ker x (pt i k) + (wr i k:ℝ)*Article169.A81N17.ker x (pt i (k+1)) ≤
      Article169.A81N17.cum N x (pt i (k+1)) - Article169.A81N17.cum N x (pt i k) := by
  have ha := (node hi (k := k) (mem_range.mpr ((mem_range.mp hk).trans (Nat.lt_succ_self _)))).1
  have hb := node hi (k := k+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hk)))
  obtain ⟨hab,hL,hU⟩ := (geometry i hi).2.2.2.2 k hk
  have hab' : (pt i k:ℝ) < pt i (k+1) := Rat.cast_lt.mpr hab
  rw [← Article169.A81N17.diff hn hab'.le]
  refine Article169.A81N17.cell hn ha hab' hb.2.2.1 (by linarith only [hx,hb.2.1]) ?_ ?_
  · have h1 : 2 ≤ ((pt i (k+1) / pt i k + 1 : ℚ) : ℝ) := by
      push_cast
      have h : 1 ≤ (pt i (k+1):ℝ) / pt i k :=
        (one_le_div (by linarith only [ha] : 0 < (pt i k:ℝ))).mpr hab'.le
      linarith only [h]
    have h := (Rat.cast_le (K:=ℝ)).mpr hL |>.trans (Article169.BQ11.poly_le h1)
    push_cast at h
    rw [add_sub_cancel_right] at h
    exact le_sub_iff_add_le.mpr h
  · have h := (Rat.cast_le (K:=ℝ)).mpr hU
    push_cast at h
    exact h

private def dot (i : ℕ) (f : ℝ → ℝ) := ∑ k ∈ range (steps i+1), (wt i k:ℝ) * f (pt i k)
private theorem axis (hn : threshold ≤ N) (hi : i ∈ bands) (hx : x + (ed (i+1):ℝ) ≤ 0.325) :
    dot i (Article169.A81N17.ker x) ≤ ∑ p ∈ J12a.band N i, Article169.A81N17.ker x (sz N p) * Z13.a p := by
  have h := sum_le_sum (s := range (steps i)) fun k hk ↦ oneCell hn hi hx hk
  obtain ⟨h0,h1,h2,_⟩ := geometry i hi
  rw [sum_range_sub (fun k ↦ Article169.A81N17.cum N x (pt i k)),h0,h1,sum_add_distrib] at h
  have h11 : i < 11 := (show ∀ j ∈ bands, j < 11 by decide) i hi
  rw [BD11.band_eq hn (show i < 16 by omega)]
  change _ ≤ ∑ p ∈ bl N (Range52.edge i) (Range52.edge (i+1)), _
  rw [Article169.A81N17.diff hn (BL09.endpoints (show i < 16 by omega)).2]
  refine le_trans (le_of_eq ?_) h
  unfold dot wt
  simp only [Rat.cast_add,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ,h2,Rat.cast_zero,zero_mul,add_zero]
  · rw [sum_range_succ']
    simp


private def pairMass (N i j : ℕ) :=
  ∑ p ∈ J12a.band N i, ∑ q ∈ J12a.band N j,
    Article169.A81N17.ker (sz N p) (sz N q) * Z13.a q * Z13.a p

private theorem rectangle (hn : threshold ≤ N) (hi : i ∈ bands) (hj : j ∈ bands)
    (hu : ed (i+1) + ed (j+1) ≤ 0.325) :
    (quad i (fun a ↦ quad j (Article169.A81N17.coeff a)):ℝ) ≤ pairMass N i j := by
  have hh : (ed (i+1):ℝ) + ed (j+1) ≤ 0.325 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hu
    norm_num at h ⊢
    exact h
  have ha : (quad i (fun a ↦ quad j (Article169.A81N17.coeff a)):ℝ) ≤
      dot i (fun a ↦ ∑ q ∈ J12a.band N j, Article169.A81N17.ker a (sz N q)*Z13.a q) := by
    unfold quad dot
    push_cast
    refine sum_le_sum fun k hk ↦ ?_
    obtain ⟨h1,h2,_,h3⟩ := node hi hk
    apply mul_le_mul_of_nonneg_left _ h3
    refine le_trans ?_ (axis hn hj (add_le_add_left h2 _ |>.trans hh))
    refine sum_le_sum fun l hl ↦ ?_
    obtain ⟨h4,h5,_,h6⟩ := node hj hl
    exact mul_le_mul_of_nonneg_left (Article169.A81N17.vert h1 h4 ((add_le_add h2 h5).trans hh)) h6
  refine ha.trans ?_
  unfold dot pairMass
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := J12a.band N i)]
  refine sum_le_sum fun q hq ↦ ?_
  have hq' := Article169.A81N17.upper ((show ∀ j ∈ bands, j < 11 by decide) j hj) hq
  have ax := mul_le_mul_of_nonneg_right
    (axis hn hi (x := sz N q) (by linarith only [hh,hq'])) (Article169.R66A14.ap hq)
  unfold dot at ax
  rw [sum_mul,sum_mul] at ax
  refine le_trans (le_of_eq ?_) (ax.trans_eq ?_)
  · refine sum_congr rfl fun k _ ↦ ?_
    unfold Article169.A81N17.ker
    rw [add_comm (pt i k:ℝ)]; ring
  · refine sum_congr rfl fun p _ ↦ ?_
    unfold Article169.A81N17.ker
    rw [add_comm (sz N q)]; ring


private theorem off (hn : threshold ≤ N) (he : Even N)
    (hj : j ∈ bands) (hne : 0 ≠ j) (hu : ed 1 + ed (j+1) ≤ 0.325)
    {B : ℚ} (hB : B ≤ rate j) :
    (B:ℝ) * Article169.Next75A17.base N - Article169.A80N17.cellErr N 0 j ≤
      BQ16.cross N 0 j := by
  have hj' := (show ∀ l ∈ bands, l < 11 by decide) j hj
  apply A92N06.charge (by omega) hne hn he
  have h := (Rat.cast_le (K:=ℝ)).mpr hB
  unfold rate at h
  rw [show quick = Article169.A81N17.coeff from funext fun a ↦ funext (quick_eq a)] at h
  rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
  refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
  rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
    sum_image (Article169.BQ16.inject hne N),sum_product]
  refine (mul_le_mul_of_nonneg_left (rectangle hn (by decide : 0 ∈ bands) hj hu)
    (Article169.R66A14.x0 he)).trans ?_
  unfold pairMass
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun q hq ↦ Article169.A81N17.pair hn he (by decide : 0 < 11) hj' hu hne hp hq

open private Article169.BQ16.acts Article169.BQ16.apart Article169.BQ16.cross_eq from Route60.Q16
open private Article169.BQ11.early Article169.BQ11.product_eq from Route60.Q11
open private Article169.Next75A17.fee Article169.Next75A17.fee_bound
  Article169.Next75A17.crossTag Article169.Next75A17.digit from Next75A17

local notation "keys" => Article169.BQ16.keys
local notation "digit" => Article169.Next75A17.digit
local notation "fee" => Article169.Next75A17.fee
local notation "base" => Article169.Next75A17.base

private theorem tagged (hn : threshold ≤ N) (he : Even N) (hj : j ∈ bands)
    (hne : 0 ≠ j) (hu : ed 1 + ed (j+1) ≤ 0.325) (hs : keys N 0 j ⊆ Next75A17.rows N)
    {B : ℚ} (hB : B ≤ rate j) :
    (B:ℝ) * base N - fee N (digit 0 + digit j) ≤
      ∑ t ∈ keys N 0 j, Article169.BQ16.acts N t := by
  have hj' := (show ∀ l ∈ bands, l < 11 by decide) j hj
  have herr := Article169.Next75A17.fee_bound hs (Article169.Next75A17.crossTag N hne)
  have hm : (B:ℝ) * base N ≤ ∑ t ∈ keys N 0 j,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hB
    unfold rate at h
    rw [show quick = Article169.A81N17.coeff from funext fun a ↦ funext (quick_eq a)] at h
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
    rw [mul_right_comm,Article169.Next75A17.base_id,Article169.BQ16.keys,
      sum_image (Article169.BQ16.inject hne N),sum_product]
    refine (mul_le_mul_of_nonneg_left (rectangle hn (by decide : 0 ∈ bands) hj hu)
      (Article169.R66A14.x0 he)).trans ?_
    unfold pairMass
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun q hq ↦ Article169.A81N17.pair hn he (by decide : 0 < 11) hj' hu hne hp hq
  refine (sub_le_sub hm herr).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem early (hn : threshold ≤ N) (he : Even N) (hj : j < 3)
    (hne : 0 ≠ j) (hu : ed 1 + ed (j+1) ≤ 0.325) {B : ℚ} (hB : B ≤ rate j) :
    (B:ℝ) * base N - fee N (digit 0 + digit j) ≤ BQ16.cross N 0 j := by
  rw [Article169.BQ16.cross_eq (by decide : 0 < 3) hj hne]
  refine tagged hn he (mem_range.mpr (by omega : j < 11)) hne hu ?_ hB
  intro t ht
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  apply mem_union_left
  refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
  intro r hr
  rcases mem_insert.mp hr with h | h
  · rw [h]; exact Article169.BQ11.early (by decide : 0 < 3) hp
  · rw [mem_singleton.mp h]; exact Article169.BQ11.early hj hq

private theorem tail (hn : threshold ≤ N) (he : Even N) (hl : 4 ≤ j) (hj : j < 8)
    (hu : ed 1 + ed (j+1) ≤ 0.325) {B : ℚ} (hB : B ≤ rate j) :
    (B:ℝ) * base N - fee N (digit 0 + digit j) ≤ Anchor57.block N j := by
  have hne : 0 ≠ j := by omega
  have hs : keys N 0 j ⊆ Next75A17.rows N := by
    intro t ht
    refine mem_union_right _ (mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨hl,hj⟩,?_⟩)
    rw [Anchor57.bag,Article169.BQ11.product_eq N (by omega : 1 ≤ j)]
    exact ht
  refine (tagged hn he (mem_range.mpr (by omega : j < 11)) hne hu hs hB).trans_eq ?_
  rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N),Anchor57.block,
    Article169.BQ11.product_eq N (by omega : 1 ≤ j)]
  rfl

set_option maxHeartbeats 900000000 in
private theorem num1 : 0.2846435649881378 ≤ rate 1 := by decide +kernel

theorem cross1 (hn : threshold ≤ N) (he : Even N) :
    0.2846435649881378 * Article169.Next75A17.base N - Article169.Next75A17.fee N 1 ≤
      BQ16.cross N 0 1 := by
  rw [show (0.2846435649881378:ℝ) = ((0.2846435649881378:ℚ):ℝ) by norm_num]
  exact early (j:=1) hn he (by decide) (by decide) (by decide +kernel) num1

#print axioms cross1

set_option maxHeartbeats 900000000 in
private theorem num2 : 0.2500682390988121 ≤ rate 2 := by decide +kernel

theorem cross2 (hn : threshold ≤ N) (he : Even N) :
    0.2500682390988121 * Article169.Next75A17.base N - Article169.Next75A17.fee N 4 ≤
      BQ16.cross N 0 2 := by
  rw [show (0.2500682390988121:ℝ) = ((0.2500682390988121:ℚ):ℝ) by norm_num]
  exact early (j:=2) hn he (by decide) (by decide) (by decide +kernel) num2

#print axioms cross2

set_option maxHeartbeats 900000000 in
private theorem num3 : 0.1207746712670080 ≤ rate 3 := by decide +kernel

theorem cross3 (hn : threshold ≤ N) (he : Even N) :
    0.1207746712670080 * Article169.Next75A17.base N - Article169.A80N17.cellErr N 0 3 ≤
      BQ16.cross N 0 3 := by
  rw [show (0.1207746712670080:ℝ) = ((0.1207746712670080:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) num3

#print axioms cross3

set_option maxHeartbeats 900000000 in
private theorem num4 : 0.1193346753963998 ≤ rate 4 := by decide +kernel

theorem cross4 (hn : threshold ≤ N) (he : Even N) :
    0.1193346753963998 * Article169.Next75A17.base N - Article169.Next75A17.fee N 14 ≤
      Anchor57.block N 4 := by
  rw [show (0.1193346753963998:ℝ) = ((0.1193346753963998:ℚ):ℝ) by norm_num]
  exact tail (j:=4) hn he (by decide) (by decide) (by decide +kernel) num4

#print axioms cross4

set_option maxHeartbeats 900000000 in
private theorem num5 : 0.1717374139555935 ≤ rate 5 := by decide +kernel

theorem cross5 (hn : threshold ≤ N) (he : Even N) :
    0.1717374139555935 * Article169.Next75A17.base N - Article169.Next75A17.fee N 15 ≤
      Anchor57.block N 5 := by
  rw [show (0.1717374139555935:ℝ) = ((0.1717374139555935:ℚ):ℝ) by norm_num]
  exact tail (j:=5) hn he (by decide) (by decide) (by decide +kernel) num5

#print axioms cross5

set_option maxHeartbeats 900000000 in
private theorem num6 : 0.1550556371244370 ≤ rate 6 := by decide +kernel

theorem cross6 (hn : threshold ≤ N) (he : Even N) :
    0.1550556371244370 * Article169.Next75A17.base N - Article169.Next75A17.fee N 16 ≤
      Anchor57.block N 6 := by
  rw [show (0.1550556371244370:ℝ) = ((0.1550556371244370:ℚ):ℝ) by norm_num]
  exact tail (j:=6) hn he (by decide) (by decide) (by decide +kernel) num6

#print axioms cross6

set_option maxHeartbeats 900000000 in
private theorem num7 : 0.0812656494548649 ≤ rate 7 := by decide +kernel

theorem cross7 (hn : threshold ≤ N) (he : Even N) :
    0.0812656494548649 * Article169.Next75A17.base N - Article169.Next75A17.fee N 17 ≤
      Anchor57.block N 7 := by
  rw [show (0.0812656494548649:ℝ) = ((0.0812656494548649:ℚ):ℝ) by norm_num]
  exact tail (j:=7) hn he (by decide) (by decide) (by decide +kernel) num7

#print axioms cross7

set_option maxHeartbeats 900000000 in
private theorem num8 : 0.0174165178354164 ≤ rate 8 := by decide +kernel

theorem cross8 (hn : threshold ≤ N) (he : Even N) :
    0.0174165178354164 * Article169.Next75A17.base N - Article169.A80N17.cellErr N 0 8 ≤
      BQ16.cross N 0 8 := by
  rw [show (0.0174165178354164:ℝ) = ((0.0174165178354164:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) num8

#print axioms cross8

set_option maxHeartbeats 900000000 in
private theorem num9 : 0.0176954583509666 ≤ rate 9 := by decide +kernel

theorem cross9 (hn : threshold ≤ N) (he : Even N) :
    0.0176954583509666 * Article169.Next75A17.base N - Article169.A80N17.cellErr N 0 9 ≤
      BQ16.cross N 0 9 := by
  rw [show (0.0176954583509666:ℝ) = ((0.0176954583509666:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) num9

#print axioms cross9

set_option maxHeartbeats 900000000 in
private theorem num10 : 0.0666650215861833 ≤ rate 10 := by decide +kernel

theorem cross10 (hn : threshold ≤ N) (he : Even N) :
    0.0666650215861833 * Article169.Next75A17.base N - Article169.A80N17.cellErr N 0 10 ≤
      BQ16.cross N 0 10 := by
  rw [show (0.0666650215861833:ℝ) = ((0.0666650215861833:ℚ):ℝ) by norm_num]
  exact off hn he (by decide) (by decide) (by decide +kernel) num10

#print axioms cross10

end Rect

/-! A common multiplier absorbs the unused endpoint allowance on both
branches. This lets us reuse all 3072 certified panels without rounding
a second time or rebuilding the table. -/
namespace Majorant
open private Article169.B90N06.Delay.ordinary_le Article169.B90N06.k from B90N06
open private Article169.B90N18.Micro.node Article169.B90N18.Micro.intc
  Article169.B90N18.Micro.slope Article169.B90N18.Micro.levelAt
  Article169.B90N18.Micro.bill Article169.B90N18.Micro.lines
  Article169.B90N18.Micro.high Article169.B90N18.Micro.total
  Article169.B90N18.Micro.rec_upper Article169.B90N18.fine_moment from B90N18
open private Article169.A92N18.Delay.linear Article169.A92N18.Delay.partialLine
  Article169.A92N18.Delay.prefix_num from A92N18
open private Article169.A93N17.Micro.rec_upper Article169.A93N17.Micro.rebate
  Article169.A93N17.Micro.rebateFirst Article169.A93N17.Micro.saving
  Article169.A93N17.moment Article169.A93N17.logA Article169.A93N17.logB from A93N17
open private Article169.R66A17.block Article169.R66A17.subset_block
  Article169.R66A17.bounds from R66A17
open A93N17 (reciprocal suffix depth scale)
attribute [local irreducible] Mertens52.eps
private def amp : ℝ := 1.000000000000824
private def priced (N q : ℕ) := amp * term N q
private lemma kpos : 0 ≤ Article169.B90N06.k := by norm_num [Article169.B90N06.k]

private theorem reach (hn : threshold ≤ N) (hq : q.Prime) :
    (N:ℝ)^(0.499899999999 - size N q) ≤ wide N q := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have h0 := zero_lt_one.trans hN
  rw [wide,rpow_sub h0,show (N:ℝ)^(size N q) = q by
    rw [rpow_def_of_pos h0,size,mul_div_cancel₀ _ (log_pos hN).ne',exp_log hp]]

private theorem factor (hn : threshold ≤ N) (hi : i < 3072) (hq : q.Prime)
    (hl : (Article169.B90N18.Micro.node i:ℝ) ≤ size N q)
    (hu : size N q < (Article169.B90N18.Micro.node (i+1):ℝ)) :
    amp * mult N q ≤ Article169.B90N06.k *
      ((Article169.B90N18.Micro.intc i:ℝ) + (Article169.B90N18.Micro.slope i:ℝ) * size N q) := by
  obtain ⟨ht,hF⟩ := Article169.A92N18.Delay.linear hi hl hu.le
  have h := Article169.B90N06.Delay.ordinary_le hn (reach hn hq) ht
    (by unfold Article169.B90N18.Micro.levelAt ordinary; exact le_of_eq (by ring)) hF
  have hu' : size N q ≤ 0.24125 := by
    have h' : (i:ℝ) + 1 ≤ 3072 := by exact_mod_cast (show i+1 ≤ 3072 from hi)
    unfold Article169.B90N18.Micro.node at hu
    push_cast at hu
    linarith only [hu,h']
  have hF' : buchstabF cBuchstab 2.97 ≤ 3.56214483598042 / 2.97 := by
    rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num)]
    exact div_le_div_of_nonneg_right A90N06.c_upper (by norm_num)
  have hm : mult N q ≤ 1.2 := by
    refine (Article169.B90N06.Delay.ordinary_le hn (reach hn hq)
      (by norm_num : (0:ℝ) < 2.97) (by unfold ordinary; linarith only [hu']) hF').trans ?_
    norm_num
  have hk : 0.999999 ≤ Article169.B90N06.k := by norm_num [Article169.B90N06.k]
  unfold amp
  unfold mult at hm ⊢
  linarith only [h,hm,hk]

private theorem branch (hn : threshold ≤ N) (hq : q.Prime)
    (hl : 0.24125 ≤ size N q) (hu : size N q < 1/3) :
    amp * mult N q ≤ (3.56214483598342 / 11.49) / (0.499899999999 - size N q) := by
  let t := (0.499899999999 - size N q) * 11.49
  have ht : 0 < t := by unfold t; linarith only [hu]
  have hu' : t ≤ 3 := by unfold t; linarith only [hl]
  have hF : buchstabF cBuchstab t ≤ 3.56214483598042 / t := by
    rw [buchstabF_on_zero_three _ ht hu']
    exact div_le_div_of_nonneg_right A90N06.c_upper ht.le
  have hf := Article169.B90N06.Delay.ordinary_le hn (reach hn hq) ht
    (by unfold t ordinary; exact le_of_eq (by ring)) hF
  have hx : 0 < 0.499899999999 - size N q := by linarith only [hu]
  rw [show (3.56214483598342 / 11.49) / (0.499899999999 - size N q) =
      3.56214483598342 / t by unfold t; field_simp]
  refine (mul_le_mul_of_nonneg_left hf (by norm_num [amp] : 0 ≤ amp)).trans ?_
  rw [le_div_iff₀ ht,mul_assoc,add_mul,div_mul_cancel₀ _ ht.ne']
  unfold amp
  linarith only [hu']
private theorem late (hn : threshold ≤ N) (ha : 0.24125 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    ∑ q ∈ band N a b, priced N q ≤ scale *
      (log (b/a) + 1/a*(2/10^28) + (log ((depth-a)/(depth-b)) + 1/(depth-b)*(1/10^28))) := by
  have ha' : 0.01 ≤ a := by linarith only [ha]
  have hb' : b < depth := by unfold depth; linarith only [hb]
  rw [log_div (by linarith only [ha,hab]) (by linarith only [ha]),
    log_div (sub_pos.mpr (hab.trans_lt hb')).ne' (sub_pos.mpr hb').ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (reciprocal hn ha' hab) (suffix hn ha' hab hb')) (by norm_num [scale,depth]))
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,_,hl,hr⟩ := mem_band.mp hq
  have pr := (mem_filter.mp hp).2
  have hx := sub_pos.mpr (hr.trans hb')
  have hq' : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast pr.one_lt)
  unfold priced term
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right
    (branch hn pr (ha.trans hl) (hr.trans_le hb)) hq'.le).trans_eq ?_
  unfold scale depth at *
  field_simp
  ring

private theorem upperBands (hn : threshold ≤ N) :
    (∑ q ∈ band N 0.24125 Y, priced N q) ≤ 0.415972373078235280266 := by
  refine (late hn le_rfl (by norm_num [Y]) Y_lt.le).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add_left Article169.A93N17.logA _) (add_le_add_left Article169.A93N17.logB _))
    (by norm_num [scale,depth])) ?_
  norm_num [scale,depth,Y]

private theorem cut_cost (hn : threshold ≤ N) (hi : i < 3072) {x : ℚ}
    (hab : (Article169.B90N18.Micro.node i:ℝ) ≤ x)
    (ht : (x:ℝ) ≤ Article169.B90N18.Micro.node (i+1)) :
    (∑ q ∈ band N (Article169.B90N18.Micro.node i) x, priced N q) ≤
      Article169.B90N06.k * (Article169.A92N18.Delay.partialLine i x:ℝ) := by
  have ha : 0.01 ≤ (Article169.B90N18.Micro.node i:ℝ) := by
    unfold Article169.B90N18.Micro.node; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨hm,hc,_⟩ := Article169.B90N18.Micro.lines i (mem_range.mpr hi)
  have hm' : (0:ℝ) ≤ Article169.B90N18.Micro.slope i := by exact_mod_cast hm
  have hc' : (0:ℝ) ≤ Article169.B90N18.Micro.intc i := by exact_mod_cast hc
  refine le_trans (b := Article169.B90N06.k * ∑ q ∈ Article169.R66A17.block N (Article169.B90N18.Micro.node i) x,
    ((Article169.B90N18.Micro.intc i:ℝ) * (1/((q:ℝ)-1)) + (Article169.B90N18.Micro.slope i:ℝ) * (size N q/((q:ℝ)-1)))) ?_ ?_
  · rw [mul_sum]
    refine le_trans (sum_le_sum fun q hq => ?_) (sum_le_sum_of_subset_of_nonneg
      (Article169.R66A17.subset_block hn) ?_)
    · obtain ⟨hp,_,hl,hu⟩ := mem_band.mp hq
      have pr := (mem_filter.mp hp).2
      unfold priced term
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right (factor hn hi pr hl (hu.trans_le ht))
        (sub_nonneg.mpr (by exact_mod_cast pr.one_le) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
    intro q hq _
    obtain ⟨hp,hl,_⟩ := Article169.R66A17.bounds hn hq
    have hq0 : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.one_le)
    have hq1 : 0 ≤ size N q := by linarith only [ha,hl]
    have hk := kpos
    positivity
  apply mul_le_mul_of_nonneg_left _ kpos
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold Article169.A92N18.Delay.partialLine Article169.B90N18.Micro.high
  dsimp only
  push_cast
  exact (add_le_add (mul_le_mul_of_nonneg_left (Article169.B90N18.Micro.rec_upper hn ha hab) hc')
    (mul_le_mul_of_nonneg_left (Article169.B90N18.fine_moment hn ha hab) hm'))


private theorem cost (hn : threshold ≤ N) (hi : i < 3072) :
    (∑ q ∈ band N (Article169.B90N18.Micro.node i) (Article169.B90N18.Micro.node (i+1)), priced N q) ≤
    Article169.B90N06.k * ((Article169.B90N18.Micro.bill i:ℝ) -
      (Article169.B90N18.Micro.intc i:ℝ) * Article169.A93N17.Micro.saving) := by
  have ha : 0.01 ≤ (Article169.B90N18.Micro.node i:ℝ) := by
    unfold Article169.B90N18.Micro.node; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hab : (Article169.B90N18.Micro.node i:ℝ) ≤ Article169.B90N18.Micro.node (i+1) := by
    unfold Article169.B90N18.Micro.node; push_cast; linarith
  obtain ⟨hm,hc,_,_,he⟩ := Article169.B90N18.Micro.lines i (mem_range.mpr hi)
  have hm' : (0:ℝ) ≤ Article169.B90N18.Micro.slope i := by exact_mod_cast hm
  have hc' : (0:ℝ) ≤ Article169.B90N18.Micro.intc i := by exact_mod_cast hc
  have he' := (Rat.cast_le (K := ℝ)).mpr he
  unfold Article169.B90N18.Micro.high at he'
  dsimp only at he'
  push_cast at he'
  refine le_trans (b := Article169.B90N06.k * ∑ q ∈ band N (Article169.B90N18.Micro.node i)
    (Article169.B90N18.Micro.node (i+1)),
    ((Article169.B90N18.Micro.intc i:ℝ) * (1/((q:ℝ)-1)) +
      (Article169.B90N18.Micro.slope i:ℝ) * (size N q/((q:ℝ)-1)))) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro q hq
    obtain ⟨hp,_,hl,hu⟩ := mem_band.mp hq
    have pr := (mem_filter.mp hp).2
    unfold priced term
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (factor hn hi pr hl hu)
      (sub_nonneg.mpr (by exact_mod_cast pr.one_le) : 0 ≤ (q:ℝ)-1)).trans_eq (by ring)
  apply mul_le_mul_of_nonneg_left _ kpos
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h := (add_le_add (mul_le_mul_of_nonneg_left (Article169.A93N17.Micro.rec_upper hn ha hab) hc')
    (mul_le_mul_of_nonneg_left (Article169.A93N17.moment hn ha hab (Subset.refl _)) hm')).trans he'
  rw [mul_add,add_right_comm] at h
  exact le_sub_iff_add_le.mpr h

private theorem partial_cost (hn : threshold ≤ N) (n : ℕ) (h : n ≤ 3072) :
    (∑ q ∈ band N ordinary (Article169.B90N18.Micro.node n), priced N q) ≤
    Article169.B90N06.k * (((∑ i ∈ range n, Article169.B90N18.Micro.bill i : ℚ) : ℝ) -
      ((∑ i ∈ range n, Article169.B90N18.Micro.intc i : ℚ) : ℝ) * Article169.A93N17.Micro.saving) := by
  induction n with
  | zero =>
    have hz : ((Article169.B90N18.Micro.node 0:ℚ):ℝ) = ordinary := by norm_num [Article169.B90N18.Micro.node,ordinary]
    simp [hz,band]
  | succ n ih =>
    have h0 : ordinary ≤ (Article169.B90N18.Micro.node n:ℝ) := by
      unfold Article169.B90N18.Micro.node ordinary; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h1 : (Article169.B90N18.Micro.node n:ℝ) ≤ (Article169.B90N18.Micro.node (n+1):ℝ) := by
      unfold Article169.B90N18.Micro.node; push_cast; linarith
    rw [splitBand h0 h1,sum_range_succ,sum_range_succ,Rat.cast_add,Rat.cast_add]
    exact (add_le_add (ih (by omega)) (cost hn h)).trans_eq (by ring)

private theorem early (hn : threshold ≤ N) :
    (∑ q ∈ band N ordinary 0.24125, priced N q) ≤ 1.05940808921453166638 := by
  have h := partial_cost hn 3072 le_rfl
  rw [show ((Article169.B90N18.Micro.node 3072:ℚ):ℝ) = 0.24125 by
    norm_num [Article169.B90N18.Micro.node]] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (sub_le_sub ((Rat.cast_le (K:=ℝ)).mpr Article169.B90N18.Micro.total)
      (mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr Article169.A93N17.Micro.rebate)
        (by norm_num [Article169.A93N17.Micro.saving]))) kpos).trans ?_)
  norm_num [Article169.B90N06.k,Article169.A93N17.Micro.saving]

private theorem prefix_grid (hn : threshold ≤ N) :
    (∑ q ∈ marked N 0.105, priced N q) ≤ 0.18853176681299874116 := by
  have h0 : ordinary ≤ (Article169.B90N18.Micro.node 357:ℝ) := by
    norm_num [ordinary,Article169.B90N18.Micro.node]
  have h1 : (Article169.B90N18.Micro.node 357:ℝ) ≤ 0.105 := by
    norm_num [Article169.B90N18.Micro.node]
  have h2 : (0.105:ℝ) ≤ Article169.B90N18.Micro.node (357+1) := by
    norm_num [Article169.B90N18.Micro.node]
  have hx : ((0.105:ℚ):ℝ) = 0.105 := by norm_num
  have hp := cut_cost (x:=0.105) hn (by decide : 357 < 3072)
    (by rw [hx]; exact h1) (by rw [hx]; exact h2)
  rw [hx] at hp
  have hu := add_le_add (partial_cost hn 357 (by decide)) hp
  rw [← mul_add,sub_add_eq_add_sub,← Rat.cast_add] at hu
  rw [marked,splitBand h0 h1]
  refine hu.trans ((mul_le_mul_of_nonneg_left
    (sub_le_sub ((Rat.cast_le (K:=ℝ)).mpr Article169.A92N18.Delay.prefix_num)
      (mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr Article169.A93N17.Micro.rebateFirst)
        (by norm_num [Article169.A93N17.Micro.saving]))) kpos).trans ?_)
  norm_num [Article169.B90N06.k,Article169.A93N17.Micro.saving]


theorem grid (hn : threshold ≤ N) :
    (∑ q ∈ marked N Y, term N q) ≤ 1.475380462291551233146 := by
  have h : (∑ q ∈ marked N Y, priced N q) ≤ 1.475380462292766946646 := by
    rw [marked,splitBand (by norm_num [ordinary] : ordinary ≤ (0.24125:ℝ)) (by norm_num [Y])]
    linarith only [early hn,upperBands hn]
  unfold priced amp at h
  rw [← mul_sum] at h
  linarith only [h]

theorem firstBand (hn : threshold ≤ N) :
    (∑ q ∈ marked N 0.105, term N q) ≤ 0.188531766812843390985 := by
  have h := prefix_grid hn
  unfold priced amp at h
  rw [← mul_sum] at h
  linarith only [h]

theorem first (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 0.188531766812843390985 * BE11.base N + B76N17.singleErr N := by
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr : (∑ q ∈ J12a.band N 0, excess N (wide N) q) ≤ B76N17.singleErr N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  have hm : (∑ q ∈ J12a.band N 0, term N q) ≤ 0.188531766812843390985 := by
    rw [A92N18.same_first hn]
    exact firstBand hn
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm hp) herr)
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun q hq => C89N02.upper_test hn he (Prime55.facts hn (hs hq)).1



#print axioms grid
#print axioms first
end Majorant

open private Article169.A78N06.block_cross from A78N06
open private Article169.A90N08.disjoint_tags from A90N08
open private Article169.A85N04.widened from A85N04
open private Article169.Next75A17.fee from Next75A17
open Best93 (anchorCredit reserve credit)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)

/-- Keep the actual diagonal. No diagonal or core lower estimate enters
this replacement of the ten off-diagonal rectangular prices. -/
theorem off_grid (hn : threshold ≤ N) (he : Even N) :
    0.1004794655219052476417 * BE11.base N +
      2 * (BQ16.diag N 0 + Article169.Next75A17.fee N 0) - 3 * A80N17.wideErr N ≤
      A90N08.pairs N + BQ16.cross N 0 11 := by
  have hx (j : ℕ) (hj : j ∈ Ico 3 12) := Article169.A78N06.block_cross hj N
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hm := A93N06.mix011 hn he
  unfold BE11.base at hb hm ⊢
  unfold A90N08.pairs
  norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.reduceAdd]
  linarith only [Article169.Next75A17.base_id N,hb,hm,
    Rect.cross1 hn he,Rect.cross2 hn he,Rect.cross3 hn he,Rect.cross4 hn he,Rect.cross5 hn he,
    Rect.cross6 hn he,Rect.cross7 hn he,Rect.cross8 hn he,Rect.cross9 hn he,Rect.cross10 hn he,
    hx 4 (by decide),hx 5 (by decide),hx 6 (by decide),hx 7 (by decide),
    Article169.A90N08.disjoint_tags N,Article169.A85N04.widened N,A93N06.five N]

/-- Express the actual diagonal using exactly the existing Best93 credit. -/
theorem pairs_joint (hn : threshold ≤ N) (he : Even N) :
    0.1335089132475097201217 * BE11.base N + 4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N ≤ A90N08.pairs N + BQ16.cross N 0 11 := by
  have h := off_grid hn he
  unfold A93N09.excess A93N09.benchmark
  unfold BE11.base at h ⊢
  linarith only [h]

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.526473281357029770035 * H N + 6.526473281362433771035 * (H N / log N) +
      4/3 * A78N17.plus00 N + anchorCredit N < scored N + BQ16.cross N 0 11 / 3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hp := P13.hpos (above hn)
  unfold scored Best93.anchorCredit
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (Majorant.grid hn) hb,
    Majorant.first hn he,pairs_joint hn he,B90N06.corrected hn he,
    A93N16.base_two hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

/-- The rest of the ledger is unchanged, including the old core estimate. -/
theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76656278171247866586 * H N + 0.00001007572695843889 * (H N / log N) + reserve N) + 2 * H N / 10^107 < score N := by
  unfold score reserve Best92.reserve
  have h := anchor hn he
  unfold scored at h
  have hc := A93N12.core_credit hn he
  unfold A92N05.coeff at hc
  linarith only [h,Union92.combined hn,A93N15.short_bound hn he,B90N08.cross_lower hn he,
    A93N20.wing_signed hn he,hc,A93N20.tail_bound hn he,Quartic93.fourth hn he,P13.hpos (above hn)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76656278171247866586 * H N + 0.00001007572695843889 * (H N / log N) + reserve N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76656278171247866586 * H N + 0.00001007572695843889 * (H N / log N) + credit N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold credit
  linarith only [h,clean hn he]


theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76656278171247866586 * H N + 0.00001007572695843889 * (H N / log N) < (D12 N:ℝ) := by
  linarith only [signed hn he,Best93.credit_nn hn he]

open A90N09.Coupled (pairWave)
open Close86 (gap)

/-- Add exactly eight times the D12 increment to the overlap comparison. -/
theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close93.fourth N + Overlap93.rest N + 0.00008060581566751112 * (H N + H N / log N) <
      pairWave N 4 + 8 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Close93.fourth gap
  linarith only [hr,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,Overlap93.combine hn he,P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Close93.fourth N + Overlap93.rest N + 0.00008060581566751112 * (H N + H N / log N) < pairWave N 4 := by
  have hg : gap N ≤ 0 := sub_nonpos.mpr hd
  linarith only [wave hn he,hg]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Overlap93.limit N + 0.00002015145391687778 * (H N + H N / log N) -
        A90N09.Joint.mass N * (B90N09.box N).card) / 2 < (D b170 N:ℝ) := by
  unfold Overlap93.limit
  linarith only [Overlap93.bound hn he,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

#print axioms off_grid
#print axioms pairs_joint
#print axioms anchor
#print axioms lower
#print axioms signed
#print axioms chen
#print axioms wave
#print axioms forced
#print axioms margin

/-- Direct replacement for Best93.signed, keeping Best93.credit unchanged. -/
theorem substitute (hn : threshold ≤ N) (he : Even N) :
    0.76656278171247866586 * H N + Best93.credit N < (D12 N:ℝ) := by
  linarith only [signed hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms substitute
end Article169.A94N06
