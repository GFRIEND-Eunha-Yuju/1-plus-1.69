import Overlap93

/-! # The marked interval and first label at the fixed cut

The split is at B = 0.499899999999 - 3/11.49. The part below B uses one
polynomial certificate, including the endpoint 0.105. The part above B
uses the exact reciprocal branch and the two summation bounds from A93N17.
The interval ending at 0.24125 is retained as an interface for the old grid.

The prices enter Best93 with its original credits. At b170, count and wave
retain both gains without assuming either of the two remaining inequalities.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A94N17
open Real Finset Sift V04 Charge55 GoldbachBelowTwo.Sieve
open A90N18 (Y Y_lt marked joint_product)
open C89N02 (term splitBand)
open R70A12 (wide mult)
open private Article169.A93N17.moment from A93N17
variable {N q : ℕ} {a b x : ℝ}

-- The extra fourth and sixth powers in the correction allow a short
-- harmonic sum at 511. The four-term log lower bound proves monotonicity.
section Gamma
open Filter
private def corr (x : ℝ) := 1/(2*x) + 1/(12*x^2) - 1/(120*x^4) + 1/(252*x^6)
private theorem corrected_step {x : ℝ} (hx : 0 < x) :
    1/x + corr (x+1) ≤ corr x + (log (x+1) - log x) := by
  let y := 1/(2*x+1)
  have hy : y < 1 := by unfold y; rw [div_lt_iff₀ (by positivity)]; linarith
  have h := sum_range_le_log_div (show 0 ≤ y by unfold y; positivity) hy 4
  rw [show (1+y)/(1-y) = (x+1)/x by
    rw [div_eq_div_iff (by linarith) hx.ne']
    unfold y
    field_simp
    ring, log_div (by positivity) hx.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  rw [← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul] at hh
  refine le_trans ?_ (add_le_add le_rfl hh)
  norm_num [sum_range_succ,corr,y]
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem ceiling (m : ℕ) :
    eulerMascheroniConstant ≤ eulerMascheroniSeq m + corr (m+1) := by
  let g (n : ℕ) := eulerMascheroniSeq n + corr (n+1)
  have hg : Antitone g := by
    refine antitone_nat_of_succ_le fun n => ?_
    have h := corrected_step (show (0:ℝ) < n+1 by positivity)
    unfold g eulerMascheroniSeq
    rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
    simp only [one_div] at h ⊢
    linarith only [h]
  refine le_of_tendsto tendsto_eulerMascheroniSeq (eventually_atTop.2 ⟨m,fun n hn => ?_⟩)
  have hpos : (0:ℝ) ≤ corr (n+1) := by
    have hs : (1:ℝ)/(120*(n+1:ℝ)^4) ≤ 1/(12*(n+1:ℝ)^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have h := pow_le_pow_right₀ (by simp : (1:ℝ) ≤ n+1) (by decide : 2 ≤ 4)
      linarith only [h,show (0:ℝ) ≤ (n+1:ℝ)^2 by positivity]
    unfold corr
    exact add_nonneg (sub_nonneg.mpr (hs.trans (le_add_of_nonneg_left (by positivity)))) (by positivity)
  exact (le_add_of_nonneg_right hpos).trans (hg hn)

theorem c_upper : cBuchstab ≤ 3.562144835980395970474 := by
  have hh : harmonic 511 ≤ (6.814563409549723109018223 : ℚ) := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hh'
  have hl : 0.693147180559945309417232 ≤ log 2 := by
    have h := sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) 27
    norm_num [sum_range_succ] at h
    linarith only [h]
  have h := ceiling 511
  rw [eulerMascheroniSeq,show (↑(511:ℕ):ℝ)+1 = 2^9 by norm_num,log_pow] at h
  norm_num only [Nat.cast_ofNat,corr] at h
  have hu : eulerMascheroniConstant ≤ 0.57721566490153286060652 := by linarith only [h,hh',hl]
  have he := (exp_le_exp.mpr hu).trans
    (exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 26))
  unfold cBuchstab
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  norm_num [sum_range_succ,Nat.factorial]
end Gamma
#print axioms c_upper

/-! A differential certificate on the whole interval between 100/1149
and the exact break s = 3. Coefficients are listed in increasing order.
All numeric comparisons are rational and checked by the kernel. -/
namespace Micro
abbrev Coeff := List ℚ

private def val : Coeff → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c:ℝ) + x * val p x

private def rat : Coeff → ℚ → ℚ
  | [], _ => 0
  | c :: p, x => c + x * rat p x

private def lb (l r : ℚ) : Coeff → ℚ
  | [] => 0
  | c :: p => let t := lb l r p; c + min (l*t) (r*t)

private def lin (u v : ℚ) : Coeff → ℚ → Coeff
  | [], t => [t]
  | c :: p, t => (u*c+t) :: lin u v p (v*c)

private def ds : Coeff → ℕ → Coeff
  | [], _ => []
  | c :: p, n => (n*c) :: ds p (n+1)

private def ints : Coeff → ℕ → Coeff
  | [], _ => []
  | c :: p, n => (c/n) :: ints p (n+1)

private def diff (p : Coeff) := ds p.tail 1
private def prim (p : Coeff) := 0 :: ints p 1

private lemma at_rat (p : Coeff) (y : ℚ) : val p y = (rat p y:ℝ) := by
  induction p with
  | nil => simp [val,rat]
  | cons c p ih => simp only [val,rat,ih,Rat.cast_add,Rat.cast_mul]

private lemma bound (p : Coeff) {l r : ℚ} (hl : (l:ℝ) ≤ x) (hr : x ≤ (r:ℝ)) (hx : 0 ≤ x) :
    (lb l r p:ℝ) ≤ val p x := by
  induction p with
  | nil => simp [lb,val]
  | cons c p ih =>
    rw [lb,val,Rat.cast_add]
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left ih hx))
    rcases le_total 0 (lb l r p:ℝ) with h | h
    · refine le_trans ((Rat.cast_le (K:=ℝ)).mpr (min_le_left _ _)) ?_
      rw [Rat.cast_mul]; exact mul_le_mul_of_nonneg_right hl h
    · refine le_trans ((Rat.cast_le (K:=ℝ)).mpr (min_le_right _ _)) ?_
      rw [Rat.cast_mul]; exact mul_le_mul_of_nonpos_right hr h

private lemma eval_lin (u v : ℚ) (p : Coeff) (t : ℚ) (x : ℝ) :
    val (lin u v p t) x = ((u:ℝ) + v*x) * val p x + t := by
  induction p generalizing t with
  | nil => simp [lin,val]
  | cons c p ih => rw [lin,val,ih,val]; push_cast; ring

private lemma eval_ds (p : Coeff) (n : ℕ) (x : ℝ) :
    val (ds p n) x = n * val p x + x * val (diff p) x := by
  induction p generalizing n with
  | nil => simp [diff,ds,val]
  | cons c p ih =>
    rw [ds,val,val,diff,List.tail_cons,ih (n+1),ih 1]
    push_cast
    ring

private lemma deriv_val (p : Coeff) (x : ℝ) :
    HasDerivAt (val p) (val (diff p) x) x := by
  induction p with
  | nil => simpa [diff,ds,val] using (hasDerivAt_const x (0:ℝ))
  | cons c p ih =>
    rw [diff,List.tail_cons,eval_ds]
    convert (hasDerivAt_const x (c:ℝ)).fun_add ((hasDerivAt_id' x).fun_mul ih) using 1
    · ext y; rw [val]
    · simp

private lemma deriv_prim (p : Coeff) : diff (prim p) = p := by
  suffices h : ∀ n : ℕ, 0 < n → ds (ints p n) n = p from h 1 (by decide)
  induction p with
  | nil => simp [ints,ds]
  | cons c p ih =>
    intro n hn
    rw [ints,ds,ih _ (by omega),mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

private lemma cont (p : Coeff) : Continuous (val p) :=
  continuous_iff_continuousAt.mpr fun x => (deriv_val p x).continuousAt

private def K : ℚ := 11.49
private def U : ℚ := K*0.499899999999
private def A : ℚ := 100/1149
private def B : ℚ := (U-3)/K
private def p0 : ℚ := 0.280737572036994539563247537063928702428715669
/- Write s = U - Kx and P(x) = p0 + x R(x). For Q = s P, set
   G = -(s-1) Q′ / K and E = K + (s-2) G′.
   Positivity of E and the check at zero give G ≥ log(s-2). Integrating
   backwards from Q(B) ≥ 1 bounds the delay integral on the entire segment.
   Positivity and monotonicity of R then allow the first moment summation.

   The candidate coefficients come from expanding log(s-2) at x = 0,
   adding 10⁻²¹ + 10⁻¹⁹ Kx, and solving the two polynomial relations
   in ascending powers through degree 165 with an endpoint allowance.
   R is stored in units of 10⁻⁴⁶. Only the exact inequalities in cert
   are used in the proof, independently of coefficient generation. -/
private def R : Coeff := (
[
  49178542863527059242325528354230570156571997,
  -172332773918612815916280702181331627925980352,
  5837832859161142483766332223353122871050271827,
  33067037340149692360779522412609008695633843511,
  126297289983271977953621749843730055344534152386,
  412323168630409682039727910796082503005177901123,
  1240211081093984978530054119012000456139180988141,
  3554395920821605129200408032022486694098795128235,
  9882332834955442367149579851943441033698549056192,
  26943256709336343597279701887505182040349765987457,
  72536973869524348800027400617475871123509698956695,
  193755802255827145386585284956376151781003732346995,
  515240257810377824495735718220579259405924881963983,
  1367435511218257237918156845047016622694448238013196,
  3628740975226252410015043846806167669875416457940675,
  9642051647004336760658609945595127795340392283679396,
  25680908201586227286824284766882997569113142031184609,
  68616031131343829677029963133114393651808292400317198,
  184021803517558877776832688146152370411547280304371217,
  495587740826912329675692015361047024855023033542812616,
  1340593791604996713423240238362949381687080208570929557,
  3643064764921398423721013836372491144056777509524686464,
  9946184985390254365204739502116125648199071055309694290,
  27281001716348874246884397072894100768860220149702153022,
  75170359624626238845277092363892203768232622213355451823,
  208048248388226000190893943750928213144334359156118815369,
  578291137096933987968491547139192578861910583519768287435,
  1614052472926512082618340427776872445513804935659210603734,
  4522664083696462401467341106382005674739544239154052596215,
  12720079274773003959217533039021318136766217567397059958238,
  35901784272997016363342225444853922933274109561693585423658,
  101668276103335113045366227276867298220626300987416905227543,
  288810213737739712653810782867388626606672885575054945893094,
  822838763408093327202897818658281755722984682511832041907737,
  2350786533218928205333120448277357919838501646034684204435483,
  6733381290119554540144986103494807320885722559155580307636966,
  19333233382522555354535591655773745677483417950279825284044646,
  55636685982536398134097251521126882734390126999940979322308496,
  160450897672226354847350970716468271860548895470375810117737883,
  463649929486840008800310987285038320749842127583024766715643480,
  1342309221418634638643813786536559628455491330376933962753828914,
  3892964210607500861865503106958053905537268576826890471803579780,
  11309113348259479655977988157098414922040224503526189459046256476,
  32904501907026170283573547630606476835851700498401982480560374397,
  95878719328662717299605234156212274198318801756260581714255675552,
  279765238597224994900538852290100359487996465450200259748764930718,
  817404664931043181559011534696714701061971288097374497863155717765,
  2391233653888164291060214815615832286100700642574429010281972617703,
  7003585814797883794014335842405567847498983954318992219245522653061,
  20535558465037252381407184679755276829513730071467093535708459238832,
  60277634182261604492078492315200090216663434556899253591611912383620,
  177111691187997013116073557425382789343485581826004995343287085016716,
  520905489918183028351298031243134477039932724116998240099236618990418,
  1533458695984500978454366695409123644104175684639125477575241122477744,
  4518234495621959199156162795718405294933848173657961627999038203878411,
  13323928317644701580511887624582427750660911347153897286152704167581555,
  39323036632645923037704952419061645760706854498366276171615668896809652,
  116144449825053410545504670534980625267017103025734202930891208118986394,
  343299258112733801021803394674507184758860133511334802796610712010148959,
  1015447430326536887608196348653855836718812548306384719055350767040277415,
  3005662169992066226556333562000396192381730282044141608879410036279893468,
  8902453330983130445737271793070174275790580324334153786003662179126122127,
  26384897120385700965149230183695816414092277728158375332863043006315551070,
  78246912526965514644694682172034323385784285562885254518998216573890965206,
  232185785399266710808256225915217425071470964066469664911467933076353338151,
  689368899253879649348742078707603353122254768776440028974727144649734022581,
  2047891254969700268145640423705415142877271440583928734449035587714915548433,
  6086858367769692095602653555076539540667492288920595262051967807935189004338,
  18101016676235776498145674410967430165841991296070449674062727186969656288093,
  53855363265704104702431868324632002856907314247325362663894412591594917762948,
  160311353505679259154491395220954164143194055419394117229862505280133101218045,
  477421944983414926480924993648070172893147910800522461466791467463875647856770,
  1422449995873283130102331298522005784917397166247363090802753009234655529875352,
  4239964527230583980297145076060821285387410460756949214063856163758439315118734,
  12643646538817788341227659919180693406124827724171961140099071351988519154746335,
  37719155328002100157874356757946264812519172417593543822142922338964798051780883,
  112570833551854280848836723350174029531208296856050397597181892103965717625595694,
  336092765352608110856676935179124129513206257224139974606834382801298363300057443,
  1003822824307127695580712302935798432828400128755841366825830336845209381362853459,
  2999266452832851974426754950957818481443922971756087966827583216982270188185757790,
  8964555616682188494141112368530092541669370851421102743469992702295559808233326831,
  26803656491551061626269197378498264929601300237001847115540079927672116462512735055,
  80169076399708126180865393649859821164625013593222730462849208190662596494853910443,
  239863095117366218246485275437300048862841593176578774645611768676680671041876628261,
  717893482857744131699910233191615116750118653556104702987087256675259273607121879371,
  2149280325622955572063210964124572709826902072325451285684135956333107741403560599771,
  6436639364134295504822525559863040121453154169242697527820956037016598941203147862775,
  19282132662927599751736826297570538424052200128458942582609925654734547590118778065004,
  57780004151278854966806275784685207899556140002377593298890162432922020497417048403451,
  173190328510358104148511798239418415843405146073616722340762244074790860910413118098472,
  519266530751842451163239762836607772163495077751655715610572359887049705749136882248764,
  1557309100960341888308329349401023953455326758737030792801037547996155329916568010767626,
  4671693856117650270086131725365573743945230931653725890184813409791711397962590720431510,
  14018009621661670673588518275000494575388507212192762174815312102540848964254943187359071,
  42073458303885850924653775737575041249153602941672296785148766719877244427477755226408339,
  126309927788928364675669674935880010571754649541554624701783363163856893749205114934458468,
  379290358670053984353791825323885603129406714861605664933866752117824997603978253836232086,
  1139223307868652648661165288978683079877182559530979207802244597733859407852463760387935073,
  3422523500510459376287168939332815023092399343118109371781547206461617527691911268682133118,
  10284481072540940410840585916872427719999276122940776113023841264886882228618360515479920413,
  30911110854338497283806884145849977840385127638813429718049679625428397895729248206953687845,
  92926827492911274270742564324143991832620114948688532352803585706351260229558521546388182851,
  279421567293626543520265068905827041977217177300405715749044411592645734817507737117220477606,
  840367331092791540768930573875659688113059813757831658027492132982281279649947795856350422221,
  2527941307388491185064548903888436105334212921160984833796649409178394056699841469778191199898,
  7605917700286671655979844772028897528937867500878232842026872485795528976379208990401787693005,
  22888711325667180004814962834757233665336374326381125127536710044436625819079005147409141997643,
  68892900956356761161866941098551752684235801670259139739056189663433892458998754268667373806778,
  207400304240041108338034063880284824771472477167641491029517493027811205642551637049508944272287,
  624488599410085526048340634533546944102613129171727533939178545065184519863851975140123408861866,
  1880694767711030997654113775057828260234240151192517562532362722074550386449505956662171746373185,
  5664861638340080375328318275274730956331101877912450892780286117404186630262141360775285172680424,
  17066168925079250591898739636421138741882133077883064411014720420095166802897762388258775767543429,
  51422964563867941531302488701446267388789914667727442320091251498408201138792917541669874418583974,
  154971255411378045614855015991810711854443046397448206560021678335533694225785518179966407654582323,
  467107492773223318284053991434800939187473484268890230661019025406492561701861072125789492485570160,
  1408162793436417752005032334627907796017535323934959363669059148302493560358326008749725988045773375,
  4245784894326101009125345205854225014334566138032738441734522587791595959535895987341790884713818748,
  12803566948316166734002078170679825039513002773410545604721253510421038096138579791975761264865606543,
  38616298305560035168713248287189812818062910012410545291129477940463964152433641353529042171129902215,
  116486559687483285312026007287125218580395850787088624197568350199309809787010250825078285235284015006,
  351435299293680119042913924808590161240092609309733004045464025512047555118882719366694269243997189982,
  1060420772029670056861649719125275046828807917024846271154905132864857272652358087162125279855932179056,
  3200171705238175302065973967499456195556004031435259651379691401030660984491892665666038956614224156611,
  9658940694688102045543249961419416918320483920328387443339642710837918996175418239475275825543931962546,
  29157203116464294858835875113284908399641142919843787416952220301831963240616004230695189546888198693072,
  88028109499376533863521997394961375230570644119586356919957119144254224266869886970576366466806294263200,
  265800056010783306279556896791853369821566948654554914526624095038214929910988225597381138918792864685026,
  802686568173089498652424572722718667791614945397686829091300228449549819356184614493951917065456412337889,
  2424338368902476804121175892204269094846734599373094124424048563958379979180614619421937296658840220728059,
  7323115519317830181366583804531959011155460762559046616759901619318221105882282952353438830063431246692744,
  22123460887228235374811910618586295937867408274566692898151453451555307092806409903929625765467149713550528,
  66844229585822464395967248870342582030462170693946797362084434549907105351846767494192798853476083934130907,
  201988950571097786848365929489942741325893532312312577198415466276339499311514591274262878238066416379583839,
  610440473051402542393709401996949708390291537571963745862254318970068196888497125947375486634608712686425750,
  1845058942606527734102955198298567110123744717944234738896789059105011692113885577385476076087033085478394567,
  5577346227112122709069319512032727862261812851289421865687232763183810578820940180736930134419941091822837618,
  16861439090832799777104716171689936259044687229262495465253990042701643055156221687642861757312614835208524417,
  50981263793757086829203690459147093760845840627736832059604611437990171697850513078951788168212750938167924562,
  154161083153549077783739106620714452295210498257040482532011855930638964021865714799333844633503005972666694301,
  466215161215718790820817105008211295294609084135426655663898481320023220938713153092588733785103679187499315235,
  1410083459489654733651625995674066342185682044797695563374830869977139176403523996496586473594101180494354721550,
  4265297695348706162875117455421376614977652282836594813453876612991005156720916965058420322112770549562309675268,
  12903256025001767143921912637300610647928974811604044878012073629435861970024972289177845684367509981730722620238,
  39038584759862563874406440144792744931370189676886207552478245908717888152544318740556622342187414040254551442019,
  118122589951056009476631967496593582972554301746041016747555528277236529288216896007208680986679394724264423299678,
  357450061619168683555799582244503816530470785092259336717310142595394506353262023424446022364924928586805068568045,
  1081784363608416282068120813957127970217227264745378577384220995962482359196262243064621725353384360519978831146375,
  3274223581408816490371032487915086642791370604491067867098612395182735478946603636343400272078923407669732123424939,
  9911004800170494306699616448157922323977867419675461012037798835482190318852996151370288710798358422045977828256287,
  30003242254216290677215105368018893585765107873415386959767238546261179011958881504907328417326410388619543850743027,
  90836266499857802390860282132747754054773204948393556865043542839583452978381070055823497482274794740554850615397321,
  275036540590983769113164363709911656591864587127914814979271648985476876837872235057369548053638445374785989976100472,
  832838918884132042057811759872713370805873975611240737564926592426198370871534927559210059042794645980565910130154799,
  2522148139082925022682835660523488046451915199265073196208162900875867282978712709597364664565202073329025057717166968,
  7638685283552272852409665859964460900199798591578675235942023005757135622976427681340234083323540706094518077112040575,
  23136868661450697777028894390031876892163705340099691268745670322403010186723521596556032717603922705343013934045404885,
  70085469192862318863205086117050396814365578923542452879007269436102691246044659169269234777050941434150411385348118973,
  212318745957693062666160477841220920402323877512219951691664429101584429812909366692019201797979927272034659217518530913,
  643257958807263354046331381151528642142638077792164493043485589260032484312472733643625380961817512902856984260678383178,
  1949027644816147068987194227760872003043234784418441457198377684263011992497008860569838772078040462518954904581324290280,
  5905903852408222517001608234116701353337384142099791459293982919514634023301615238582671392250668016378091110027906506711,
  17897395540038021341072559991773747240048995090844355205812877807284071867107376700249702077836873242951367837880338164331,
  54241032461810719561032509755233373028328577883236061836839867211726003672866484037987944693343127473758547388332628322088,
  164399416398911994733923043537321397745932074336605028293756356367817728144311709274224074352559139491610429638875452576421] : List ℤ).map (fun z => (z:ℚ)/10^46)
private def P : Coeff := p0 :: R
private def Q := lin U (-K) P 0
private def G := lin (-(U-1)/K) 1 (diff Q) 0
private def E := lin (U-2) (-K) (diff G) K

set_option maxHeartbeats 120000000 in
private theorem cert :
    0 ≤ lb 0 B E ∧ 1.32011476081180761747 ≤ rat G 0 ∧ 1 ≤ rat Q B ∧
    0 ≤ lb A B R ∧ 0 ≤ lb A B (diff R) ∧ rat R B ≤ 1 ∧
    rat (prim R) B - rat (prim R) A ≤ 0.01062769791731221751865 ∧
    rat (prim R) 0.105 - rat (prim R) A ≤ 0.00023703914381179857141 := by
  decide +kernel
#print axioms cert

-- Compare G with log(U-2-Kx) by clearing its positive denominator.
private lemma kpos : (0:ℝ) < K := by norm_num [K]
private lemma at_A : (A:ℝ) = ordinary := by norm_num [A,ordinary]
private lemma at_B : (K:ℝ)*B = (U:ℝ)-3 := by norm_num [A,B,K,U]
private lemma ab : (A:ℝ) ≤ B := by norm_num [A,B,K,U]
private lemma apos : (0.01:ℝ) ≤ A := by norm_num [A]

private lemma log_U : log ((U:ℝ)-2) ≤ 1.32011476081180761747 := by
  apply (log_le_iff_le_exp (by norm_num [U,K])).mpr
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 32)
  norm_num [U,K,sum_range_succ,Nat.factorial]

private def level (x : ℝ) := (U:ℝ) - K*x

private lemma level_low (hb : x ≤ B) : 3 ≤ level x := by
  unfold level
  linarith only [at_B,mul_le_mul_of_nonneg_left hb kpos.le]

private lemma log_major (hx : 0 ≤ x) (hb : x ≤ B) :
    log (level x - 2) ≤ val G x := by
  let f (t : ℝ) := val G t - log (level t - 2)
  let df (t : ℝ) := val (diff G) t - ((level t - 2)⁻¹ * (-(K:ℝ)))
  have hd : ∀ t ∈ Set.Icc (0:ℝ) B, HasDerivAt f (df t) t := by
    intro t ht
    have h : HasDerivAt (fun z => level z - 2) (-(K:ℝ)) t := by
      unfold level
      simpa using (((hasDerivAt_id' t).const_mul (K:ℝ)).const_sub (U:ℝ)).sub_const 2
    have hp : level t - 2 ≠ 0 := by linarith only [level_low ht.2]
    have hg : HasDerivAt (Real.log ∘ (fun z => level z - 2)) ((level t-2)⁻¹ * (-(K:ℝ))) t :=
      (Real.hasDerivAt_log hp).comp t h
    exact (deriv_val G t).sub hg
  have hm : MonotoneOn f (Set.Icc (0:ℝ) B) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨ht0,ht1⟩ := interior_subset ht
    have he := ((Rat.cast_nonneg (K:=ℝ)).mpr cert.1).trans
      (bound E (by simpa only [Rat.cast_zero] using ht0) ht1 ht0)
    rw [E,eval_lin] at he
    push_cast at he
    have hp : 0 < level t - 2 := by linarith only [level_low ht1]
    unfold df
    rw [← div_eq_inv_mul,sub_nonneg,div_le_iff₀ hp]
    unfold level
    linarith only [he]
  have hi := (Rat.cast_le (K:=ℝ)).mpr cert.2.1
  push_cast at hi
  have hz : (0:ℝ) ≤ f 0 := by
    unfold f
    rw [show level 0 = (U:ℝ) by simp [level],← Rat.cast_zero,at_rat,Rat.cast_zero]
    exact sub_nonneg.mpr (log_U.trans hi)
  exact sub_nonneg.mp (hz.trans (hm ⟨le_rfl,hx.trans hb⟩ ⟨hx,hb⟩ hx))

/-- The substitution t = s-1 in the delay integral. The right endpoint of
the polynomial corresponds exactly to the lower endpoint of the integral. -/
private lemma integral (hx : 0 ≤ x) (hb : x ≤ B) :
    1 + (∫ t in (2:ℝ)..level x - 1, log (t-1)/t) ≤ val Q x := by
  let z (t : ℝ) := ((U:ℝ)-1-t)/K
  let g (t : ℝ) := val (diff Q) (z t) * (-1/K)
  have hk := kpos
  have h2 : (2:ℝ) ≤ level x - 1 := by linarith only [level_low hb]
  have hi : IntervalIntegrable g MeasureTheory.volume 2 (level x - 1) := by
    have hc : Continuous z := by unfold z; fun_prop
    exact ((cont (diff Q) |>.comp hc).mul continuous_const).intervalIntegrable _ _
  have he : (∫ t in (2:ℝ)..level x - 1, g t) = val Q x - val Q B := by
    have ht : (∫ t in (2:ℝ)..level x - 1, g t) =
        (val Q ∘ z) (level x - 1) - (val Q ∘ z) 2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
      intro t _
      have hz : HasDerivAt z (-1/K) t :=
        ((hasDerivAt_id' t).const_sub ((U:ℝ)-1)).div_const _
      exact (deriv_val Q (z t)).comp t hz
    simpa only [Function.comp_apply,show z 2 = (B:ℝ) by norm_num [z,U,K,B],
      show z (level x - 1) = x by unfold z level; field_simp; ring] using ht
  have hc : IntervalIntegrable (fun t : ℝ => log (t-1)/t)
      MeasureTheory.volume 2 (level x-1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h2]
    exact (continuousOn_id.sub continuousOn_const).log (fun t ht =>
      by change t - 1 ≠ 0; linarith only [ht.1]) |>.div continuousOn_id
        (fun t ht => by change t ≠ 0; linarith only [ht.1])
  have hu := intervalIntegral.integral_mono_on h2 hc hi (by
    intro t ht
    have hz : 0 ≤ z t := by
      unfold z
      apply div_nonneg _ hk.le
      have h' := ht.2
      unfold level at h'
      linarith only [h',mul_nonneg hk.le hx]
    have hz' : z t ≤ B := by
      unfold z
      rw [div_le_iff₀ hk]
      linarith only [ht.1,at_B]
    have h := log_major hz hz'
    rw [show level (z t) - 2 = t-1 by unfold level z; field_simp; ring,
      G,eval_lin] at h
    push_cast at h
    change log (t-1)/t ≤ g t
    rw [div_le_iff₀ (by linarith only [ht.1] : 0 < t)]
    refine h.trans_eq ?_
    unfold g z
    ring)
  have hq := (Rat.cast_le (K:=ℝ)).mpr cert.2.2.1
  rw [Rat.cast_one,← at_rat] at hq
  linarith only [hu,he,hq]

#print axioms integral

private theorem nonneg (ha : (A:ℝ) ≤ x) (hb : x ≤ B) : 0 ≤ val R x :=
  ((Rat.cast_nonneg (K:=ℝ)).mpr cert.2.2.2.1).trans
    (bound R ha hb (by linarith only [apos,ha]))

private theorem mono : MonotoneOn (val R) (Set.Icc (A:ℝ) B) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (cont R).continuousOn
    (fun t _ => (deriv_val R t).hasDerivWithinAt) ?_
  intro t ht
  obtain ⟨hl,hu⟩ := interior_subset ht
  exact ((Rat.cast_nonneg (K:=ℝ)).mpr cert.2.2.2.2.1).trans
    (bound (diff R) hl hu (by linarith only [hl,apos]))

private lemma major (ha : (A:ℝ) ≤ x) (hb : x ≤ B) :
    buchstabF cBuchstab (level x) ≤ 3.562144835980395970474 * val P x := by
  have hx : 0 ≤ x := by linarith only [ha,apos]
  have h3 := level_low hb
  have h5 : level x ≤ 5 := by
    have h := mul_le_mul_of_nonneg_left ha kpos.le
    unfold level
    norm_num [K,U,A] at h ⊢
    linarith only [h]
  have hp : 0 < level x := by linarith only [h3]
  have hv : 0 ≤ val P x := by
    rw [P,val]
    exact add_nonneg (by norm_num [p0]) (mul_nonneg hx (nonneg ha hb))
  have he : val Q x = level x * val P x := by
    rw [Q,eval_lin,level]; push_cast; ring
  rw [buchstabF_eq_on_3_5 _ h3 h5]
  refine (mul_le_mul_of_nonneg_left (integral hx hb) (div_nonneg cBuchstab_pos.le hp.le)).trans ?_
  rw [he,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_right c_upper hv

attribute [local irreducible] Mertens52.eps
private theorem ordinary_le {a s y : ℝ} {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^a ≤ D)
    (hs : 0 < s) (hsa : s * ordinary ≤ a) (hF : buchstabF cBuchstab s ≤ y) :
    Kernel53.factor true N ordinary D ≤ y + 1/10^28 := by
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
  have he : 25000 * Mertens52.eps ≤ 1 / 10^28 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 28 ≤ 9995))
  exact add_le_add (h.trans hF) he

private lemma factor (hn : threshold ≤ N) (hq : q.Prime)
    (hu : size N q ≤ 1/3) {y : ℝ}
    (hf : buchstabF cBuchstab (level (size N q)) ≤ y) :
    mult N q ≤ y + 1/10^28 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have h0 := zero_lt_one.trans hN
  have hd : (N:ℝ)^(0.499899999999 - size N q) ≤ wide N q := by
    rw [wide, rpow_sub h0, show (N:ℝ)^(size N q) = q by
      rw [rpow_def_of_pos h0, size, mul_div_cancel₀ _ (log_pos hN).ne', exp_log hp]]
  apply ordinary_le hn hd _ _ hf
  · norm_num [level,U,K]; linarith only [hu]
  · norm_num [level,U,K,ordinary]; linarith

private lemma tangent {t : ℝ} (ha : (A:ℝ) ≤ a) (hab : a ≤ b)
    (hb : b ≤ B) (ht : t ≤ val R a) :
    t * (b-a) ≤ val (prim R) b - val (prim R) a := by
  have hd : ∀ z : ℝ, HasDerivAt (fun y => val (prim R) y - t*y) (val R z - t) z := by
    intro z
    have h := deriv_val (prim R) z
    rw [deriv_prim] at h
    simpa using h.fun_sub ((hasDerivAt_id' z).const_mul t)
  have hm : MonotoneOn (fun y => val (prim R) y - t*y) (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).hasDerivWithinAt) ?_
    intro z hz
    obtain ⟨hl,hu⟩ := interior_subset hz
    exact sub_nonneg.mpr (ht.trans (mono ⟨ha,hab.trans hb⟩ ⟨ha.trans hl,hu.trans hb⟩ hl))
  linarith only [hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab]

#print axioms major
#print axioms tangent
#print axioms factor

/-- A first moment estimate on suffixes integrates any increasing kernel.
Here the kernel is R(x) = (P(x) - P(0))/x, with its exact polynomial primitive. -/
private theorem peel {t : ℝ} (x w : ℕ → ℝ) (s : Finset ℕ)
    (ha : (A:ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ B) (ht : t ≤ val R a)
    (hs : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b)
    (hm : ∀ (r : Finset ℕ), r ⊆ s → ∀ u : ℝ, a ≤ u → u ≤ b →
      (∀ i ∈ r, u ≤ x i) → ∑ i ∈ r, w i ≤ b-u+1/10^28) :
    ∑ i ∈ s, (val R (x i)-t)*w i ≤
      val (prim R) b - val (prim R) a - t*(b-a) + (val R b-t)*(1/10^28) := by
  induction s using Finset.strongInductionOn generalizing a t with
  | _ s ih =>
    have hmono (u : ℝ) (hl : a ≤ u) (hu : u ≤ b) : t ≤ val R u :=
      ht.trans (mono ⟨ha,hab.trans hb⟩ ⟨ha.trans hl,hu.trans hb⟩ hl)
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h,sum_empty]
      exact add_nonneg (sub_nonneg.mpr (tangent ha hab hb ht))
        (mul_nonneg (sub_nonneg.mpr (hmono _ hab le_rfl)) (by norm_num))
    obtain ⟨j,hj,hmin⟩ := exists_min_image s x h
    obtain ⟨hl,hu⟩ := hs j hj
    have he := erase_subset j s
    have hr := ih (s.erase j) (erase_ssubset hj) (ha.trans hl) hu le_rfl
      (fun i hi => ⟨hmin i (he hi),(hs i (he hi)).2⟩)
      (fun r hr u hl' hu' => hm r (hr.trans he) u (hl.trans hl') hu')
    rw [sum_erase_eq_sub hj] at hr
    have hw := mul_le_mul_of_nonneg_left (hm s (Subset.refl _) _ hl hu hmin)
      (sub_nonneg.mpr (hmono _ hl hu))
    have hsplit : ∑ i ∈ s, (val R (x i)-t)*w i =
        ∑ i ∈ s, (val R (x i)-val R (x j))*w i + (val R (x j)-t)*∑ i ∈ s, w i := by
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith only [hsplit,hr,hw,tangent ha hl (hu.trans hb) ht]

private theorem weighted (hn : threshold ≤ N) (hab : (A:ℝ) ≤ b) (hb : b ≤ B) :
    ∑ q ∈ band N A b, val R (size N q)*(size N q/((q:ℝ)-1)) ≤
      val (prim R) b - val (prim R) A + 1/10^28 := by
  have hh := peel (size N) (fun q => size N q/((q:ℝ)-1)) (band N A b)
    le_rfl hab hb (nonneg le_rfl ab)
    (fun i hi => ⟨(mem_band.mp hi).2.2.1,(mem_band.mp hi).2.2.2.le⟩)
    (by
      intro r hr u hl hu hr'
      apply Article169.A93N17.moment hn (apos.trans hl) hu
      intro i hi
      obtain ⟨hp,hd,_,hb'⟩ := mem_band.mp (hr hi)
      exact mem_band.mpr ⟨hp,hd,hr' i hi,hb'⟩)
  have hend := (Rat.cast_le (K:=ℝ)).mpr cert.2.2.2.2.2.1
  rw [← at_rat,Rat.cast_one] at hend
  simp only [sub_zero,zero_mul] at hh
  linarith only [hh,(mono ⟨hab,hb⟩ ⟨ab,le_rfl⟩ hb).trans hend]

private def base : ℝ := 3.562144835980395970474 * p0 + 1/10^28

private theorem price (hn : threshold ≤ N) (hab : (A:ℝ) ≤ b) (hb : b ≤ B) :
    (∑ q ∈ band N A b, term N q) ≤
      base * (log (b/A) + 1/(A:ℝ)*(2/10^28)) +
        3.562144835980395970474 * (val (prim R) b - val (prim R) A + 1/10^28) := by
  rw [log_div (by linarith only [apos,hab]) (by linarith only [apos])]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (A93N17.reciprocal hn apos hab)
    (by norm_num [base,p0])) (mul_le_mul_of_nonneg_left (weighted hn hab hb) (by norm_num)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hp,_,hl,hu⟩ := mem_band.mp hq
  have pr := (mem_filter.mp hp).2
  have hr := hu.le.trans hb
  have hf := factor hn pr (hr.trans (by norm_num [B,U,K])) (major hl hr)
  rw [term]
  refine (div_le_div_of_nonneg_right hf
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le) : 0 ≤ (q:ℝ)-1)).trans_eq ?_
  rw [P,val,base]
  ring

#print axioms price

private lemma log_bound (u v : ℚ) (hu : 0 < u) (hv : 0 ≤ v)
    (h : u ≤ ∑ i ∈ range 30, v^i / (i.factorial : ℚ)) :
    log (u:ℝ) ≤ (v:ℝ) := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hh
  exact (log_le_iff_le_exp (by exact_mod_cast hu)).mpr
    (hh.trans (sum_le_exp_of_nonneg (by exact_mod_cast hv) _))

private theorem left (hn : threshold ≤ N) :
    (∑ q ∈ band N ordinary B, term N q) ≤ 1.047247960986301738672 := by
  have hl := log_bound (B/A) 1.00936240809359185519177
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Rat.cast_div] at hl
  have hp := (Rat.cast_le (K:=ℝ)).mpr cert.2.2.2.2.2.2.1
  rw [Rat.cast_sub,← at_rat,← at_rat] at hp
  rw [← at_A]
  refine (price hn ab le_rfl).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add_left hl _) (by norm_num [base,p0]))
    (mul_le_mul_of_nonneg_left (add_le_add_left hp _) (by norm_num))).trans ?_)
  norm_num [base,p0,A]

theorem prefix_grid (hn : threshold ≤ N) :
    (∑ q ∈ marked N 0.105, term N q) ≤ 0.188531765722322249108 := by
  have hl := log_bound (0.105/A) 0.1876821630360506323997
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [Rat.cast_div] at hl
  have hp := (Rat.cast_le (K:=ℝ)).mpr cert.2.2.2.2.2.2.2
  rw [Rat.cast_sub,← at_rat,← at_rat] at hp
  rw [marked,← at_A,← show ((0.105:ℚ):ℝ) = 0.105 by norm_num]
  refine (price hn (by norm_num [A]) (by norm_num [B,K,U])).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add_left hl _) (by norm_num [base,p0]))
    (mul_le_mul_of_nonneg_left (add_le_add_left hp _) (by norm_num))).trans ?_)
  norm_num [base,p0,A]

open A93N17 (depth)
private def num : ℝ := 3.562144835980395970474000001
private def scale : ℝ := (num / 11.49) / depth

private theorem branch (hn : threshold ≤ N) (hq : q.Prime)
    (hl : (B:ℝ) ≤ size N q) (hu : size N q < 1/3) :
    mult N q ≤ (num / 11.49) / (depth - size N q) := by
  have hs : level (size N q) ≤ 3 := by
    unfold level
    linarith only [at_B,mul_le_mul_of_nonneg_left hl kpos.le]
  have hp : 0 < level (size N q) := by norm_num [level,U,K]; linarith only [hu]
  have hf : buchstabF cBuchstab (level (size N q)) ≤
      3.562144835980395970474 / level (size N q) := by
    rw [buchstabF_on_zero_three _ hp hs]
    exact div_le_div_of_nonneg_right c_upper hp.le
  refine (factor hn hq hu.le hf).trans ?_
  rw [div_div,show 11.49 * (depth - size N q) = level (size N q) by
    norm_num [depth,level,U,K]; ring]
  rw [← le_sub_iff_add_le',← sub_div,le_div_iff₀ hp]
  unfold num
  linarith only [hs]

private theorem late (hn : threshold ≤ N) (ha : (B:ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    ∑ q ∈ band N a b, term N q ≤ scale *
      (log (b/a) + 1/a*(2/10^28) + (log ((depth-a)/(depth-b)) + 1/(depth-b)*(1/10^28))) := by
  have ha' : 0.01 ≤ a := apos.trans (ab.trans ha)
  have hb' : b < depth := by unfold depth; linarith only [hb]
  rw [log_div (by linarith only [ha',hab]) (by linarith only [ha']),
    log_div (sub_pos.mpr (hab.trans_lt hb')).ne' (sub_pos.mpr hb').ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (A93N17.reciprocal hn ha' hab) (A93N17.suffix hn ha' hab hb'))
    (by norm_num [scale,depth,num]))
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,_,hl,hr⟩ := mem_band.mp hq
  have pr := (mem_filter.mp hp).2
  have hx := sub_pos.mpr (hr.trans hb')
  have hq' : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast pr.one_lt)
  unfold term
  refine (div_le_div_of_nonneg_right
    (branch hn pr (ha.trans hl) (hr.trans_le hb)) hq'.le).trans_eq ?_
  unfold scale depth at *
  field_simp
  ring

private theorem short (hn : threshold ≤ N) :
    (∑ q ∈ band N B 0.24125, term N q) ≤ 0.012160118750646442277 := by
  have h1 := log_bound (0.24125/B) 0.01019314500403071372781
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := log_bound ((0.499899999999-B)/(0.499899999999-0.24125)) 0.00941467934392457270373
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine (late hn le_rfl (by norm_num [B,U,K]) (by norm_num)).trans ?_
  norm_num [B,K,U,depth,scale,num] at h1 h2 ⊢
  linarith only [h1,h2]

theorem early (hn : threshold ≤ N) :
    (∑ q ∈ band N ordinary 0.24125, term N q) ≤ 1.059408079736948180949 := by
  rw [splitBand (at_A.ge.trans ab) (by norm_num [B,K,U])]
  linarith only [left hn,short hn]

theorem upperBands (hn : threshold ≤ N) :
    (∑ q ∈ band N 0.24125 Y, term N q) ≤ 0.415972373077882146747 := by
  have h1 := log_bound ((371/1149)/0.24125) 0.29147632352172120229428
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := log_bound ((0.499899999999-0.24125)/(0.499899999999-371/1149)) 0.37926656905732051844948
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine (late hn (by norm_num [B,U,K]) (by norm_num [Y]) Y_lt.le).trans ?_
  norm_num [Y,depth,scale,num] at h1 h2 ⊢
  linarith only [h1,h2]
end Micro

theorem upperBands (hn : threshold ≤ N) :
    (∑ q ∈ band N 0.24125 Y, term N q) ≤ 0.415972373077882146747 := Micro.upperBands hn

theorem grid (hn : threshold ≤ N) :
    (∑ q ∈ marked N Y, term N q) ≤ 1.475380452814830327696 := by
  rw [marked,splitBand (by norm_num [ordinary] : ordinary ≤ (0.24125:ℝ)) (by norm_num [Y])]
  linarith only [Micro.early hn,upperBands hn]

theorem first (hn : threshold ≤ N) (he : Even N) :
    J12a.bandCount N 0 ≤ 0.188531765722322249108 * BE11.base N + B76N17.singleErr N := by
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr : (∑ q ∈ J12a.band N 0, excess N (wide N) q) ≤ B76N17.singleErr N :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
  have hm : (∑ q ∈ J12a.band N 0, term N q) ≤ 0.188531765722322249108 := by
    rw [A92N18.same_first hn]
    exact Micro.prefix_grid hn
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hm hp) herr)
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun q hq => C89N02.upper_test hn he (Prime55.facts hn (hs hq)).1


#print axioms grid
#print axioms first
#print axioms Micro.early
#print axioms Micro.prefix_grid
#print axioms upperBands

/-! Same population, density and credits as Best93. The unqualified
lower, clean, signed and chen bounds have its original interfaces. -/
open A92N18 (scored)
open Reverse92 (score)
open Best93 (pairs_joint anchorCredit reserve credit credit_nn)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)

theorem anchor (hn : threshold ≤ N) (he : Even N) :
    6.52645325688142278478 * H N + 6.52645325688682678578 * (H N / log N) +
      4/3 * A78N17.plus00 N + anchorCredit N < scored N + BQ16.cross N 0 11 / 3 := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hp := P13.hpos (above hn)
  unfold scored anchorCredit
  linarith only [joint_product hn he Y_lt.le,mul_le_mul_of_nonneg_right (grid hn) hb,
    first hn he,pairs_joint hn he,B90N06.corrected hn he,
    A93N16.base_two hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

def logGain (N : ℕ) := 0.000000063489154946262 * (H N / log N)

theorem logGain_nn (hn : threshold ≤ N) : 0 ≤ logGain N :=
  mul_nonneg (by norm_num) (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N))

theorem lower_log (hn : threshold ≤ N) (he : Even N) :
    2 * (0.766552769474675173232 * H N + reserve N + logGain N) +
      2 * H N / 10^107 < score N := by
  unfold score reserve Best92.reserve logGain
  have h := anchor hn he
  unfold scored at h
  have hc := A93N12.core_credit hn he
  unfold A92N05.coeff at hc
  have hp := P13.hpos (above hn)
  linarith only [h,Union92.combined hn,A93N15.short_bound hn he,B90N08.cross_lower hn he,
    A93N20.wing_signed hn he,hc,A93N20.tail_bound hn he,Quartic93.fourth hn he,hp,
    div_nonneg hp.le (log_natCast_nonneg N)]

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.766552769474675173232 * H N + reserve N) + 2 * H N / 10^107 < score N := by
  linarith only [lower_log hn he,logGain_nn hn]

theorem clean_log (hn : threshold ≤ N) (he : Even N) :
    0.766552769474675173232 * H N + reserve N + paid N Y / 2 + logGain N <
      ((cleanTwo N).card:ℝ) := by
  have hs := lower_log hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.766552769474675173232 * H N + reserve N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  linarith only [clean_log hn he,logGain_nn hn]

theorem signed_log (hn : threshold ≤ N) (he : Even N) :
    0.766552769474675173232 * H N + credit N + logGain N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold credit
  linarith only [h,clean_log hn he]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.766552769474675173232 * H N + credit N < (D12 N:ℝ) := by
  linarith only [signed_log hn he,logGain_nn hn]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.766552769474675173232 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,credit_nn hn he]

#print axioms anchor
#print axioms logGain_nn
#print axioms clean_log
#print axioms lower_log
#print axioms lower
#print axioms clean
#print axioms signed_log
#print axioms signed
#print axioms chen

/-! Carry both gains to the exact exponent b170 and the same overlap
account. A failed target must violate both strengthened thresholds. -/
open A90N09.Coupled (pairWave)
open Close86 (gap)
open B90N09 (box)
open Overlap93 (recovered rest)

def gain (N : ℕ) := 0.000000063489154946262 * (H N + H N / log N)

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close93.fourth N + rest N + 8 * gain N < pairWave N 4 + 8 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Close93.fourth gap gain
  have hs := signed_log hn he
  unfold logGain at hs
  linarith only [hr,hs,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,Overlap93.combine hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.76655276947467517323199999999999999999 * H N + credit N + logGain N +
      (A93N10.hits N).card + (recovered N - A90N09.Joint.mass N * (box N).card) / 2 <
      (D b170 N:ℝ) := by
  linarith only [Overlap93.bound hn he,signed_log hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

def limit (N : ℕ) := Overlap93.limit N + 2 * gain N

/-- The target follows whenever the mass of the box is at most limit N.
The difference from Overlap93.limit is exactly twice gain N. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (limit N - A90N09.Joint.mass N * (box N).card) / 2 <
      (D b170 N:ℝ) := by
  have h := margin hn he
  unfold limit gain Overlap93.limit
  unfold logGain at h
  linarith only [h]

theorem forced (hn : threshold ≤ N) (he : Even N) :
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
      limit N < A90N09.Joint.mass N * (box N).card ∧
      Close93.fourth N + rest N + 8 * gain N < pairWave N 4 := by
  intro hd
  have h := wave hn he
  unfold gap at h
  constructor <;> linarith only [count hn he,h,hd]

#print axioms wave
#print axioms margin
#print axioms count
#print axioms forced
end Article169.A94N17
