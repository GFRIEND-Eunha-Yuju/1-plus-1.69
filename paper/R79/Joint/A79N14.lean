import Close78
import A78N14
import A78N05

/-! Joint pricing on the two rectangles ending at .222 and the ordered strip to .2945.
The same mesh controls both the basic charge and the quotient charge.
Each nested quadrature uses the first moment of the shifted prime weights. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 55000000
open scoped Classical
namespace Article169.A79N14
open Finset Filter Sift Anchor57 Charge55 R70A01 Panel74 GoldbachBelowTwo.Sieve
open private Article169.Side75A04.mean from Side75A04
open private Article169.BN15.local_pos from Route58.N15
open private Article169.A77N14.width Article169.A77N14.mean Article169.A77N14.logs from A77N14
open private Article169.B76N08.range_r Article169.B76N08.qpos
  Article169.B76N08.payment Article169.B76N08.num from B76N08
open private Article169.A77N08.qpos Article169.A77N08.payment Article169.A77N08.num from A77N08
attribute [local irreducible] Mertens52.eps
variable {N r i : ℕ} {z : ℕ × ℕ}

private abbrev rule (l u p q c d : ℚ) : Prop :=
  1/100 ≤ l ∧ u ≤ 1 ∧ l < u ∧ 0 ≤ p ∧ p ≤ q ∧
    p * Article169.A77N14.width l u + (q-p)/(u-l)*Article169.A77N14.mean l u ≤ d-c

private theorem segment (hn : threshold ≤ N) {l u p q c d : ℚ} (hc : rule l u p q c d)
    (S : Finset ℕ) (f : ℝ → ℝ)
    (hs : ∀ r ∈ S, r ∈ G19.late N ∧ (l:ℝ) ≤ V04.size N r ∧ V04.size N r < (u:ℝ) ∧ 0 ≤ Z13.a r)
    (hf : ∀ x : ℝ, l ≤ x → x < u → ((u:ℝ)-l)*f x ≤ (u-x)*p+(x-l)*q) :
    (∑ r ∈ S, f (V04.size N r)*Z13.a r) ≤ (d:ℝ)-c := by
  rcases hc with ⟨hl,hu,hlu,hp,hpq,hc⟩
  have h1 : 0.01 ≤ (l:ℝ) := by have h : (↑(1 / 100 : ℚ) : ℝ) ≤ l := Rat.cast_le.mpr hl; norm_num at h; linarith only [h]
  have h2 : (u:ℝ) ≤ 1 := by exact_mod_cast hu
  have h3 : (l:ℝ) < u := by exact_mod_cast hlu
  have h4 : (0:ℝ) ≤ p := by exact_mod_cast hp
  have h5 : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have h0 : 0 < (l:ℝ) := by linarith only [h1]
  have sub : S ⊆ G19.late N := fun _ hr => (hs _ hr).1
  have hw : (∑ r ∈ S, Z13.a r) ≤ (Article169.A77N14.width l u : ℝ) := by
    refine le_trans (BE08.reciprocal hn h0 h3.le sub ?_) ?_
    · intro r hr
      have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have hn0 := zero_lt_one.trans hn'
      have hr' : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (sub hr)).1.pos
      obtain ⟨_,ha,hb,_⟩ := hs _ hr
      rw [Cut.z,Cut.z,Nat.ceil_le,Nat.lt_ceil,
        ← Real.log_le_log_iff (Real.rpow_pos_of_pos hn0 _) hr',
        ← Real.log_lt_log_iff hr' (Real.rpow_pos_of_pos hn0 _),Real.log_rpow hn0,Real.log_rpow hn0]
      exact ⟨(le_div_iff₀ (Real.log_pos hn')).mp ha,(div_lt_iff₀ (Real.log_pos hn')).mp hb⟩
    · unfold Article169.A77N14.width
      push_cast
      exact add_le_add (Article169.A77N14.logs h0 h3.le).2 le_rfl
  have hm : (∑ r ∈ S, max 0 (V04.size N r - l)*Z13.a r) ≤
      (Article169.A77N14.mean l u : ℝ) := by
    have h := Article169.Side75A04.mean hn h1 h3.le h2 (S := S)
      (fun _ hr => ⟨sub hr,(hs _ hr).2.2.1⟩)
    unfold Article169.A77N14.mean
    push_cast
    exact h.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (Article169.A77N14.logs h0 h3.le).1 le_rfl) h0.le))
  have h := add_le_add (mul_le_mul_of_nonneg_left hw h4)
    (mul_le_mul_of_nonneg_left hm (div_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h3.le)))
  refine le_trans ?_ (h.trans (by exact_mod_cast hc))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨_,ha,hb,hr0⟩ := hs _ hr
  rw [max_eq_right (sub_nonneg.mpr ha),← mul_assoc _ (_ - _),← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hr0
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h3)]
  linarith only [hf _ ha hb]

private theorem sweep (hn : threshold ≤ N) (e v c : ℕ → ℚ) (hc0 : c 0 = 0)
    (n : ℕ) (f : ℝ → ℝ)
    (hc : ∀ i ∈ range n, rule (e i) (e (i+1)) (v i) (v (i+1)) (c i) (c (i+1)))
    (hf : ∀ i ∈ range n, ∀ x : ℝ, e i ≤ x → x < e (i+1) →
       ((e (i+1):ℝ)-e i)*f x ≤ (e (i+1)-x)*v i+(x-e i)*v (i+1))
    (S : Finset ℕ)
    (hs : ∀ r ∈ S, r ∈ G19.late N ∧ (e 0:ℝ) ≤ V04.size N r ∧ V04.size N r < (e n:ℝ) ∧ 0 ≤ Z13.a r) :
    (∑ r ∈ S, f (V04.size N r)*Z13.a r) ≤ (c n:ℝ) := by
  induction n generalizing S with
  | zero =>
    have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun r hr =>
      (not_lt_of_ge (hs r hr).2.1) (hs r hr).2.2.1
    simp [hS,hc0]
  | succ n ih =>
    rw [← sum_filter_add_sum_filter_not S (fun r => V04.size N r < (e n:ℝ))]
    have hi : range n ⊆ range (n+1) := range_mono (Nat.le_succ _)
    refine (add_le_add (ih (fun i h => hc i (hi h)) (fun i h => hf i (hi h)) _ ?_)
      (segment hn (hc n (mem_range.mpr (Nat.lt_succ_self _))) _ f ?_ (hf n (mem_range.mpr (Nat.lt_succ_self _))))).trans ?_
    · intro r hr
      obtain ⟨h,h'⟩ := mem_filter.mp hr
      obtain ⟨ha,hb,_,hd⟩ := hs _ h
      exact ⟨ha,hb,h',hd⟩
    · intro r hr
      obtain ⟨h,h'⟩ := mem_filter.mp hr
      obtain ⟨ha,_,hb,hd⟩ := hs _ h
      exact ⟨ha,le_of_not_gt h',hb,hd⟩
    · linarith

private def X (i : ℕ) : ℚ := 0.0870322019 + i * (0.105 - 0.0870322019) / 16
private def Y (b : Fin 3) (j : ℕ) : ℚ :=
  if b = 2 then 0.222 + j*0.0725/40 else if b = 1 then 0.216 + j * 0.006 / 4 else 0.1953125 + j * 0.0206875 / 12
private def m (b : Fin 3) : ℕ := if b = 2 then 40 else if b = 1 then 4 else 12
private def shift (b : Fin 3) : ℚ := if b = 2 then 161/750 else 0.1165
private def rate (b : Fin 3) (i j : ℕ) : ℚ :=
  (X i + Y b j - shift b)/(0.178 + X i) * (0.310059879/(0.499899 - (X i + Y b j)))
private def rows (b : Fin 3) (i j : ℕ) : ℚ :=
  (((if b = 2 then
    [[0,0.004771195013869,0.009640405518019,0.014608697423413,0.019677188279343,0.024847048679273,0.030119503762519,0.035495834816378,0.040977380983746,0.046565541081658,0.052261775536671,0.058067608443471,0.063984629753640,0.070014497602082,0.076158940779221,0.082419761357770,0.088798837483586,0.095298126340918,0.101919667303229,0.108665585281695,0.115538094284526,0.122539501201352,0.129672209828160,0.136938725149596,0.144341657896921,0.151883729401522,0.159567776765650,0.167396758374011,0.175373759771991,0.183501999938664,0.191784837985360,0.200225780313473,0.208828488268399,0.217596786330077,0.226534670884560,0.235646319625458,0.244936101639021,0.254408588232108,0.264068564568437,0.273921042185372,0.283971272471211],
     [0,0.004835653115601,0.009769855304211,0.014803700368651,0.019938334629206,0.025174958381673,0.030514827454140,0.035959254867347,0.041509612603885,0.047167333491948,0.052933913209818,0.058810912417784,0.064799959024754,0.070902750597413,0.077121056920436,0.083456722716974,0.089911670539384,0.096487903841022,0.103187510240820,0.110012664993350,0.116965634678177,0.124048781123462,0.131264565580083,0.138615553163953,0.146104417585777,0.153733946189182,0.161507045320047,0.169426746051932,0.177496210294770,0.185718737316533,0.194097770710351,0.202636905842661,0.211339897821395,0.220210670026999,0.229253323253331,0.238472145510179,0.247871622544406,0.257456449142595,0.267231541284643,0.277202049225116,0.287373371587440],
     [0,0.004900577474245,0.009900254344187,0.015000152881658,0.020201448785370,0.025505372692970,0.030913211794849,0.036426311554792,0.042046077542988,0.047773977387372,0.053611542849780,0.059560372033943,0.065622131732911,0.071798559924151,0.078091468421231,0.084502745691745,0.091034359851951,0.097688361849459,0.104466888846273,0.111372167815524,0.118406519366380,0.125572361812862,0.132872215503661,0.140308707431549,0.147884576142633,0.155602676967489,0.163465987598228,0.171477614037727,0.179640796949694,0.187958918440900,0.196435509309902,0.205074256799840,0.213879012896563,0.222853803217389,0.232002836540307,0.241330515028489,0.250841445210565,0.260540449783441,0.270432580311439,0.280523130903466,0.290817652958787],
     [0,0.004965980360833,0.010031627533076,0.015198092853514,0.020466582026623,0.025838356692494,0.031314736099687,0.036897098888336,0.042586884989281,0.048385597645499,0.054294805562615,0.060316145195856,0.066451323181402,0.072702118920780,0.079070387327633,0.085558061747001,0.092167157058086,0.098899772972409,0.105758097540259,0.112744410879455,0.119861089141623,0.127110608732532,0.134495550804460,0.142018606040152,0.149682579749677,0.157490397303413,0.165445109926482,0.173549900882322,0.181808092075626,0.190223151107746,0.198798698820818,0.207538517370352,0.216446558869932,0.225526954656002,0.234784025225526,0.244222290904693,0.253846483312861,0.263661557692656,0.273672706184694,0.283885372133870,0.294305265523696],
     [0,0.005031874279047,0.010164000243451,0.015397558910383,0.020733786638047,0.026173976751437,0.031719481276335,0.037371712787127,0.043132146374486,0.049002321739501,0.054983845421351,0.061078393166239,0.067287712445938,0.073613625134989,0.080058030356356,0.086622907506158,0.093310319469001,0.100122416036393,0.107061437541800,0.114129718727066,0.121329692856170,0.128663896093720,0.136134972167077,0.143745677332712,0.151498885669222,0.159397594721478,0.167444931522618,0.175644159023072,0.183998682958545,0.192512059191916,0.201188001567374,0.210030390318838,0.219043281078868,0.228230914538881,0.237597726816646,0.247148360592797,0.256887677084521,0.266820768931808,0.276952974079746,0.287289890749447,0.297837393600439],
     [0,0.005098271973653,0.010297398342637,0.015598590440143,0.021003115947469,0.026512300579660,0.032127529882842,0.037850251149108,0.043681975455294,0.049624279832529,0.055678809574016,0.061847280689117,0.068131482512498,0.074533280477823,0.081054619066275,0.087697524941039,0.094464110279850,0.101356576318712,0.108377217121015,0.115528423587535,0.122812687724102,0.130232607185231,0.137790890113610,0.145490360297123,0.153333962667043,0.161324769163186,0.169465984994201,0.177760955323800,0.186213172416651,0.194826283280867,0.203604097847626,0.212550597732419,0.221669945626866,0.230966495374958,0.240444802793115,0.250109637299587,0.259965994425646,0.270019109288731,0.280274471116425,0.290737838919911,0.301415258426596],
     [0,0.005165186439211,0.010431848210583,0.015801227619911,0.021274624363159,0.026853397274116,0.032538966187366,0.038332813922712,0.044236488397693,0.050251604875419,0.056379848355530,0.062622976116749,0.068982820420213,0.075461291383520,0.082060380036288,0.088782161568909,0.095628798787200,0.102602545786710,0.109705751861647,0.116940865664679,0.124310439635279,0.131817134715853,0.139463725376593,0.147253104971888,0.155188291453209,0.163272433465651,0.171508816857874,0.179900871637963,0.188452179410830,0.197166481336224,0.206047686650220,0.215099881797322,0.224327340225017,0.233734532897922,0.243326139594544,0.253107061056266,0.263082432065589,0.273257635538940,0.283638317728708,0.294230404639694,0.305040119777042],
     [0,0.005232630929081,0.010567376758341,0.016005511444497,0.021548367412794,0.027197337368911,0.032953876229964,0.038819503181048,0.044795803864277,0.050884432707891,0.057087115403616,0.063405651541164,0.069841917409493,0.076397868975268,0.083075545049834,0.089877070656984,0.096804660614839,0.103860623346311,0.111047364933873,0.118367393435714,0.125823323481882,0.133417881170656,0.141153909287204,0.149034372868584,0.157062365141355,0.165241113860479,0.173573988080908,0.182064505396210,0.190716339681883,0.199533329384692,0.208519486403401,0.217679005610839,0.227016275072266,0.236535887020657,0.246242649655840,0.256141599841481,0.266238016781855,0.276537436769246,0.287045669102881,0.297768813291601,0.308713277665309],
     [0,0.005300618964723,0.010704011447164,0.016211483755833,0.021824401783792,0.027544192887145,0.033372347886585,0.039310423198754,0.045360043104711,0.051522902163441,0.057800767778999,0.064195482930592,0.070708969075708,0.077343229237237,0.084100351286462,0.090982511434808,0.097991977948355,0.105131115100302,0.112402387377922,0.119808363961975,0.127351723498147,0.135035259181832,0.142861884179492,0.150834637411955,0.158956689727350,0.167231350493962,0.175662074646149,0.184252470219627,0.193006306415952,0.201927522239925,0.211020235757999,0.220288754030592,0.229737583776632,0.239371442834691,0.249195272491818,0.259214250758774,0.269433806678891,0.279859635767342,0.290497716688436,0.301354329290735,0.312436074133604],
     [0,0.005369164345324,0.010841780308272,0.016419187273425,0.022102785365039,0.027894037394555,0.033794470935318,0.039805680531579,0.045929330049434,0.052167155178022,0.058520966089978,0.064992650270928,0.071584175528609,0.078297593193109,0.085135041520705,0.092098749314829,0.099191039778870,0.106414334616800,0.113771158398992,0.121264143212149,0.128896033613946,0.136669691914827,0.144588103811456,0.152654384398555,0.160871784588368,0.169243697969709,0.177773668141629,0.186465396560076,0.195322750939694,0.204349774257062,0.213550694406308,0.222929934563222,0.232492124319758,0.242242111657285,0.252184975834208,0.262326041271691,0.272670892530391,0.283225390481395,0.293995689786196,0.304988257813695,0.316209895137104],
     [0,0.005438281157745,0.010980711963289,0.016628665625868,0.022383577290103,0.028246946055092,0.034220337125045,0.040305384098884,0.046503791406846,0.052817336902796,0.059247874621711,0.065797337712582,0.072467741557860,0.079261187091501,0.086179864328717,0.093226056121655,0.100402142156455,0.107710603208499,0.115154025674130,0.122735106398751,0.130456657822991,0.138321613470601,0.146333033803899,0.154494112474974,0.162808183003501,0.171278725914949,0.179909376376189,0.188703932369113,0.197666363446870,0.206800820121772,0.216111643938870,0.225603378294749,0.235280780067267,0.245148832128897,0.255212756824110,0.265478030499964,0.275950399188907,0.286635895553892,0.297540857218431,0.308671946618405,0.320036172528536],
     [0,0.005507983786829,0.011120835645424,0.016839963383492,0.022666837981999,0.028602995688504,0.034650040246593,0.040809645269175,0.047083556764079,0.053473595821093,0.059981661470362,0.066609733722906,0.073359876804929,0.080234242598591,0.087235074303001,0.094364710330384,0.101625588453667,0.109020250223164,0.116551345671600,0.124221638328435,0.132034010566346,0.139991469304798,0.148097152097940,0.156354333636605,0.164766432696995,0.173337019571745,0.182069824022509,0.190968743797048,0.200037853758060,0.209281415675736,0.218703888741337,0.228309940865002,0.238104460827621,0.248092571364048,0.258279643263269,0.268671310580524,0.279273487066971,0.290092383934423,0.301134529086196,0.312406787960424,0.323916386149596],
     [0,0.005578286926063,0.011262181221380,0.017053126092166,0.022952629199561,0.028962264830011,0.035083676206501,0.041318577948798,0.047668758691540,0.054136083869776,0.060722498682358,0.067430031244484,0.074260795941642,0.081216996998275,0.088300932275621,0.095514997314439,0.102861689639723,0.110343613345992,0.117963483983424,0.125724133766907,0.133628517132094,0.141679716664761,0.149880949432205,0.158235573748122,0.166747096405393,0.175419180414512,0.184255653289074,0.193260515923837,0.202437952115398,0.211792338780632,0.221328256933685,0.231050503488667,0.240964103962297,0.251074326158715,0.261386694927649,0.271907008097222,0.282641353694062,0.293596128576270,0.304778058619366,0.316194220611892,0.327852066036154],
     [0,0.005649205588627,0.011404779214078,0.017268200308348,0.023241014085538,0.029324833792203,0.035521343103543,0.041832298673983,0.048259532851430,0.054804956565270,0.061470562399036,0.068258427859601,0.075170718855776,0.082209693400294,0.089377705550383,0.096677209603452,0.104110764565868,0.111681038914416,0.119390815671758,0.127242997819173,0.135240614071966,0.143386825045288,0.151684929840712,0.160138373086765,0.168750752469814,0.177525826795225,0.186467524622633,0.195579953523531,0.204867410014246,0.214334390222801,0.223985601354224,0.233825974025666,0.243860675550313,0.254095124257623,0.264535004947080,0.275186285583493,0.286055235354161,0.297148444222104,0.308472844125299,0.320035731989767,0.331844794744709],
     [0,0.005720755118836,0.011548660826182,0.017485233635398,0.023532057216438,0.029690784729229,0.035963141308121,0.042350926706371,0.048856018110407,0.055480373134442,0.062226033006907,0.069095125961158,0.076089870843992,0.083212580956659,0.090465668144365,0.097851647151639,0.105373140262499,0.113032882246026,0.120833725629831,0.128778646325937,0.136870749635860,0.145113276664175,0.153509611172606,0.162063286909734,0.170777995454809,0.179657594617914,0.188706117442910,0.197927781864254,0.207327001073985,0.216908394660973,0.226676800591034,0.236637288103794,0.246795171610367,0.257156025685108,0.267725701255075,0.278510343102524,0.289516408808992,0.300750689284518,0.312220331042573,0.323932860400617,0.335896209808295],
     [0,0.005792951204010,0.011693857964517,0.017704274761265,0.023825824654266,0.030060201703422,0.036409173544692,0.042874584132215,0.049458356656618,0.056162496650601,0.062989095293856,0.069940332930397,0.077018482812522,0.084225915086864,0.091565101039335,0.099038617617264,0.106649152248651,0.114399507980254,0.122292608958202,0.130331506277001,0.138519384225190,0.146859566958575,0.155355525634886,0.164010886046968,0.172829436795221,0.181815138044025,0.190972130911339,0.200304747545665,0.209817521950115,0.219515201619531,0.229402760063604,0.239485410296717,0.249768619384053,0.260258124143381,0.270959948113104,0.281880419909750,0.293026193112365,0.304404267827465,0.316022014106608,0.327887197409625,0.340008006330467],
     [0,0.005865809886772,0.011840403265376,0.017925373497567,0.024122384000199,0.030433170754451,0.036859544977343,0.043403395965409,0.050066694121282,0.056851494174832,0.063759938611520,0.070794261321718,0.077956791485942,0.085249957712249,0.092676292443493,0.100238436653687,0.107939144854468,0.115781290434547,0.123767871357119,0.131902016242529,0.140186990866026,0.148626205103267,0.157223220359358,0.165981757520673,0.174905705472567,0.183999130230354,0.193266284735718,0.202711619376033,0.212339793290036,0.222155686529944,0.232164413157601,0.242371335360600,0.252782078683807,0.263402548482319,0.274238947713940,0.285297796202828,0.296585951521405,0.308110631655112,0.319879439634528,0.331900390342105,0.344181939726754]] else if b = 1 then
    [[0,0.007731639735367,0.015531298008232,0.023399915598717,0.031338457758136],
     [0,0.007789789280731,0.015648085343945,0.023575847019091,0.031574058076705],
     [0,0.007848497391793,0.015766002887902,0.023753493743501,0.031811972640113],
     [0,0.007907775285547,0.015885073354319,0.023932890275248,0.032052248044793],
     [0,0.007967634417585,0.016005319943750,0.024114071861271,0.032294931898111],
     [0,0.008028086489637,0.016126766358485,0.024297074515737,0.032540072850500],
     [0,0.008089143457370,0.016249436818481,0.024481935044451,0.032787720628722],
     [0,0.008150817538449,0.016373356077833,0.024668691070105,0.033037926070281],
     [0,0.008213121220879,0.016498549441817,0.024857381058407,0.033290741159042],
     [0,0.008276067271644,0.016625042784545,0.025048044345146,0.033546219062122],
     [0,0.008339668745635,0.016752862567215,0.025240721164183,0.033804414168074],
     [0,0.008403938994906,0.016882035857038,0.025435452676485,0.034065382126476],
     [0,0.008468891678256,0.017012590346829,0.025632281000174,0.034329179888929],
     [0,0.008534540771157,0.017144554375310,0.025831249241691,0.034595865751576],
     [0,0.008600900576041,0.017277956948157,0.026032401528090,0.034865499399176],
     [0,0.008667985732963,0.017412827759817,0.026235783040530,0.035138141950818],
     [0,0.008735811230660,0.017549197216136,0.026441440049020,0.035413856007359]] else
    [[0,0.007909580576888,0.015894871958539,0.023956884600999,0.032096659204522,0.040315267518219,0.048613813186095,0.056993432636133,0.065455296014221,0.074000608164835,0.082630609660543,0.091346577882520,0.100149828154436],
     [0,0.007970572231327,0.016017224176185,0.024140986699502,0.032342921338888,0.040624121135816,0.048985711509171,0.057428851172919,0.065954733099756,0.074564585532750,0.083259673047120,0.092041297664442,0.100910800021746],
     [0,0.008032035567760,0.016140531872449,0.024326540526560,0.032591144258697,0.040935457772002,0.049360628645977,0.057867838283540,0.066458302905257,0.075133274592849,0.083894042384213,0.092741933422346,0.101678314160742],
     [0,0.008093980144804,0.016264814379867,0.024513575413875,0.032841367530471,0.041249327474668,0.049738625383740,0.058310465764501,0.066966088519008,0.075706770020884,0.084533824244578,0.093448603950082,0.102452501925758],
     [0,0.008156415688095,0.016390091371914,0.024702121215213,0.033093631431452,0.041565781198966,0.050119763621744,0.058756806737804,0.067478174577297,0.076285168272617,0.085179127222960,0.094161430315937,0.103233497209018],
     [0,0.008219352095475,0.016516382873573,0.024892208322577,0.033347976971617,0.041884870835411,0.050504106405782,0.059206935692034,0.067994647312418,0.076868567639062,0.085830061998907,0.094880535933377,0.104021436519672],
     [0,0.008282799442318,0.016643709272211,0.025083867682855,0.033604445916344,0.042206649238825,0.050891717963645,0.059660928524676,0.068515594602140,0.077457068303423,0.086486741401522,0.095606046633977,0.104816459065299],
     [0,0.008346767987009,0.016772091328761,0.025277130814957,0.033863080809746,0.042531170258133,0.051282663741675,0.060118862585731,0.069041106020694,0.078050772399793,0.087149280476237,0.096338090742658,0.105618706836009],
     [0,0.008411268176592,0.016901550189251,0.025472029827460,0.034123924998710,0.042858488767080,0.051677010442443,0.060580816722667,0.069571272891332,0.078649784073681,0.087817796553681,0.097076799155289,0.106428324691214],
     [0,0.008476310652578,0.017032107396666,0.025668597436791,0.034387022657661,0.043188660695860,0.052074826063564,0.061046871326747,0.070106188340521,0.079254209544432,0.088492409320721,0.097822305418773,0.107245460449194],
     [0,0.008541906256926,0.017163784903162,0.025866866985940,0.034652418814072,0.043521743063733,0.052476179937730,0.061517108380822,0.070645947353852,0.079864157169645,0.089173240893796,0.098574745813728,0.108070264979589],
     [0,0.008608066038210,0.017296605082668,0.026066872463780,0.034920159374787,0.043857794012662,0.052881142774007,0.061991611508638,0.071190646833739,0.080479737511658,0.089860415894618,0.099334259439856,0.108902892298925],
     [0,0.008674801257971,0.017430590743862,0.026268648524954,0.035190291153142,0.044196872841997,0.053289786700423,0.062470466025704,0.071740385658955,0.081101063406177,0.090554061528334,0.100100988304118,0.109743499669300],
     [0,0.008742123397268,0.017565765143562,0.026472230510417,0.035462861896967,0.044539040044280,0.053702185307942,0.062953758991820,0.072295264746132,0.081728250033179,0.091254307664300,0.100875077411868,0.110592247700406],
     [0,0.008810044163427,0.017702152000522,0.026677654468591,0.035737920317448,0.044884357342171,0.054118413695836,0.063441579265292,0.072855387113240,0.082361414990117,0.091961286919495,0.101656674860994,0.111449300454947],
     [0,0.008878575497014,0.017839775509688,0.026884957177234,0.036015516118952,0.045232887726601,0.054538548518556,0.063934017558949,0.073420857945203,0.083000678367601,0.092675134744775,0.102445931939282,0.112314825557692],
     [0,0.008947729579017,0.017978660356888,0.027094176165985,0.036295700029795,0.045584695496150,0.054962668034135,0.064431166498006,0.073991784661682,0.083646162827604,0.093395989514028,0.103243003225087,0.113188994308256]]) : List (List ℚ)).getD i []).getD j 0
private def table (b : Fin 3) (i : ℕ) : ℚ :=
  ((if b = 2 then
    [0,0.003662440810828,0.007321852508522,0.010978845284340,0.014634021131861,0.018287974687748,0.021941294040883,0.025594561513088,0.029248354414463,0.032903245776162,0.036559805063294,0.040218598870472,0.043880191602423,0.047545146141959,0.051214024507524,0.054887388502446,0.058565800357966] else if b = 1 then
    [0,0.000403284524903,0.000804461040442,0.001203611468145,0.001600815276794,0.001996149614600,0.002389689433813,0.002781507608316,0.003171675044712,0.003560260787375,0.003947332117894,0.004332954649309,0.004717192415503,0.005100107956097,0.005481762397150,0.005862215527962,0.006241525874253] else
    [0,0.001288847408536,0.002571054039493,0.003846868517895,0.005116531897386,0.006380278061022,0.007638334098880,0.008890920664176,0.010138252309438,0.011380537804161,0.012617980435246,0.013850778291442,0.015079124532891,0.016303207646820,0.017523211690319,0.018739316521088,0.019951698016975]) : List ℚ).getD i 0

private theorem checkY : ∀ b : Fin 3, ∀ i ∈ range 17, ∀ j ∈ range (m b),
    rule (Y b j) (Y b (j+1)) (rate b i j) (rate b i (j+1)) (rows b i j) (rows b i (j+1)) := by
  decide +kernel

private theorem checkX : ∀ b : Fin 3, ∀ i ∈ range 16,
    rule (X i) (X (i+1)) (rows b i (m b)) (rows b (i+1) (m b)) (table b i) (table b (i+1)) := by
  decide +kernel

private def g (b : Fin 3) (x y : ℝ) :=
  (x+y-(shift b:ℝ))/(0.178+x)*(0.310059879/(0.499899-(x+y)))

private theorem chordY (b : Fin 3) {x l y u : ℝ} (ha : 0.087 ≤ x) (hb : x ≤ 0.105)
    (hc : 0.195 ≤ l) (hd : u ≤ 0.2945) (hl : l ≤ y) (hu : y < u) :
    (u-l)*g b x y ≤ (u-y)*g b x l+(y-l)*g b x u := by
  have hc0 : (shift b:ℝ) ≤ 0.215 := by fin_cases b <;> norm_num [shift]
  have hd0 (t : ℝ) (ht : t ≤ u) : 0 < (0.178+x)*(0.499899-(x+t)) :=
    mul_pos (by linarith) (by linarith)
  have eq (t : ℝ) (ht : t ≤ u) :
      g b x t*((0.178+x)*(0.499899-(x+t))) = (x+t-(shift b:ℝ))*0.310059879 := by
    rw [g,div_mul_div_comm,div_mul_cancel₀ _ (hd0 t ht).ne']
  have hp : g b x l ≤ g b x u := by
    rw [g,g,div_mul_div_comm,div_mul_div_comm]
    refine div_le_div₀ ?_ (by linarith) (hd0 _ le_rfl) ?_
    · linarith
    · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [g,div_mul_div_comm,← mul_div_assoc,div_le_iff₀ (hd0 _ hu.le)]
  linarith only [congrArg ((u-y)*·) (eq l (hl.trans hu.le)),congrArg ((y-l)*·) (eq u le_rfl),
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le))
      (sub_nonneg.mpr hp)) (by linarith : 0 ≤ 0.178+x)]

private theorem chordX (b : Fin 3) {l x u y : ℝ} (ha : 0.087 ≤ l) (hb : u ≤ 0.105)
    (hc : 0.195 ≤ y) (hd : y ≤ 0.2945) (hl : l ≤ x) (hu : x < u) :
    (u-l)*g b x y ≤ (u-x)*g b l y+(x-l)*g b u y := by
  have hc0 : (shift b:ℝ) ≤ 0.215 := by fin_cases b <;> norm_num [shift]
  have hd0 (t : ℝ) (ht : l ≤ t) (ht' : t ≤ u) : 0 < (0.178+t)*(0.499899-(t+y)) :=
    mul_pos (by linarith) (by linarith)
  have eq (t : ℝ) (ht : l ≤ t) (ht' : t ≤ u) :
      g b t y*((0.178+t)*(0.499899-(t+y))) = (t+y-(shift b:ℝ))*0.310059879 := by
    rw [g,div_mul_div_comm,div_mul_cancel₀ _ (hd0 t ht ht').ne']
  have hlu := hl.trans hu.le
  have hp : g b l y ≤ g b u y := by
    rw [g,g,div_mul_div_comm,div_mul_div_comm]
    refine div_le_div₀ ?_ (by linarith) (hd0 _ hlu le_rfl) ?_
    · linarith
    · linarith only [mul_nonneg (sub_nonneg.mpr hlu) (by linarith : 0 ≤ l+u+y-0.321899)]
  have hp0 : 0 ≤ g b l y := by
    rw [g,div_mul_div_comm]
    exact div_nonneg (by linarith) (hd0 _ le_rfl hlu).le
  rw [g,div_mul_div_comm,← mul_div_assoc,div_le_iff₀ (hd0 _ hl hu.le)]
  linarith only [congrArg ((u-x)*·) (eq l le_rfl hlu),congrArg ((x-l)*·) (eq u hlu le_rfl),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hlu) hp0)
        (mul_nonneg (sub_nonneg.mpr hp) (by linarith : 0 ≤ x+u+y-0.321899)))]

private theorem xbounds {i : ℕ} (hi : i ∈ range 17) :
    0.087 ≤ (X i:ℝ) ∧ (X i:ℝ) ≤ 0.105 := by
  have h : ∀ k ∈ range 17, X 0 ≤ X k ∧ X k ≤ X 16 := by decide +kernel
  exact ⟨le_trans (by norm_num [X] : (0.087:ℝ) ≤ X 0) (Rat.cast_le.mpr (h i hi).1),
    le_trans (Rat.cast_le.mpr (h i hi).2) (by norm_num [X] : (X 16:ℝ) ≤ 0.105)⟩

private theorem ybounds {b : Fin 3} {j : ℕ} (hj : j ∈ range (m b)) :
    0.195 ≤ (Y b j:ℝ) ∧ (Y b (j+1):ℝ) ≤ 0.2945 := by
  have h : ∀ a : Fin 3, ∀ k ∈ range (m a), Y a 0 ≤ Y a k ∧ Y a (k+1) ≤ Y a (m a) := by decide +kernel
  exact ⟨le_trans (by fin_cases b <;> norm_num [Y] : (0.195:ℝ) ≤ Y b 0) (Rat.cast_le.mpr (h b j hj).1),
    le_trans (Rat.cast_le.mpr (h b j hj).2) (by fin_cases b <;> norm_num [Y,m] : (Y b (m b):ℝ) ≤ 0.2945)⟩

private def term (b : Fin 3) (N : ℕ) (z : ℕ × ℕ) :=
  g b (V04.size N z.1) (V04.size N z.2) * Z13.a z.1 * Z13.a z.2

private theorem mesh (hn : threshold ≤ N) (b : Fin 3) (S : Finset ℕ)
    (hs : ∀ q ∈ S, q ∈ G19.late N ∧ (Y b 0:ℝ) ≤ V04.size N q ∧
      V04.size N q < (Y b (m b):ℝ) ∧ 0 ≤ Z13.a q) :
    (∑ z ∈ J12a.band N 0 ×ˢ S, term b N z) ≤ (table b 16:ℝ) := by
  let f := fun x : ℝ => ∑ q ∈ S, g b x (V04.size N q)*Z13.a q
  have row (i : ℕ) (hi : i ∈ range 17) : f (X i) ≤ (rows b i (m b):ℝ) := by
    have h0 : ∀ a : Fin 3, ∀ k ∈ range 17, rows a k 0 = 0 := by decide +kernel
    refine sweep hn (Y b) (rate b i) (rows b i) (h0 b i hi) (m b) (g b (X i))
      (checkY b i hi) ?_ S hs
    intro j hj y hl hu
    have h := chordY b (xbounds hi).1 (xbounds hi).2 (ybounds hj).1 (ybounds hj).2 hl hu
    unfold rate
    push_cast
    exact h
  have h0 : ∀ a : Fin 3, table a 0 = 0 := by decide +kernel
  rw [sum_product]
  refine le_trans (le_of_eq ?_) (sweep hn X (fun i => rows b i (m b)) (table b)
    (h0 b) 16 f (checkX b) ?_ (J12a.band N 0) ?_)
  · refine sum_congr rfl fun r _ => ?_
    unfold f
    rw [sum_mul]
    exact sum_congr rfl fun q _ => mul_right_comm _ _ _
  · intro i hi x hl hu
    have hi' := mem_range.mp hi
    have ha : i ∈ range 17 := mem_range.mpr (by omega)
    have hb : i+1 ∈ range 17 := mem_range.mpr (by omega)
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (row i ha) (sub_nonneg.mpr hu.le))
      (mul_le_mul_of_nonneg_left (row (i+1) hb) (sub_nonneg.mpr hl)))
    unfold f
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨_,hy,hz,hq0⟩ := hs q hq
    have h := chordX b (xbounds ha).1 (xbounds hb).2
      (le_trans (by fin_cases b <;> norm_num [Y]) hy)
      (le_trans hz.le (by fin_cases b <;> norm_num [m,Y])) hl hu
    simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right h hq0
  · intro r hr
    obtain ⟨hl,hu⟩ := BM19.band_size hr
    unfold ordinary at hl
    refine ⟨(mem_filter.mp hr).1,?_,?_,Article169.BN15.local_pos hn hr⟩
    · norm_num [X]; linarith only [hl]
    · norm_num [X]; linarith only [hu]

private theorem commonMesh (hn : threshold ≤ N) :
    (∑ z ∈ B76N08.rect N, term 0 N z) ≤ 0.019951698016975 := by
  refine (mesh hn 0 (B76N08.sides N) ?_).trans_eq ?_
  · intro q hq
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp hq
    exact ⟨h0,by norm_num [Y]; linarith only [h1],by norm_num [Y,m]; linarith only [h2],
      Article169.B76N08.qpos hn hq⟩
  · rw [show table 0 16 = 0.019951698016975 by decide +kernel]; norm_num

private theorem extensionMesh (hn : threshold ≤ N) :
    (∑ z ∈ A77N08.rect N 0.222, term 1 N z) ≤ 0.006241525874253 := by
  refine (mesh hn 1 (A77N08.sides N 0.222) ?_).trans_eq ?_
  · intro q hq
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp hq
    exact ⟨h0,by norm_num [Y]; linarith only [h1],by norm_num [Y,m]; linarith only [h2],
      Article169.A77N08.qpos hn hq⟩
  · rw [show table 1 16 = 0.006241525874253 by decide +kernel]; norm_num


open private Article169.A77N14.sides Article169.A77N14.rect Article169.A77N14.sub
  Article169.A77N14.qpos Article169.A77N14.payment from A77N14

private theorem orderedMesh (hn : threshold ≤ N) :
    (∑ z ∈ Article169.A77N14.rect N 0.222 0.2945, term 2 N z) ≤ 0.058565800357966 := by
  refine (mesh hn 2 (Article169.A77N14.sides N 0.222 0.2945) ?_).trans_eq ?_
  · intro q hq
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp hq
    exact ⟨h0,by norm_num [Y]; linarith only [h1],by norm_num [Y,m]; linarith only [h2],
      Article169.A77N14.qpos hn hq⟩
  · rw [show table 2 16 = 0.058565800357966 by decide +kernel]; norm_num

open A78N03 (gap refund)
open private Article169.A77N03.Right.both Article169.A77N03.full_budget from A77N03
open private Article169.A77N08.range_r from A77N08

/- Extend the pointwise A78N03 refund through the last admissible band. -/
open A78N03 (quoted)
open private Article169.BN15.param from Route58.N15
variable {q : ℕ}
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
private theorem factor (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ G19.late N) (hc : 0.1953125 ≤ V04.size N q) (hd : V04.size N q < 0.2945) :
    BN15.actual N r q ≤ (0.999875706 * 0.310059879) / (0.499899 - (V04.size N r + V04.size N q)) := by
  let u := 0.499899 - (V04.size N r + V04.size N q)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := Real.log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn hq).1.pos
  obtain ⟨ha,hb⟩ := BM19.band_size hr
  unfold ordinary at ha
  have hu : ordinary ≤ u := by unfold u ordinary; linarith only [hb,hd]
  have hu0 : 0 < u := by unfold u; linarith only [hb,hd]
  have hu1 : u*11.49 ≤ 3 := by unfold u; linarith only [ha,hc]
  have hm : (N:ℝ)^u = (N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q) := by
    rw [show u = 0.499899 - (Real.log r/Real.log N + Real.log q/Real.log N) by rfl,
      Real.rpow_sub h0, Real.rpow_add h0, Real.rpow_def_of_pos h0 (Real.log r/Real.log N),
      Real.rpow_def_of_pos h0 (Real.log q/Real.log N),
      mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hl.ne',Real.exp_log hr0,Real.exp_log hq0]
  rw [BN15.actual,← hm,Article169.BN15.param hn hu,
    buchstabF_on_zero_three _ (by positivity) hu1]
  change _ ≤ (0.999875706 * 0.310059879) / u
  refine le_trans (add_le_add le_rfl Article169.BP08.eps_le) ?_
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity : 0 < u*11.49),sub_mul,
    ← mul_assoc,div_mul_cancel₀ _ hu0.ne']
  linarith only [BP15.constant_upper,hu1]

private theorem raised (hn : threshold ≤ N) (he : Even N) (hr : z.1 ∈ J12a.band N 0)
    (hq : z.2 ∈ G19.late N) (hc : 0.1953125 ≤ V04.size N z.2)
    (hd : V04.size N z.2 < 0.2945) (hne : z.1 ≠ z.2) (hq0 : 0 ≤ Z13.a z.2) :
    Anchor57.actual N z + gap N z ≤ (12.900735856423 * H N) *
      (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) *
      Z13.a z.1 * Z13.a z.2 + Article169.BM15.discrepancy N {z.1,z.2} := by
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn hq).1
  have hlev : Kernel53.factor true N ordinary (BE07.radius N {z.1,z.2}) ≤
      BN15.actual N z.1 z.2 := by
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have ha : Anchor57.actual N z ≤
      Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N) +
        Article169.BM15.discrepancy N {z.1,z.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have hp := Article169.R64A03.price_pair he pr pq hne (hlev.trans (factor hn hr hq hc hd))
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hr0 := Article169.BN15.local_pos hn hr
  have hu : 0 < 0.499899 - (V04.size N z.1 + V04.size N z.2) := by
    linarith only [(BM19.band_size hr).2,hd]
  unfold gap
  rcases max_choice (0:ℝ) (quoted N z - Anchor57.actual N z) with hx|hx
  · rw [hx,add_zero]
    refine (ha.trans (add_le_add hp le_rfl)).trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hr0) hq0
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hu]
    linarith only [hb,P13.hpos (above hn)]
  rw [hx,show Anchor57.actual N z + (quoted N z - Anchor57.actual N z) = quoted N z by ring]
  refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
  unfold quoted
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hr0) hq0
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hu]
  linarith only [P13.hpos (above hn)]

private theorem envelope (hn : threshold ≤ N) (he : Even N)
    {T S : Finset (ℕ × ℕ)} (sub : T ⊆ S) (w f : ℕ × ℕ → ℝ) {c : ℝ}
    (bounds : ∀ z ∈ S, z.1 ∈ J12a.band N 0 ∧ z.2 ∈ G19.late N ∧
      0.1953125 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.2945 ∧ 0 ≤ Z13.a z.2)
    (distinct : ∀ z ∈ T, z.1 ≠ z.2)
    (hw : ∀ z ∈ S, 0 ≤ w z)
    (major : ∀ z ∈ S, w z * (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) *
      Z13.a z.1 * Z13.a z.2 ≤ f z)
    (estimate : (∑ z ∈ S, f z) ≤ c) :
    (∑ z ∈ T, w z * (Anchor57.actual N z + gap N z)) ≤ (12.900735856423 * H N) * c +
      ∑ z ∈ T, w z * Article169.BM15.discrepancy N {z.1,z.2} := by
  have hp : 0 ≤ 12.900735856423 * H N := mul_nonneg (by norm_num) (P13.hpos (above hn)).le
  have e : (∑ z ∈ T, f z) ≤ c := by
    refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans estimate
    intro z hz _
    obtain ⟨hr,_,_,hd,hq0⟩ := bounds z hz
    refine le_trans ?_ (major z hz)
    refine mul_nonneg (mul_nonneg (mul_nonneg (hw z hz) (div_nonneg (by norm_num) ?_))
      (Article169.BN15.local_pos hn hr)) hq0
    linarith only [(BM19.band_size hr).2,hd]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left e hp) le_rfl)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z hz ↦ ?_
  obtain ⟨hr,hq,hc,hd,hq0⟩ := bounds z (sub hz)
  refine (mul_le_mul_of_nonneg_left (raised hn he hr hq hc hd (distinct z hz) hq0)
    (hw z (sub hz))).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (major z (sub hz)) hp)

section Common
open B76N08 (strip rect strip_sub amount charge localError)

theorem common (hn : threshold ≤ N) (he : Even N) :
    amount N false + amount N true + refund N (strip N) ≤
      (12.900735856423 * H N) * 0.019951698016975 + 409/566 * B76N08.error N := by
  have h : localError N false + localError N true ≤ 409/566 * B76N08.error N := by
    rw [localError,localError,← sum_add_distrib,B76N08.error,mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hm := strip_sub hn hz
    obtain ⟨hl,hu⟩ := Article169.B76N08.range_r (mem_product.mp hm).1
    have hv := (mem_filter.mp hz).2.2
    rw [(Article169.B76N08.payment false hm).1,(Article169.B76N08.payment true hm).1,← add_div,
      div_le_iff₀ (by linarith only [hl])]
    norm_num [Article169.B76N08.num]
    linarith only [hu,hv]
  have e : amount N false + amount N true + refund N (strip N) ≤
      (12.900735856423 * H N) * 0.019951698016975 + (localError N false + localError N true) := by
    have h' := envelope hn he (strip_sub hn) (fun z => charge false N z + charge true N z)
      (term 0 N) (by
        intro z hz
        obtain ⟨hr,hq⟩ := mem_product.mp hz
        obtain ⟨h0,h1,h2⟩ := mem_filter.mp hq
        exact ⟨hr,h0,h1,by linarith only [h2],Article169.B76N08.qpos hn hq⟩)
      (fun _ hz => (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2)
      (fun _ hz => Article169.A77N03.Right.both hz) (by
        intro z hz

        rw [(Article169.B76N08.payment false hz).1,(Article169.B76N08.payment true hz).1,← add_div]
        apply le_of_eq
        simp only [Article169.B76N08.num,term,g,Bool.false_eq_true,↓reduceIte]
        simp only [shift,show (0:Fin 3) ≠ 2 by decide,↓reduceIte]
        push_cast
        ring)
      (commonMesh hn)
    rw [amount,amount,refund,localError,localError,← sum_add_distrib,← sum_add_distrib,
      ← sum_add_distrib]
    refine le_trans (le_of_eq ?_) (h'.trans_eq ?_)
    · refine sum_congr rfl fun z _ => ?_
      norm_num [B76N08.charge]; ring
    · exact congrArg (_ + ·) (sum_congr rfl fun z _ => add_mul _ _ _)
  exact e.trans (add_le_add le_rfl h)

end Common

section Extension
open A77N08 (strip rect strip_sub amount charge localError error jointFee coefficient
  Valid cost rate remaining shared_error split_middle ordered_eq base)
theorem extension (hn : threshold ≤ N) (he : Even N) :
    amount N 0.222 false + amount N 0.222 true + refund N (strip N 0.222) ≤
      (12.900735856423 * H N) * 0.006241525874253 + jointFee 0.222 * error N 0.222 := by
  have ht : Valid 0.222 := by norm_num [Valid]
  have h : localError N 0.222 false + localError N 0.222 true ≤ jointFee 0.222 * error N 0.222 := by
    rw [localError,localError,← sum_add_distrib,A77N08.error,mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hm := strip_sub hn ht hz
    obtain ⟨hl,hu⟩ := Article169.A77N08.range_r (mem_product.mp hm).1
    have hv := (mem_filter.mp hz).2.2
    rw [(Article169.A77N08.payment ht false hm).1,(Article169.A77N08.payment ht true hm).1,← add_div,
      div_le_iff₀ (by linarith only [hl])]
    norm_num [Article169.A77N08.num,jointFee]
    linarith only [hu,hv]

  have e : amount N 0.222 false + amount N 0.222 true + refund N (strip N 0.222) ≤
      (12.900735856423 * H N) * 0.006241525874253 +
        (localError N 0.222 false + localError N 0.222 true) := by
    have h' := envelope hn he (strip_sub hn ht)
      (fun z => charge false N z + charge true N z) (term 1 N) (by
        intro z hz
        obtain ⟨hr,hq⟩ := mem_product.mp hz
        obtain ⟨h0,h1,h2⟩ := mem_filter.mp hq
        exact ⟨hr,h0,by linarith only [h1],by linarith only [h2],Article169.A77N08.qpos hn hq⟩)
      (fun _ hz => (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2)
      (fun _ hz => add_nonneg (Article169.A77N08.payment ht false hz).2.1.le
        (Article169.A77N08.payment ht true hz).2.1.le) (by
        intro z hz
        rw [(Article169.A77N08.payment ht false hz).1,(Article169.A77N08.payment ht true hz).1,← add_div]
        apply le_of_eq
        simp only [Article169.A77N08.num,term,g,Bool.false_eq_true,↓reduceIte]
        simp only [shift,show (1:Fin 3) ≠ 2 by decide,↓reduceIte]
        push_cast
        ring)
      (extensionMesh hn)
    rw [amount,amount,refund,localError,localError,← sum_add_distrib,← sum_add_distrib,
      ← sum_add_distrib]
    refine le_trans (le_of_eq ?_) (h'.trans_eq ?_)
    · refine sum_congr rfl fun z _ => ?_
      norm_num [A77N08.charge]; ring
    · exact congrArg (_ + ·) (sum_congr rfl fun z _ => add_mul _ _ _)
  exact e.trans (add_le_add le_rfl h)

theorem shared_middle (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N + refund N (strip N 0.222) ≤
      remaining N 0.222 + (12.900735856423 * H N) * 0.006241525874253 +
      (1.000000000001 * jointFee 0.222) * totalErr N := by
  have ht : Valid 0.222 := by norm_num [Valid]
  have h0 : 409/566 ≤ jointFee 0.222 := by
    rw [jointFee,le_div_iff₀ (by norm_num)]
    linarith only [ht.1]
  have hp : 0 ≤ B76N08.error N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := mul_le_mul_of_nonneg_left (shared_error hn he ht)
    ((by norm_num : (0:ℝ) ≤ 409/566).trans h0)
  rw [split_middle hn ht,add_assoc (base N 0.222),ordered_eq]
  change remaining N 0.222 + (amount N 0.222 false + amount N 0.222 true) + _ + refund N (strip N 0.222) ≤ _
  linarith only [extension hn he,h,mul_le_mul_of_nonneg_right h0 hp]


end Extension

open private Article169.A76N03.previous Article169.A76N03.raw Article169.A76N03.err from A76N03
open Next75A18 (tailFrom)
open A77N03 (fifth_saving error)
theorem combined (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.1345 + A76N11.missed N true +
      B76N03.missed N + B76N08.missed N + refund N (B76N08.strip N) +
        max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
    B76N08.outside N + 0.45174259702484 * H N +
      0.722614840991 * totalErr N + tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have benefit : max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
      0.370396 * B76N03.bandError N + 0.000000000000001 * H N := by
    refine max_le (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) ?_
    linarith only [A77N03.Left.base_price hn he,hb,P13.hpos (above hn)]
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split]
  linarith only [benefit,A77N03.Seventh.shared hn he,common hn he,hb,P13.hpos (above hn),Article169.A77N03.full_budget hn he,A76N11.full_shared hn he,
    B76N08.split_bill hn,B76N08.split_tail N,Article169.A76N03.previous hn he,
    Article169.A76N03.raw hn he,mul_le_mul_of_nonneg_left (fifth_saving hn) hp]

open Middle76 (charge region)
theorem reduce (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + refund N (B76N08.strip N) +
      max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
       Middle76.charge N + 0.46289480779484 * H N + A77N03.error * totalErr N := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge A77N03.error
  linarith only [h,hx,Next75A01.joint_saved hn he,combined hn he,B76N05.corner hn he]


theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.222 ≤
      Pair77.rest N + 0.54341508443961 * H N + 1.833922262 * totalErr N := by
  have hl := reduce hn he
  have hr := shared_middle hn he
  unfold A77N03.error at hl
  unfold A77N08.jointFee at hr
  unfold Pair77.rest A78N03.credit
  linarith only [hl,hr,P13.hpos (above hn),Band55.total_nonneg N]

open Window78 (credit shortCredit)
open private Article169.A78N16.raw from A78N16
open private Article169.A77N16.shared_nn Article169.A77N16.shared Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tail_nn Article169.A77N04.tailFee from A77N04
theorem earlier (hn : threshold ≤ N) (he : Even N) :
    5.36217388294695264 * H N + 6.04386807470544197 * (H N / Real.log N) -
      30.242405481 * totalErr N - Pair77.cost N + credit N - (OffDiagonal.count N:ℝ) <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := A78N04.book hn
  unfold A78N04.restored at h
  unfold Pair77.cost credit shortCredit A78N16.saved
  linarith only [A78N17.surplus_signed hn he,A78N04.refund_lower hn he,h,Pair77.separate hn,
    A78N13.upper hn he,Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,
    A78N15.lower_error hn he,pair_price hn he,ht,Article169.A77N04.tail_nn N,
    hp,R70A12.marked_le N,Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.10873547426158333 * H N + 6.04386807470544197 * (H N / Real.log N) -
      30.242405481 * totalErr N - Pair77.cost N + credit N + A78N09.credit N - A78N09.net N <
      (D b170 N:ℝ) := by
  linarith only [earlier hn he,A78N09.optimized hn he,P13.hpos (above hn)]

#print axioms pair_price
#print axioms earlier
#print axioms effective

open A77N14 (strip ordered paidError missed supFee lost)
open A78N14 (tail baseOnly baseRest floorFee)

def orderedCredit (N : ℕ) :=
  ∑ z ∈ strip N 0.222 0.2945, residue N z * gap N z

theorem orderedCredit_nonneg (N : ℕ) : 0 ≤ orderedCredit N :=
  sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)

theorem ordered_price (hn : threshold ≤ N) (he : Even N) :
    A77N14.ordered N 0.222 0.2945 + missed N 0.222 0.2945 + orderedCredit N ≤
      0.75554192063813 * H N + paidError N 0.222 0.2945 := by
  have h := envelope hn he
    (Article169.A77N14.sub hn (by norm_num : (0.1953125:ℝ) ≤ 0.222) (le_refl 0.2945))
    (residue N) (term 2 N) (by
      intro z hz
      obtain ⟨hr,hq⟩ := mem_product.mp hz
      obtain ⟨h0,h1,h2⟩ := mem_filter.mp hq
      exact ⟨hr,h0,by linarith only [h1],h2,Article169.A77N14.qpos hn hq⟩)
    (fun _ hz => (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2)
    (fun _ _ => le_max_left _ _) (by
      intro z hz
      rw [(Article169.A77N14.payment (by norm_num) le_rfl hz).1]
      unfold term g
      rw [show shift 2 = 161/750 by decide +kernel]
      push_cast
      exact le_rfl) (orderedMesh hn)
  unfold A77N14.ordered missed orderedCredit paidError
  rw [← sum_add_distrib,← sum_add_distrib]
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add ?_ le_rfl))
  · exact sum_congr rfl fun z _ => by ring
  · linarith only [P13.hpos (above hn)]

open private Article169.A78N05.triangle Article169.A78N05.band Article169.A78N05.cost
  Article169.A78N05.lo Article169.A78N05.mu from A78N05


/- From 0.3995 through 0.485 use the moving two-prime sieve of A78N05
with 342 layers. Both the reciprocal chord and the sieve radius vary.
The only tabulated numbers are cumulative upper bounds, rounded up. -/
section Layers
private def cutoff (i : ℕ) : ℚ := 0.3995 + (i:ℚ)/4000
private def L : ℚ := 0.087032201914
private def M : ℚ := 0.187682163056
private def rad (i : ℕ) := (0.9999 - cutoff (i+1)) / 2
private def coeff (i : ℕ) := 0.0001 + 0.662 / (0.165 * (rad i - 0.000001)^2)
private def val (i : ℕ) (x : ℚ) := (cutoff (i+1)-cutoff i)/((0.178+x)*(cutoff i-x))
private def slope (i : ℕ) := (val i 0.105 - val i L)/(0.105-L)
private def level0 (i : ℕ) := val i L - slope i * L
private def cap (i : ℕ) : ℚ :=
  (((([[0,465807273289,932248392374,1399323849002,1867034136485,2335379749700,2804361185090,3273978940665,3744233516003,4215125412252,4686655132129,5158823179923,5631630061495,6105076284278,6579162357281,7053888791086,7529256097853,8005264791319,8481915386798],
       [8959208401185,9437144352955,9915723762165,10394947150455,10874815041047,11355327958751,11836486429961,12318290982659,12800742146417,13283840452394,13767586433343,14251980623607,14737023559123,15222715777424,15709057817637,16196050220487,16683693528298,17171988284993,17660935036096],
       [18150534328735,18640786711639,19131692735144,19623252951192,20115467913333,20608338176725,21101864298137,21596046835950,22090886350158,22586383402370,23082538555812,23579352375326,24076825427373,24574958280036,25073751503018,25573205667647,26073321346875,26574099115281,27075539549071],
       [27577643226082,28080410725780,28583842629265,29087939519271,29592701980168,30098130597962,30604225960299,31110988656464,31618419277386,32126518415637,32635286665434,33144724622642,33654832884774,34165612050993,34677062722115,35189185500609,35701980990600,36215449797870,36729592529860],
       [37244409795672,37759902206070,38276070373483,38792914912005,39310436437398,39828635567094,40347512920197,40867069117483,41387304781405,41908220536091,42429817007348,42952094822665,43475054611212,43998697003845,44523022633106,45048032133225,45573726140123,46100105291411,46627170226397],
       [47154921586083,47683360013171,48212486152061,48742300648857,49272804151366,49803997309101,50335880773285,50868455196848,51401721234436,51935679542406,52470330778834,53005675603513,53541714677957,54078448665404,54615878230815,55154004040879,55692826764014,56232347070370,56772565631830],
       [57313483122013,57855100216275,58397417591713,58940435927167,59484155903221,60028578202205,60573703508200,61119532507036,61666065886299,62213304335330,62761248545228,63309899208853,63859257020828,64409322677542,64960096877150,65511580319578,66063773706524,66616677741461,67170293129639],
       [67724620578089,68279660795622,68835414492834,69391882382109,69949065177619,70506963595329,71065578352998,71624910170182,72184959768235,72745727870315,73307215201383,73869422488207,74432350459365,74995999845248,75560371378060,76125465791823,76691283822378,77257826207391,77825093686350],
       [78393087000573,78961806893208,79531254109236,80101429395473,80672333500575,81243967175038,81816331171202,82389426243255,82963253147232,83537812641022,84113105484369,84689132438873,85265894267997,85843391737065,86421625613268,87000596665666,87580305665191,88160753384650,88741940598726],
       [89323868083984,89906536618871,90489946983722,91074099960759,91658996334097,92244636889746,92831022415614,93418153701509,94006031539145,94594656722141,95184030046026,95774152308243,96365024308151,96956646847026,97549020728068,98142146756402,98736025739080,99330658485087,99926045805340],
       [100522188512696,101119087421952,101716743349848,102315157115071,102914329538259,103514261442003,104114953650851,104716406991309,105318622291849,105921600382906,106525342096887,107129848268170,107735119733110,108341157330041,108947961899280,109555534283129,110163875325881,110772985873819,111382866775225],
       [111993518880378,112604943041561,113217140113063,113830110951182,114443856414229,115058377362532,115673674658439,116289749166321,116906601752575,117524233285630,118142644635947,118761836676026,119381810280407,120002566325675,120624105690462,121246429255453,121869537903386,122493432519060,123118113989336],
       [123743583203140,124369841051468,124996888427390,125624726226052,126253355344682,126882776682591,127512991141179,128143999623937,128775803036453,129408402286413,130041798283607,130675991939932,131310984169394,131946775888116,132583368014337,133220761468420,133858957172853,134497956052254,135137759033376],
       [135778367045108,136419781018482,137062001886675,137705030585013,138348868050977,138993515224203,139638973046491,140285242461805,140932324416279,141580219858220,142228929738113,142878455008624,143528796624606,144179955543100,144831932723342,145484729126766,146138345717008,146792783459910,147448043323525],
       [148104126278121,148761033296183,149418765352421,150077323423771,150736708489402,151396921530717,152057963531361,152719835477222,153382538356436,154046073159394,154710440878744,155375642509394,156041679048520,156708551495567,157376260852255,158044808122585,158714194312839,159384420431589,160055487489699],
       [160727396500330,161400148478945,162073744443313,162748185413513,163423472411939,164099606463306,164776588594652,165454419835345,166133101217085,166812633773912,167493018542207,168174256560699,168856348870469,169539296514955,170223100539956,170907761993638,171593281926538,172279661391567,172966901444018],
       [173655003141568,174343967544286,175033795714634,175724488717474,176416047620074,177108473492109,177801767405670,178495930435267,179190963657834,179886868152734,180583645001764,181281295289160,181979820101601,182679220528217,183379497660591,184080652592765,184782686421246,185485600245009,186189395165503],
       [186894072286658,187599632714887,188306077559094,189013407930677,189721624943534,190430729714069,191140723361196,191851607006344,192563381773465,193276048789035,193989609182062,194704064084091,195419414629210,196135661954054,196852807197811,197570851502226,198289796011609,199009641872838,199730390235367],
       [200452042251229]] : List (List ℕ)).getD (i/19) []).getD (i%19) 0) : ℚ) / 10^14

private abbrev admissible (u v d C k j B : ℚ) :=
  0.3 ≤ u ∧ u ≤ v ∧ 0.22 ≤ d ∧ v+2*d ≤ 0.9999 ∧ 0.0001 < C ∧
  0.662 ≤ (C-0.0001)*0.165*(d-0.000001)^2 ∧ -20 ≤ k ∧ k ≤ 1 ∧ 0 ≤ j ∧
  v-u ≤ (k*L+j)*(0.178+L)*(u-L) ∧
  v-u ≤ (k*0.105+j)*(0.178+0.105)*(u-0.105) ∧
  0 ≤ j+k*(L+0.105+L+0.178-u) ∧ 0 ≤ j+k*(L+0.105+0.105+0.178-u) ∧
  (v-161/750)*C*(k*(0.105-L)+20/10^12+(j+4/10^12)*M) ≤ B

private theorem allLayers : ∀ i ∈ range 342, admissible (cutoff i) (cutoff (i+1)) (rad i)
    (coeff i) (slope i) (level0 i) (cap (i+1)-cap i) := by decide +kernel

private theorem oneLayer (hn : threshold ≤ N) (he : Even N) {u v d C k j B : ℚ}
    (h : admissible u v d C k j B) : A76N05.layer N u v ≤ (B:ℝ)*H N := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  apply Article169.A78N05.band hn he u v d C k j B
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · have h := (Rat.cast_le (K := ℝ)).mpr h0
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h1
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h2
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h3
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_lt (K := ℝ)).mpr h4
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h5
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h6
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h7
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h8
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h9
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h10
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h11
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h12
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr h13
    norm_num [L,M,Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu] at h ⊢; exact h

private theorem layers (hn : threshold ≤ N) (he : Even N) (n : ℕ) (hn' : n ≤ 342) :
    A76N05.layer N (cutoff n) 0.5525 ≤
      (1.93906812131 + (cap 342:ℝ) - cap n)*H N := by
  have aux (k : ℕ) : ∀ i : ℕ, i + k = 342 →
      A76N05.layer N (cutoff i) 0.5525 ≤
        (1.93906812131 + (cap 342:ℝ) - cap i)*H N := by
    induction k with
    | zero =>
      intro i hi
      have e : i = 342 := by omega
      subst i
      rw [add_sub_cancel_right,show (cutoff 342:ℝ) = 0.485 by norm_num [cutoff]]
      exact A78N05.top485 hn he
    | succ k ih =>
      intro i hi
      have hi' : i < 342 := by omega
      have h := allLayers i (mem_range.mpr hi')
      have ha : (cutoff i:ℝ) ≤ cutoff (i+1) := Rat.cast_le.mpr h.2.1
      have hb : (cutoff (i+1):ℝ) ≤ 0.5525 := by
        have hi'' : (i:ℝ) < 342 := by exact_mod_cast hi'
        norm_num [cutoff]
        linarith only [hi'']
      rw [A76N05.layer_split N ha hb]
      have ht := oneLayer hn he h
      rw [Rat.cast_sub] at ht
      linarith only [ht,ih (i+1) (by omega)]
  exact aux (342-n) n (by omega)

theorem high (hn : threshold ≤ N) (he : Even N) :
    A76N05.layer N 0.3995 0.5525 ≤ 3.94358854382229 * H N := by
  have h := layers hn he 0 (by decide)
  rw [show (cutoff 0:ℝ) = 0.3995 by norm_num [cutoff],
    show cap 342 = 2.00452042251229 by decide +kernel,show cap 0 = 0 by decide +kernel] at h
  norm_num at h ⊢
  linarith only [h]

end Layers

#print axioms high

theorem terminal (hn : threshold ≤ N) (he : Even N) :
    A78N14.tail N 0.2945 + A78N05.corner N ≤ 4.12690851234257 * H N := by
  have h := Article169.A78N05.triangle hn he 0.2945 0.3002 44.52014173444386
    12.81197422055803 0.18331996852028
    (by norm_num [Article169.A78N05.cost,Article169.A78N05.lo,Article169.A78N05.mu])
  have ht : Next75A18.tailFrom N 0.2945 = A78N14.tail N 0.2945 + A78N05.corner N := by
    rw [A78N05.split N (by norm_num : (0.2945:ℝ)+0.105 ≤ 0.55249),A78N05.corner,
      A77N05.high_eq N (by norm_num)]
    unfold A78N14.tail A78N05.low A77N08.region
    simp only [not_lt]
  rw [← ht,A78N05.split N (le_refl (0.2945+0.105:ℝ))]
  change A78N05.bottom N 0.2945 + A76N05.layer N (0.2945+0.105) 0.5525 ≤ _
  rw [show (0.2945+0.105:ℝ) = 0.3995 by norm_num]
  linarith only [h,high hn he]

def extra (N : ℕ) :=
  orderedCredit N + (missed N 0.222 0.2945 - floorFee 0.222 * lost N 0.222 0.2945)

theorem extra_nonneg (hn : threshold ≤ N) : 0 ≤ extra N :=
  add_nonneg (orderedCredit_nonneg N) (sub_nonneg.mpr
    (A78N14.refund hn (by norm_num) le_rfl))

theorem rest_local (hn : threshold ≤ N) (he : Even N) :
    Pair77.rest N + A78N05.corner N + extra N ≤
      baseRest N 0.222 + 4.88245043298070 * H N + paidError N 0.222 0.2945 := by
  have h := A78N14.remaining_eq N (by norm_num : (0.222:ℝ) ≤ 0.2945) le_rfl
  unfold A78N14.unpaid at h
  unfold Pair77.rest baseRest baseOnly extra
  linarith only [ordered_price hn he,terminal hn he,h]

theorem rest_upper (hn : threshold ≤ N) (he : Even N) :
    Pair77.rest N + A78N05.corner N + extra N ≤
      baseRest N 0.222 + 4.88245043298070 * H N + 0.6531213192 * totalErr N := by
  have h := A77N14.paid_le hn (by norm_num : (0.216:ℝ) ≤ 0.222) (le_refl 0.2945)
  have he' := A78N14.total_error hn he (by norm_num : (0.1953125:ℝ) ≤ 0.222) (le_refl 0.2945)
  unfold supFee at h
  linarith only [rest_local hn he,h,he',Band55.total_nonneg N]

#print axioms ordered_price
#print axioms terminal
#print axioms rest_upper

/-- Unspent part of the shared discrepancy bound, after the exact payment
on the ordered strip. The common-strip rebate remains in baseRest. -/
def slack (N : ℕ) :=
  A77N08.jointFee 0.222 * (1.000000000001 * totalErr N - A77N08.error N 0.222) -
  (409/566) * B76N08.error N - paidError N 0.222 0.2945

theorem slack_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ slack N := by
  have h := A78N14.three_errors hn he (by norm_num [A77N08.Valid] : A77N08.Valid 0.222)
    (by norm_num : (0.222:ℝ) ≤ 0.2945) le_rfl
  have hp := A77N14.paid_le hn (by norm_num : (0.216:ℝ) ≤ 0.222) (le_refl 0.2945)
  have h0 : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : 0 ≤ A77N14.error N 0.222 0.2945 := sum_nonneg fun _ _ => abs_nonneg _
  unfold slack A77N08.jointFee
  unfold supFee at hp
  linarith only [h,hp,h0,h1]

theorem pair_exact (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.222 + slack N + paidError N 0.222 0.2945 ≤
      Pair77.rest N + 0.54341508443961 * H N + 1.833922262 * totalErr N := by
  have ht : A77N08.Valid 0.222 := by norm_num [A77N08.Valid]
  have hs := A77N08.split_middle hn ht
  rw [add_assoc (A77N08.base N 0.222),A77N08.ordered_eq] at hs
  change Middle76.charge N = A77N08.remaining N 0.222 +
    (A77N08.amount N 0.222 false + A77N08.amount N 0.222 true) at hs
  have hl := reduce hn he
  have hr := extension hn he
  unfold A77N03.error at hl
  unfold A77N08.jointFee at hr
  unfold Pair77.rest A78N03.credit slack A77N08.jointFee
  linarith only [hl,hr,hs,P13.hpos (above hn),Band55.total_nonneg N]

theorem base_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + A78N03.credit N 0.222 + A78N05.corner N + extra N + slack N ≤
      baseRest N 0.222 + 5.42586551742031 * H N + 1.833922262 * totalErr N := by
  linarith only [pair_exact hn he,rest_local hn he]

theorem earlier_exact (hn : threshold ≤ N) (he : Even N) :
    5.36217388294695264 * H N + 6.04386807470544197 * (H N / Real.log N) -
      30.242405481 * totalErr N - Pair77.cost N + credit N - (OffDiagonal.count N:ℝ) +
      slack N + paidError N 0.222 0.2945 < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := A78N04.book hn
  unfold A78N04.restored at h
  unfold Pair77.cost credit shortCredit A78N16.saved
  linarith only [A78N17.surplus_signed hn he,A78N04.refund_lower hn he,h,Pair77.separate hn,
    A78N13.upper hn he,Article169.A78N16.raw hn he,Article169.A77N16.exact0 hn he,
    A78N15.lower_error hn he,pair_exact hn he,ht,Article169.A77N04.tail_nn N,
    hp,R70A12.marked_le N,Band55.total_nonneg N,div_nonneg hp.le (Real.log_natCast_nonneg N)]

def baseCost (N : ℕ) :=
  baseRest N 0.222 + (500/89) * (Pair77.charge N - Pair77.rebate N)

theorem base_count (hn : threshold ≤ N) (he : Even N) :
    0.47972344996625264 * H N + 6.04386807470544197 * (H N / Real.log N) -
      30.242405481 * totalErr N - baseCost N + credit N - (OffDiagonal.count N:ℝ) +
      A78N05.corner N + extra N + slack N < (D b170 N:ℝ) := by
  have h := earlier_exact hn he
  unfold Pair77.cost at h
  unfold baseCost
  linarith only [h,rest_local hn he]

#print axioms slack_nonneg
#print axioms earlier_exact
#print axioms base_price
#print axioms base_count
