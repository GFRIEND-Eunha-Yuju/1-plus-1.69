import Bridge65
import Finish64
import Route55.L13
import Route56.Corners56

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.R66A02
open Finset Real Sift Book52 Kernel53 GoldbachBelowTwo.Sieve MeasureTheory intervalIntegral Filter
attribute [local irreducible] Mertens52.eps
variable {N : ℕ}

/-!
A lower polynomial for the second Buchstab integral at both levels.
For x ≥ 0 put U = (3+x)G' and V = (2+x)U'.  We choose G by making
1-(1+x)V' vanish to order two at five rational nodes.  Its remaining quadratic
has positive coefficients.  G(0)=U(0)=V(0)=0 then allows three integrations
without any error from a partition or a numerical quadrature.
-/

private def G (x : ℝ) : ℝ :=
  1810372663906101147137786862240398407834308879639875 / 65173418026768737154015707929166821864673261268034796 * x^3
    - 7036908965020304446190774249542855236305535063489743125 / 337772101160066775090212075627561915450646622065135002736 * x^4
    + 54621871104477975727773026134986822770546208945429297125 / 4369926558758363902729618728431582281142740672967684097897 * x^5
    - 564084477998574819597296338688003638181280745866492578125 / 78658678057650550249133137111768481060569332113418313762146 * x^6
    + 1140025240743260666488147685339784042949628927474072265625 / 275305373201776925871965979891189683711992662396964098167511 * x^7
    - 175100717421886368603814666964461562176002096880126953125 / 72608010514754354076122895795478597902063998873924597318904 * x^8
    + 4279247119040503272091463079917360092819216282812500000000 / 3185676461334847285089892053026623482953057950593441707366913 * x^9
    - 8333061512369489009782943724232541893655904062500000000 / 13109779676275091708188856185294746843428222018903052293691 * x^10
    + 33504626237743423196928670023314296496093750000000000 / 158064570448329567544841890432855917366872972825648785419 * x^11
    - 160710380872475954348152893818418920898437500000000 / 4551831221267536953578168499195737880130164660704736339 * x^12

private def U (x : ℝ) : ℝ :=
  1810372663906101147137786862240398407834308879639875 / 7241490891863193017112856436574091318297029029781644 * x^2
    - 639718561384449917256715691595460777166574844332228875 / 3838319331364395171479682677585930857393711614376534122 * x^3
    + 606890703503158507768297099481279444105842259527793666875 / 5826568745011151870306158304575443041523654230623578797196 * x^4
    - 96991707492061646986143736004356508109516567046448697500 / 1456642186252787967576539576143860760380913557655894699299 * x^5
    + 191980254248228615630283782217260134922782727202526562500 / 4369926558758363902729618728431582281142740672967684097897 * x^6
    - 3931778843395370675991152197917703340271274505078125000 / 136087678300433477939676707805827821904099190507644141457 * x^7
    + 412891732128629247627679325784242379825023505126953125 / 24322411273237646953968193293682276147362192984977833569 * x^8
    - 2470532705978782825832721336710998841042066007812500000000 / 353964051259427476121099117002958164772561994510382411929657 * x^9
    + 8371546889008859192164332611485810573249553125000000000 / 13109779676275091708188856185294746843428222018903052293691 * x^10
    + 259086190196014650547155999539157685257812500000000000 / 244281608874691149842028376123504599566985503457820850193 * x^11
    - 642841523489903817392611575273675683593750000000000 / 1517277073755845651192722833065245960043388220234912113 * x^12

private def V (x : ℝ) : ℝ :=
  1810372663906101147137786862240398407834308879639875 / 1810372722965798254278214109143522829574257257445411 * x
    - 7036889805854883020723167681571708486412687960148841125 / 14073837548336115628758836484481746477110275919380625114 * x^2
    + 970923649740241569479646768162253586815078117566689519125 / 2913284372505575935153079152287721520761827115311789398598 * x^3
    - 33002397401587087463012750960207785180847582812426664375 / 132422016932071633416049052376714614580083050695990427209 * x^4
    + 5548283912404043678243459781318784296932315168193387500 / 28561611495152705246598815218507073732959089365801856849 * x^5
    - 5541043470973324511024877553042980428907309378609659375000 / 39329339028825275124566568555884240530284666056709156881073 * x^6
    + 389763756206151573870459802900343570494888542981640625000 / 5618477004117896446366652650840605790040666579529879554439 * x^7
    + 400102034858382295646217084922961743332372046697265625000 / 39329339028825275124566568555884240530284666056709156881073 * x^8
    - 1968239892638251274302861380021850206647092820312500000000 / 39329339028825275124566568555884240530284666056709156881073 * x^9
    + 1168829692344549668002956528712270838380658468750000000000 / 39329339028825275124566568555884240530284666056709156881073 * x^10
    + 366008445391172805613664868073251696429687500000000000 / 244281608874691149842028376123504599566985503457820850193 * x^11
    - 2571366093959615269570446301094702734375000000000000 / 505759024585281883730907611021748653347796073411637371 * x^12

private def slope (x : ℝ) : ℝ :=
  1810372663906101147137786862240398407834308879639875 / 1810372722965798254278214109143522829574257257445411
    - 7036889805854883020723167681571708486412687960148841125 / 7036918774168057814379418242240873238555137959690312557 * x
    + 970923649740241569479646768162253586815078117566689519125 / 971094790835191978384359717429240506920609038437263132866 * x^2
    - 132009589606348349852051003840831140723390331249706657500 / 132422016932071633416049052376714614580083050695990427209 * x^3
    + 27741419562020218391217298906593921484661575840966937500 / 28561611495152705246598815218507073732959089365801856849 * x^4
    - 11082086941946649022049755106085960857814618757219318750000 / 13109779676275091708188856185294746843428222018903052293691 * x^5
    + 389763756206151573870459802900343570494888542981640625000 / 802639572016842349480950378691515112862952368504268507777 * x^6
    + 3200816278867058365169736679383693946658976373578125000000 / 39329339028825275124566568555884240530284666056709156881073 * x^7
    - 1968239892638251274302861380021850206647092820312500000000 / 4369926558758363902729618728431582281142740672967684097897 * x^8
    + 11688296923445496680029565287122708383806584687500000000000 / 39329339028825275124566568555884240530284666056709156881073 * x^9
    + 366008445391172805613664868073251696429687500000000000 / 22207418988608286349275306920318599960635045768892804563 * x^10
    - 10285464375838461078281785204378810937500000000000000 / 168586341528427294576969203673916217782598691137212457 * x^11

private theorem derivG {x : ℝ} (hx : 0 ≤ x) : HasDerivAt G (U x / (3 + x)) x := by
  have h := hasDerivAt_id' x
  unfold G U
  convert ((((((((((h.pow 3).const_mul (1810372663906101147137786862240398407834308879639875 / 65173418026768737154015707929166821864673261268034796)
    ).sub ((h.pow 4).const_mul (7036908965020304446190774249542855236305535063489743125 / 337772101160066775090212075627561915450646622065135002736))
    ).add ((h.pow 5).const_mul (54621871104477975727773026134986822770546208945429297125 / 4369926558758363902729618728431582281142740672967684097897))
    ).sub ((h.pow 6).const_mul (564084477998574819597296338688003638181280745866492578125 / 78658678057650550249133137111768481060569332113418313762146))
    ).add ((h.pow 7).const_mul (1140025240743260666488147685339784042949628927474072265625 / 275305373201776925871965979891189683711992662396964098167511))
    ).sub ((h.pow 8).const_mul (175100717421886368603814666964461562176002096880126953125 / 72608010514754354076122895795478597902063998873924597318904))
    ).add ((h.pow 9).const_mul (4279247119040503272091463079917360092819216282812500000000 / 3185676461334847285089892053026623482953057950593441707366913))
    ).sub ((h.pow 10).const_mul (8333061512369489009782943724232541893655904062500000000 / 13109779676275091708188856185294746843428222018903052293691))
    ).add ((h.pow 11).const_mul (33504626237743423196928670023314296496093750000000000 / 158064570448329567544841890432855917366872972825648785419))
    ).sub ((h.pow 12).const_mul (160710380872475954348152893818418920898437500000000 / 4551831221267536953578168499195737880130164660704736339))
    using 1
  field_simp
  ring

private theorem derivU {x : ℝ} (hx : 0 ≤ x) : HasDerivAt U (V x / (2 + x)) x := by
  have h := hasDerivAt_id' x
  unfold U V
  convert (((((((((((h.pow 2).const_mul (1810372663906101147137786862240398407834308879639875 / 7241490891863193017112856436574091318297029029781644)
    ).sub ((h.pow 3).const_mul (639718561384449917256715691595460777166574844332228875 / 3838319331364395171479682677585930857393711614376534122))
    ).add ((h.pow 4).const_mul (606890703503158507768297099481279444105842259527793666875 / 5826568745011151870306158304575443041523654230623578797196))
    ).sub ((h.pow 5).const_mul (96991707492061646986143736004356508109516567046448697500 / 1456642186252787967576539576143860760380913557655894699299))
    ).add ((h.pow 6).const_mul (191980254248228615630283782217260134922782727202526562500 / 4369926558758363902729618728431582281142740672967684097897))
    ).sub ((h.pow 7).const_mul (3931778843395370675991152197917703340271274505078125000 / 136087678300433477939676707805827821904099190507644141457))
    ).add ((h.pow 8).const_mul (412891732128629247627679325784242379825023505126953125 / 24322411273237646953968193293682276147362192984977833569))
    ).sub ((h.pow 9).const_mul (2470532705978782825832721336710998841042066007812500000000 / 353964051259427476121099117002958164772561994510382411929657))
    ).add ((h.pow 10).const_mul (8371546889008859192164332611485810573249553125000000000 / 13109779676275091708188856185294746843428222018903052293691))
    ).add ((h.pow 11).const_mul (259086190196014650547155999539157685257812500000000000 / 244281608874691149842028376123504599566985503457820850193))
    ).sub ((h.pow 12).const_mul (642841523489903817392611575273675683593750000000000 / 1517277073755845651192722833065245960043388220234912113))
    using 1
  field_simp
  ring

private theorem derivV (x : ℝ) : HasDerivAt V (slope x) x := by
  have h := hasDerivAt_id' x
  unfold V slope
  convert (((((((((((h.const_mul (1810372663906101147137786862240398407834308879639875 / 1810372722965798254278214109143522829574257257445411)
    ).sub ((h.pow 2).const_mul (7036889805854883020723167681571708486412687960148841125 / 14073837548336115628758836484481746477110275919380625114))
    ).add ((h.pow 3).const_mul (970923649740241569479646768162253586815078117566689519125 / 2913284372505575935153079152287721520761827115311789398598))
    ).sub ((h.pow 4).const_mul (33002397401587087463012750960207785180847582812426664375 / 132422016932071633416049052376714614580083050695990427209))
    ).add ((h.pow 5).const_mul (5548283912404043678243459781318784296932315168193387500 / 28561611495152705246598815218507073732959089365801856849))
    ).sub ((h.pow 6).const_mul (5541043470973324511024877553042980428907309378609659375000 / 39329339028825275124566568555884240530284666056709156881073))
    ).add ((h.pow 7).const_mul (389763756206151573870459802900343570494888542981640625000 / 5618477004117896446366652650840605790040666579529879554439))
    ).add ((h.pow 8).const_mul (400102034858382295646217084922961743332372046697265625000 / 39329339028825275124566568555884240530284666056709156881073))
    ).sub ((h.pow 9).const_mul (1968239892638251274302861380021850206647092820312500000000 / 39329339028825275124566568555884240530284666056709156881073))
    ).add ((h.pow 10).const_mul (1168829692344549668002956528712270838380658468750000000000 / 39329339028825275124566568555884240530284666056709156881073))
    ).add ((h.pow 11).const_mul (366008445391172805613664868073251696429687500000000000 / 244281608874691149842028376123504599566985503457820850193))
    ).sub ((h.pow 12).const_mul (2571366093959615269570446301094702734375000000000000 / 505759024585281883730907611021748653347796073411637371))
    using 1
  ring

private theorem slope_le {x : ℝ} (hx : 0 ≤ x) : slope x ≤ (1+x)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by positivity : 0 < 1+x), ← sub_nonneg]
  have hid : 1 - slope x * (1+x) =
    (59336919193612987122740568357104339853601562500000000000 / 232717982419084468192701589088072429173282047672835247817
    + 62146059290516388793040248470677574234335937500000000000 / 244281608874691149842028376123504599566985503457820850193 * x
    + 10285464375838461078281785204378810937500000000000000 / 168586341528427294576969203673916217782598691137212457 * x^2) *
      (x - 1 / 50)^2 * (x - 3 / 20)^2 * (x - 8 / 25)^2 * (x - 27 / 50)^2 * (x - 69 / 100)^2 := by
    unfold slope
    ring
  rw [hid]
  positivity

private theorem first {x : ℝ} (hx : 0 ≤ x) : V x ≤ log (1+x) := by
  let f (t : ℝ) := log (1+t) - V t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f ((1+t)⁻¹ - slope t) t := by
    have h := ((hasDerivAt_id' t).const_add 1).log (show 1 + t ≠ 0 by positivity)
    simpa only [f, one_div] using! h.sub (derivV t)
  have h : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (f' := fun t ↦ (1+t)⁻¹ - slope t)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun _ ht ↦ sub_nonneg.mpr (slope_le (interior_subset ht)))
  have hz : f 0 = 0 := by norm_num [f,V]
  exact sub_nonneg.mp (hz.ge.trans (h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx))

private theorem inner {b : ℝ} (hb : 2 ≤ b) :
    U (b-2) ≤ ∫ t in (2:ℝ)..b, log (t-1) / t := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ V (t-2) / t) volume 2 b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    have hv : Continuous (fun t : ℝ ↦ V (t-2)) := by unfold V; fun_prop
    exact hv.continuousOn.div continuousOn_id (fun t ht ↦ show t ≠ 0 by linarith [ht.1])
  have hj : IntervalIntegrable (fun t : ℝ ↦ log (t-1) / t) volume 2 b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    refine ((continuousOn_id.sub continuousOn_const).log ?_).div continuousOn_id ?_
    · intro t ht
      show t - 1 ≠ 0
      linarith [ht.1]
    · intro t ht
      show t ≠ 0
      linarith [ht.1]
  have hd : ∀ t ∈ Set.uIcc (2:ℝ) b,
      HasDerivAt (fun r ↦ U (r-2)) (V (t-2) / t) t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have h := (derivU (sub_nonneg.mpr ht.1)).comp t ((hasDerivAt_id' t).sub_const 2)
    simpa only [Function.comp_def, mul_one, add_sub_cancel] using h
  have h := integral_mono_on hb hi hj (fun t ht ↦
    div_le_div_of_nonneg_right (by
      rw [show t-1 = 1+(t-2) by ring]
      exact first (sub_nonneg.mpr ht.1)) (by linarith [ht.1]))
  have hz : U (2-2) = 0 := by norm_num [U]
  rw [integral_eq_sub_of_hasDerivAt hd hi, hz, sub_zero] at h
  exact h

private theorem upper_integrand {t : ℝ} (ht : 4 ≤ t) (hu : t ≤ 6) :
    cBuchstab * ((t-1)⁻¹ + U (t-4) / (t-1)) ≤ buchstabF cBuchstab (t-1) := by
  rw [buchstabF_eq_on_3_5 _ (by linarith) (by linarith), div_mul_eq_mul_div]
  have hp : 0 < t-1 := by linarith
  rw [le_div_iff₀ hp, mul_assoc, add_mul, inv_mul_cancel₀ hp.ne', div_mul_cancel₀ _ hp.ne']
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) cBuchstab_pos.le
  rw [show t-4 = t-1-1-2 by ring]
  exact inner (by linarith)

private theorem recursion {b : ℝ} (hb : 4 ≤ b) (hu : b ≤ 6) :
    cBuchstab * (log (b-1) + G (b-4)) ≤ b * buchstabf cBuchstab b := by
  let f := fun t : ℝ ↦ (t-1)⁻¹ + U (t-4) / (t-1)
  let F := fun t : ℝ ↦ log (t-1) + G (t-4)
  have hi : IntervalIntegrable f volume 4 b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    have hn : ∀ t ∈ Set.Icc (4:ℝ) b, t-1 ≠ 0 := fun _ ht ↦ by linarith [ht.1]
    have hg : Continuous (fun t : ℝ ↦ U (t-4)) := by unfold U; fun_prop
    exact ContinuousOn.add ((continuousOn_id.sub continuousOn_const).inv₀ hn)
      (hg.continuousOn.div (continuousOn_id.sub continuousOn_const) hn)
  have hd : ∀ t ∈ Set.uIcc (4:ℝ) b, HasDerivAt F (f t) t := by
    intro t ht
    rw [Set.uIcc_of_le hb] at ht
    have hl := ((hasDerivAt_id' t).sub_const 1).log (show t-1 ≠ 0 by linarith [ht.1])
    have hg := (derivG (sub_nonneg.mpr ht.1)).comp t ((hasDerivAt_id' t).sub_const 4)
    simpa only [f,F,Function.comp_def,mul_one,one_div,show 3+(t-4) = t-1 by ring] using! hl.add hg
  have h := integral_mono_on hb (hi.const_mul cBuchstab)
    (buchstab_intervalIntegrable_shift (buchstabF_continuousOn _) (by norm_num) (by linarith))
    (fun _ ht ↦ upper_integrand ht.1 (ht.2.trans hu))
  rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt hd hi,
    ← buchstabf_integral_eq _ (by norm_num) hb,
    buchstabf_eq_on_2_4 _ (by norm_num : (2:ℝ) ≤ 4) le_rfl] at h
  unfold F at h
  rw [show G (4-4) = 0 by norm_num [G]] at h
  linarith only [h]

/-- Full width divided by the shifted exponent. -/
def sigma : ℝ := 499899 / 105000

theorem buchstab_lower : 0.99671218632 ≤ buchstabf cBuchstab sigma := by
  have hc : 3.562144747 ≤ cBuchstab := by
    have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721564) 13).trans
      (exp_le_exp.mpr BD10.gamma_lower)
    unfold cBuchstab
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hl : 1.3246696856 ≤ log (sigma-1) := by
    have h := sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 26633/236633)
      (by norm_num : (26633:ℝ)/236633 < 1) 6
    rw [show (1+(26633:ℝ)/236633)/(1-26633/236633) = (sigma-1)/3 by norm_num [sigma],
      log_div (by norm_num [sigma]) (by norm_num)] at h
    norm_num [Finset.sum_range_succ] at h
    linarith only [h, log_three_gt_d9]
  have hg : 0.0074743178448 ≤ G (sigma-4) := by norm_num [G,sigma]
  have h := (mul_le_mul hc (add_le_add hl hg) (by norm_num) cBuchstab_pos.le).trans
    (recursion (by norm_num [sigma]) (by norm_num [sigma]))
  unfold sigma at *
  linarith only [h]

#print axioms buchstab_lower

private theorem tiny : 25000 * Mertens52.eps ≤ 1 / 10^16 := by
  rw [S12.preGen_error]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 9995))

theorem factor_lower (hn : threshold ≤ N) :
    0.99671218631 ≤ Kernel53.factor false N shifted (BL13.scale N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [shifted] : 0 < shifted)
  have h : sigma ≤ log (Kernel53.level N shifted (BL13.scale N)) / log (Core53.z N shifted) := by
    rw [le_div_iff₀ (log_pos hz)]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp (0.499899:ℝ)) (le_max_right _ _))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [sigma,shifted]) (log_pos hN).le
  have hs : 0 < sigma := by norm_num [sigma]
  have hm := buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le h)) h
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  linarith only [buchstab_lower, hm, tiny]

theorem ratio (hn : threshold ≤ N) (he : Even N) :
    0.8288781134734 * Q11.density (small N ordinary) ≤ Q11.density (small N shifted) := by
  have hc := S17.density_compare hn (a := ordinary) (c := shifted)
    (by norm_num [ordinary]) (by norm_num [ordinary,shifted])
  have hs := (positive_density he shifted).le
  have hl := mul_le_mul_of_nonneg_right tiny hs
  unfold shifted ordinary at *
  linarith only [hc,hs,hl]

theorem density (hn : threshold ≤ N) (he : Even N) :
    10.6944663531 * CN N / log N ≤ Q11.density (small N shifted) := by
  have hp := div_nonneg (show 0 ≤ CN N by linarith only [Sector.cn N])
    (show 0 ≤ log N by linarith only [K15.huge hn])
  have h := BE03.density hn he
  rw [mul_div_assoc] at h ⊢
  linarith only [h,ratio hn he,hp]

private theorem mass (hn : threshold ≤ N) :
    0.999999999999 * (N:ℝ) / log N ≤ T09.X N := by
  have hL := K15.huge hn
  have hN : 1 < N := above hn
  have hbig : 10^16 ≤ (N:ℝ) := by
    linarith only [hL,log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ))]
  have hx (n : ℕ) : ∑ i ∈ range n, T09.kernel i = T04.mass n := by
    induction n with
    | zero => simp [T04.mass]
    | succ n ih =>
      rw [sum_range_succ, ih, T04.mass, T04.mass, sum_Icc_succ_top (Nat.succ_pos n)]
      simp [T09.kernel, T04.f, one_div]
  rw [T09.X,hx]
  refine le_trans ?_ (Ux01.mass_prefix hN (Nat.sub_le N 2))
  rw [Nat.cast_sub (by omega : 2 ≤ N),Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by linarith only [hbig]) (by linarith only [hL])

/-- Retain the unrounded mass, Euler product and sieve function for this particular N. -/
def massAt (N : ℕ) (D : ℝ) : ℝ :=
  T09.X N * (Q11.density (small N shifted) * Kernel53.factor false N shifted D)

/-- Signed AP correction.  The q=1 beta term compensates the presieve density. -/
def errorAt (N : ℕ) (D : ℝ) : ℝ :=
  T04.beta false N shifted D * Ux17.E N 1 +
    ∑ q ∈ (modulus (small N shifted)).divisors,
      Kernel53.coeff false N shifted D q * Ux17.E N q

theorem test_at (N : ℕ) (D : ℝ) :
    test false N 1 shifted D (realAP N) = massAt N D + errorAt N D := by
  have h := Ux17.test_eq (N := N) (d := 1) (c := shifted)
    (fun _ _ ↦ Nat.coprime_one_left _) false D
  simp only [Ux17.center,T04.center,Ideal53.price,Nat.totient_one,Nat.cast_one,
    div_one,Nat.lcm_one_left] at h
  unfold massAt errorAt
  simp only [Ux17.E] at h ⊢
  linarith only [h]

/-- A pointwise certificate requiring no uniformity hypothesis. -/
theorem actual_at (D : ℝ) (hn : threshold ≤ N) (he : Even N) :
    massAt N D + errorAt N D ≤ sift N shifted := by
  rw [← test_at]
  exact Test53.root hn he (by norm_num [shifted]) _

abbrev mainTerm (N : ℕ) := massAt N (BL13.scale N)
abbrev signed (N : ℕ) := errorAt N (BL13.scale N)

theorem actual (hn : threshold ≤ N) (he : Even N) :
    mainTerm N + signed N ≤ sift N shifted := actual_at _ hn he

theorem abs_signed (hn : threshold ≤ N) (he : Even N) :
    |signed N| ≤ 1.000000000001 * Charge55.totalErr N := by
  have hm : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 < N from above hn).le
  have hs : (1:ℕ) * Kernel53.level N shifted (BL13.scale N) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rw [Nat.cast_one,one_mul]
    exact max_le (rpow_le_rpow_of_exponent_le hm (by norm_num [shifted])) le_rfl
  have h := T04.test_bound hn he (by norm_num [shifted] : 0 < shifted)
    (d:=1) (by decide) (Nat.coprime_one_left _) (fun _ _ ↦ Nat.coprime_one_left _)
    (D:=BL13.scale N) (Ux17.width_le hn hs) false (realAP N) (T09.X N)
  rw [test_at, Ideal53.price,Nat.totient_one,Nat.cast_one,div_one] at h
  change |mainTerm N + signed N - mainTerm N -
    T04.beta false N shifted (BL13.scale N) * Ux17.E N 1| ≤ Charge55.totalErr N at h
  rw [add_sub_cancel_left] at h
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact Real.one_le_rpow hm (by norm_num)
  have hj : |Ux17.E N 1| ≤ Charge55.totalErr N :=
    single_le_sum (f:=fun q ↦ |Ux17.E N q|) (fun _ _ ↦ abs_nonneg _) hi
  have hb : |T04.beta false N shifted (BL13.scale N)| ≤ 1 / 10^12 := by
    refine (Ux04.beta_small hn he (by norm_num [ordinary,shifted]) _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 13 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hk
  rw [show (1.000000000001:ℝ) = 1 + 1/10^12 by norm_num,add_mul,one_mul]
  have ht := abs_sub_le (signed N) (T04.beta false N shifted (BL13.scale N) * Ux17.E N 1) 0
  rw [sub_zero,sub_zero] at ht
  exact ht.trans (add_le_add h hk)

theorem main_lower (hn : threshold ≤ N) (he : Even N) :
    10.6593049402 * H N ≤ mainTerm N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := mul_le_mul (density hn he) (factor_lower hn) (by norm_num)
    (positive_density he shifted).le
  have hu := mul_le_mul (mass hn) h (by positivity) (BL01.mass_nonneg N)
  refine le_trans ?_ hu
  rw [show 0.999999999999 * (N:ℝ) / log N * (10.6944663531 * CN N / log N * 0.99671218631) =
    (0.999999999999 * 10.6944663531 * 0.99671218631) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

theorem main_relative (hn : threshold ≤ N) (he : Even N) :
    0.82615291666 * BE11.base N ≤ mainTerm N := by
  have h := mul_le_mul (ratio hn he) (factor_lower hn) (by norm_num)
    (positive_density he shifted).le
  have hm := mul_le_mul_of_nonneg_left h (BL01.mass_nonneg N)
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold BE11.base mainTerm massAt
  linarith only [hm,hp]

#print axioms actual
#print axioms abs_signed
#print axioms main_lower

/-! The near-half level below is only invoked at infinity. Its error is
the actual unweighted sum over a larger set of reduced moduli. -/
open F20 Chebyshev
open private Article169.T09.removed Article169.T09.delta_pos Article169.T09.delta_mass
  from Route54.T09
attribute [local irreducible] Mertens52.start

def cap (N : ℕ) := ⌊(N:ℝ)^(0.49999999999:ℝ)⌋₊
def reduced (N : ℕ) := (Icc 1 (cap N)).filter fun q ↦ q.Coprime N
def wide (N : ℕ) := (N:ℝ)^(0.49999999998:ℝ)
def discrepancy (N : ℕ) := ∑ q ∈ reduced N, |Ux17.E N q|

private theorem fits (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, cap N ≤ ⌊Real.sqrt N / log N ^ B⌋₊ := by
  have h := (isLittleO_log_rpow_rpow_atTop B (show (0:ℝ) < 0.00000000001 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h, eventually_ge_atTop (2:ℕ)]
    with N hg hN
  have hp : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hN)
  have hpos := log_pos hp
  have hN' := zero_lt_one.trans hp
  simp only [Real.norm_eq_abs, one_mul, abs_of_pos (rpow_pos_of_pos hpos _),
    abs_of_pos (rpow_pos_of_pos hN' _)] at hg
  refine Nat.floor_mono ((le_div_iff₀ (rpow_pos_of_pos hpos _)).mpr ?_)
  refine (mul_le_mul_of_nonneg_left hg (rpow_pos_of_pos hN' (0.49999999999:ℝ)).le).trans_eq ?_
  rw [← Real.rpow_add hN', Real.sqrt_eq_rpow]
  norm_num

private theorem powers_cost : ∀ᶠ N : ℕ in atTop,
    ((reduced N).card:ℝ) * (psi N - theta N + log N) ≤ H N / 10^150 := by
  filter_upwards [fits 14, eventually_ge_atTop threshold] with N hq hn
  have hN : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  have hs : 1 ≤ √(N:ℝ) := le_sqrt_of_sq_le (by simpa using hN.le)
  have hu : psi N - theta N + log N ≤ 3 * √(N:ℝ) * log N := by
    linarith only [psi_sub_theta_le hN.le, mul_le_mul_of_nonneg_right hs hl.le]
  have hc : ((reduced N).card:ℝ) ≤ √(N:ℝ) / (log N)^14 := by
    have hx : (reduced N).card ≤ cap N := by
      simpa using (card_le_card (show reduced N ⊆ Icc 1 (cap N) from filter_subset _ _))
    rw [show (log N)^14 = (log N)^(14:ℝ) by norm_cast]
    exact (Nat.cast_le.mpr (hx.trans hq)).trans (Nat.floor_le (by positivity))
  refine (mul_le_mul hc hu (add_nonneg (sub_nonneg.mpr (theta_le_psi _)) hl.le)
    (by positivity)).trans (le_trans ?_ (Sector.tiny_bound hn))
  have hw : 3 * (1 + log N)^12 ≤ (log N)^13 := by
    have hv := K15.huge hn
    have h1 : 1 + log N ≤ 2 * log N := by linarith only [hv]
    have h2 := pow_le_pow_left₀ (by positivity) h1 12
    rw [mul_pow] at h2
    linarith only [h2,pow_nonneg hl.le 12,mul_le_mul_of_nonneg_right hv (pow_nonneg hl.le 12)]
  unfold Sector.tiny
  rw [show √(N:ℝ) / log N ^ 14 * (3 * √(N:ℝ) * log N) = 3 * (N:ℝ) / (log N)^13 by
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg N)]]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

private theorem prefix_bound : ∀ᶠ N : ℕ in atTop, ∀ n ≤ N-2,
    ∑ q ∈ reduced N, |T09.E N n q| ≤ 2 * (H N / 10^150) := by
  obtain ⟨B,_,K,h⟩ := LeanLab.PNTPort.BVMax.bombieriVinogradovMax 136 (by norm_num)
  filter_upwards [fits B, Distribution51.absorb K, powers_cost, eventually_ge_atTop threshold]
    with N hq hk hp hn n hy
  let a := fun q : ℕ ↦ if q.Coprime N then N else 1
  have ha : ∀ q, (a q).Coprime q := by
    intro q
    unfold a
    split
    · exact Nat.Coprime.symm (by assumption)
    exact Nat.coprime_one_left _
  have hy' : (n:ℝ) ≤ N := Nat.cast_le.mpr (hy.trans (Nat.sub_le _ _))
  have hs : reduced N ⊆ Icc 1 (cap N) := filter_subset _ _
  have hl := log_pos (by exact_mod_cast (show 1 < N from above hn) : (1:ℝ) < N)
  have hlim : 1 ≤ 1 + log N := by linarith
  have hψ : ∑ q ∈ reduced N, |psiAP n q N - (n:ℝ) / q.totient| ≤ H N / 10^150 := by
    refine le_trans ?_ (Sector.tiny_bound hn)
    refine le_trans ?_ (div_le_div_of_nonneg_left (Nat.cast_nonneg N)
      (by positivity) (pow_le_pow_right₀ hlim (by decide : 12 ≤ 135)))
    refine le_trans ?_ ((h N (by exact_mod_cast (show 2 ≤ N from above hn)) a ha
      (fun _ ↦ n) (fun _ ↦ ⟨Nat.cast_nonneg _,hy'⟩)).trans hk)
    let g := fun q : ℕ ↦ |psiAP n q (a q) - (n:ℝ) / q.totient|
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := g)
      (hs.trans (Icc_subset_Icc le_rfl hq)) fun _ _ _ ↦ abs_nonneg _)
    exact le_of_eq (sum_congr rfl fun q hq' ↦ by
      simp only [g,a,ite_eq_left (mem_filter.mp hq').2])
  rw [two_mul]
  refine le_trans ?_ (add_le_add hψ hp)
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  rw [T09.E,abs_sub_comm]
  refine (abs_sub_le _ (psiAP n q N) _).trans (add_le_add (abs_sub_comm _ _).le ?_)
  exact (abs_sub_le _ (thetaAP n q N) _).trans
    (add_le_add (powers_le hy' _ _) (Article169.T09.removed (above hn) hy q))

theorem discrepancy_small : ∀ᶠ N : ℕ in atTop, discrepancy N ≤ 4 * (H N / 10^150) := by
  filter_upwards [prefix_bound, eventually_ge_atTop threshold] with N hb hn
  have hp := P13.hpos (above hn)
  have hh := mul_le_mul_of_nonneg_right (Article169.T09.delta_mass N)
    (show 0 ≤ 2 * (H N / 10^150) by positivity)
  refine le_trans ?_ (hh.trans_eq (by ring))
  rw [sum_mul,discrepancy]
  simp only [Ux17.E,T04.err,T09.abel]
  refine le_trans (sum_le_sum (s := reduced N) fun _ _ ↦ abs_sum_le_sum_abs _ _) ?_
  simp only [abs_mul, abs_of_nonneg (Article169.T09.delta_pos _ _)]
  rw [sum_comm]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← sum_mul,mul_comm (T09.delta N i)]
  exact mul_le_mul_of_nonneg_right (hb _ (mem_range.mp hi)) (Article169.T09.delta_pos _ _)

#print axioms discrepancy_small

private theorem support : ∀ᶠ N : ℕ in atTop,
    T04.width N shifted (wide N) ≤ (N:ℝ)^(0.49999999999:ℝ) := by
  let K : ℕ := ∏ p ∈ Ico 1 Mertens52.start, p
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^(0.00000000001:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00000000001)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (K:ℝ)), eventually_ge_atTop (1:ℕ)]
    with N hK hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hP : (∏ p ∈ (small N shifted).filter (fun p => p < Mertens52.start), p) ≤ K := by
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact mem_Ico.mpr ⟨(Sift.is_prime N shifted p (mem_filter.mp hp).1).one_le, (mem_filter.mp hp).2⟩
    · intro p hp _
      exact (mem_Ico.mp hp).1
  rw [T04.width, ← Nat.cast_prod, Kernel53.level, max_eq_right
    (show Core53.z N shifted ≤ wide N from
      rpow_le_rpow_of_exponent_le hN (by norm_num [shifted]))]
  unfold wide
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hP).trans hK) (by positivity :
    0 ≤ (N:ℝ)^(0.49999999998:ℝ))).trans_eq ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le hN)]
  norm_num

theorem wide_error (hn : threshold ≤ N) (he : Even N) {D : ℝ}
    (hD : T04.width N shifted D ≤ (N:ℝ)^(0.49999999999:ℝ)) :
    |errorAt N D| ≤ 3 * discrepancy N := by
  let P := small N shifted
  let w := Kernel53.coeff false N shifted D
  let s := (modulus P).divisors.filter fun q ↦ w q ≠ 0
  have hc : 0 < shifted := by norm_num [shifted]
  have hsub : s ⊆ reduced N := by
    intro q hq
    obtain ⟨hq',hw⟩ := mem_filter.mp hq
    have hlt := (T04.weights hn he hc false hq' hw).2
    have hcop : (modulus P).Coprime N :=
      (Sift.coprime (N := N) (c := shifted) (mem_powerset.mpr (Subset.refl P))).symm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq',
      Nat.le_floor (hlt.le.trans hD)⟩, Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq').1 hcop⟩
  have ht : |∑ q ∈ (modulus P).divisors, w q * Ux17.E N q| ≤ discrepancy N := by
    have drop : (∑ q ∈ s, w q * Ux17.E N q) =
        ∑ q ∈ (modulus P).divisors, w q * Ux17.E N q :=
      sum_subset (filter_subset _ _) fun q hq h ↦ by
        rw [not_ne_iff.mp (fun ne ↦ h (mem_filter.mpr ⟨hq,ne⟩)), zero_mul]
    rw [← drop]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (sum_le_sum_of_subset_of_nonneg (f := fun q ↦ |Ux17.E N q|) hsub
        (fun _ _ _ ↦ abs_nonneg _)))
    refine sum_le_sum fun q hq ↦ ?_
    obtain ⟨hq',hw⟩ := mem_filter.mp hq
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (T04.weights hn he hc false hq' hw).1
  have hi : 1 ∈ reduced N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (show 1 < N from above hn).le) (by norm_num)
  have hj : |Ux17.E N 1| ≤ discrepancy N :=
    single_le_sum (f:=fun q ↦ |Ux17.E N q|) (fun _ _ ↦ abs_nonneg _) hi
  have hb : |T04.beta false N shifted D| ≤ 2 :=
    (Ux04.beta_small hn he (by norm_num [ordinary,shifted]) D).trans
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  unfold errorAt
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul hb hj (abs_nonneg _) (by norm_num)) ht).trans_eq (by ring)

def sigmaWide : ℝ := 8333333333 / 1750000000

theorem buchstab_wide : 0.99672032319 ≤ buchstabf cBuchstab sigmaWide := by
  have hc : 3.562144747 ≤ cBuchstab := by
    have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721564) 13).trans
      (exp_le_exp.mpr BD10.gamma_lower)
    unfold cBuchstab
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hl : 1.32492541448 ≤ log (sigmaWide-1) := by
    have h := sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1333333333/11833333333)
      (by norm_num : (1333333333:ℝ)/11833333333 < 1) 6
    rw [show (1+(1333333333:ℝ)/11833333333)/(1-1333333333/11833333333) = (sigmaWide-1)/3 by norm_num [sigmaWide],
      log_div (by norm_num [sigmaWide]) (by norm_num)] at h
    norm_num [Finset.sum_range_succ] at h
    linarith only [h, log_three_gt_d9]
  have hg : 0.007498613802 ≤ G (sigmaWide-4) := by norm_num [G,sigmaWide]
  have h := (mul_le_mul hc (add_le_add hl hg) (by norm_num) cBuchstab_pos.le).trans
    (recursion (by norm_num [sigmaWide]) (by norm_num [sigmaWide]))
  unfold sigmaWide at *
  linarith only [h]

theorem factor_wide (hn : threshold ≤ N) :
    0.99672032318 ≤ Kernel53.factor false N shifted (wide N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [shifted] : 0 < shifted)
  have h : sigmaWide ≤ log (Kernel53.level N shifted (wide N)) / log (Core53.z N shifted) := by
    rw [le_div_iff₀ (log_pos hz)]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp (0.49999999998:ℝ)) (le_max_right _ _))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [sigmaWide,shifted]) (log_pos hN).le
  have hs : 0 < sigmaWide := by norm_num [sigmaWide]
  have hm := buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le h)) h
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false]
  linarith only [buchstab_wide, hm, tiny]

theorem wide_lower (hn : threshold ≤ N) (he : Even N) :
    10.6593919596 * H N ≤ massAt N (wide N) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have h := mul_le_mul (density hn he) (factor_wide hn) (by norm_num)
    (positive_density he shifted).le
  have hu := mul_le_mul (mass hn) h (by positivity) (BL01.mass_nonneg N)
  refine le_trans ?_ hu
  rw [show 0.999999999999 * (N:ℝ) / log N * (10.6944663531 * CN N / log N * 0.99672032318) =
    (0.999999999999 * 10.6944663531 * 0.99672032318) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

theorem wide_relative (hn : threshold ≤ N) (he : Even N) :
    0.82615966113 * BE11.base N ≤ massAt N (wide N) := by
  have h := mul_le_mul (ratio hn he) (factor_wide hn) (by norm_num)
    (positive_density he shifted).le
  have hm := mul_le_mul_of_nonneg_left h (BL01.mass_nonneg N)
  have hp := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold BE11.base massAt
  linarith only [hm,hp]

#print axioms wide_lower
#print axioms wide_error

/-! Use the better *signed* test, independently at each target. -/
def betterTest (N : ℕ) : ℝ :=
  max (mainTerm N + signed N) (massAt N (wide N) + errorAt N (wide N))

/-- Round only after comparing the signed sums. Even a negative test gives zero. -/
def lower (N : ℕ) : ℝ := ⌈betterTest N⌉₊

theorem better_le (N : ℕ) : betterTest N ≤ lower N := Nat.le_ceil _

/-- The integral count is taken on the actual pool, with divisors of N excluded. -/
theorem zero_hits (N : ℕ) :
    sift N shifted = (((V20.survivors N).filter fun p ↦ T13.hits N p = 0).card:ℝ) := by
  rw [BL13.shifted_eq, sum_boole]

theorem lower_le (hn : threshold ≤ N) (he : Even N) : lower N ≤ sift N shifted := by
  have h : betterTest N ≤ sift N shifted := max_le (actual hn he) (actual_at _ hn he)
  rw [zero_hits] at h ⊢
  exact Nat.cast_le.mpr (Nat.ceil_le.mpr h)

theorem finite_bound (hn : threshold ≤ N) (he : Even N) :
    10.6593049402 * H N - 1.000000000001 * Charge55.totalErr N ≤ lower N := by
  refine le_trans ?_ ((le_max_left _ _).trans (better_le N))
  linarith only [main_lower hn he,(abs_le.mp (abs_signed hn he)).1]

theorem finite_uniform (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    10.65930494 * H N < lower N := by
  linarith only [finite_bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- In particular the larger slice does not need Prefix54.Uniform as a hypothesis. -/
theorem eventual_lower : ∀ᶠ N : ℕ in atTop, Even N →
    10.6593919595 * H N < lower N ∧
    0.82615966113 * BE11.base N - 12 * (H N / 10^150) ≤ lower N := by
  filter_upwards [support, discrepancy_small, eventually_ge_atTop threshold] with N hs hd hn he
  have h := (abs_le.mp (wide_error hn he hs)).1
  have hl : massAt N (wide N) + errorAt N (wide N) ≤ lower N := (le_max_right _ _).trans (better_le N)
  constructor
  · linarith only [hl,h,hd,wide_lower hn he,P13.hpos (above hn)]
  · linarith only [hl,h,hd,wide_relative hn he]

/-- Increment in the units of the combined sum, measured from BE04.shifted. -/
def saved (N : ℕ) := 5.3207547 * (lower N - 10.638507 * H N)

theorem saved_le (hn : threshold ≤ N) (he : Even N) :
    5.3207547 * (10.638507 * H N) + saved N ≤ 5.3207547 * sift N shifted := by
  unfold saved
  linarith only [lower_le hn he]

theorem finite_saved (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.110660737005318 * H N < saved N := by
  unfold saved
  linarith only [finite_uniform hn he hb]

/-- The shifted part of the R64/R65 debit, evaluated at an arbitrary lower bound. -/
def shiftDebit (N : ℕ) (x : ℝ) := 5.3207547 * ((Budget.nextPrice - Budget.toll) * H N - x)

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    10.6593919595 * H N < sift N shifted ∧
    0.11112374641893465 * H N < saved N ∧
    shiftDebit N (sift N shifted) ≤ shiftDebit N (lower N) ∧
    shiftDebit N (lower N) < 0.171737679739 * H N := by
  filter_upwards [eventual_lower,eventually_ge_atTop threshold] with N h hn he
  have hl := (h he).1
  have hs := lower_le hn he
  unfold saved shiftDebit Budget.nextPrice Budget.toll Budget.den
  refine ⟨hl.trans_le hs,?_,?_,?_⟩ <;> linarith only [hl,hs,P13.hpos (above hn)]

/-- Integrated56 supplies the unchanged ordinary price and corrected singles.
Only the shifted contribution is replaced in the Switch56/Corners56 ledger. -/
theorem integrated (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    48.91130681 * H N + saved N < sumAP N (small N ordinary) (Joint.combined N) := by
  refine lt_of_lt_of_le ?_ (Switch56.ledger hn)
  linarith only [Integrated56.root hn he hb,saved_le hn he,Integrated56.corrected hn he,
    Corners56.pair_bound hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual_integrated : ∀ᶠ N : ℕ in atTop, Even N →
    220.22057035832926965 * H N <
      12.6792453 * sift N ordinary + 5.3207547 * sift N shifted ∧
    49.02243055641893465 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [eventual,Prefix54.eventual,eventually_ge_atTop threshold] with N h hb hn he
  constructor
  · linarith only [Integrated56.root hn he hb,(h he).1]
  · linarith only [integrated hn he hb,(h he).2.1]

/-- Repeated hits are the signed correction to charging band zero once per factor. -/
theorem difference : ∀ᶠ N : ℕ in atTop, Even N →
    sift N ordinary - sift N shifted < 2.268883147271 * H N ∧
    0.138491072119 * H N <
      ∑ p ∈ V20.survivors N, (((V20.low N (N-p)).count 0:ℝ) -
        (if 0 ∈ V20.low N (N-p) then (1:ℝ) else 0)) := by
  filter_upwards [eventual_lower,Prefix54.eventual,eventually_ge_atTop threshold]
    with N h hb hn he
  have hu : BE11.base N ≤ 12.902353 * H N := Integrated56.product hn he
  have hd : sift N ordinary - sift N shifted < 2.268883147271 * H N := by
    linarith only [BE11.ordinary_upper hn he, (h he).2, lower_le hn he,hu,
      Band55.small_error hn hb,P13.hpos (above hn)]
  refine ⟨hd,?_⟩
  rw [BE11.correction hn]
  linarith only [hd,BN10.band0_lower hn he hb]

/-- In Pool64 the shifted count occurs via the third-order refund. The alternating
moments must be subtracted before taking the positive part, to avoid a double credit. -/
def additional (N : ℕ) :=
  max 0 (lower N - ((R64A01.moment N 0 : ℝ) - R64A01.moment N 1 +
    R64A01.moment N 2 - R64A01.moment N 3))

theorem refund_le (hn : threshold ≤ N) (he : Even N) : additional N ≤ Third58.refund N := by
  refine max_le (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) ?_
  linarith only [lower_le hn he,R64A01.shift_identity hn]

theorem pool (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.147104524651 * H N + 5.3207547 * additional N < Budget64.S N := by
  unfold Budget64.S
  linarith only [Pool64.full hn he hb,refund_le hn he]

open Tables R64A15 Angle Pricing

/-- All remaining R65 charges after removing just the shifted debit.
The row-deletion refund is kept separate. -/
def rest (N : ℕ) (six : Bool) : ℝ :=
  12.6792453 * ((Budget.mainPrice - Budget.toll) * H N - sift N ordinary) -
  (Book52.total (marginAt N) (marked.filter (keep six)) +
    Book52.total (carry N) (dropped six)) / 10^7 +
  (Top.total N - (P+A)*H N) + 18 * ((OffDiagonal.count N:ℝ) - badCost * H N) -
  J07a.credit N - V17.saving N

theorem debit_eq (N : ℕ) (six : Bool) :
    Credit65.debit N six = rest N six + shiftDebit N (sift N shifted) := by
  unfold Credit65.debit Rows64.deficit rest shiftDebit
  ring

theorem balance (hn : threshold ≤ N) (he : Even N) (six : Bool) :
    (3439258:ℝ)/10^12 * H N +
      (Credit65.cap six * H N + Ledger65.refund N six - rest N six -
       shiftDebit N (lower N)) / 18 < (D b170 N:ℝ) := by
  have h := Ledger65.balance hn six
  rw [debit_eq] at h
  unfold shiftDebit at *
  linarith only [h,lower_le hn he]

/-- Sufficient remaining payment, not an assertion that the other rows supply it. -/
theorem remaining : ∀ᶠ N : ℕ in atTop, Even N →
    rest N false + 0.16523848619173 * H N ≤ Ledger65.refund N false →
      (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  filter_upwards [eventual,eventually_ge_atTop threshold] with N h hn he hr
  have hc := mul_le_mul_of_nonneg_right Credit65.caps.1 (P13.hpos (above hn)).le
  linarith only [hr,hc,(h he).2.2.2,balance hn he false]

/-- The usable unconditional conclusion. This does not assume a bound for the other
R65 terms. The surcharge of 0.16523848619173 is only needed in `remaining`. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    10.6593919595 * H N < lower N ∧ lower N ≤ sift N shifted ∧
    0.11112374641893465 * H N < saved N ∧
    shiftDebit N (sift N shifted) < 0.171737679739 * H N ∧
    sift N ordinary - sift N shifted < 2.268883147271 * H N ∧
    49.02243055641893465 * H N < Budget64.S N := by
  filter_upwards [eventual_lower, eventual, difference, eventual_integrated,
    eventually_ge_atTop threshold] with N hl he hd hi hn h
  exact ⟨(hl h).1,lower_le hn h,(he h).2.1,
    (he h).2.2.1.trans_lt (he h).2.2.2,(hd h).1,(hi h).2⟩

#print axioms zero_hits
#print axioms lower_le
#print axioms finite_bound
#print axioms finite_saved
#print axioms eventual_lower
#print axioms eventual
#print axioms integrated
#print axioms eventual_integrated
#print axioms difference
#print axioms pool
#print axioms balance
#print axioms remaining
#print axioms main
end Article169.R66A02
