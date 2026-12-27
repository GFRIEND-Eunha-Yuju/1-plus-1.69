import Coupled69

/-! Lower quadrature for unweighted first-band incidences. The 64 windows
are those of R66A08. Each endpoint uses the delayed integral minorant of
R64A03 and a positive truncated series for log ((s-1)/3). -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.R70A14
open Finset Filter Real Sift GoldbachBelowTwo.Sieve Base59 Charge55 Finish67
open private Article169.R66A08.edge Article169.R66A08.width Article169.R66A08.tile
  Article169.R66A08.gap Article169.R66A08.gap_bounds Article169.R66A08.spanQ
  Article169.R66A08.tile_band Article169.R66A08.endpoints Article169.R66A08.tile_lower
  Article169.R66A08.first Article169.R66A08.moments_bound Article169.R66A08.limit from R66A08
open private Article169.BP10.arg Article169.BP10.lower from Route59.P10
open private Article169.R64A03.correction Article169.R64A03.logThree from R64A03
open private Article169.BQ15.low from Route60.Q15
open private Article169.BN15.local_pos from Route58.N15
open private Article169.BE11.band_error from Route56.E11
open private Article169.Recovery67.active_extra from Recovery67
attribute [local irreducible] Mertens52.eps
variable {N i : ℕ}

/-- Keep the cubic term in sinh (log ((x+1)/x)). Its contribution pays
for a telescoping second-order correction to the harmonic estimate. -/
private theorem log_step (x : ℝ) (hx : 0 < x) :
    log (x+1) - log x + (1/(x+1))^2/12 - (1/(x+2))^2/12 ≤
      1/x/2 + 1/(x+1)/2 := by
  let y := log ((x+1)/x)
  have hy : 0 ≤ y := log_nonneg ((one_le_div hx).mpr (by linarith))
  have ht : 1/(x+1) ≤ y := by
    have hh := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
    rw [log_div hx.ne' (by positivity)] at hh
    unfold y
    rw [log_div (by positivity) hx.ne']
    linarith only [hh,show 1/(x+1) + x/(x+1) = 1 by field_simp; ring]
  have hs : y + y^3/6 ≤ sinh y := by
    have hh := (hasSum_sinh y).summable.sum_le_tsum (range 2)
      (fun k _ => by positivity)
    rw [(hasSum_sinh y).tsum_eq] at hh
    norm_num [sum_range_succ,Nat.factorial] at hh
    exact hh
  have hd : (1/(x+1))^2/12 - (1/(x+2))^2/12 ≤ (1/(x+1))^3/6 := by
    field_simp
    nlinarith
  have hh := pow_le_pow_left₀ (by positivity) ht 3
  have he : sinh y = 1/x/2 + 1/(x+1)/2 := by
    rw [show y = log ((x+1)/x) by rfl,sinh_log (by positivity)]
    field_simp
    ring
  rw [he] at hs
  rw [← log_div (by positivity) hx.ne']
  change y + _ - _ ≤ _
  linarith only [hs,hd,hh]

theorem gamma_correction (m : ℕ) :
    eulerMascheroniSeq m + 1/((m:ℝ)+1)/2 + (1/((m:ℝ)+2))^2/12 ≤
      eulerMascheroniConstant := by
  let f (j : ℕ) := eulerMascheroniSeq j + 1/((j:ℝ)+1)/2 + (1/((j:ℝ)+2))^2/12
  have hm : Monotone f := by
    refine monotone_nat_of_le_succ fun j => ?_
    have h := log_step (j+1) (by positivity)
    unfold f eulerMascheroniSeq
    rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
    simp only [one_div, show (j:ℝ)+1+1 = (j:ℝ)+2 by ring] at h ⊢
    linarith only [h]
  have h₁ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₂ : Tendsto (fun j : ℕ => (1:ℝ)/(j+2)) atTop (nhds 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
      h₁.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto f atTop (nhds eulerMascheroniConstant) := by
    simpa only [zero_div,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] using
      (tendsto_eulerMascheroniSeq.add (h₁.div_const 2)).add ((h₂.pow 2).div_const 12)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_atTop.2 ⟨m,fun _ hj => hm hj⟩)

theorem gamma_lower : 0.577215664882 ≤ eulerMascheroniConstant := by
  have hh : (82015904905677168 / 10^16 : ℚ) ≤ harmonic 2047 := by decide +kernel
  have hh' := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hh'
  have hl : log 2 ≤ 0.693147180559946 := by
    rw [log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 18)
    norm_num [sum_range_succ,Nat.factorial]
  have h := gamma_correction 2047
  rw [eulerMascheroniSeq,show (↑(2047:ℕ) : ℝ) + 1 = 2^11 by norm_num,log_pow,
    Nat.cast_ofNat] at h
  norm_num at h
  linarith only [h,hh',hl]

theorem buchstab_constant : 3.56214483591081 ≤ cBuchstab := by
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.577215664882) 18).trans
    (exp_le_exp.mpr gamma_lower)
  unfold cBuchstab
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  norm_num [sum_range_succ,Nat.factorial]

private def ordinate (i : ℕ) : ℚ :=
  (([
    99656429379556,99653569686801,99650687405921,99647782366361,99644854396296,
    99641903322621,99638928970940,99635931165560,99632909729475,99629864484361,
    99626795250562,99623701847082,99620584091576,99617441800335,99614274788278,
    99611082868943,99607865854471,99604623555603,99601355781662,99598062340544,
    99594743038709,99591397681167,99588026071470,99584628011695,99581203302439,
    99577751742803,99574273130381,99570767261250,99567233929956,99563672929504,
    99560084051342,99556467085355,99552821819847,99549148041530,99545445535513,
    99541714085291,99537953472725,99534163478037,99530343879793,99526494454890,
    99522614978546,99518705224282,99514764963910,99510793967523,99506792003475,
    99502758838376,99498694237066,99494597962614,99490469776294,99486309437575,
    99482116704107,99477891331704,99473633074332,99469341684091,99465016911205,
    99460658504002,99456266208901,99451839770397,99447378931044,99442883431441,
    99438353010217,99433787404012,99429186347464,99424549573191,99419876811776
  ] : List ℕ).getD i 0 : ℚ) / 10^14

private def delayed (x : ℚ) : ℚ :=
      (927344958933655812533089865856521334941187341103752735878518593528158360995701340628048587920551931728975549468905249864575/33384418547406420512975615830241186787000266133741127304811266109969632116691695300748126306619416224436793851238260437605408) * x^3 +
      (-3436631168725690786408539261948256247185200976701233438100713398508792208497953090601497646890968999033930870769276344587875/164958303410714077828820689984721158241648373837309099623773314896320535164829553250755447632707703697217099029647875103462016) * x^4 +
      (552093989693793813650796209046345795584110945342908086968871278909760965346526300355787413736306640059581431425583925276649125/44167585738218694338666739743409090119201352094939511424265305063489823290383112882889771103657487664929878265188218558951954784) * x^5 +
      (-5704801716967656810054483264323632282423898838005589826023603478557669037096587727467147082353034694804970059223278456750115625/795016543287936498096001315381363622145624337708911205636775491142816819226896031892015879865834777968737808773387934061135186112) * x^6 +
      (51737552361779046905630627116456770120123865406541259387044612867648614066377149909678729672926458562225876693045395072468750/12422133488874007782750020552833806596025380276701737588074617049106512800420250498312748122903668405761528262084186469705237283) * x^7 +
      (-2976494570501235409879808641367605993712242025862542308841924762284568288014219424947180843806972341008854992844014287965078125/1192524814931904747144001973072045433218436506563366808455163236714225228840344047838023819798752166953106713160081901091702779168) * x^8 +
      (443022041033928137953783608007182807835054578942409065645612370249118499073428426993458489306014176453640068054924789287890625/287483660742512751543643332794153809793730229260811641324012565993607867666868654389523599415770611676195368351091172584606919978) * x^9 +
      (-1270236437643797225712259831687311194353223209637952763723290350106460593502548174312938612227693241515424152356176509241328125/1341590416798392840537002219706051112370741069883787659512058641303503382445387053817776797273596187822245052305092138728165626564) * x^10 +
      (1974680627730376242936022336089870076590559724334987326169405929947077738873600476709902686228847820838508405854794670625000000/3689373646195580311476756104191640559019537942180416063658161263584634301724814397998886192502389516511173893839003381502455473051) * x^11 +
      (-82693322378669322902393774656086232798161028049179211470912655879648382227526507469440981969332030433071528750554078320312500/335397604199598210134250554926512778092685267470946914878014660325875845611346763454444199318399046955561263076273034682041406641) * x^12 +
      (30872030211970783799605774794159285291266082402613494890412589120099789908797159206897651424180151401303940671424531250000000/396378986781343339249568837640424192291355316102028172128562780385125999358864356809797690103562510038390583635595404624230753303) * x^13 +
      (-28540508778953268691255437419455268403670426872982533070616827942175429388089269597742712908906146534380086903400390625000000/2347783229397187470939753884485589446648796872296628404146102622281130919279427344181109395228793328688928841533911242774289846487) * x^14

private theorem delayed_cast (x : ℚ) :
    (delayed x : ℝ) = Article169.R64A03.correction x := by
  unfold delayed Article169.R64A03.correction
  push_cast
  rfl

private def series (z : ℚ) : ℚ :=
  1.09861228866810 + 2 * (z + z^3/3 + z^5/5 + z^7/7 + z^9/9 +
    z^11/11 + z^13/13 + z^15/15)

private def argQ (i : ℕ) : ℚ := (0.499899 - Article169.R66A08.edge i)*11.49
private def approx (s : ℚ) := series ((s-4)/(s+2)) + delayed (s-4)

private theorem endpoints_cert : ∀ j ∈ range 65,
    let s := argQ j
    4 ≤ s ∧ s ≤ 5 ∧ 0 ≤ approx s ∧
    s * (ordinate j + 1/10^15) ≤ 3.56214483591081 * approx s := by
  decide +kernel

private def panel (i : ℕ) : ℚ :=
  ordinate i * (Article169.R66A08.width i - 4/10^12) -
    (ordinate i - ordinate (i+1))/Article169.R66A08.spanQ i * Article169.R66A08.limit i

private theorem coeffs : ∀ j ∈ range 64, 0 ≤ ordinate j ∧ ordinate (j+1) ≤ ordinate j ∧
    0 < Article169.R66A08.spanQ j := by
  decide +kernel

private theorem numeric : 0.18684061607285451 ≤ ∑ j ∈ range 64, panel j := by
  decide +kernel

/-- The odd series is evaluated after division by three to keep z small. -/
private theorem log_minor {v : ℝ} (hv : 4 ≤ v) :
    let z := (v-4)/(v+2)
    1.09861228866810 + 2 * (z + z^3/3 + z^5/5 + z^7/7 + z^9/9 +
      z^11/11 + z^13/13 + z^15/15) ≤ log (v-1) := by
  intro z
  have hp : 0 < v+2 := by linarith only [hv]
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hv) hp.le
  have hu : z < 1 := (div_lt_one hp).mpr (by linarith)
  have hs := sum_range_le_log_div hz hu 8
  have hq : (1+z)/(1-z) = (v-1)/3 := by
    rw [div_eq_iff (sub_pos.mpr hu).ne']
    unfold z
    field_simp
    ring
  rw [hq,log_div (by linarith only [hv]) (by norm_num)] at hs
  norm_num [sum_range_succ] at hs
  linarith only [hs,Article169.R64A03.logThree]

private theorem knot (hi : i ≤ 64) :
    (ordinate i : ℝ) ≤ Article169.BP10.lower (Article169.R66A08.edge i) := by
  obtain ⟨hl,hu,hp,hs⟩ := endpoints_cert i (mem_range.mpr (by omega))
  have hl' : 4 ≤ (argQ i : ℝ) := by exact_mod_cast hl
  have hu' : (argQ i : ℝ) ≤ 5 := by exact_mod_cast hu
  have hp' := (Rat.cast_le (K := ℝ)).mpr hp
  have hs' := (Rat.cast_le (K := ℝ)).mpr hs
  push_cast at hp' hs'
  have h : (approx (argQ i) : ℝ) ≤
      log ((argQ i : ℝ)-1) + Article169.R64A03.correction ((argQ i : ℝ)-4) := by
    unfold approx series
    rw [Rat.cast_add,delayed_cast]
    push_cast
    exact add_le_add (log_minor hl') le_rfl
  have harg : Article169.BP10.arg (Article169.R66A08.edge i) = (argQ i : ℝ) := by
    unfold Article169.BP10.arg argQ
    push_cast
    rfl
  have he : 25000 * Mertens52.eps ≤ 1 / 10^15 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 9995))
  have hb := (hs'.trans (mul_le_mul buchstab_constant h hp' cBuchstab_pos.le)).trans
    (R64A03.refined hl' hu')
  rw [Article169.BP10.lower,harg]
  linarith only [le_of_mul_le_mul_left hb (show 0 < (argQ i : ℝ) by linarith only [hl']),he]

/-- Interpolate s f(s) before dividing by s. The cross term has the
correct sign because the tabulated lower ordinates are nonincreasing. -/
private theorem chord {l u x L U : ℝ} (hu : u ≤ 0.105) (hlu : l < u)
    (hx₁ : l ≤ x) (hx₂ : x ≤ u) (hLU : U ≤ L)
    (hlo : L ≤ Article169.BP10.lower l) (hhi : U ≤ Article169.BP10.lower u) :
    L - (L-U)/(u-l)*(x-l) ≤ Article169.BP10.lower x := by
  have ha : 2 ≤ Article169.BP10.arg u := by unfold Article169.BP10.arg; linarith only [hu]
  have hb : Article169.BP10.arg u ≤ Article169.BP10.arg x := by
    unfold Article169.BP10.arg; linarith only [hx₂]
  have hc : Article169.BP10.arg x ≤ Article169.BP10.arg l := by
    unfold Article169.BP10.arg; linarith only [hx₁]
  have hpos : 0 < Article169.BP10.arg x := by linarith only [ha,hb]
  have h₃ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos ha hb).1
    (sub_nonneg.mpr hx₁)
  have h₄ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos (ha.trans hb) hc).2
    (sub_nonneg.mpr hx₂)
  have h₅ := mul_le_mul_of_nonneg_left hlo
    (mul_nonneg (sub_nonneg.mpr hx₂) (hpos.le.trans hc))
  have h₆ := mul_le_mul_of_nonneg_left hhi
    (mul_nonneg (sub_nonneg.mpr hx₁) (by linarith only [ha] : 0 ≤ Article169.BP10.arg u))
  have h₇ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hx₂)) (sub_nonneg.mpr hLU)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlu)
  rw [show (u-l)*(L-(L-U)/(u-l)*(x-l)) = (u-x)*L + (x-l)*U by
    have hh := sub_pos.mpr hlu
    field_simp
    ring]
  apply le_of_mul_le_mul_left _ hpos
  unfold Article169.BP10.lower at h₅ h₆ ⊢
  unfold Article169.BP10.arg at h₃ h₄ h₅ h₆ ⊢
  linarith only [h₃,h₄,h₅,h₆,h₇]

private theorem window (hn : threshold ≤ N) (hi : i < 64) :
    (panel i : ℝ) ≤ ∑ r ∈ Article169.R66A08.tile N i, Article169.BQ15.low N r := by
  obtain ⟨ha,hb,hd⟩ := coeffs i (mem_range.mpr hi)
  have ha' : 0 ≤ (ordinate i : ℝ) := by exact_mod_cast ha
  have hb' : (ordinate (i+1):ℝ) ≤ ordinate i := by exact_mod_cast hb
  have hd' : 0 < (Article169.R66A08.spanQ i:ℝ) := by exact_mod_cast hd
  have hu : (Article169.R66A08.edge (i+1):ℝ) ≤ 0.105 :=
    (Article169.R66A08.endpoints hi).2.2.2.2.trans
      (by norm_num [Range52.edge,Tables.edges,List.getD])
  have h₀ := Article169.R66A08.tile_lower hn hi
  have h₁ := (Article169.R66A08.moments_bound hn hi).2.2.2
  unfold panel
  push_cast
  refine (sub_le_sub (mul_le_mul_of_nonneg_left h₀ ha')
    (mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr hb') hd'.le))).trans ?_
  unfold Article169.R66A08.first
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  have hr' := Article169.R66A08.tile_band hn hi hr
  obtain ⟨hl,hx⟩ := Article169.R66A08.gap_bounds hn hi hr
  rw [Article169.R66A08.spanQ,Rat.cast_sub] at hd' hx ⊢
  unfold Article169.R66A08.gap at hl hx ⊢
  rw [← mul_assoc,Article169.BQ15.low,Z13.a,← sub_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (BP10.full_factor hn hr'))
    (Article169.BN15.local_pos hn hr')
  exact chord hu (sub_pos.mp hd') (sub_nonneg.mp hl) ((sub_le_sub_iff_right _).mp hx)
    hb' (knot hi.le) (knot (Nat.succ_le_of_lt hi))

/-- Telescope the actual filtered prime sets, including any empty windows. -/
private theorem partition (hn : threshold ≤ N) (f : ℕ → ℝ) :
    ∑ r ∈ J12a.band N 0, f r =
      ∑ j ∈ range 64, ∑ r ∈ Article169.R66A08.tile N j, f r := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have mono : Monotone (fun x : ℝ => primes (Cut.z N x)) := by
    intro x y h p hp
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hp).1).trans_le
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))),(mem_filter.mp hp).2⟩
  let F (j : ℕ) := ∑ p ∈ primes (Cut.z N (Article169.R66A08.edge j)),
    if ¬ p ∣ N then f p else 0
  have eq (j : ℕ) (hj : j ∈ range 64) :
      ∑ p ∈ Article169.R66A08.tile N j, f p = F (j+1) - F j := by
    rw [Article169.R66A08.tile,sum_filter,
      sum_sdiff_eq_sub (mono (Article169.R66A08.endpoints (mem_range.mp hj)).2.1)]
  rw [sum_congr rfl eq,sum_range_sub,BD11.band_eq hn (by decide : 0 < 16),sum_filter,
    show Range52.edge 0 = (Article169.R66A08.edge 0:ℝ) by
      norm_num [Range52.edge,Tables.edges,Article169.R66A08.edge,List.getD],
    show Range52.edge (0+1) = (Article169.R66A08.edge 64:ℝ) by
      norm_num [Range52.edge,Tables.edges,Article169.R66A08.edge,List.getD],
    sum_sdiff_eq_sub (mono (show (Article169.R66A08.edge 0:ℝ) ≤ Article169.R66A08.edge 64 by
      norm_num [Article169.R66A08.edge]))]

private theorem lowerSum (hn : threshold ≤ N) :
    0.18684061607285451 ≤ ∑ r ∈ J12a.band N 0, Article169.BQ15.low N r := by
  have h := (Rat.cast_le (K := ℝ)).mpr numeric
  rw [Rat.cast_ofScientific,Rat.cast_sum] at h
  rw [partition hn]
  exact h.trans (sum_le_sum fun _ hi => window hn (mem_range.mp hi))

/-- Price the whole first band with one discrepancy estimate, as in R66A11. -/
theorem anchors (hn : threshold ≤ N) (he : Even N) :
    BE11.base N * 0.18684061607285451 - 3 * Charge55.totalErr N ≤ J12a.bandCount N 0 := by
  let err (r : ℕ) := |Kernel53.test false N r ordinary (BL18.radius N r) (Kernel53.realAP N) -
    Ideal53.price false N r ordinary (BL18.radius N r) (T09.X N)|
  have hs : J12a.band N 0 ⊆ G19.late N := filter_subset _ _
  have herr := (sum_le_sum_of_subset_of_nonneg (f := err) hs
    (fun _ _ _ => abs_nonneg _)).trans (Article169.BE11.band_error hn he _ (BD19.admissible hn))
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (lowerSum hn) hp) herr).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r hr => ?_
  have pr := (Prime55.facts hn (hs hr)).1
  have h : BE11.base N * Article169.BQ15.low N r = Ideal53.price false N r ordinary (BL18.radius N r) (T09.X N) := by
    rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,BE11.base,Article169.BQ15.low,Z13.a]
    ring
  rw [h,Prime55.count_eq]
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    r (BL18.radius N r)).1
  unfold err
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _

/-- Keep the common density until after taking the difference. -/
theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04681713531285451 * BE11.base N - 195 * Charge55.totalErr N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,anchors hn he,R66A11.pair_bound hn he,BN09.exceptional_card hn]

/-- Use the full lower mass after debiting the pairs, retaining the
logarithmic contribution from R66A01. -/
theorem normalized_lower (hn : threshold ≤ N) (he : Even N) :
    0.6040505476177096 * H N + 0.604050547611669 * (H N / log N) -
      195 * totalErr N + 198 * (H N / 10^150) <
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hb : 12.9023389317 * (H N + 0.99999999999 * (H N / log N)) ≤ BE11.base N :=
    R66A01.base_lower hn he
  have hp := P13.hpos (above hn)
  linarith only [clean_lower hn he,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.6040505476177096 * H N + 0.604050547611669 * (H N / log N) + 0.6 * Base58.triples N - 195 * totalErr N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,normalized_lower hn he,R66A11.accounting N]

theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.6040505476177096 * H N + 0.604050547611669 * (H N / log N) + 0.6 * Base58.triples N - 195 * totalErr N - charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [charge,spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]


theorem short_lower (hn : threshold ≤ N) (he : Even N) :
    0.6082910996825656 * H N + 0.604050547611669 * (H N / log N) - 196.8 * totalErr N - charge N <
      ((Band59.short N).card:ℝ) := by
  linarith only [short_raw hn he,Dual69.triples hn he,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.608291099682565 * H N + 0.604050547611669 * (H N / log N) + (∑ p ∈ Base57.clean N, Recovery67.extra N p) <
      ((BQ19.positive N).card:ℝ) ∧
    0.608291099682565 * H N + 0.604050547611669 * (H N / log N) < ((BQ19.positive N).card:ℝ) ∧
    0.608291099682565 * H N + 0.604050547611669 * (H N / log N) - charge N < ((Band59.short N).card:ℝ) ∧
    ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have h : 0.608291099682565 * H N + 0.604050547611669 * (H N / log N) + (∑ p ∈ Base57.clean N, Recovery67.extra N p) <
      ((BQ19.positive N).card:ℝ) := by
    linarith only [positive hn he,Dual69.triples hn he,Band55.small_error hn hb,P13.hpos (above hn)]
  refine ⟨h,lt_of_le_of_lt (le_add_of_nonneg_right
    (sum_nonneg fun _ hp ↦ Recovery67.nonnegative hn hp)) h,?_,
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))⟩
  linarith only [short_lower hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- Combine the two lower estimates before applying either bound on triples. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.6 * (63.890928803551 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N) + 16.4389292 * (0.6040505476177096 * H N + 0.604050547611669 * (H N / log N) - charge N) -
      3444.7519956 * totalErr N <
    0.6 * Budget64.S N + 16.4389292 * ((Band59.short N).card:ℝ) := by
  unfold Budget64.S
  linarith only [short_raw hn he,Coupled69.sieve hn he]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (48.26440778592338 * H N + 9.92994418540945 * (H N / log N) - Coupled69.cost N) / 27.2389292 <
      (D b170 N:ℝ) := by
  have h := Ledger65.balance hn false
  rw [Ledger65.invariant] at h
  have hl : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  unfold Coupled69.cost Peak66.pending
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by norm_num : (0:ℝ) < 27.2389292)]
  linarith only [h,hl,joint hn he,mul_lt_mul_of_pos_right margin.2 (P13.hpos (above hn)),
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

open private Article169.R66A11.nonpositive from R66A11

/-- Positivity restricted to the actual normalized weight, before using
the extra credit for multiple hits. -/
theorem positive_weight (hn : threshold ≤ N) (he : Even N) :
    0.6040505476177096 * H N + 0.604050547611669 * (H N / log N) - 195 * totalErr N <
      ∑ p ∈ BQ19.positive N, BM19.boosted N p / R66A11.cap N p := by
  have hs : BQ19.positive N ⊆ Base57.clean N := fun _ hp =>
    (mem_filter.mp (mem_filter.mp hp).1).1
  have h : (∑ p ∈ Base57.clean N \ BQ19.positive N, R66A11.net N p) ≤ 0 :=
    sum_nonpos fun _ hp => Article169.R66A11.nonpositive hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  rw [sum_sdiff_eq_sub hs] at h
  rw [← sum_congr (s₁ := BQ19.positive N) rfl (fun p hp => (R66A11.normalized hn hp).1)]
  linarith only [h,normalized_lower hn he,P13.hpos (above hn)]

/-- The new sufficient bound is stated on the original charge with its
distribution error, with no uniformity required at the given input. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.6082876604245656 * H N + 0.604050547611669 * (H N / log N) < charge N + 196.8 * totalErr N ∧
    48.26440778592338 * H N + 9.92994418540945 * (H N / log N) < Coupled69.cost N := by
  have hl : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  constructor
  · linarith only [short_lower hn he,hl,h]
  · exact lt_of_not_ge fun hc => h.not_gt (lt_of_le_of_lt
      (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hc) (by norm_num))) (balance hn he))

#print axioms gamma_correction
#print axioms buchstab_constant
#print axioms anchors
#print axioms normalized_lower
#print axioms clean_lower
#print axioms positive_weight
#print axioms positive
#print axioms short_lower
#print axioms eventual
#print axioms joint
#print axioms balance
#print axioms obstruction
end Article169.R70A14
