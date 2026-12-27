import Coupled69

/-! A separate upper sieve for ordered first-band pairs.  Use the 64 intervals
of R66A08 on each axis but evaluate the upper Buchstab function.  The two
coordinates enter only through their sum, so 129 nodes suffice.  The delayed
integral uses the R66A03 mesh and one final certified midpoint panel. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.R70A13
open Finset Filter Real Sift Anchor57 BM19 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BE15.J Article169.BE15.panel from Route56.E15
open private Article169.R66A03.point Article169.R66A03.area Article169.R66A03.integral_cap from R66A03
open private Article169.R66A08.edge Article169.R66A08.spanQ Article169.R66A08.width
  Article169.R66A08.limit Article169.R66A08.loWt Article169.R66A08.hiWt
  Article169.R66A08.node Article169.R66A08.quad Article169.R66A08.quadQ
  Article169.R66A08.cast_quad Article169.R66A08.weights Article169.R66A08.moments_bound
  Article169.R66A08.zero Article169.R66A08.first Article169.R66A08.gap
  Article169.R66A08.tile Article169.R66A08.tile_band Article169.R66A08.covers
  Article169.R66A08.gap_bounds from R66A08
open private Article169.BN15.local_pos from Route58.N15
open private Article169.BQ15.F Article169.BQ15.atSize from Route60.Q15
attribute [local irreducible] Mertens52.eps
variable {N i j k p : ℕ} {x : ℝ}

private def idx (k : ℕ) : ℕ :=
  (([
    150,149,148,148,147,147,146,145,
    145,144,143,143,142,141,141,140,
    139,139,138,137,137,136,136,135,
    134,134,133,132,132,131,130,130,
    129,128,128,127,126,125,125,124,
    124,123,122,122,121,120,120,119,
    118,118,117,116,116,115,114,114,
    113,113,112,111,111,110,109,109,
    108,107,107,106,105,105,104,104,
    103,102,102,101,100,99,99,98,
    97,97,96,96,95,94,94,92,
    92,91,90,90,89,89,88,87,
    87,86,85,85,84,83,83,82,
    81,81,80,79,79,78,78,77,
    76,76,75,74,74,73,72,72,
    71,70,70,69,68,68,67,67,
    66
  ] : List ℕ).getD k 0)
private def height (k : ℕ) : ℚ :=
  (([
    5557200729,5533578882,5509901104,5500600420,5476844334,5467512840,5443677927,5419786069,
    5410401153,5386429562,5362400369,5352961417,5328851571,5304683456,5295189842,5270940137,
    5246631484,5237082571,5212691375,5188240540,5178635680,5154101332,5144463610,5119845176,
    5095165986,5085471268,5060706995,5035881242,5026128851,5001217000,4976242933,4966432178,
    4941370979,4916246817,4906376994,4887751037,4862491626,4837168250,4827220030,4801807063,
    4791823585,4766320391,4740751988,4730707339,4705047601,4679321850,4669215276,4643397059,
    4617512013,4607342744,4581364080,4555317752,4545085006,4518943889,4492734256,4482437237,
    4456131621,4445796823,4419394518,4392922320,4382521955,4355951837,4329310934,4318844166,
    4292104088,4265292315,4254758290,4227846065,4200861217,4190259064,4163172460,4152530253,
    4125341121,4098077863,4087366118,4059998989,4036725508,4009219248,3998411844,3970799848,
    3943111400,3932232274,3904436683,3893515379,3865611812,3837630167,3826635617,3790530440,
    3779483955,3751259927,3722956014,3711834588,3683418707,3672253198,3643724459,3615114099,
    3603872020,3575147248,3547418118,3536099634,3507179244,3478174972,3466777798,3437655937,
    3408449019,3396972054,3367645895,3338233480,3326675598,3297142254,3285536755,3255881483,
    3226138006,3214449761,3184582612,3154625990,3142853811,3112771734,3082598892,3070741564,
    3040441445,3010049237,2998105521,2967584174,2936969387,2924938015,2894192187,2882109206,
    2851231212
  ] : List ℕ).getD k 0 : ℚ) / 10^10
private def vertex (k : ℕ) : ℚ :=
  (([
    1038454190550,1038727816963,1039003263428,1039280540602,1039559661094,1039840637129,1040123479547,1040408201470,
    1040694815024,1040983331611,1041273764534,1041566125886,1041860427712,1042156683467,1042454905179,1042755105614,
    1043057298354,1043361495321,1043667710089,1043975956337,1044286245844,1044598593079,1044913011532,1045229513564,
    1045548113868,1045868825920,1046191662753,1046516639252,1046843768841,1047173065315,1047504543717,1047838217386,
    1048174100964,1048512209627,1048852556580,1049195158123,1049540027311,1049887180444,1050236631173,1050588395427,
    1050942488850,1051298925203,1051657721200,1052018892339,1052382453091,1052748420419,1053116809800,1053487636515,
    1053860917740,1054236668891,1054614906159,1054995646902,1055378906424,1055764701939,1056153050947,1056543968592,
    1056937473224,1057333582177,1057732311195,1058133679071,1058537703099,1058944399877,1059353788460,1059765886106,
    1060180710372,1060598280545,1061018613790,1061441728750,1061867644899,1062296379257,1062727951677,1063162381660,
    1063599686380,1064039886676,1064483001884,1064929050073,1065378052831,1065830028759,1066284997410,1066742979227,
    1067203995414,1067668064468,1068135208168,1068605447698,1069078801873,1069555293415,1070034943371,1070517772683,
    1071003801806,1071493053114,1071985549344,1072481310238,1072980359496,1073482719714,1073988411299,1074497458669,
    1075009884357,1075525709878,1076044960145,1076567657661,1077093824751,1077623486758,1078156666676,1078693387826,
    1079233675884,1079777553753,1080325046205,1080876179194,1081430975466,1081989461406,1082551663070,1083117603351,
    1083687310046,1084260808998,1084838124308,1085419284235,1086004314645,1086593241006,1087186091993,1087782893420,
    1088383672301,1088988457669,1089597275209,1090210153668,1090827122379,1091448206815,1092073437652,1092702844040,
    1093336452412
  ] : List ℕ).getD k 0 : ℚ) / 10^12

private def arg (k : ℕ) : ℚ :=
  (0.499899 - (Article169.R66A08.edge 0 + Article169.R66A08.edge k))*11.49
private def left (k : ℕ) := Article169.R66A03.point (idx k)
private def mid (k : ℕ) := (left k + (arg k - 1))/2
private def area (k : ℕ) :=
  Article169.R66A03.area (idx k) + (arg k - 1 - left k)*(height k/mid k)
private def poly (y : ℚ) := ∑ n ∈ range 10, y^n / (n.factorial:ℚ)

private theorem nodes_valid : ∀ k ∈ range 129,
    3 ≤ arg k ∧ arg k ≤ 5 ∧ idx k ≤ 354 ∧ 0 ≤ area k ∧
    2 ≤ left k ∧ left k ≤ arg k - 1 ∧ 0 ≤ height k ∧
    height k * (mid k - 1) ≤ mid k ∧ mid k - 1 ≤ poly (height k) ∧
    3.5621452 / arg k * (1 + area k) + 1/10^10 ≤ vertex k := by
  decide +kernel

private def boxCost := Article169.R66A08.quadQ fun i ↦
  Article169.R66A08.quadQ fun j ↦ vertex (i+j)

private theorem numeric : boxCost ≤ 0.037348165405510 := by decide +kernel

private theorem node_upper (hk : k ≤ 128) :
    buchstabF cBuchstab (arg k) + 1/10^10 ≤ (vertex k:ℝ) := by
  obtain ⟨ha,hb,hj,hn,hl,hr,hy,hv,hu,hg⟩ := nodes_valid k (mem_range.mpr (by omega))
  have hp : (0:ℝ) < arg k := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℚ) < 3) ha
  have hn' : (0:ℝ) ≤ area k := by exact_mod_cast hn
  have hJ : Article169.BE15.J ((arg k:ℝ)-1) ≤ (area k:ℝ) := by
    have hc : Article169.BE15.J (left k) ≤ (Article169.R66A03.area (idx k):ℝ) :=
      Article169.R66A03.integral_cap _ hj
    have hl' : (2:ℝ) ≤ left k := by exact_mod_cast hl
    have hr' := (Rat.cast_le (K := ℝ)).mpr hr
    have hy' : (0:ℝ) ≤ height k := by exact_mod_cast hy
    have hv' := (Rat.cast_le (K := ℝ)).mpr hv
    have hu' := (Rat.cast_le (K := ℝ)).mpr hu
    unfold area
    unfold mid at hv' hu' ⊢
    unfold poly at hu'
    push_cast at hr' hv' hu' ⊢
    have ht := (log_le_iff_le_exp (by linarith only [hl',hr'] :
      (0:ℝ) < ((left k:ℝ) + ((arg k:ℝ)-1))/2-1)).mpr
      (hu'.trans (sum_le_exp_of_nonneg hy' 10))
    exact (Article169.BE15.panel hl' hr' ht hv').trans (add_le_add hc le_rfl)
  rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast ha) (by exact_mod_cast hb)]
  have hg' := (Rat.cast_le (K := ℝ)).mpr hg
  push_cast at hg'
  refine le_trans (add_le_add ?_ le_rfl) hg'
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
    (div_nonneg cBuchstab_pos.le hp.le)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right BP15.constant_upper hp.le)
      (by positivity))

private def K (x y : ℝ) := buchstabF cBuchstab ((0.499899 - (x+y))*11.49) + 1/10^10

private theorem K_symm (x y : ℝ) : K x y = K y x := by unfold K; rw [add_comm x]

private theorem K_nonneg {y : ℝ} (hx : x ≤ 0.105) (hy : y ≤ 0.105) : 0 ≤ K x y := by
  have h : 1 ≤ buchstabF cBuchstab ((0.499899 - (x+y))*11.49) := by
    simpa using External.buchstabSeriesPremise_proved.one_add_sum_le_buchstabF
      (show 1 ≤ (0.499899 - (x+y))*11.49 by linarith only [hx,hy]) 0
  unfold K
  linarith only [h]

private theorem chord {a b : ℝ} (hx : x ≤ 0.105) (hb : b ≤ 0.105) (hab : a < b) :
    ∃ m : ℝ, 0 ≤ m ∧ K x b = K x a + m * (b-a) ∧
      ∀ t : ℝ, a ≤ t → t ≤ b → K x t ≤ K x a + m * (t-a) := by
  let r (t : ℝ) := (0.499899 - (x+t))*11.49
  have h₂ : 2 ≤ r b := by unfold r; linarith only [hx,hb]
  have hp : 0 < r b := by linarith only [h₂]
  have hr : r b ≤ r a := by unfold r; linarith only [hab]
  have h : K x a ≤ K x b := by
    unfold K
    exact add_le_add (buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr hp)
      (Set.mem_Ioi.mpr (hp.trans_le hr)) hr) le_rfl
  let m := (K x b - K x a)/(b-a)
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr h) (sub_pos.mpr hab).le
  have he : K x b = K x a + m * (b-a) := by
    unfold m
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  refine ⟨m,hm,he,fun t ht hu ↦ ?_⟩
  let u := m / 11.49
  let v := K x a - 1/10^10 + m * (0.499899 - x - a)
  have eq (z : ℝ) : v - u * r z = K x a + m * (z-a) - 1/10^10 := by
    unfold v u r
    ring
  have hb' : buchstabF cBuchstab (r b) ≤ v - u * r b := by
    rw [eq,← he]
    unfold K r
    linarith
  have ha' : buchstabF cBuchstab (r a) ≤ v - u * r a := by
    rw [eq]
    unfold K r
    linarith
  have ht' := BE15.secant (u := u) (v := v) (s := r t) (by unfold u; positivity) h₂
    (by unfold r; linarith only [hu]) (by unfold r; linarith only [ht]) hb' ha'
  rw [eq] at ht'
  exact (le_sub_iff_add_le.mp ht')

private theorem node_size (hi : i ≤ 64) : Article169.R66A08.node i ≤ 0.105 := by
  have h : ∀ k ∈ range 65, Article169.R66A08.edge k ≤ 0.105 := by decide +kernel
  have e := (Rat.cast_le (K := ℝ)).mpr (h i (mem_range.mpr (by omega)))
  rw [Rat.cast_ofScientific] at e
  exact e

private theorem cap_bound (hi : i ≤ 64) (hj : j ≤ 64) :
    K (Article169.R66A08.node i) (Article169.R66A08.node j) ≤ (vertex (i+j):ℝ) := by
  have h := node_upper (k := i+j) (by omega)
  have he : Article169.R66A08.edge i + Article169.R66A08.edge j =
      Article169.R66A08.edge 0 + Article169.R66A08.edge (i+j) := by
    unfold Article169.R66A08.edge
    push_cast
    ring
  unfold arg at h
  rw [← he] at h
  push_cast at h
  exact h

private def axis (N : ℕ) (S : Finset ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ S, f (V04.size N p) * Z13.a p

private theorem window (hn : threshold ≤ N) (hi : i < 64) (hx : x ≤ 0.105) :
    axis N (Article169.R66A08.tile N i) (K x) ≤
      (Article169.R66A08.loWt i : ℝ) * K x (Article169.R66A08.node i) + (Article169.R66A08.hiWt i : ℝ) * K x (Article169.R66A08.node (i+1)) := by
  have hs := (Article169.R66A08.weights hi).1
  have ha := node_size hi.le
  have hb := node_size (Nat.succ_le_of_lt hi)
  have sp : (Article169.R66A08.spanQ i : ℝ) = Article169.R66A08.node (i+1) - Article169.R66A08.node i := by
    simp only [Article169.R66A08.spanQ,Article169.R66A08.node,Rat.cast_sub]
  obtain ⟨m,hm,he,h⟩ := chord hx hb (sub_pos.mp (sp ▸ hs))
  obtain ⟨_,h0,_,h1⟩ := Article169.R66A08.moments_bound hn hi
  calc
    _ ≤ K x (Article169.R66A08.node i) * Article169.R66A08.zero N i + m * Article169.R66A08.first N i := by
      unfold axis Article169.R66A08.zero Article169.R66A08.first
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl,hu⟩ := Article169.R66A08.gap_bounds hn hi hp
      rw [sp] at hu
      change 0 ≤ V04.size N p - Article169.R66A08.node i at hl
      change V04.size N p - Article169.R66A08.node i ≤ _ at hu
      rw [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right
        (h _ (sub_nonneg.mp hl) (by linarith only [hu]))
        (Article169.BN15.local_pos hn (Article169.R66A08.tile_band hn hi hp))
    _ ≤ K x (Article169.R66A08.node i) * (Article169.R66A08.width i:ℝ) + m * (Article169.R66A08.limit i:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (K_nonneg hx ha))
        (mul_le_mul_of_nonneg_left h1 hm)
    _ = _ := by
      rw [he,← sp]
      unfold Article169.R66A08.loWt Article169.R66A08.hiWt
      push_cast
      field_simp
      ring

private theorem axis_le (hn : threshold ≤ N) (hx : x ≤ 0.105) :
    axis N (J12a.band N 0) (K x) ≤ Article169.R66A08.quad (K x) := by
  let g (p : ℕ) := K x (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ J12a.band N 0) : 0 ≤ g p :=
    mul_nonneg (K_nonneg hx (band_size hp).2.le) (Article169.BN15.local_pos hn hp)
  refine le_trans (b := ∑ i ∈ range 64, ∑ p ∈ Article169.R66A08.tile N i, g p) ?_
    (sum_le_sum fun _ hi ↦ window hn (mem_range.mp hi) hx)
  have e (i : ℕ) (hi : i ∈ range 64) :
      ∑ p ∈ Article169.R66A08.tile N i, g p =
        ∑ p ∈ J12a.band N 0, if p ∈ Article169.R66A08.tile N i then g p else 0 := by
    rw [← sum_filter, show (J12a.band N 0).filter (· ∈ Article169.R66A08.tile N i) =
        Article169.R66A08.tile N i by
      ext p
      rw [mem_filter, and_iff_right_of_imp (fun h ↦ Article169.R66A08.tile_band hn (mem_range.mp hi) h)]]
  rw [sum_congr rfl e,sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨j,hj,ht⟩ := Article169.R66A08.covers hn hp
  refine le_trans ?_ (single_le_sum (f := fun i ↦
    if p ∈ Article169.R66A08.tile N i then g p else 0)
    (fun _ _ ↦ ite_nonneg (hg p hp) le_rfl) hj)
  rw [ite_eq_left ht]

private def weight (N : ℕ) (z : ℕ × ℕ) :=
  K (V04.size N z.1) (V04.size N z.2) * Z13.a z.2 * Z13.a z.1

private theorem box (hn : threshold ≤ N) :
    (∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0, weight N z) ≤ (boxCost:ℝ) := by
  rw [sum_product]
  simp only [weight, ← sum_mul]
  refine le_trans (b := axis N (J12a.band N 0)
    (fun x ↦ Article169.R66A08.quad (K x))) (sum_le_sum fun p hp ↦
      mul_le_mul_of_nonneg_right
        (axis_le hn (band_size hp).2.le) (Article169.BN15.local_pos hn hp)) ?_
  have exch (f : ℝ → ℝ → ℝ) :
      axis N (J12a.band N 0) (fun x ↦ Article169.R66A08.quad (f x)) =
        Article169.R66A08.quad (fun y ↦ axis N (J12a.band N 0) (fun x ↦ f x y)) := by
    unfold axis Article169.R66A08.quad
    simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
    rw [sum_comm]
  rw [exch,boxCost]
  refine Article169.R66A08.cast_quad fun v hv ↦ ?_
  rw [show (fun t ↦ K t (Article169.R66A08.node v)) = K (Article169.R66A08.node v) by funext t; exact K_symm _ _]
  refine (axis_le hn (node_size hv)).trans (Article169.R66A08.cast_quad fun u hu ↦ ?_)
  exact cap_bound hv hu

open private Article169.R66A11.model Article169.R66A11.cost
  Article169.R66A11.fee_bounds from R66A11

private theorem model_zero (hn : threshold ≤ N) :
    (∑ z ∈ pairs N 0, Article169.R66A11.model N 0 z) ≤ 0.037348165405510 := by
  have hv := (Rat.cast_le (K := ℝ)).mpr numeric
  rw [Rat.cast_ofScientific] at hv
  refine le_trans (b := ∑ z ∈ pairs N 0, weight N z) (sum_le_sum ?_)
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans ((box hn).trans hv))
  · intro z hz
    obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
    have h : BN15.actual N z.1 z.2 ≤ K (V04.size N z.1) (V04.size N z.2) := by
      unfold K
      rw [← sub_sub]
      exact Article169.BQ15.atSize hn hr hq
    rw [Article169.R66A11.model,Article169.R66A11.cost,R66A11.fee,ite_eq_left rfl,
      one_mul,mul_comm (Z13.a _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (Article169.BN15.local_pos hn hq)) (Article169.BN15.local_pos hn hr)
  · intro z hz _
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    exact mul_nonneg (mul_nonneg (K_nonneg (band_size hr).2.le (band_size hq).2.le)
      (Article169.BN15.local_pos hn hq)) (Article169.BN15.local_pos hn hr)


open private Article169.BM15.discrepancy Article169.BM15.weighted from Route57.M15
open private Article169.R64A03.price_pair from R64A03

private theorem compare_unit (hn : threshold ≤ N) (he : Even N) (_hi : i < 16) :
    Article169.R66A11.debit N i ≤ BE11.base N * (∑ x ∈ pairs N i, Article169.R66A11.model N i x) +
      (∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}) := by
  rw [Article169.R66A11.debit,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
  let T : Finset ℕ := {x.1,x.2}
  have hlev : Kernel53.factor true N ordinary (BE07.radius N T) ≤ BN15.actual N x.1 x.2 := by
    unfold T
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have hc := Article169.R64A03.price_pair he pr pq hne hlev
  have ha : actual N x ≤
      Ideal53.price true N (modulus T) ordinary (BE07.radius N T) (T09.X N) +
      Article169.BM15.discrepancy N T := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus T) (BE07.radius N T)).2.trans ?_
    rw [add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  have hf := (Article169.R66A11.fee_bounds i x.2 hr).1
  have ht : Article169.R66A11.fee N i x.1 x.2 ≤ 1 := by
    have hs : ordinary ≤ V04.size N x.2 :=
      (I17.late_range hn (mem_filter.mp (mem_filter.mp hq).1).1).1
    have hl := (band_size hr).1
    unfold ordinary at hl hs
    unfold Article169.R66A11.fee
    split
    · exact le_rfl
    rw [div_le_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N x.1),one_mul]
    unfold Base57.pay Base57.y
    exact max_le (by linarith only [hl]) (by linarith only [hl,hs])
  refine (mul_le_mul_of_nonneg_left ha hf).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) ht)
  exact (mul_le_mul_of_nonneg_left hc hf).trans_eq (by unfold Article169.R66A11.model Article169.R66A11.cost Z13.a; ring)

/-- Both orientations are included. This estimate is independent of all other bands. -/
theorem debit_zero (hn : threshold ≤ N) (he : Even N) :
    R66A11.debit N 0 ≤ BE11.base N * 0.037348165405510 + 6 * totalErr N :=
  (compare_unit hn he (by decide : 0 < 16)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (model_zero hn)
      (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)) (BM15.error hn he (by decide : 0 < 16)))

#print axioms debit_zero

open private Article169.BQ15.e Article169.BQ15.w Article169.BQ15.len Article169.BQ15.cell
  Article169.BQ15.label Article169.BQ15.amount Article169.BQ15.location Article169.BQ15.parent
  Article169.BQ15.t Article169.BQ15.blend Article169.BQ15.partition
  Article169.BQ15.split3 Article169.BQ15.moments from Route60.Q15
open private Article169.R66A11.line Article169.R66A11.outer Article169.R66A11.tail
  Article169.R66A11.slope Article169.R66A11.intercept Article169.R66A11.divisor
  Article169.R66A11.part Article169.R66A11.column Article169.R66A11.ratio_bound
  Article169.R66A11.cert from R66A11

/- Separate the remaining nineteen columns before bounding either contribution. -/
private theorem partition_tail (hn : threshold ≤ N) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range 15, ∑ q ∈ J12a.band N (1+i), f (1+i) q) =
      ∑ i ∈ range 19, ∑ q ∈ Article169.BQ15.cell N (3+i),
        f (Article169.BQ15.label (3+i)) q := by
  have h := Article169.BQ15.partition hn f
  rw [show 16 = 1+15 by decide,show 22 = 3+19 by decide,sum_range_add,sum_range_add] at h
  have h0 : (∑ i ∈ range 1, ∑ q ∈ J12a.band N i, f i q) =
      ∑ i ∈ range 3, ∑ q ∈ Article169.BQ15.cell N i, f (Article169.BQ15.label i) q := by
    rw [sum_range_one,Article169.BQ15.split3 hn (by decide : 0 < 3)]
    simp [sum_range_succ,Article169.BQ15.label]
  rw [h0] at h
  exact add_left_cancel h

private theorem row_tail (hj : j < 4) (hx : 0 ≤ x) :
    (∑ i ∈ range 19, Article169.R66A11.part j (3+i) x) ≤ (Article169.R66A11.outer j:ℝ)/(0.178+x) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (Article169.R66A11.tail hj)
  rw [Rat.cast_sum] at h
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by positivity))
  rw [sum_div]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [Article169.R66A11.part,Article169.R66A11.divisor,ite_eq_right (by omega)]

private theorem partner_tail (hn : threshold ≤ N) (hj : j < 3) {r : ℕ}
    (hr : r ∈ Article169.BQ15.cell N j) :
    (∑ i ∈ range 15, ∑ q ∈ J12a.band N (1+i), Article169.R66A11.cost N (1+i) r q) ≤
      Article169.R66A11.line false j (V04.size N r) := by
  have h0 : r ∈ J12a.band N 0 := by
    have h := Article169.BQ15.parent hn (show j < 22 by omega) hr
    rwa [Article169.BQ15.label,ite_eq_left (by omega),Nat.div_eq_of_lt hj] at h
  obtain ⟨hl,hu⟩ := Article169.BQ15.location hn hr
  obtain ⟨ht,hv,_⟩ := Article169.BQ15.blend hj hl hu
  have hx : 0 ≤ V04.size N r := le_trans (by norm_num [ordinary]) (band_size h0).1
  rw [partition_tail hn (fun i q => Article169.R66A11.cost N i r q)]
  refine le_trans (sum_le_sum fun i hi => Article169.R66A11.column hn hj
    (show 3+i < 22 by have := mem_range.mp hi; omega) h0 hl hu) ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (row_tail (show j < 4 by omega) hx) ht)
    (mul_le_mul_of_nonneg_left (row_tail (show j+1 < 4 by omega) hx) (sub_nonneg.mpr hv))).trans ?_
  simp only [← mul_div_assoc,← add_div]
  exact Article169.R66A11.ratio_bound hj hl hu

private def tailCost : ℚ := ∑ j ∈ range 3,
    (Article169.R66A11.intercept false j * Article169.BQ15.w j +
      Article169.R66A11.slope false j * (Article169.BQ15.len j + 1/10^12))

private theorem tail_numeric : tailCost ≤ 0.102667933250672 := by decide +kernel
private theorem model_tail (hn : threshold ≤ N) :
    (∑ i ∈ range 15, ∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤ 0.102667933250672 := by
  let G (r : ℕ) := Z13.a r * ∑ i ∈ range 15, ∑ q ∈ J12a.band N (1+i), Article169.R66A11.cost N (1+i) r q
  have hh : (∑ i ∈ range 15, ∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤
      ∑ r ∈ J12a.band N 0, G r := by
    unfold G
    simp_rw [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    have h : (∑ x ∈ pairs N (1+i), Article169.R66A11.model N (1+i) x) ≤
        ∑ x ∈ J12a.band N 0 ×ˢ J12a.band N (1+i), Article169.R66A11.model N (1+i) x := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => ?_
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mul_nonneg (Article169.BN15.local_pos hn hr)
        (mul_nonneg (mul_nonneg (Article169.R66A11.fee_bounds (1+i) x.2 hr).1
          (BN15.factor hn (show 1+i < 16 by have := mem_range.mp hi; omega) hr hq).1) (Article169.BN15.local_pos hn hq))
    rw [sum_product] at h
    exact h
  have hs : (∑ r ∈ J12a.band N 0, G r) = ∑ j ∈ range 3, ∑ r ∈ Article169.BQ15.cell N j, G r := by
    rw [Article169.BQ15.split3 hn (by decide : 0 < 3)]
    simp [sum_range_succ]
  rw [hs] at hh
  have hb := (Rat.cast_le (K := ℝ)).mpr tail_numeric
  rw [Rat.cast_ofScientific,tailCost,Rat.cast_sum] at hb
  refine hh.trans (le_trans (sum_le_sum fun j hj => ?_) hb)
  have hj' := mem_range.mp hj
  have hj'' : j < 22 := by omega
  obtain ⟨hw,_,hu⟩ := Article169.BQ15.moments hn hj''
  obtain ⟨hb₁,hg₁,_⟩ := Article169.R66A11.cert false (by simp) j hj
  have hc : 0 ≤ (Article169.R66A11.intercept false j:ℝ) := by exact_mod_cast hb₁
  have hm : 0 ≤ (Article169.R66A11.slope false j:ℝ) := by exact_mod_cast hg₁
  push_cast
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hw hc)
    (mul_le_mul_of_nonneg_left hu hm))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  exact (mul_le_mul_of_nonneg_left (partner_tail hn hj' hr)
    (Article169.BN15.local_pos hn (Article169.BQ15.parent hn hj'' hr))).trans_eq (by unfold Article169.R66A11.line; ring)

private theorem combined_model (hn : threshold ≤ N) :
    (∑ i ∈ range 16, ∑ z ∈ pairs N i, Article169.R66A11.model N i z) ≤ 0.140016098656182 := by
  rw [show 16 = 1+15 by decide,sum_range_add,sum_range_one]
  exact (add_le_add (model_zero hn) (model_tail hn)).trans (by norm_num)


/-- All marked bags are disjoint even though the two orientations within
the first bag have the same underlying prime set. -/
private theorem bag_label (hn : threshold ≤ N) (hi : i < 16)
    {t : Finset ℕ} (ht : t ∈ bag N i) :
    Core53.labels (Tables.level N) t = [0,i] := by
  have h := (mem_filter.mp (mem_filter.mp (mem_filter.mp (BM06.eligible hn hi ht)).1).1).2
  have he : Core53.tag N [0,i] = Tables.level N := by funext p; simp [Core53.tag]
  rwa [he] at h

private theorem shared_error (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, ∑ z ∈ pairs N i, Article169.BM15.discrepancy N {z.1,z.2}) ≤
      6 * totalErr N := by
  have hd : (↑(range 16) : Set ℕ).PairwiseDisjoint (bag N) := by
    intro i hi j hj hij
    refine disjoint_left.mpr fun t ht ht' ↦ hij ?_
    have a := bag_label hn (mem_range.mp hi) ht
    have b := bag_label hn (mem_range.mp hj) ht'
    simpa using a.symm.trans b
  have h : (∑ t ∈ (range 16).biUnion (bag N), Article169.BM15.discrepancy N t) ≤
      (1+2) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num)
      (fun _ _ ↦ BL04.beta hn he _)
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact ⟨[0,i],BM06.eligible hn (mem_range.mp hi) ht⟩
    · intro t ht
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
      exact BM15.support hn (mem_range.mp hi) ht
  rw [sum_biUnion hd] at h
  refine le_trans (sum_le_sum fun i _ ↦ Article169.BM15.weighted N i
    (Article169.BM15.discrepancy N) (fun _ ↦ abs_nonneg _)) ?_
  rw [← mul_sum]
  linarith only [h]

/-- With the original ordered debit, sum the discrepancy on the union
before paying for orientation. -/
theorem pair_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, R66A11.debit N i) ≤
      BE11.base N * 0.140016098656182 + 6 * totalErr N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (sum_le_sum fun i hi ↦ compare_unit hn he (mem_range.mp hi)) ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (combined_model hn) hb) (shared_error hn he)

#print axioms pair_bound

open Base59
open private Article169.Recovery67.active_extra from Recovery67

theorem clean_lower (hn : threshold ≤ N) (he : Even N) :
    0.04682247858745735 * BE11.base N - 9 * Charge55.totalErr N - 2 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N, R66A11.net N p := by
  have hsub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h := sum_le_sum (s := V20.survivors N \ Base57.clean N) fun p _ => R66A11.net_le_one N p
  rw [sum_sdiff_eq_sub hsub,R66A11.identity,sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h,R66A11.anchors hn he,pair_bound hn he,BN09.exceptional_card hn]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    0.604119482316445 * H N + 0.6 * Base58.triples N - 9 * totalErr N +
      (∑ p ∈ Base57.clean N, Recovery67.extra N p) < ((BQ19.positive N).card:ℝ) := by
  have hc := Coupled69.clean hn
  rw [BP14.cleanTriples] at hc
  simp only [Recovery67.extra,sum_sub_distrib,← mul_sum]
  linarith only [hc,clean_lower hn he,R66A11.accounting N,
    AnchorPrice57.scale hn he,P13.hpos (above hn)]

theorem short_raw (hn : threshold ≤ N) (he : Even N) :
    0.604119482316445 * H N + 0.6 * Base58.triples N - 9 * totalErr N - Finish67.charge N <
      ((Band59.short N).card:ℝ) := by
  have h := positive hn he
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [Finish67.charge,Finish67.spill,sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)),sum_union hd,
    Article169.Recovery67.active_extra hn,Article169.Recovery67.active_extra hn]
  linarith only [h,BQ19.support_card hn]


theorem short_lower (hn : threshold ≤ N) (he : Even N) :
    0.608360034381301 * H N - 10.8 * totalErr N - Finish67.charge N <
      ((Band59.short N).card:ℝ) := by
  linarith only [short_raw hn he,Dual69.triples hn he,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.608360034381300 * H N - Finish67.charge N < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))
  linarith only [short_lower hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- The remaining rank charge has not been eliminated. -/
theorem count (hn : threshold ≤ N) (he : Even N)
    (h : Finish67.charge N + 10.8 * totalErr N ≤ 0.608356595123301 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  exact lt_of_lt_of_le (by linarith only [short_lower hn he,h])
    (Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170])))

#print axioms clean_lower
#print axioms positive
#print axioms short_lower
#print axioms eventual
#print axioms count

/-- The gain holds on the positive set without a charge hypothesis. -/
theorem eventual_positive : ∀ᶠ N : ℕ in atTop, Even N →
    0.608360034381300 * H N + (∑ p ∈ Base57.clean N, Recovery67.extra N p) <
      ((BQ19.positive N).card:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [positive hn he,Dual69.triples hn he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms eventual_positive

open private Article169.R66A11.total from R66A11

/-- Compare with the original first three columns, without using the
rounding slack in the published sixteen-band constant. -/
theorem inner_saving :
    0.037355547508779 ≤ Article169.R66A11.total - tailCost ∧
    boxCost + 0.000007382103269 ≤ Article169.R66A11.total - tailCost := by
  decide +kernel

/-- Explicit improvement against the published bound in H units. -/
theorem saving (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 16, R66A11.debit N i) + 0.000095246404536 * H N +
      186 * totalErr N ≤ BE11.base N * 0.14002348076 + 192 * totalErr N := by
  linarith only [pair_bound hn he,AnchorPrice57.scale hn he,P13.hpos (above hn)]

/-- Keep the same third moment in both inequalities until it cancels. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.6 * (63.890928803551 * H N + 232.190749692 * (H N / Real.log N) +
      5.3207547 * Third58.refund N) + 16.4389292 * (0.604119482316445 * H N - Finish67.charge N) -
      387.1111644 * totalErr N <
    0.6 * Budget64.S N + 16.4389292 * ((Band59.short N).card:ℝ) := by
  unfold Budget64.S
  linarith only [short_raw hn he,Coupled69.sieve hn he]

def cost (N : ℕ) := 0.6 * Peak66.pending N + 16.4389292 * Finish67.charge N + 387.1111644 * totalErr N

theorem balance (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (48.26554099855532 * H N - cost N) / 27.2389292 <
      (D b170 N:ℝ) := by
  have h := Ledger65.balance hn false
  rw [Ledger65.invariant] at h
  have hl : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  unfold cost Peak66.pending
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by norm_num : (0:ℝ) < 27.2389292)]
  linarith only [h,hl,joint hn he,mul_lt_mul_of_pos_right margin.2 (P13.hpos (above hn)),
    P13.hpos (above hn)]

#print axioms inner_saving
#print axioms saving
#print axioms joint
#print axioms balance

end Article169.R70A13
