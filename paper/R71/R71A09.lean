import Coupled69

/-! Third moments outside the pure first band. Restrict the certified 95-cell
quadrature of R66A10 to exact band intervals. The mixed rectangle argument
follows Route60.Q14 and keeps the two orders of the paired factors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.R71A09
open Finset Sift Duo55 Charge55 GoldbachBelowTwo.Sieve Base60
open Fine66
open private Article169.R66A10.edge Article169.R66A10.spanQ Article169.R66A10.tile
  Article169.R66A10.loWt Article169.R66A10.hiWt Article169.R66A10.node
  Article169.R66A10.c Article169.R66A10.F Article169.R66A10.axis
  Article169.R66A10.weights Article169.R66A10.window Article169.R66A10.f_nonneg
  Article169.R66A10.gap Article169.R66A10.gap_bounds Article169.R66A10.endpoints
  Article169.R66A10.tile_nonneg Article169.R66A10.coverAll Article169.R66A10.factor
  Article169.R66A10.address Article169.R66A10.shift
  Article169.R66A10.major from R66A10
open private Article169.BQ14.mainSum Article169.BQ14.rows Article169.BQ14.pack
  Article169.BQ14.twice Article169.BQ14.unique Article169.BQ14.support
  Article169.BQ14.transpose Article169.BQ14.moment Article169.BQ14.apart
  Article169.BQ14.side_eq from Route60.Q14
open private Article169.BP17.size_bounds from Route59.P17
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.Fine66.divisors from Fine66Bounds

variable {N i j : ℕ} {S T I J : Finset ℕ}

private def bandId (u : ℕ) := if u < 36 then 0 else if u < 65 then 1 else 2
private def beginAt (k : ℕ) := if k = 0 then 0 else if k = 1 then 36 else 65
private def endAt (k : ℕ) := if k = 0 then 36 else if k = 1 then 65 else 95
private def cells (k : ℕ) := Ico (beginAt k) (endAt k)
private def Cover (N : ℕ) (S I : Finset ℕ) : Prop :=
  I ⊆ range 95 ∧ S ⊆ early N ∧ ∀ p ∈ S, ∃ i ∈ I, p ∈ Article169.R66A10.tile N i

private theorem tile_band (hn : threshold ≤ N) (hi : i < 95) :
    Article169.R66A10.tile N i ⊆ J12a.band N (bandId i) := by
  have he : ∀ u ∈ range 95,
      (Tables.edges.getD (bandId u) 0 ≤ Article169.R66A10.edge u ∧
       Article169.R66A10.edge (u+1) ≤ Tables.edges.getD (bandId u+1) 0) := by decide +kernel
  obtain ⟨hl,hu⟩ := he i (mem_range.mpr hi)
  rw [BD11.band_eq hn (by unfold bandId; split_ifs <;> decide)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr (hz (Rat.cast_le.mpr hu)) h,
    fun h' => g (hpr (hz (Rat.cast_le.mpr hl)) h')⟩,hd⟩

private theorem cover (hn : threshold ≤ N) (hi : i < 3) :
    Cover N (J12a.band N i) (cells i) := by
  have sub : J12a.band N i ⊆ early N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,h'.trans_lt hi⟩
  refine ⟨fun u hu ↦ mem_range.mpr ((mem_Ico.mp hu).2.trans_le ?_), sub, fun p hp ↦ ?_⟩
  · unfold endAt
    split_ifs <;> decide
  obtain ⟨u,hu,ht⟩ := (Article169.R66A10.coverAll hn).2.2 p (sub hp)
  have h := mem_range.mp hu
  have hid : i = bandId u := (mem_filter.mp hp).2.symm.trans
    (mem_filter.mp (tile_band hn h ht)).2
  refine ⟨u,mem_Ico.mpr ?_,ht⟩
  unfold bandId at hid
  unfold beginAt endAt
  split_ifs at * <;> omega

private theorem coverOther (hn : threshold ≤ N) :
    Cover N (other N) (Ico 36 95) := by
  refine ⟨fun _ h ↦ mem_range.mpr (mem_Ico.mp h).2,sdiff_subset,fun p hp ↦ ?_⟩
  obtain ⟨he,ho⟩ := mem_sdiff.mp hp
  obtain ⟨u,hu,ht⟩ := (Article169.R66A10.coverAll hn).2.2 p he
  have h := mem_range.mp hu
  refine ⟨u,mem_Ico.mpr ⟨le_of_not_gt fun hu' ↦ ho ?_,h⟩,ht⟩
  have hm := tile_band hn h ht
  rwa [bandId,ite_eq_left hu'] at hm

private def quad (I : Finset ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ I, ((Article169.R66A10.loWt i : ℝ) * f (Article169.R66A10.node i) +
    (Article169.R66A10.hiWt i : ℝ) * f (Article169.R66A10.node (i+1)))

private def quadQ (I : Finset ℕ) (f : ℚ → ℚ) : ℚ :=
  ∑ i ∈ I, (Article169.R66A10.loWt i * f (Article169.R66A10.edge i) +
    Article169.R66A10.hiWt i * f (Article169.R66A10.edge (i+1)))

private def value (I J : Finset ℕ) : ℚ :=
  quadQ J fun z => quadQ J fun y => quadQ I fun x =>
    3.5621452 * (100/1149) / (0.499899 - (z+y+x)) + 1/10^12


private theorem axis_bound (hn : threshold ≤ N) (hs : Cover N S I)
    {x y : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) :
    Article169.R66A10.axis N S (Article169.R66A10.F x y) ≤ quad I (Article169.R66A10.F x y) := by
  let g (p : ℕ) := Article169.R66A10.F x y (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ early N) : 0 ≤ g p :=
    mul_nonneg (Article169.R66A10.f_nonneg hx hy (Article169.BP17.size_bounds hn hp).2) (Article169.BN17.ap_nonneg hp)
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ I, if p ∈ Article169.R66A10.tile N i then g p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := I)
        (f := fun i ↦ if p ∈ Article169.R66A10.tile N i then g p else 0)
        (fun i _ ↦ ite_nonneg (hg p (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi ↦ ?_
      have hi' := mem_range.mp (hs.1 hi)
      rw [← sum_filter]
      refine le_trans ?_ (Article169.R66A10.window hn hi' hx hy)
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p hp _ ↦ by
          have hb := (Article169.R66A10.endpoints hi').2.2
          have hgap := (Article169.R66A10.gap_bounds hn hp).2
          unfold Article169.R66A10.gap Article169.R66A10.spanQ at hgap
          rw [Rat.cast_sub, sub_le_sub_iff_right] at hgap
          exact mul_nonneg (Article169.R66A10.f_nonneg hx hy
            (show V04.size N p ≤ 0.1345 from hgap.trans hb))
            (Article169.R66A10.tile_nonneg hp))

private theorem axis_mono (hn : threshold ≤ N) (hs : Cover N S I) {f g : ℝ → ℝ}
    (hh : ∀ x, x ≤ 0.1345 → f x ≤ g x) :
    Article169.R66A10.axis N S f ≤ Article169.R66A10.axis N S g :=
  sum_le_sum fun _ hp => mul_le_mul_of_nonneg_right
    (hh _ (Article169.BP17.size_bounds hn (hs.2.1 hp)).2)
    (Article169.BN17.ap_nonneg (hs.2.1 hp))

private theorem quad_mono (hi : I ⊆ range 95) {f g : ℝ → ℝ}
    (hh : ∀ x, x ≤ 0.1345 → f x ≤ g x) : quad I f ≤ quad I g := by
  refine sum_le_sum fun i h => ?_
  obtain ⟨_,hl,hu,ha,hb⟩ := Article169.R66A10.weights (mem_range.mp (hi h))
  exact add_le_add (mul_le_mul_of_nonneg_left (hh _ ha) hl)
    (mul_le_mul_of_nonneg_left (hh _ hb) hu)

private theorem exchange (N : ℕ) (S I : Finset ℕ) (f : ℝ → ℝ → ℝ) :
    Article169.R66A10.axis N S (fun x => quad I (f x)) =
      quad I (fun y => Article169.R66A10.axis N S (fun x => f x y)) := by
  unfold Article169.R66A10.axis quad
  simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
  rw [sum_comm]

private theorem integrated (hn : threshold ≤ N) (hs : Cover N S I) (ht : Cover N T J) :
    Article169.R66A10.axis N S (fun x =>
      Article169.R66A10.axis N T (fun y => Article169.R66A10.axis N T (Article169.R66A10.F x y))) ≤
      (value I J : ℝ) := by
  have flip (x y z : ℝ) : Article169.R66A10.F x y z = Article169.R66A10.F x z y := by
    unfold Article169.R66A10.F
    rw [add_right_comm x y z]
  have turn (x y z : ℝ) : Article169.R66A10.F x y z = Article169.R66A10.F z x y := by
    unfold Article169.R66A10.F
    rw [add_comm (x+y) z,← add_assoc]
  calc
    _ ≤ Article169.R66A10.axis N S (fun x =>
        Article169.R66A10.axis N T (fun y => quad J (Article169.R66A10.F x y))) :=
      axis_mono hn hs fun x hx => axis_mono hn ht fun y hy => axis_bound hn ht hx hy
    _ ≤ Article169.R66A10.axis N S (fun x =>
        quad J (fun z => quad J (Article169.R66A10.F x z))) := by
      refine axis_mono hn hs fun x hx => ?_
      rw [exchange]
      refine quad_mono ht.1 fun z hz => ?_
      rw [show (fun y => Article169.R66A10.F x y z) = Article169.R66A10.F x z from
        funext fun y => flip x y z]
      exact axis_bound hn ht hx hz
    _ ≤ quad J (fun z => quad J (fun y => quad I (Article169.R66A10.F z y))) := by
      rw [exchange N S J (fun x z => quad J (Article169.R66A10.F x z))]
      refine quad_mono ht.1 fun z hz => ?_
      rw [exchange]
      refine quad_mono ht.1 fun y hy => ?_
      rw [show (fun x => Article169.R66A10.F x z y) = Article169.R66A10.F z y from
        funext fun x => (turn z y x).symm]
      exact axis_bound hn hs hz hy
    _ = _ := by
      unfold value quadQ quad Article169.R66A10.F Article169.R66A10.c ordinary Article169.R66A10.node
      push_cast
      norm_num only [Rat.cast_ofScientific]

/-- Insert the paired coordinates in both orders, then apply the
product-level sieve majorant while retaining the singleton coordinate. -/
private theorem rectangle (hn : threshold ≤ N) (he : Even N)
    (hs : Cover N S I) (ht : Cover N T J) (hd : Disjoint S T) :
    2 * Article169.BQ14.mainSum N S T ≤ (T09.X N * Q11.density (small N ordinary)) * (value I J : ℝ) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integrated hn hs ht) hX)
  rw [Article169.BQ14.mainSum,sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,mul_sum]
  unfold Article169.R66A10.axis
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  let w (q r : ℕ) := X * (Article169.R66A10.F (V04.size N p) (V04.size N q) (V04.size N r) *
    Z13.a p * Z13.a q * Z13.a r)
  have hp' := hs.2.1 hp
  have hw (q : ℕ) (hq : q ∈ T) (r : ℕ) (hr : r ∈ T) : 0 ≤ w q r := by
    have hq' := ht.2.1 hq
    have hr' := ht.2.1 hr
    have hf := Article169.R66A10.f_nonneg (Article169.BP17.size_bounds hn hp').2
      (Article169.BP17.size_bounds hn hq').2 (Article169.BP17.size_bounds hn hr').2
    exact mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg hf
      (Article169.BN17.ap_nonneg hp')) (Article169.BN17.ap_nonneg hq'))
        (Article169.BN17.ap_nonneg hr'))
  refine le_trans (Article169.BQ14.twice T (fun t => BG17.main N (insert p t)) w hw ?_) ?_
  · intro q hq r hr hqr
    have hpq : p ≠ q := fun h => disjoint_left.mp hd hp (h.symm ▸ hq)
    have hpr : p ≠ r := fun h => disjoint_left.mp hd hp (h.symm ▸ hr)
    exact BG17.price_le he hp' (ht.2.1 hq) (ht.2.1 hr) hpq hpr hqr
      (Article169.R66A10.factor hn hp' (ht.2.1 hq) (ht.2.1 hr) hpq hpr hqr)
  · simp only [sum_mul,mul_sum]
    refine le_of_eq (sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_)
    unfold w
    ring

private theorem scaled (hn : threshold ≤ N) (he : Even N)
    (hs : Cover N S I) (ht : Cover N T J) (hd : Disjoint S T) {v : ℚ} {c : ℝ}
    (hv : value I J ≤ v) (hv0 : 0 ≤ (v : ℝ)) (hc : 12.902339539813 * (v : ℝ) ≤ 2 * c) :
    Article169.BQ14.mainSum N S T ≤ c * H N := by
  have hX := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h₁ := (rectangle hn he hs ht hd).trans
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hv) hX)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (R66A10.scale hn he) hv0)
  linarith only [h₂,mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le]

private theorem main_le (hn : threshold ≤ N) (he : Even N) (hs : Cover N S I)
    {K : ℝ} (hk : (value I I:ℝ) ≤ 6*K) :
    (∑ t ∈ S.powersetCard 3, BG17.main N t) ≤
      K * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hw : ∀ z ∈ S ×ˢ S ×ˢ S, 0 ≤ X * Article169.R66A10.major N z := by
    rintro ⟨p,q,r⟩ hz
    simp only [mem_product] at hz
    obtain ⟨hp,hq,hr⟩ := hz
    have h (t : ℕ) (ht : t ∈ S) := (Article169.BP17.size_bounds hn (hs.2.1 ht)).2
    have a (t : ℕ) (ht : t ∈ S) := Article169.BN17.ap_nonneg (hs.2.1 ht)
    exact mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg
      (Article169.R66A10.f_nonneg (h p hp) (h q hq) (h r hr)) (a p hp)) (a q hq)) (a r hr))
  have h := BG17.ordered S (BG17.main N) (fun z ↦ X * Article169.R66A10.major N z) hw
    (fun _ hp _ hq _ hr hpq hpr hqr ↦ BG17.price_le he (hs.2.1 hp) (hs.2.1 hq)
      (hs.2.1 hr) hpq hpr hqr (Article169.R66A10.factor hn (hs.2.1 hp) (hs.2.1 hq) (hs.2.1 hr) hpq hpr hqr))
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, Article169.R66A10.major N z) ≤ 6*K := by
    refine le_trans (le_of_eq ?_) ((integrated hn hs hs).trans hk)
    simp only [sum_product,Article169.R66A10.axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [Article169.R66A10.major]
    ring
  rw [← mul_sum] at h
  change _ ≤ K * X
  linarith only [h,mul_le_mul_of_nonneg_left hi hX]

/- Collapse the two repeated axes by endpoint sum. For a zero index
the initial endpoint is irregular, so the address range 0..36 is reserved.
Each rounded row is a rational upper bound verified by the kernel. -/
private def inner (I : Finset ℕ) (t : ℕ) : ℚ :=
  quadQ I fun x ↦
    3.5621452 * (100/1149) / (0.499899 - (Article169.R66A10.shift 36 t + x)) + 1/10^12

private def weighted (a b : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Ico a b, (Article169.R66A10.loWt i * f i + Article169.R66A10.hiWt i * f (i+1))

private theorem weighted_mono {a b : ℕ} {f g : ℕ → ℚ} (hb : b ≤ 95)
    (h : ∀ i ∈ Icc a b, f i ≤ g i) : weighted a b f ≤ weighted a b g := by
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  obtain ⟨_,h1,h2,_⟩ := Article169.R66A10.weights (hu.trans_le hb)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h i (mem_Icc.mpr ⟨hl,hu.le⟩)) (by exact_mod_cast h1))
    (mul_le_mul_of_nonneg_left (h (i+1) (mem_Icc.mpr ⟨by omega,hu⟩)) (by exact_mod_cast h2))

private def cost (a b : ℕ) (row : ℕ → ℚ) : ℚ :=
  weighted a b fun i ↦ weighted a b fun j ↦ row (Article169.R66A10.address 36 i j)

private def aligned (a b l u : ℕ) : Prop :=
  ∀ i ∈ Icc a b, ∀ j ∈ Icc a b,
    Article169.R66A10.address 36 i j ∈ Icc l u ∧
    Article169.R66A10.edge i + Article169.R66A10.edge j =
      Article169.R66A10.shift 36 (Article169.R66A10.address 36 i j)

private theorem compression {a b l u : ℕ} (hb : b ≤ 95) (hal : aligned a b l u)
    {row : ℕ → ℚ} (hrow : ∀ t ∈ Icc l u, inner I t ≤ row t) :
    value I (Ico a b) ≤ cost a b row := by
  change (weighted a b fun i ↦ weighted a b fun j ↦ quadQ I fun x ↦
    3.5621452 * (100/1149) /
      (0.499899 - (Article169.R66A10.edge i + Article169.R66A10.edge j + x)) + 1/10^12) ≤ _
  refine weighted_mono hb fun i hi ↦ weighted_mono hb fun j hj ↦ ?_
  obtain ⟨ht,he⟩ := hal i hi j hj
  rw [he]
  exact hrow _ ht

private theorem align0 : aligned 0 36 0 108 := by unfold aligned; decide +kernel
private theorem align1 : aligned 36 65 108 166 := by unfold aligned; decide +kernel
private theorem align2 : aligned 65 95 166 226 := by unfold aligned; decide +kernel
private theorem align3 : aligned 36 95 108 226 := by unfold aligned; decide +kernel

private def row0 (t : ℕ) : ℚ :=
  (([2998868912785111793244, 3006622529674032028709, 3014416373864833367772, 3022250759461879791061, 3030126003850611379939, 3038042427740530038855, 3046000355208863286531, 3054000113744918636862, 3062042034295141355557, 3070126451308888649980, 3078253702784933627677, 3086424130318712643666, 3094638079150329948128, 3102895898213333844662, 3111197940184278875071, 3119544561533088859862, 3127936122574235944472, 3136372987518751129938, 3144855524527082103454, 3153384105762814529243, 3161959107447273313714, 3170580909915020721058, 3179249897670268586663, 3187966459444222256145, 3196730988253374267682, 3205543881458766194950, 3214405540826237477627, 3223316372587680486319, 3232276787503321499293, 3241287200925047709730, 3250348032860800834810, 3259459708040058361931, 3268622655980423943259, 3277837311055348937813, 3287104112563007600790, 3296423504796348933243, 3305795937114348731791, 3315221864014485918279, 3324701745206467783496, 3334236045687229347677, 3343825235817232623959, 3353469791398092169625, 3363170193751553924365, 3372926929799854965330, 3382740492147492455903, 3392611379164430729417, 3402540095070776130932, 3412527150022949940289, 3422573060201390418337, 3432678347899815756260, 3442843541616080465698, 3453069176144658525575, 3463355792670787400754, 3473703938866307868536, 3484114168987235432202, 3494587043973099966964, 3505123131548091133566, 3515723006324048009020, 3526387249905332323407, 3537116450995625656996, 3547911205506691944018, 3558772116669147649048, 3569699795145283029964, 3580694859143978978775, 3591757934537765039101, 3602889654982065337750, 3614090662036680338595, 3625361605289553530883, 3636703142482873402144, 3648115939641562319257, 3659600671204205250913, 3671158020156472611991, 3682788678167092896363, 3694493345726432190636, 3706272732287739128580, 3718127556411115355863, 3730058545910273128565, 3742066438002143268187, 3754151979459398342046, 3766315926765957632506, 3778559046275542203141, 3790882114373350166160, 3803285917640924105091, 3815771253024284511542, 3828338928005405056577, 3840989760777107537966, 3853724580421456426053, 3866544227091735075398, 3879449552198087878821, 3892441418596914917109, 3905520700784108003842, 3918688285092219442835, 3931945069891657308065, 3945291965796003625239, 3958729895871554482939, 3972259795851183832357, 3985882614352635550865, 3999599313101351248935, 4013410867157944295442, 4027318265150433626199, 4041322509511354088116, 4055424616719863360045, 4069625617548968884740, 4083926557318001748209, 4098328496150468056830, 4112832509237412093105, 4127439687106429381860, 4142151135896471774545, 4156967977638590764506, 4171891350542769485360, 4186922409290998222893, 4202062325336752793172, 4217312287211039811275, 4232673500835177701507, 4248147189840487287120, 4263734595895070951202, 4279436979037864686835, 4295255618020152860302, 4311191810654741202761] : List ℕ).getD (t-108) 0 : ℚ) / 10^22

private def row1 (t : ℕ) : ℚ :=
  (([18769721530608501, 18810923296842359, 18855161817599416, 18899608985954280, 18944266282083105,
    18989135200201547, 19034217248731685, 19079513950471323, 19125026842765723, 19170757477681813,
    19216707422184897, 19262878258317919, 19309271583383328, 19355889010127576, 19402732166928306,
    19449802697984267, 19497102263508004, 19544632539921381, 19592395220053964, 19640392013344338,
    19688624646044390, 19737094861426615, 19785804419994505, 19834755099696059, 19883948696140483,
    19933387022818127, 19983071911323723, 20033005211582967, 20083188792082529, 20133624540103519,
    20184314361958503, 20235260183232107, 20286463949025286, 20337927624203318, 20389653193647592,
    20441642662511255, 20493898056478791, 18808081283609071, 18852306417067955, 18896740103272953,
    18941383821501690, 18986239065060619, 19031307341451796, 19076590172542025, 19122089094734436,
    19167805659142527, 19213741431766717, 19259897993673440, 19306276941176845, 19352879886023120,
    19399708455577508, 19446764293014041, 19494049057508055, 19541564424431526, 19589312085551268,
    19637293749230058, 19685511140630729, 19733966001923279, 19782660092495057, 19831595189164076,
    19880773086395501, 19930195596521378, 19979864549963656, 20029781795460557, 20079949200296352,
    20130368650534618, 20181042051255011, 20231971326793642, 20283158420987110, 20334605297420248,
    20386313939677672, 20438286351599171, 20490524557539034, 20543030602629368, 20595806553047484,
    20648854496287428, 20702176541435726, 20755774819451423, 20809651483450493, 20863808708994702,
    20918248694385006, 20972973660959559, 21027985853396429, 21083287540021097, 21138881013118838,
    21194768589252066, 21250952609582737, 21307435440199910, 21364219472452558, 21421307123287726,
    21478700835594139, 21536403078551364, 21594416347984631, 21652743166725413, 21711386084977887,
    21770347680691379, 21829630559938907, 21889237357301945, 21949170736261527, 22009433389595803,
    22070028039784190, 22130957439418221, 22192224371619254, 22253831650463142, 22315782121412023,
    22378078661753360, 22440724181046378, 22503721621576035, 22567073958814689, 22630784201891605,
    22694855394070455, 22759290613234983, 22824092972382981, 22889265620128765, 22954811741214294,
    23020734557029133, 23087037326139422, 23153723344826039, 23220795947632147, 23288258507920311,
    23356114438439385, 23424367191901366, 23493020261568425, 23562077181850321, 23631541528912416,
    23701416921294505, 23771707020540698, 23842415531840573, 23913546204681843, 23985102833514776,
    24057089258428621, 24129509365840286, 24202367089195531, 24275666409682952, 24349411356961008,
    24423606009898393, 24498254497328025, 24573360998814949, 24648929745438459, 24724965020588739,
    24801471160778346, 24878452556468857, 24955913652913010, 25033858951012679, 25112293008193037,
    25191220439293251, 25270645917474099, 25350574175142857, 25431010004895864, 25511958260479150,
    25593423857767532, 25675411775762598, 25757927057610002, 25840974811636516, 25924560212407268,
    26008688501803659, 26093364990122396, 26178595057196158, 26264384153536367, 26350737801498601,
    26437661596471142, 26525161208087237, 26613242381461586, 26701910938451655, 26791172778944382,
    26881033882168877, 26971500308035734, 27062578198503590, 27154273778973570, 27246593359712297,
    27339543337304141, 27433130196133422, 27527360509897281, 27622240943149972, 27717778252879329,
    27813979290116203, 27910851001577670, 28008400431344849, 28106634722576170, 28205561119256987,
    28305186967986422, 28405519719802385, 28506566932045716, 28608336270264427, 28710835510159072,
    28814072539570268, 28918055360509449, 29022792091233950, 29128290968367552, 29234560349067669,
    29341608713240362, 29449444665804426, 29558076939005829, 29667514394783800, 29777766027189940,
    29888840964861722, 30000748473551837, 30113497958714851, 30227098968152695, 30341561194720567,
    30456894479094852, 30573108812604729, 30690214340129189, 30808221363061226, 30927140342341040,
    31046981901560121, 31167756830138162, 31289476086574812, 31412150801778328, 31535792282473253,
    31660412014689335, 31786021667333946, 31912633095850353, 32040258345964246, 32168909657521042,
    32298599468416521, 32429340418623478, 32561145354317119, 32694027332102064, 32827999623343872,
    32963075718608135, 33099269332210264, 33236594406879208, 33375065118538452, 33514695881207756,
    33655501352029211, 33797496436421302] : List ℕ).getD t 0 : ℚ) / 10^17

private def row2 (t : ℕ) : ℚ :=
  (([18432173249756358, 18475649998975343, 18522347013450419, 18569280792873649, 18616453143380270,
    18663865889531876, 18711520874552119, 18759419960566036, 18807565028843075, 18855957980043882,
    18904600734470909, 18953495232322934, 19002643433953541, 19052047320133643, 19101708892318127,
    19151630172916685, 19201813205568918, 19252260055423783, 19302972809423470, 19353953576591795,
    19405204488327177, 19456727698700300, 19508525384756544, 19560599746823266, 19612953008822038,
    19665587418585919, 19718505248181862, 19771708794238362, 19825200378278432, 19878982347058013,
    19933057072909927, 19987426954093467, 20042094415149750, 20097061907262926, 20152331908627364,
    20207906924820938, 20263789489184519, 18472650605467931, 18519332432850074, 18566250909484430,
    18613407840327501, 18660805048747093, 18708444376757775, 18756327685259983, 18804456854282797,
    18852833783230485, 18901460391132866, 18950338616899575, 18999470419578281, 19048857778616956,
    19098502694130244, 19148407187170027, 19198573300000245, 19249003096376064, 19299698661827468,
    19350662103947355, 19401895552684214, 19453401160639490, 19505181103369698, 19557237579693395,
    19609572812003089, 19662189046582189, 19715088553927078, 19768273629074421, 19821746591933790,
    19875509787625726, 19929565586825331, 19983916386111490, 20038564608321850, 20093512702913649,
    20148763146330515, 20204318442375354, 20260181122589436, 20316353746637811, 20372838902701168,
    20429639207874273, 20486757308571106, 20544195880936834, 20601957631266755, 20660045296432355,
    20718461644314601, 20777209474244648, 20836291617452064, 20895710937520770, 20955470330852812,
    21015572727140145, 21076021089844585, 21136818416686086, 21197967740139529, 21259472127940183,
    21321334683598014, 21383558546921032, 21446146894547862, 21509102940489717, 21572429936681985,
    21636131173545612, 21700209980558496, 21764669726837104, 21829513821728512, 21894745715413101,
    21960368899518121, 22026386907742368, 22092803316492197, 22159621745529110, 22226845858629182,
    22294479364254559, 22362526016237302, 22430989614475832, 22499874005644253, 22569183083914836,
    22638920791693936, 22709091120371656, 22779698111085536, 22850745855498587, 22922238496591989,
    22994180229472766, 23066575302196774, 23139428016607346, 23212742729189936, 23286523851943127,
    23360775853266360, 23435503258864771, 23510710652671516, 23586402677787980, 23662584037442276,
    23739259495966457, 23816433879792854, 23894112078470002, 23972299045698578, 24050999800387839,
    24130219427733010, 24209963080314129, 24290235979216843, 24371043415175662, 24452390749740209,
    24534283416464995, 24616726922123295, 24699726847945672, 24783288850883757, 24867418664899874,
    24952122102283138, 25037405054992656, 25123273496028494, 25209733480831071, 25296791148709681,
    25384452724300845, 25472724519057231, 25561612932767887, 25651124455110560, 25741265667236897,
    25832043243391338, 25923463952564551, 26015534660182261, 26108262329830367, 26201654025017264,
    26295716910974300, 26390458256495346, 26485885435816471, 26582005930536741, 26678827331581209,
    26776357341207168, 26874603775054799, 26973574564243349, 27073277757514040, 27173721523420925,
    27274914152570938, 27376864059914449] : List ℕ).getD t 0 : ℚ) / 10^17

private theorem rows12 : ∀ t ∈ Icc 166 226, inner (cells 1) t ≤ row1 t := by
  decide +kernel

private theorem num12 : value (cells 1) (cells 2) ≤ 0.0041944511538540 := by
  refine (compression (by decide) align2 rows12).trans ?_
  decide +kernel

private theorem rows11 : ∀ t ∈ Icc 108 166, inner (cells 1) t ≤ row1 t := by
  decide +kernel

private theorem num11 : value (cells 1) (cells 1) ≤ 0.0041094157485181 := by
  refine (compression (by decide) align1 rows11).trans ?_
  decide +kernel

private theorem rows01 : ∀ t ∈ Icc 108 166, inner (cells 0) t ≤ row0 t := by
  decide +kernel

private theorem num01 : value (cells 0) (cells 1) ≤ 0.0054201215508710 := by
  refine (compression (by decide) align1 rows01).trans ?_
  decide +kernel

private theorem rows10 : ∀ t ∈ Icc 0 108, inner (cells 1) t ≤ row1 t := by
  decide +kernel

private theorem num10 : value (cells 1) (cells 0) ≤ 0.0072083525201592 := by
  refine (compression (by decide) align0 rows10).trans ?_
  decide +kernel

private theorem rows20 : ∀ t ∈ Icc 0 108, inner (cells 2) t ≤ row2 t := by
  decide +kernel

private theorem num20 : value (cells 2) (cells 0) ≤ 0.0071274568082249 := by
  refine (compression (by decide) align0 rows20).trans ?_
  decide +kernel

private theorem rows21 : ∀ t ∈ Icc 108 166, inner (cells 2) t ≤ row2 t := by
  decide +kernel

private theorem num21 : value (cells 2) (cells 1) ≤ 0.0041309059207621 := by
  refine (compression (by decide) align1 rows21).trans ?_
  decide +kernel

private theorem rows03 : ∀ t ∈ Icc 108 226, inner (cells 0) t ≤ row0 t := by
  decide +kernel

private theorem num03 : value (cells 0) (Ico 36 95) ≤ 0.021641917429029276064 := by
  refine (compression (by decide) align3 rows03).trans ?_
  decide +kernel

/- For three factors the code is 4 times the number of band-0 factors
plus the number of band-1 factors. This separates the seven contributions
except for the intended overlap of 011 with the side term. -/
private def digit (i : ℕ) : ℕ := if i = 0 then 4 else if i = 1 then 1 else 0
private def code (N : ℕ) (t : Finset ℕ) : ℕ := ∑ p ∈ t, digit (Tables.level N p)

private def loss (N : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ t ∈ (early N).powersetCard 3, if P (code N t) then BG17.err N t else 0

private theorem loss_le (hn : threshold ≤ N) (he : Even N) (P : ℕ → Prop) [DecidablePred P] :
    loss N P ≤ 3 * totalErr N := by
  refine le_trans (sum_le_sum fun t _ ↦ ?_) (BM17.error hn he)
  split
  · exact le_rfl
  · exact abs_nonneg _

private theorem local_sieve (hn : threshold ≤ N) (he : Even N) {U : Finset (Finset ℕ)}
    (hs : U ⊆ (early N).powersetCard 3) {P : ℕ → Prop} [DecidablePred P] (hk : ∀ t ∈ U, P (code N t)) :
    (∑ t ∈ U, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤
      (∑ t ∈ U, BG17.main N t) + loss N P := by
  have h : (∑ t ∈ U, BG17.err N t) ≤ loss N P := by
    unfold loss
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun t ht ↦ mem_filter.mpr ⟨hs ht,hk t ht⟩)
      (fun _ _ _ ↦ abs_nonneg _)
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

private theorem code_band {t : Finset ℕ} (ht : t ⊆ J12a.band N i) :
    code N t = t.card * digit i := by
  calc
    _ = ∑ _p ∈ t, digit i := sum_congr rfl fun p hp ↦
      congrArg digit (mem_filter.mp (ht hp)).2
    _ = _ := by rw [sum_const,smul_eq_mul]

private theorem code_rows (hd : Disjoint (J12a.band N i) (J12a.band N j)) :
    ∀ t ∈ (Article169.BQ14.rows (J12a.band N i) (J12a.band N j)).image Article169.BQ14.pack,
      code N t = digit i + 2 * digit j := by
  intro t ht
  obtain ⟨⟨p,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have hpu : p ∉ u := fun h ↦ disjoint_left.mp hd hp (hs h)
  change code N (insert p u) = _
  have heq := code_band hs
  rw [hc] at heq
  unfold code at heq ⊢
  rw [sum_insert hpu,heq,(mem_filter.mp hp).2]

private theorem code_side (N : ℕ) :
    ∀ t ∈ (Article169.BQ14.rows (J12a.band N 0) (other N)).image Article169.BQ14.pack,
      4 ≤ code N t ∧ code N t ≤ 6 := by
  intro t ht
  obtain ⟨⟨p,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have hpu : p ∉ u := fun h ↦ disjoint_left.mp (Article169.BQ14.apart N) hp (hs h)
  have hb : (∑ q ∈ u, digit (Tables.level N q)) ≤ 2 := by
    refine le_trans (sum_le_sum (g := fun _ ↦ (1:ℕ)) fun q hq ↦ ?_) ?_
    · have hq' := mem_sdiff.mp (hs hq)
      have hne : Tables.level N q ≠ 0 := fun hz ↦ hq'.2 (mem_filter.mpr
        ⟨(mem_filter.mp hq'.1).1,hz⟩)
      unfold digit
      rw [ite_eq_right hne]
      split <;> decide
    · simp [hc]
  change 4 ≤ code N (insert p u) ∧ code N (insert p u) ≤ 6
  unfold code
  rw [sum_insert hpu,(mem_filter.mp hp).2,show digit 0 = 4 by decide]
  omega

private theorem price_point (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    3.9504606 * (if 4 ≤ k ∧ k ≤ 6 then x else 0) +
    2.7907340 * (if k = 6 then x else 0) + 9.6261021 * (if k = 9 then x else 0) +
    4.6251575 * (if k = 3 then x else 0) + 0.8343815 * (if k = 1 then x else 0) +
    6.4905886 * (if k = 8 then x else 0) + 3.0540902 * (if k = 2 then x else 0)
      ≤ 9.6261021 * x := by
  by_cases hk : k ≤ 9
  · interval_cases k <;> norm_num <;> linarith only [hx]
  · simp only [ite_eq_right (by omega : ¬ (4 ≤ k ∧ k ≤ 6)),
      ite_eq_right (by omega : k ≠ 6),ite_eq_right (by omega : k ≠ 9),
      ite_eq_right (by omega : k ≠ 3),ite_eq_right (by omega : k ≠ 1),
      ite_eq_right (by omega : k ≠ 8),ite_eq_right (by omega : k ≠ 2)]
    linarith only [hx]

private theorem price_loss (hn : threshold ≤ N) (he : Even N) :
    3.9504606 * loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) +
    2.7907340 * loss N (fun k ↦ k = 6) + 9.6261021 * loss N (fun k ↦ k = 9) +
    4.6251575 * loss N (fun k ↦ k = 3) + 0.8343815 * loss N (fun k ↦ k = 1) +
    6.4905886 * loss N (fun k ↦ k = 8) + 3.0540902 * loss N (fun k ↦ k = 2)
      ≤ 28.8783063 * totalErr N := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (BM17.error hn he)
    (by norm_num : (0:ℝ) ≤ 9.6261021)).trans_eq (by ring))
  simp only [loss,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun t _ ↦ price_point (code N t) (BG17.err N t) (abs_nonneg _)


private theorem mixed_local (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 3)
    (hne : i ≠ j) {v : ℚ} {c : ℝ}
    (hv : value (cells i) (cells j) ≤ v)
    (hv0 : 0 ≤ (v : ℝ)) (hc : 12.902339539813 * (v : ℝ) ≤ 2 * c) :
    Article169.Fine66.tri N i j ≤ c * H N + loss N (fun k ↦ k = digit i + 2 * digit j) := by
  have hs := cover hn hi
  have ht := cover hn hj
  have hd : Disjoint (J12a.band N i) (J12a.band N j) :=
    disjoint_left.mpr fun _ hp hq ↦ hne ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  change Article169.BQ14.moment N (J12a.band N i) (J12a.band N j) ≤ _
  rw [Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  exact (local_sieve hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)
    (P := fun k ↦ k = digit i + 2 * digit j) (code_rows hd)).trans
    (add_le_add (scaled hn he hs ht hd hv hv0 hc) le_rfl)


private theorem side_explicit_local (hn : threshold ≤ N) (he : Even N) :
    BQ14.sideTriples N ≤ 0.13961568348096627 * H N + loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) := by
  have hs := cover hn (by decide : 0 < 3)
  have ht := coverOther hn
  have hd := Article169.BQ14.apart N
  rw [Article169.BQ14.side_eq hn, Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  exact (local_sieve hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)
    (P := fun k ↦ 4 ≤ k ∧ k ≤ 6) (code_side N)).trans
    (add_le_add (scaled hn he hs ht hd num03 (by norm_num) (by norm_num)) le_rfl)

theorem side_explicit (hn : threshold ≤ N) (he : Even N) :
    BQ14.sideTriples N ≤ 0.13961568348096627 * H N + 3 * totalErr N :=
  (side_explicit_local hn he).trans (add_le_add le_rfl (loss_le hn he _))

#print axioms side_explicit
end Article169.R71A09
