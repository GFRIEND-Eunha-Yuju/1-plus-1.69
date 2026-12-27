import Coupled69

/-! Third moments outside the pure first band. Restrict the certified 95-cell
quadrature of R66A10 to exact band intervals. The mixed rectangle argument
follows Route60.Q14 and keeps the two orders of the paired factors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 22000000
open scoped Classical
namespace Article169.R70A16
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
  (([29988689127851118, 30066225296740321, 30144163738648334, 30222507594618798, 30301260038506114,
    30380424277405301, 30460003552088633, 30540001137449187, 30620420342951414, 30701264513088887,
    30782537027849337, 30864241303187127, 30946380791503300, 31028958982133339, 31111979401842789,
    31195445615330889, 31279361225742360, 31363729875187512, 31448555245270822, 31533841057628146,
    31619591074472734, 31705809099150208, 31792498976702686, 31879664594442223, 31967309882533743,
    32055438814587662, 32144055408262375, 32233163725876805, 32322767875033215, 32412872009250478,
    32503480328608009, 32594597080400584, 32686226559804240, 32778373110553490, 32871041125630077,
    32964235047963490, 33057959371143488, 33152218640144860, 33247017452064678, 33342360456872294,
    33438252358172327, 33534697913980922, 33631701937515540, 33729269297998550, 33827404921474925,
    33926113791644308, 34025400950707762, 34125271500229500, 34225730602013905, 34326783478998158,
    34428435416160805, 34530691761446586, 34633557926707875, 34737039388663079, 34841141689872355,
    34945870439731000, 35051231315480912, 35157230063240481, 35263872499053324, 35371164509956257,
    35479112055066920, 35587721166691477, 35696997951452831, 35806948591439790, 35917579345377651,
    36028896549820654, 36140906620366804, 36253616052895536, 36367031424828735, 36481159396415624,
    36596006712042053, 36711580201564727, 36827886781670929, 36944933457264322, 37062727322877392,
    37181275564111154, 37300585459102732, 37420664380021433, 37541519794593984, 37663159267659577,
    37785590462755423, 37908821143733502, 38032859176409242, 38157712530242846, 38283389280054051,
    38409897607771076, 38537245804214565, 38665442270917351, 38794495521980879, 38924414185969150,
    39055207007841081, 39186882850922195, 39319450698916574, 39452919657960037, 39587298958715545,
    39722597958511839, 39858826143526356, 39995993131013513, 40134108671579443, 40273182651504337,
    40413225095113541, 40554246167198634, 40696256175489689, 40839265573180018, 40983284961504681,
    41128325092374121, 41274396871064294, 41421511358964718, 41569679776385908, 41718913505427695,
    41869224092909983, 42020623253367528, 42173122872110399, 42326735008351778, 42481471898404873,
    42637345958950710, 42794369790378647, 42952556180201529, 43111918106547413] : List ℕ).getD (t-108) 0 : ℚ) / 10^17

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

private theorem num03 : value (cells 0) (Ico 36 95) ≤ 0.0216419174290293 := by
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


private theorem tri12_local (hn : threshold ≤ N) (he : Even N) :
    tri N 1 2 ≤ 0.027059116485093 * H N + loss N (fun k ↦ k = 1) :=
  mixed_local hn he (by decide) (by decide) (by decide) num12 (by norm_num) (by norm_num)

theorem tri12 (hn : threshold ≤ N) (he : Even N) :
    tri N 1 2 ≤ 0.027059116485093 * H N + 3 * totalErr N :=
  (tri12_local hn he).trans (add_le_add le_rfl (loss_le hn he _))

private theorem cube1_local (hn : threshold ≤ N) (he : Even N) :
    cube N 1 ≤ 0.008836846216273 * H N + loss N (fun k ↦ k = 3) := by
  have hs := cover hn (by decide : 1 < 3)
  have heq : cube N 1 = ∑ t ∈ (J12a.band N 1).powersetCard 3,
      V04.restricted N ordinary (fun _ => 1) (modulus t) := by
    simp only [cube,BQ16.countAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm (s := (J12a.band N 1).powersetCard 3)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_boole,Article169.Fine66.divisors hs.2.1,card_powersetCard]
  rw [heq]
  have sub : (J12a.band N 1).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs.2.1,hc⟩
  have hk : ∀ t ∈ (J12a.band N 1).powersetCard 3, code N t = 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    rw [code_band h,hc]
    decide
  refine (local_sieve hn he sub (P := fun k ↦ k = 3) hk).trans (add_le_add ?_ le_rfl)
  refine (main_le hn he hs (K := 0.0041094157485181/6) ?_).trans ?_
  · have h := (Rat.cast_le (K := ℝ)).mpr num11
    norm_num at h ⊢
    exact h
  · refine (mul_le_mul_of_nonneg_left (R66A10.scale hn he) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

theorem cube1 (hn : threshold ≤ N) (he : Even N) :
    cube N 1 ≤ 0.008836846216273 * H N + 3 * totalErr N :=
  (cube1_local hn he).trans (add_le_add le_rfl (loss_le hn he _))

private theorem tri01_local (hn : threshold ≤ N) (he : Even N) :
    tri N 0 1 ≤ 0.034966124298198 * H N + loss N (fun k ↦ k = 6) :=
  mixed_local hn he (by decide) (by decide) (by decide) num01 (by norm_num) (by norm_num)

theorem tri01 (hn : threshold ≤ N) (he : Even N) :
    tri N 0 1 ≤ 0.034966124298198 * H N + 3 * totalErr N :=
  (tri01_local hn he).trans (add_le_add le_rfl (loss_le hn he _))

private theorem tri10_local (hn : threshold ≤ N) (he : Even N) :
    tri N 1 0 ≤ 0.046502305868881 * H N + loss N (fun k ↦ k = 9) :=
  mixed_local hn he (by decide) (by decide) (by decide) num10 (by norm_num) (by norm_num)

theorem tri10 (hn : threshold ≤ N) (he : Even N) :
    tri N 1 0 ≤ 0.046502305868881 * H N + 3 * totalErr N :=
  (tri10_local hn he).trans (add_le_add le_rfl (loss_le hn he _))

private theorem tri20_local (hn : threshold ≤ N) (he : Even N) :
    tri N 2 0 ≤ 0.045980433897535 * H N + loss N (fun k ↦ k = 8) :=
  mixed_local hn he (by decide) (by decide) (by decide) num20 (by norm_num) (by norm_num)

theorem tri20 (hn : threshold ≤ N) (he : Even N) :
    tri N 2 0 ≤ 0.045980433897535 * H N + 3 * totalErr N :=
  (tri20_local hn he).trans (add_le_add le_rfl (loss_le hn he _))

private theorem tri21_local (hn : threshold ≤ N) (he : Even N) :
    tri N 2 1 ≤ 0.026649175398349 * H N + loss N (fun k ↦ k = 2) :=
  mixed_local hn he (by decide) (by decide) (by decide) num21 (by norm_num) (by norm_num)

theorem tri21 (hn : threshold ≤ N) (he : Even N) :
    tri N 2 1 ≤ 0.026649175398349 * H N + 3 * totalErr N :=
  (tri21_local hn he).trans (add_le_add le_rfl (loss_le hn he _))

private theorem side_explicit_local (hn : threshold ≤ N) (he : Even N) :
    BQ14.sideTriples N ≤ 0.139615683480967 * H N + loss N (fun k ↦ 4 ≤ k ∧ k ≤ 6) := by
  have hs := cover hn (by decide : 0 < 3)
  have ht := coverOther hn
  have hd := Article169.BQ14.apart N
  rw [Article169.BQ14.side_eq hn, Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
  exact (local_sieve hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)
    (P := fun k ↦ 4 ≤ k ∧ k ≤ 6) (code_side N)).trans
    (add_le_add (scaled hn he hs ht hd num03 (by norm_num) (by norm_num)) le_rfl)

theorem side_explicit (hn : threshold ≤ N) (he : Even N) :
    BQ14.sideTriples N ≤ 0.139615683480967 * H N + 3 * totalErr N :=
  (side_explicit_local hn he).trans (add_le_add le_rfl (loss_le hn he _))

/-- Price all seven non-anchor terms from Tail66 together. The overlap
of the side term with 011 has price 6.7411946, below the price of 001. -/
theorem priced (hn : threshold ≤ N) (he : Even N) :
    3.9504606 * BQ14.sideTriples N +
      2.7907340 * tri N 0 1 + 9.6261021 * tri N 1 0 +
      4.6251575 * cube N 1 + 0.8343815 * tri N 1 2 +
      6.4905886 * tri N 2 0 + 3.0540902 * tri N 2 1 ≤
        1.5400418500957373286401 * H N + 28.8783063 * totalErr N := by
  linarith only [side_explicit_local hn he,tri01_local hn he,tri10_local hn he,
    cube1_local hn he,tri12_local hn he,tri20_local hn he,tri21_local hn he,price_loss hn he]

/-- Same signed balance as Coupled69.net, retaining the pure first-band
moment and the explicit discrepancy. -/
theorem net (hn : threshold ≤ N) (he : Even N) :
    8.135145966779 * H N - 11.1181745 * Base58.triples N - 234.8745327 * totalErr N ≤
      BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  linarith only [Tail66.moments hn, Tail66.reserved hn he, R66A08.anchor hn he,
    R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R66A10.explicit_all hn he, priced hn he, P13.hpos (above hn)]

#print axioms tri12
#print axioms cube1
#print axioms side_explicit
#print axioms priced
#print axioms net
end Article169.R70A16
