import Route60.Base60

/-! Third moments for two disjoint families of early primes. Only the
two prime divisors in the repeated family can be interchanged. Integrate
the mixed rectangles directly on the nine windows of the pair estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.BQ14
open Finset Sift Duo55 Base60 Charge55
open private Article169.BN05.tile Article169.BN05.tile_band Article169.BN05.covers
  Article169.BN05.tile_early from Route58.N05
open private Article169.BN17.first_sub Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.axis Article169.BP17.F Article169.BP17.c
  Article169.BP17.node Article169.BP17.loWt Article169.BP17.hiWt Article169.BP17.weights
  Article169.BP17.window Article169.BP17.factor Article169.BP17.size_bounds
  Article169.BP17.f_nonneg from Route59.P17
open private Article169.BN05.edge from Route58.N05
variable {N p : ℕ} {S T I J : Finset ℕ}

def sideTriples (N : ℕ) := ∑ p ∈ V20.survivors N, (a N p : ℝ) * ((b N p).choose 2 : ℝ)

private theorem first (N : ℕ) : J12a.band N 0 ⊆ early N :=
  Article169.BN17.first_sub N

private theorem off_card (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (off N p).card = b N p := by
  have sub : Anchor57.start N p ⊆ (early N).filter fun q => q ∣ N-p :=
    fun _ hq => mem_filter.mpr ⟨first N (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  rw [b,h,BD03.hits_eq hn hp,a,← card_sdiff_of_subset sub]
  congr 1
  ext q
  simp only [off,other,Anchor57.start,mem_sdiff,mem_filter]
  tauto

private def rows (S T : Finset ℕ) := S ×ˢ T.powersetCard 2
private def pack (x : ℕ × Finset ℕ) := insert x.1 x.2

private theorem unique (hd : Disjoint S T) : Set.InjOn pack ↑(rows S T) := by
  rintro ⟨r,t⟩ hx ⟨s,u⟩ hy he
  obtain ⟨hr,ht⟩ := mem_product.mp hx
  obtain ⟨hs,hu⟩ := mem_product.mp hy
  change insert r t = insert s u at he
  have h : r = s := by
    have hm : r ∈ insert s u := he ▸ mem_insert_self r t
    exact (mem_insert.mp hm).resolve_right fun h =>
      (disjoint_left.mp hd hr) ((mem_powersetCard.mp hu).1 h)
  subst s
  have ht' : r ∉ t := fun h => (disjoint_left.mp hd hr) ((mem_powersetCard.mp ht).1 h)
  have hu' : r ∉ u := fun h => (disjoint_left.mp hd hr) ((mem_powersetCard.mp hu).1 h)
  have he' := congrArg (fun v : Finset ℕ => v.erase r) he
  simpa only [erase_insert ht',erase_insert hu',Prod.mk.injEq,true_and] using he'

private theorem support (hs₀ : S ⊆ early N) (ht₀ : T ⊆ early N) (hd : Disjoint S T) :
    (rows S T).image pack ⊆ (early N).powersetCard 3 := by
  intro t ht
  obtain ⟨⟨r,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hr,hu⟩ := mem_product.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  have hne : r ∉ u := fun h => (disjoint_left.mp hd hr) (hs h)
  exact mem_powersetCard.mpr ⟨insert_subset (hs₀ hr) (hs.trans ht₀),
    by change (insert r u).card = 3; rw [card_insert_of_notMem hne,hc]⟩

private theorem row_hits (hs₀ : S ⊆ early N) (ht₀ : T ⊆ early N)
    (hd₀ : Disjoint S T) (p : ℕ) :
    ((rows S T).filter fun x => modulus (pack x) ∣ N-p) =
      (S.filter fun r => r ∣ N-p) ×ˢ (T.filter fun r => r ∣ N-p).powersetCard 2 := by
  ext ⟨r,t⟩
  rw [mem_filter,mem_product,mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨hx,hd⟩
    obtain ⟨hr,ht⟩ := mem_product.mp hx
    have sub := (mem_powersetCard.mp (support hs₀ ht₀ hd₀ (mem_image_of_mem pack hx))).1
    have hall := (Q10.forall_dvd_iff_prod_dvd _ (N-p)
      (fun q hq => BD05.early_prime N q (sub hq))).mpr hd
    exact ⟨⟨hr,hall r (mem_insert_self r t)⟩,fun q hq => mem_filter.mpr
      ⟨(mem_powersetCard.mp ht).1 hq,hall q (mem_insert_of_mem hq)⟩,(mem_powersetCard.mp ht).2⟩
  · rintro ⟨⟨hr,hd⟩,ht,hc⟩
    have hx : (r,t) ∈ rows S T :=
      mem_product.mpr ⟨hr,mem_powersetCard.mpr ⟨ht.trans (filter_subset _ _),hc⟩⟩
    have sub := (mem_powersetCard.mp (support hs₀ ht₀ hd₀ (mem_image_of_mem pack hx))).1
    refine ⟨hx,(Q10.forall_dvd_iff_prod_dvd _ (N-p)
      (fun q hq => BD05.early_prime N q (sub hq))).mp ?_⟩
    intro q hq
    rcases mem_insert.mp hq with hq|hq
    · exact hq.symm ▸ hd
    · exact (mem_filter.mp (ht hq)).2

private def moment (N : ℕ) (S T : Finset ℕ) :=
  ∑ p ∈ V20.survivors N, ((S.filter fun r => r ∣ N-p).card : ℝ) *
    (((T.filter fun r => r ∣ N-p).card.choose 2) : ℝ)

private theorem transpose (hs : S ⊆ early N) (ht : T ⊆ early N) (hd : Disjoint S T) :
    moment N S T =
      ∑ t ∈ (rows S T).image pack, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  rw [sum_image (unique hd)]
  simp only [moment,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := rows S T)]
  refine sum_congr rfl fun p _ => ?_
  simp only [sum_boole]
  rw [row_hits hs ht hd,card_product,card_powersetCard,Nat.cast_mul]

/-- Two orderings of an unordered pair, with diagonal terms only in the majorant. -/
private theorem twice (S : Finset ℕ) (m : Finset ℕ → ℝ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ f x y)
    (hm : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → m {x,y} ≤ f x y) :
    2 * (∑ t ∈ S.powersetCard 2, m t) ≤ ∑ x ∈ S, ∑ y ∈ S, f x y := by
  let g (z : ℕ × ℕ) := ({z.1,z.2} : Finset ℕ)
  let w (z : ℕ × ℕ) := f z.1 z.2
  have pos (z : ℕ × ℕ) (hz : z ∈ S ×ˢ S) : 0 ≤ w z :=
    hf _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ S.powersetCard 2,
      ∑ z ∈ S ×ˢ S with g z = t, w z) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    have hx := hs (mem_insert_self _ _)
    have hy := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(x,y),(y,x)} ⊆ (S ×ˢ S).filter (fun z => g z = {x,y}) := by
      intro z hz
      rcases mem_insert.mp hz with h|h
      · subst z
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩
      · rw [mem_singleton.mp h]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,pair_comm y x⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun z hz _ => pos z (mem_filter.mp hz).1)
    rw [sum_pair (by simp [hxy] : (x,y) ≠ (y,x)),two_mul]
    exact add_le_add (hm x hx y hy hxy) (by rw [pair_comm]; exact hm y hy x hx hxy.symm)
  · rw [sum_fiberwise_eq_sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z hz _ => pos z hz).trans_eq ?_
    rw [sum_product]

private def Cover (N : ℕ) (S I : Finset ℕ) : Prop :=
  I ⊆ range 9 ∧ S ⊆ early N ∧ ∀ p ∈ S, ∃ i ∈ I, p ∈ Article169.BN05.tile N i

private theorem first_cover (hn : threshold ≤ N) : Cover N (J12a.band N 0) (range 3) := by
  refine ⟨range_mono (by decide),first N,fun p hp => ?_⟩
  obtain ⟨j,hj,ht⟩ := Article169.BN05.covers hn (first N hp)
  have hl := (mem_filter.mp (Article169.BN05.tile_band hn (mem_range.mp hj) ht)).2
  have hu := (mem_filter.mp hp).2
  exact ⟨j,mem_range.mpr (by omega),ht⟩

private theorem other_cover (hn : threshold ≤ N) : Cover N (other N) (range 9 \ range 3) := by
  refine ⟨sdiff_subset,sdiff_subset,fun p hp => ?_⟩
  obtain ⟨he,hz⟩ := mem_sdiff.mp hp
  obtain ⟨j,hj,ht⟩ := Article169.BN05.covers hn he
  refine ⟨j,mem_sdiff.mpr ⟨hj,fun h => hz ?_⟩,ht⟩
  have hu := Article169.BN05.tile_band hn (mem_range.mp hj) ht
  rw [Nat.div_eq_of_lt (mem_range.mp h)] at hu
  exact hu

private def quad (I : Finset ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ I, ((Article169.BP17.loWt i : ℝ) * f (Article169.BP17.node i) +
    (Article169.BP17.hiWt i : ℝ) * f (Article169.BP17.node (i+1)))

private def quadQ (I : Finset ℕ) (f : ℚ → ℚ) : ℚ :=
  ∑ i ∈ I, (Article169.BP17.loWt i * f (Article169.BN05.edge i) +
    Article169.BP17.hiWt i * f (Article169.BN05.edge (i+1)))

private def value (I J : Finset ℕ) : ℚ :=
  quadQ J fun z => quadQ J fun y => quadQ I fun x =>
    3.562588 * (100/1149) / (0.499899 - (z+y+x)) + 1/10^6

private theorem one_two : value (range 3) (range 9 \ range 3) ≤ 0.021655969684812 := by
  decide +kernel

private theorem two_one : value (range 9 \ range 3) (range 3) ≤ 0.014344078086042 := by
  decide +kernel

private theorem axis_bound (hn : threshold ≤ N) (hs : Cover N S I)
    {x y : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) :
    Article169.BP17.axis N S (Article169.BP17.F x y) ≤ quad I (Article169.BP17.F x y) := by
  let g (p : ℕ) := Article169.BP17.F x y (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ early N) : 0 ≤ g p :=
    mul_nonneg (Article169.BP17.f_nonneg hx hy (Article169.BP17.size_bounds hn hp).2)
      (Article169.BN17.ap_nonneg hp)
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ I, if p ∈ Article169.BN05.tile N i then g p else 0 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have hu := single_le_sum (s := I)
        (f := fun i => if p ∈ Article169.BN05.tile N i then g p else 0)
        (fun _ _ => ite_nonneg (hg p (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at hu
      exact hu
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp (hs.1 hi)
      rw [← sum_filter]
      refine le_trans ?_ (Article169.BP17.window hn hi' hx hy)
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
        (fun p hp _ => hg p (Article169.BN05.tile_early hn hi' hp))

private theorem axis_mono (hn : threshold ≤ N) (hs : Cover N S I) {f g : ℝ → ℝ}
    (hh : ∀ x, x ≤ 0.1345 → f x ≤ g x) :
    Article169.BP17.axis N S f ≤ Article169.BP17.axis N S g :=
  sum_le_sum fun _ hp => mul_le_mul_of_nonneg_right
    (hh _ (Article169.BP17.size_bounds hn (hs.2.1 hp)).2)
    (Article169.BN17.ap_nonneg (hs.2.1 hp))

private theorem quad_mono (hi : I ⊆ range 9) {f g : ℝ → ℝ}
    (hh : ∀ x, x ≤ 0.1345 → f x ≤ g x) : quad I f ≤ quad I g := by
  refine sum_le_sum fun i h => ?_
  obtain ⟨_,hl,hu,ha,hb⟩ := Article169.BP17.weights (mem_range.mp (hi h))
  exact add_le_add (mul_le_mul_of_nonneg_left (hh _ ha) hl)
    (mul_le_mul_of_nonneg_left (hh _ hb) hu)

private theorem exchange (N : ℕ) (S I : Finset ℕ) (f : ℝ → ℝ → ℝ) :
    Article169.BP17.axis N S (fun x => quad I (f x)) =
      quad I (fun y => Article169.BP17.axis N S (fun x => f x y)) := by
  unfold Article169.BP17.axis quad
  simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
  rw [sum_comm]

private theorem integrated (hn : threshold ≤ N) (hs : Cover N S I) (ht : Cover N T J) :
    Article169.BP17.axis N S (fun x =>
      Article169.BP17.axis N T (fun y => Article169.BP17.axis N T (Article169.BP17.F x y))) ≤
      (value I J : ℝ) := by
  have flip (x y z : ℝ) : Article169.BP17.F x y z = Article169.BP17.F x z y := by
    unfold Article169.BP17.F
    rw [add_right_comm x y z]
  have turn (x y z : ℝ) : Article169.BP17.F x y z = Article169.BP17.F z x y := by
    unfold Article169.BP17.F
    rw [add_comm (x+y) z,← add_assoc]
  calc
    _ ≤ Article169.BP17.axis N S (fun x =>
        Article169.BP17.axis N T (fun y => quad J (Article169.BP17.F x y))) :=
      axis_mono hn hs fun x hx => axis_mono hn ht fun y hy => axis_bound hn ht hx hy
    _ ≤ Article169.BP17.axis N S (fun x =>
        quad J (fun z => quad J (Article169.BP17.F x z))) := by
      refine axis_mono hn hs fun x hx => ?_
      rw [exchange]
      refine quad_mono ht.1 fun z hz => ?_
      rw [show (fun y => Article169.BP17.F x y z) = Article169.BP17.F x z from
        funext fun y => flip x y z]
      exact axis_bound hn ht hx hz
    _ ≤ quad J (fun z => quad J (fun y => quad I (Article169.BP17.F z y))) := by
      rw [exchange N S J (fun x z => quad J (Article169.BP17.F x z))]
      refine quad_mono ht.1 fun z hz => ?_
      rw [exchange]
      refine quad_mono ht.1 fun y hy => ?_
      rw [show (fun x => Article169.BP17.F x z y) = Article169.BP17.F z y from
        funext fun x => (turn z y x).symm]
      exact axis_bound hn hs hz hy
    _ = _ := by
      unfold value quadQ quad Article169.BP17.F Article169.BP17.c ordinary Article169.BP17.node
      push_cast
      norm_num only [Rat.cast_ofScientific]

private def mainSum (N : ℕ) (S T : Finset ℕ) :=
  ∑ t ∈ (rows S T).image pack, BG17.main N t

/-- Insert the paired coordinates in both orders, then apply the
product-level sieve majorant while retaining the singleton coordinate. -/
private theorem rectangle (hn : threshold ≤ N) (he : Even N)
    (hs : Cover N S I) (ht : Cover N T J) (hd : Disjoint S T) :
    2 * mainSum N S T ≤ (T09.X N * Q11.density (small N ordinary)) * (value I J : ℝ) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integrated hn hs ht) hX)
  rw [mainSum,sum_image (unique hd),rows,sum_product,mul_sum]
  unfold Article169.BP17.axis
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  let w (q r : ℕ) := X * (Article169.BP17.F (V04.size N p) (V04.size N q) (V04.size N r) *
    Z13.a p * Z13.a q * Z13.a r)
  have hp' := hs.2.1 hp
  have hw (q : ℕ) (hq : q ∈ T) (r : ℕ) (hr : r ∈ T) : 0 ≤ w q r := by
    have hq' := ht.2.1 hq
    have hr' := ht.2.1 hr
    have hf := Article169.BP17.f_nonneg (Article169.BP17.size_bounds hn hp').2
      (Article169.BP17.size_bounds hn hq').2 (Article169.BP17.size_bounds hn hr').2
    exact mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg hf
      (Article169.BN17.ap_nonneg hp')) (Article169.BN17.ap_nonneg hq'))
        (Article169.BN17.ap_nonneg hr'))
  refine le_trans (twice T (fun t => BG17.main N (insert p t)) w hw ?_) ?_
  · intro q hq r hr hqr
    have hpq : p ≠ q := fun h => disjoint_left.mp hd hp (h.symm ▸ hq)
    have hpr : p ≠ r := fun h => disjoint_left.mp hd hp (h.symm ▸ hr)
    exact BG17.price_le he hp' (ht.2.1 hq) (ht.2.1 hr) hpq hpr hqr
      (Article169.BP17.factor hn hp' (ht.2.1 hq) (ht.2.1 hr) hpq hpr hqr)
  · simp only [sum_mul,mul_sum]
    refine le_of_eq (sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_)
    unfold w
    ring

private theorem scaled (hn : threshold ≤ N) (he : Even N)
    (hs : Cover N S I) (ht : Cover N T J) (hd : Disjoint S T) {v : ℚ} {c : ℝ}
    (hv : value I J ≤ v) (hv0 : 0 ≤ (v : ℝ)) (hc : 12.902353 * (v : ℝ) ≤ 2 * c) :
    mainSum N S T ≤ c * H N := by
  have hX := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h₁ := (rectangle hn he hs ht hd).trans
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hv) hX)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (Integrated56.product hn he) hv0)
  linarith only [h₂,mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le]

private theorem apart (N : ℕ) : Disjoint (J12a.band N 0) (other N) :=
  disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁

private theorem side_main (hn : threshold ≤ N) (he : Even N) :
    mainSum N (J12a.band N 0) (other N) ≤ 0.139706482716 * H N :=
  scaled hn he (first_cover hn) (other_cover hn) (apart N) one_two (by norm_num) (by norm_num)

private theorem missed_main (hn : threshold ≤ N) (he : Even N) :
    mainSum N (other N) (J12a.band N 0) ≤ 0.092536179463 * H N :=
  scaled hn he (other_cover hn) (first_cover hn) (apart N).symm two_one (by norm_num) (by norm_num)

private theorem side_eq (hn : threshold ≤ N) :
    sideTriples N = moment N (J12a.band N 0) (other N) := by
  refine sum_congr rfl fun p hp => ?_
  change (a N p : ℝ) * ((b N p).choose 2 : ℝ) =
    (a N p : ℝ) * ((off N p).card.choose 2 : ℝ)
  rw [off_card hn hp]

private theorem missed_eq (hn : threshold ≤ N) :
    missed N = moment N (other N) (J12a.band N 0) := by
  refine sum_congr rfl fun p hp => ?_
  change ((a N p).choose 2 : ℝ) * (b N p : ℝ) =
    ((off N p).card : ℝ) * ((a N p).choose 2 : ℝ)
  rw [off_card hn hp,mul_comm]

private theorem side_sub (N : ℕ) : other N ⊆ early N := sdiff_subset

/-- One first-band prime and two other early primes. -/
theorem side_explicit (hn : threshold ≤ N) (he : Even N) :
    sideTriples N ≤ 0.139706482716 * H N + 3 * totalErr N := by
  rw [side_eq hn,transpose (first N) (side_sub N) (apart N)]
  exact (BM17.sieve hn he (support (first N) (side_sub N) (apart N))).trans
    (add_le_add (side_main hn he) le_rfl)

/-- The other orientation uses the same rectangle proof. -/
theorem missed_explicit (hn : threshold ≤ N) (he : Even N) :
    missed N ≤ 0.092536179463 * H N + 3 * totalErr N := by
  rw [missed_eq hn,transpose (side_sub N) (first N) (apart N).symm]
  exact (BM17.sieve hn he (support (side_sub N) (first N) (apart N).symm)).trans
    (add_le_add (missed_main hn he) le_rfl)

theorem side_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ V20.survivors N, (a N p : ℝ) * ((b N p).choose 2 : ℝ)) ≤
      0.139706482717 * H N := by
  change sideTriples N ≤ _
  linarith only [side_explicit hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem missed_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    missed N ≤ 0.092536179464 * H N := by
  linarith only [missed_explicit hn he,Band55.small_error hn hb,P13.hpos (above hn)]

private theorem separate (hd : Disjoint S T) :
    Disjoint ((rows S T).image pack) ((rows T S).image pack) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨⟨r,t⟩,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨⟨s,u⟩,hy,he⟩ := mem_image.mp hw
  change insert s u = insert r t at he
  obtain ⟨ht,_⟩ := mem_powersetCard.mp (mem_product.mp hx).2
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp (mem_product.mp hy).2
  have sub : u ⊆ {r} := by
    intro q hq
    have h : q ∈ insert r t := by
      rw [← he]
      exact mem_insert_of_mem hq
    exact mem_singleton.mpr ((mem_insert.mp h).resolve_right
      fun hqt => disjoint_left.mp hd (hu hq) (ht hqt))
  have hl := card_le_card sub
  rw [hc,card_singleton] at hl
  omega

/-- The two types of mixed triples are disjoint. One application of the
distribution estimate covers both orientations. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    sideTriples N + missed N ≤ 0.232242662179 * H N + 3 * totalErr N := by
  have hs := support (first N) (side_sub N) (apart N)
  have ht := support (side_sub N) (first N) (apart N).symm
  have hu := BM17.sieve hn he (union_subset hs ht)
  rw [sum_union (separate (apart N)),sum_union (separate (apart N))] at hu
  rw [side_eq hn,missed_eq hn,transpose (first N) (side_sub N) (apart N),
    transpose (side_sub N) (first N) (apart N).symm]
  refine hu.trans (add_le_add ?_ le_rfl)
  exact (add_le_add (side_main hn he) (missed_main hn he)).trans_eq (by ring)

/-- Nonnegative prices pay the larger coefficient on the common error. -/
theorem priced (hn : threshold ≤ N) (he : Even N) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * sideTriples N + v * missed N ≤
      (0.139706482716 * u + 0.092536179463 * v) * H N + 3 * max u v * totalErr N := by
  rcases le_total u v with h|h
  · rw [max_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left (joint hn he) hu,
      mul_le_mul_of_nonneg_left (missed_explicit hn he) (sub_nonneg.mpr h)]
  · rw [max_eq_left h]
    linarith only [mul_le_mul_of_nonneg_left (joint hn he) hv,
      mul_le_mul_of_nonneg_left (side_explicit hn he) (sub_nonneg.mpr h)]

/-- The surplus of the doubled mixed triple count beyond the actual
mixed pairs vanishes for a ≤ 2. It starts at 3b for a = 3. -/
def correction (N : ℕ) :=
  ∑ p ∈ V20.survivors N, (a N p : ℝ) * ((a N p - 2 : ℕ) : ℝ) * (b N p : ℝ)

theorem correction_nonneg (N : ℕ) : 0 ≤ correction N :=
  sum_nonneg fun _ _ => by positivity

/-- Exact cost of the other marks on all complements with at least two
first-band divisors, retaining both nonnegative overcounts. -/
theorem other_count (N : ℕ) :
    2 * (∑ p ∈ V20.survivors N with 2 ≤ a N p, (b N p : ℝ)) + correction N +
      (∑ p ∈ V20.survivors N, ((a N p - 2 : ℕ) : ℝ) * (b N p : ℝ)) = 2 * missed N := by
  rw [sum_filter,correction,missed,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases ha : 2 ≤ a N p
  · rw [ite_eq_left ha,Nat.cast_sub ha,Nat.cast_choose_two]
    push_cast
    ring
  rw [ite_eq_right ha,Nat.choose_eq_zero_of_lt (lt_of_not_ge ha),
    Nat.sub_eq_zero_of_le (le_of_not_ge ha)]
  simp

theorem other_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ V20.survivors N with 2 ≤ a N p, (b N p : ℝ)) + correction N / 2 ≤
      0.092536179464 * H N := by
  have hx : 0 ≤ ∑ p ∈ V20.survivors N, ((a N p - 2 : ℕ) : ℝ) * (b N p : ℝ) :=
    sum_nonneg fun _ _ => by positivity
  linarith only [other_count N,hx,missed_bound hn he hb]

private theorem corrected_eq (N : ℕ) :
    mixed N + correction N =
      (∑ p ∈ V20.survivors N, if a N p = 1 then (b N p : ℝ) else 0) + 2 * missed N := by
  rw [mixed,correction,missed,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases ha : 2 ≤ a N p
  · rw [ite_eq_right (by omega : a N p ≠ 1),Nat.cast_sub ha,Nat.cast_choose_two]
    push_cast
    ring
  rcases (show a N p = 0 ∨ a N p = 1 by omega) with h|h <;> norm_num [h,Nat.choose]

open private Article169.BN16.length_le from Route58.N16

/-- Retain the exact nonnegative correction on the full pool. Only points
with a single first-band divisor contribute to the exceptional error. -/
theorem corrected (hn : threshold ≤ N) :
    mixed N + correction N ≤ hitsOne N + 2 * missed N + 22 * (H N / 10^150) := by
  let f (p : ℕ) : ℝ := if a N p = 1 then (b N p : ℝ) else 0
  have hx : (∑ p ∈ V20.survivors N \ Base57.clean N, f p) ≤
      11 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hl : h N p ≤ 11 :=
      (List.length_filter_le _ _).trans (Article169.BN16.length_le (mem_sdiff.mp hp).1)
    unfold f
    split
    · exact_mod_cast (show b N p ≤ 11 from (Nat.sub_le _ _).trans hl)
    · norm_num
  have sub : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hc : (∑ p ∈ Base57.clean N, f p) = hitsOne N := by
    rw [hitsOne,Base59.single,sum_filter]
    rfl
  rw [sum_sdiff_eq_sub sub,hc] at hx
  rw [corrected_eq]
  change (∑ p ∈ V20.survivors N, f p) + 2 * missed N ≤ _
  linarith only [hx,BN09.exceptional_card hn]

theorem hits_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    mixed N - 0.185072358927 * H N + correction N ≤ hitsOne N := by
  linarith only [corrected hn,missed_explicit hn he,Band55.small_error hn hb,P13.hpos (above hn)]

end Article169.BQ14
