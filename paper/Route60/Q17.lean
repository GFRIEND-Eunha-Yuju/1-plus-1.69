import Route60.Base60

/-! The mixed third moment with exactly two first-band marks. The third mark
lies in either of the next two bands. Only the first two coordinates permute. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.BQ17
open Finset Filter Real Sift Duo55 Charge55 Base60
open private Article169.BN17.first_sub Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BN05.edge Article169.BN05.covers Article169.BN05.tile
  Article169.BN05.tile_early Article169.BN05.tile_band from Route58.N05
open private Article169.BP17.Cover Article169.BP17.axis Article169.BP17.quad Article169.BP17.quadQ
  Article169.BP17.node Article169.BP17.loWt Article169.BP17.hiWt
  Article169.BP17.F Article169.BP17.c Article169.BP17.size_bounds
  Article169.BP17.f_nonneg Article169.BP17.window Article169.BP17.cover000
  Article169.BP17.axis_mono Article169.BP17.axis_le Article169.BP17.exchange
  Article169.BP17.quad_mono Article169.BP17.major Article169.BP17.factor from Route59.P17

variable {N p q r : ℕ}

private def marks (N : ℕ) := (J12a.band N 0).powersetCard 2 ×ˢ other N
private def pack (z : Finset ℕ × ℕ) : Finset ℕ := insert z.2 z.1

/-- Each modulus is marked by two distinct primes of label zero and one of label 1 or 2. -/
def family (N : ℕ) := (marks N).image pack

private theorem outside (hr : r ∈ other N) {u : Finset ℕ}
    (hu : u ⊆ J12a.band N 0) : r ∉ u :=
  fun h ↦ (mem_sdiff.mp hr).2 (hu h)

private theorem pack_inj (N : ℕ) : Set.InjOn pack ↑(marks N) := by
  rintro ⟨s,r⟩ hx ⟨t,q⟩ hy h
  obtain ⟨hs,hr⟩ := mem_product.mp (show (s,r) ∈ marks N from hx)
  obtain ⟨ht,hq⟩ := mem_product.mp (show (t,q) ∈ marks N from hy)
  change insert r s = insert q t at h
  have hrq : r = q := by
    have hm : r ∈ insert q t := h ▸ mem_insert_self r s
    exact (mem_insert.mp hm).resolve_right (outside hr (mem_powersetCard.mp ht).1)
  subst q
  have he := congrArg (fun u : Finset ℕ ↦ u.erase r) h
  simp only [erase_insert (outside hr (mem_powersetCard.mp hs).1),
    erase_insert (outside hr (mem_powersetCard.mp ht).1)] at he
  exact Prod.ext he rfl

private theorem pack_sub {z : Finset ℕ × ℕ} (hz : z ∈ marks N) :
    pack z ∈ (early N).powersetCard 3 := by
  obtain ⟨hu,hr⟩ := mem_product.mp hz
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  refine mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mp hr).1
    (hs.trans (Article169.BN17.first_sub N)),?_⟩
  rw [pack,card_insert_of_notMem (outside hr hs),hc]

theorem family_sub (N : ℕ) : family N ⊆ (early N).powersetCard 3 := by
  intro t ht
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  exact pack_sub hz

/-- The subtraction defining b counts precisely the complementary hit set. -/
theorem off_card (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (off N p).card = b N p := by
  let s := (early N).filter fun q ↦ q ∣ N-p
  have sub : Anchor57.start N p ⊆ s := by
    intro q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨Article169.BN17.first_sub N hq,hd⟩
  have eq : off N p = s \ Anchor57.start N p := by
    ext q
    constructor
    · intro hq
      obtain ⟨hu,hd⟩ := mem_filter.mp hq
      obtain ⟨he,hb⟩ := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨he,hd⟩,fun ht ↦ hb (mem_filter.mp ht).1⟩
    · intro hq
      obtain ⟨hu,hb⟩ := mem_sdiff.mp hq
      obtain ⟨he,hd⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,fun ht ↦ hb (mem_filter.mpr ⟨ht,hd⟩)⟩,hd⟩
  rw [eq,card_sdiff_of_subset sub,b,h,BD03.hits_eq hn hp]
  rfl

private theorem dividing (N p : ℕ) :
    (marks N).filter (fun z ↦ modulus (pack z) ∣ N-p) =
      (Anchor57.start N p).powersetCard 2 ×ˢ off N p := by
  ext ⟨s,r⟩
  rw [mem_filter,marks,mem_product,mem_powersetCard,mem_product,mem_powersetCard,
    off,mem_filter]
  constructor
  · rintro ⟨⟨⟨hs,hc⟩,hr⟩,hd⟩
    have hm : (s,r) ∈ marks N := mem_product.mpr ⟨mem_powersetCard.mpr ⟨hs,hc⟩,hr⟩
    have hu := (mem_powersetCard.mp (pack_sub hm)).1
    have hdiv := (Q10.forall_dvd_iff_prod_dvd (pack (s,r)) (N-p)
      (fun q hq ↦ BD05.early_prime N q (hu hq))).mpr hd
    exact ⟨⟨fun q hq ↦ mem_filter.mpr ⟨hs hq,hdiv q (mem_insert_of_mem hq)⟩,hc⟩,
      hr,hdiv r (mem_insert_self _ _)⟩
  · rintro ⟨⟨hs,hc⟩,hr,hd⟩
    have hs' : s ⊆ J12a.band N 0 := hs.trans (filter_subset _ _)
    have hm : (s,r) ∈ marks N := mem_product.mpr ⟨mem_powersetCard.mpr ⟨hs',hc⟩,hr⟩
    have hu := (mem_powersetCard.mp (pack_sub hm)).1
    refine ⟨⟨⟨hs',hc⟩,hr⟩,(Q10.forall_dvd_iff_prod_dvd (pack (s,r)) (N-p)
      (fun q hq ↦ BD05.early_prime N q (hu hq))).mp ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact hd
    · exact (mem_filter.mp (hs hq)).2

/-- Exact transposition from survivors to the restricted three-prime sieve. -/
theorem missed_eq (hn : threshold ≤ N) :
    missed N = ∑ t ∈ family N, V04.restricted N ordinary (fun _ ↦ 1) (modulus t) := by
  rw [family,sum_image (pack_inj N),missed]
  simp only [← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := marks N)]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_boole,dividing,card_product,card_powersetCard,Nat.cast_mul,off_card hn hp]
  rfl

private def box (N : ℕ) := J12a.band N 0 ×ˢ J12a.band N 0 ×ˢ other N

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N 0) (hr : r ∈ other N) (hne : p ≠ q) :
    BG17.main N (insert r {p,q}) ≤
      (T09.X N * Q11.density (small N ordinary)) * Article169.BP17.major N (p,q,r) := by
  have hpr : p ≠ r := fun h ↦ (mem_sdiff.mp hr).2 (h ▸ hp)
  have hqr : q ≠ r := fun h ↦ (mem_sdiff.mp hr).2 (h ▸ hq)
  have ep := Article169.BN17.first_sub N hp
  have eq := Article169.BN17.first_sub N hq
  have er := (mem_sdiff.mp hr).1
  rw [Finset.insert_comm r p {q},Finset.pair_comm r q]
  exact BG17.price_le he ep eq er hne hpr hqr
    (Article169.BP17.factor hn ep eq er hne hpr hqr)

/-- The two ordered representatives differ only by swapping the zero labels.
The diagonal is included only in the nonnegative upper sum. -/
private theorem ordered (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ t ∈ family N, BG17.main N t) ≤
      (T09.X N * Q11.density (small N ordinary)) *
        ∑ z ∈ box N, Article169.BP17.major N z := by
  let X := T09.X N * Q11.density (small N ordinary)
  let f (z : BG17.Triple) := X * Article169.BP17.major N z
  let g (z : BG17.Triple) := (({z.1,z.2.1} : Finset ℕ),z.2.2)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hf : ∀ z ∈ box N, 0 ≤ f z := by
    rintro ⟨p,q,r⟩ hz
    obtain ⟨hp,ht⟩ := mem_product.mp hz
    obtain ⟨hq,hr⟩ := mem_product.mp ht
    have ep := Article169.BN17.first_sub N hp
    have eq := Article169.BN17.first_sub N hq
    have er := (mem_sdiff.mp hr).1
    have h (t : ℕ) (ht : t ∈ early N) := (Article169.BP17.size_bounds hn ht).2
    exact mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg
      (Article169.BP17.f_nonneg (h p ep) (h q eq) (h r er)) (Article169.BN17.ap_nonneg ep))
      (Article169.BN17.ap_nonneg eq)) (Article169.BN17.ap_nonneg er))
  rw [family,sum_image (pack_inj N),mul_sum,mul_sum]
  refine le_trans (b := ∑ t ∈ marks N, ∑ z ∈ box N with g z = t, f z) (sum_le_sum ?_) ?_
  · rintro ⟨s,r⟩ ht
    obtain ⟨hs,hr⟩ := mem_product.mp ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q,r),(q,p,r)} ⊆ (box N).filter (fun z ↦ g z = ({p,q},r)) := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_product.mpr ⟨hq,hr⟩⟩,rfl⟩
      · rw [mem_singleton.mp hz]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,mem_product.mpr ⟨hp,hr⟩⟩,
          Prod.ext (Finset.pair_comm q p) rfl⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub
      (fun z hz _ ↦ hf z (mem_filter.mp hz).1))
    rw [sum_pair (show (p,q,r) ≠ (q,p,r) by simp [hpq]),two_mul]
    refine add_le_add (point hn he hp hq hr hpq) ?_
    rw [Finset.pair_comm p q]
    exact point hn he hq hp hr hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z hz _ ↦ hf z hz

/- The first three windows are reserved for the first band. -/
private theorem side_cover (hn : threshold ≤ N) (hr : r ∈ other N) :
    ∃ i ∈ Ico 3 9, r ∈ Article169.BN05.tile N i := by
  obtain ⟨her,hnot⟩ := mem_sdiff.mp hr
  obtain ⟨i,hi,ht⟩ := Article169.BN05.covers hn her
  have hi' := mem_range.mp hi
  have hb := Article169.BN05.tile_band hn hi' ht
  refine ⟨i,mem_Ico.mpr ⟨?_,hi'⟩,ht⟩
  by_contra h
  rw [show i/3 = 0 by omega] at hb
  exact hnot hb

private def sideQuad (f : ℝ → ℝ) :=
  ∑ i ∈ Ico 3 9, ((Article169.BP17.loWt i : ℝ) * f (Article169.BP17.node i) +
    (Article169.BP17.hiWt i : ℝ) * f (Article169.BP17.node (i+1)))

private def sideQuadQ (f : ℚ → ℚ) :=
  ∑ i ∈ Ico 3 9, (Article169.BP17.loWt i * f (Article169.BN05.edge i) +
    Article169.BP17.hiWt i * f (Article169.BN05.edge (i+1)))

private def valueQ : ℚ :=
  Article169.BP17.quadQ 3 fun x ↦ Article169.BP17.quadQ 3 fun y ↦ sideQuadQ fun z ↦
    3.562588 * (100/1149) / (0.499899 - (x+y+z)) + 1/10^6

private theorem numeric : valueQ ≤ 2 * 0.007172039043021 := by decide +kernel

private theorem side_le (hn : threshold ≤ N) {x y : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) :
    Article169.BP17.axis N (other N) (Article169.BP17.F x y) ≤
      sideQuad (Article169.BP17.F x y) := by
  let g (r : ℕ) := Article169.BP17.F x y (V04.size N r) * Z13.a r
  have hg (r : ℕ) (hr : r ∈ early N) : 0 ≤ g r :=
    mul_nonneg (Article169.BP17.f_nonneg hx hy (Article169.BP17.size_bounds hn hr).2)
      (Article169.BN17.ap_nonneg hr)
  calc
    _ ≤ ∑ r ∈ other N, ∑ i ∈ Ico 3 9, if r ∈ Article169.BN05.tile N i then g r else 0 := by
      refine sum_le_sum fun r hr ↦ ?_
      obtain ⟨j,hj,ht⟩ := side_cover hn hr
      have h := single_le_sum (s := Ico 3 9)
        (f := fun i ↦ if r ∈ Article169.BN05.tile N i then g r else 0)
        (fun i _ ↦ ite_nonneg (hg r (mem_sdiff.mp hr).1) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi ↦ ?_
      have hi' := (mem_Ico.mp hi).2
      rw [← sum_filter]
      refine le_trans ?_ (Article169.BP17.window hn hi' hx hy)
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p hp _ ↦ hg p (Article169.BN05.tile_early hn hi' hp))

local notation "Axis17" => Article169.BP17.axis
local notation "Quad17" => Article169.BP17.quad
local notation "F17" => Article169.BP17.F

/-- Integrate the two anchor coordinates first. Only the last integration
uses the complementary six windows. -/
private theorem integrated (hn : threshold ≤ N) :
    Axis17 N (other N) (fun z ↦ Axis17 N (J12a.band N 0)
      (fun y ↦ Axis17 N (J12a.band N 0) (F17 z y))) ≤ (valueQ : ℝ) := by
  have ha := Article169.BP17.cover000 hn
  have hb : Article169.BP17.Cover N (other N) 9 :=
    ⟨le_rfl,fun _ hr ↦ (mem_sdiff.mp hr).1,
      fun _ hr ↦ Article169.BN05.covers hn (mem_sdiff.mp hr).1⟩
  have flip (x y z : ℝ) : F17 x y z = F17 x z y := by
    unfold Article169.BP17.F
    rw [add_right_comm x y z]
  have turn (x y z : ℝ) : F17 x y z = F17 z x y := by
    unfold Article169.BP17.F
    rw [add_comm (x+y) z,← add_assoc]
  calc
    _ ≤ Axis17 N (other N) (fun z ↦ Axis17 N (J12a.band N 0)
        (fun y ↦ Quad17 3 (F17 z y))) :=
      Article169.BP17.axis_mono hb hn fun z hz ↦ Article169.BP17.axis_mono ha hn fun y hy ↦
        Article169.BP17.axis_le hn ha hz hy
    _ ≤ Axis17 N (other N) (fun z ↦ Quad17 3 (fun x ↦ Quad17 3 (F17 z x))) := by
      refine Article169.BP17.axis_mono hb hn fun z hz ↦ ?_
      rw [Article169.BP17.exchange]
      refine Article169.BP17.quad_mono ha.1 fun x hx ↦ ?_
      rw [show (fun y ↦ F17 z y x) = F17 z x from funext fun y ↦ flip z y x]
      exact Article169.BP17.axis_le hn ha hz hx
    _ ≤ Quad17 3 (fun x ↦ Quad17 3 (fun y ↦ sideQuad (F17 x y))) := by
      rw [Article169.BP17.exchange N (other N) 3 (fun z x ↦ Quad17 3 (F17 z x))]
      refine Article169.BP17.quad_mono ha.1 fun x hx ↦ ?_
      rw [Article169.BP17.exchange]
      refine Article169.BP17.quad_mono ha.1 fun y hy ↦ ?_
      rw [show (fun z ↦ F17 z x y) = F17 x y from funext fun z ↦ (turn x y z).symm]
      exact side_le hn hx hy
    _ = _ := by
      unfold valueQ Article169.BP17.quadQ Article169.BP17.quad sideQuadQ sideQuad
        Article169.BP17.F Article169.BP17.c ordinary Article169.BP17.node
      push_cast
      norm_num only [Rat.cast_ofScientific]

private theorem box_le (hn : threshold ≤ N) :
    (∑ z ∈ box N, Article169.BP17.major N z) ≤ 2 * 0.007172039043021 := by
  have h := (Rat.cast_le (K := ℝ)).mpr numeric
  have h' : (valueQ:ℝ) ≤ 2 * 0.007172039043021 := by
    norm_num at h ⊢
    exact h
  refine le_trans (le_of_eq ?_) ((integrated hn).trans h')
  simp only [box,sum_product,Article169.BP17.axis,sum_mul]
  rw [sum_comm (s := other N)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_comm (s := other N)]
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
  simp only [Article169.BP17.major,Article169.BP17.F]
  rw [add_comm (V04.size N p + V04.size N q) (V04.size N r),← add_assoc]
  ring

/-- Integrated price of the unordered mixed family. -/
theorem main_missed (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ family N, BG17.main N t) ≤
      0.007172039043021 * (T09.X N * Q11.density (small N ordinary)) := by
  have hX := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  linarith only [ordered hn he,mul_le_mul_of_nonneg_left (box_le hn) hX]

/-- The whole family uses one absolute discrepancy estimate. -/
theorem missed_sieve (hn : threshold ≤ N) (he : Even N) :
    missed N ≤ (∑ t ∈ family N, BG17.main N t) + 3 * totalErr N := by
  rw [missed_eq hn]
  exact BM17.sieve hn he (family_sub N)

private theorem density_product (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) ≤
      (1.000001 * (1.12291902 / ordinary)) * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hu := BD10.density_upper hn he (by norm_num [ordinary] : 0.01 ≤ ordinary)
    (by norm_num [ordinary])
  refine (mul_le_mul (BL01.mass_le hn) ((le_div_iff₀ hl).mpr hu)
    (positive_density he ordinary).le (by positivity)).trans_eq ?_
  unfold H
  ring

/-- Explicit bound for actual even N, before the uniform discrepancy estimate. -/
theorem missed_explicit (hn : threshold ≤ N) (he : Even N) :
    missed N ≤ 0.092536175462 * H N + 3 * totalErr N := by
  refine (missed_sieve hn he).trans (add_le_add ((main_missed hn he).trans ?_) le_rfl)
  refine (mul_le_mul_of_nonneg_left (density_product hn he) (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [ordinary]) (P13.hpos (above hn)).le

theorem missed_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    missed N ≤ 0.092536175463 * H N := by
  linarith only [missed_explicit hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → missed N ≤ 0.092536175463 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact missed_bound hn he hb

end Article169.BQ17
