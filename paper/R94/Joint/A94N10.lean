import Overlap93

/-! R94.10. Move the shell boundary to the cutoff of the live prime mass.
A first-coordinate selection can use both rectangles with two transfer errors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A94N10
open Finset Real
open A88N05 (region abovePrimes PrimeBand survivors)
open A90N09 (edge rate)
open A90N09.Coupled (band)
open B90N09 (rough box good)
open A93N11 (outer mid L)
open A93N10 (live rows fitsRows hits)
open C86N05 (rem)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N p r q : ℕ}

def strip (N : ℕ) := outer N \ band N
def full (N : ℕ) := region (outer N) (outer N) N
def ann (N : ℕ) := full N \ box N
def slice (N : ℕ) (S : Finset ℕ) := (ann N).filter fun x ↦ x.1 ∈ S
def sample (N : ℕ) (T : Finset (ℕ × ℕ)) := T.filter fun x ↦ rough N x = 1

theorem nested (hn : threshold ≤ N) : band N ⊆ mid N := by
  intro p hp
  obtain ⟨hr,pr,h⟩ := mem_filter.mp hp
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact mem_filter.mpr ⟨hr,pr,(rpow_le_rpow_of_exponent_le hN
    (by norm_num [edge] : (0.41176401384:ℝ) ≤ edge)).trans_lt h⟩

theorem sub (hn : threshold ≤ N) : band N ⊆ outer N :=
  (nested hn).trans (A93N11.nested hn)

theorem box_sub (hn : threshold ≤ N) : box N ⊆ full N :=
  filter_subset_filter _ (product_subset_product (sub hn) (sub hn))

theorem shell_sub (hn : threshold ≤ N) : A93N11.shell N ⊆ ann N := by
  intro x hx
  obtain ⟨h,k⟩ := mem_sdiff.mp hx
  have hs : box N ⊆ region (mid N) (mid N) N :=
    filter_subset_filter _ (product_subset_product (nested hn) (nested hn))
  exact mem_sdiff.mpr ⟨h,fun e ↦ k (hs e)⟩

theorem strip_band (hn : threshold ≤ N) : PrimeBand (strip N) N := by
  have h : PrimeBand (outer N) N := A88N05.band_above hn (by norm_num)
  refine ⟨fun p hp ↦ h.point p (mem_sdiff.mp hp).1,?_⟩
  intro r hr s hs t ht hrt hts
  obtain ⟨hs,ho⟩ := mem_sdiff.mp hs
  refine mem_sdiff.mpr ⟨h.between r (mem_sdiff.mp hr).1 s hs t ht hrt hts,fun hm ↦ ho ?_⟩
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.1,
    (mem_filter.mp hm).2.2.trans_le (Nat.cast_le.mpr hts)⟩

theorem split (hn : threshold ≤ N) (S : Finset ℕ) :
    slice N S = region (S ∩ strip N) (outer N) N ∪ region (S ∩ band N) (strip N) N ∧
    Disjoint (region (S ∩ strip N) (outer N) N) (region (S ∩ band N) (strip N) N) := by
  constructor
  · ext x
    have h₁ : x.1 ∈ band N → x.1 ∈ outer N := fun h ↦ sub hn h
    unfold slice ann full B90N09.box
    simp only [strip,region,mem_sdiff,mem_inter,mem_filter,mem_product,mem_union]
    constructor
    · rintro ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hs⟩
      by_cases h : x.1 ∈ band N
      · exact Or.inr ⟨⟨⟨hs,h⟩,hb,fun k ↦ hd ⟨⟨h,k⟩,hc⟩⟩,hc⟩
      exact Or.inl ⟨⟨⟨hs,ha,h⟩,hb⟩,hc⟩
    · rintro (⟨⟨⟨hs,ha,h⟩,hb⟩,hc⟩|⟨⟨⟨hs,ha⟩,hb,h⟩,hc⟩)
      · exact ⟨⟨⟨⟨ha,hb⟩,hc⟩,fun k ↦ h k.1.1⟩,hs⟩
      exact ⟨⟨⟨⟨h₁ ha,hb⟩,hc⟩,fun k ↦ h k.1.2⟩,hs⟩
  · apply disjoint_left.mpr
    intro x hs ht
    exact (mem_sdiff.mp (mem_inter.mp (mem_product.mp (mem_filter.mp hs).1).1).2).2
      (mem_inter.mp (mem_product.mp (mem_filter.mp ht).1).1).2

theorem rectangle (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    L N * (region S T N).card ≤ ((sample N (region S T N)).card:ℝ) + H N / 10^241 ∧
    ((sample N (region S T N)).card:ℝ) ≤ rate N * (region S T N).card + H N / 10^241 := by
  have ho : PrimeBand (outer N) N := A88N05.band_above hn (by norm_num)
  have hr := hs.trans (A88N05.band_ready _ hn ho).range
  have hl : B90N03.Lower.Compatible S T N := fun _ hq ↦
    ⟨fun _ h ↦ B90N03.Lower.units hn le_rfl (hs h) hq,
     fun _ h ↦ B90N03.Lower.units hn le_rfl (ht h) hq⟩
  have hu : A90N09.Joint.Flex.Compatible S T N := fun _ hq ↦
    ⟨fun _ h ↦ A90N09.units hn le_rfl (hs h) hq,
     fun _ h ↦ A90N09.units hn le_rfl (ht h) hq⟩
  have id : ((sample N (region S T N)).card:ℝ) = ∑ x ∈ region S T N, rough N x := by
    rw [sample,← sum_boole]
    refine sum_congr rfl fun x _ ↦ ?_
    unfold rough siftInd
    split <;> norm_num
  rw [id]
  constructor
  · refine (B90N03.Lower.switched S T hn he hb hr hl).trans (add_le_add ?_ le_rfl)
    refine sum_le_sum fun x hx ↦ ?_
    rw [B90N03.Lower.payment_eq S T hn hx]
    exact B90N03.Lower.lower hn _
  refine (sum_le_sum fun _ hx ↦ A90N09.Joint.Flex.dominates S T hn hx).trans ?_
  exact (A90N09.Joint.Flex.switched S T hn he hb hr hu).trans
    (add_le_add (mul_le_mul_of_nonneg_right (A90N09.rate_le N) (Nat.cast_nonneg _)) le_rfl)

theorem sliced (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) :
    L N * (slice N S).card ≤ ((sample N (slice N S)).card:ℝ) + 2 * (H N / 10^241) ∧
    ((sample N (slice N S)).card:ℝ) ≤ rate N * (slice N S).card + 2 * (H N / 10^241) := by
  have h₁ := rectangle hn he (S:=S ∩ strip N) (T:=outer N)
    (inter_subset_right.trans sdiff_subset) (Subset.refl _) (A88N05.band_above hn (by norm_num))
  have h₂ := rectangle hn he (S:=S ∩ band N) (T:=strip N)
    (inter_subset_right.trans (sub hn)) sdiff_subset (strip_band hn)
  obtain ⟨hs,hd⟩ := split hn S
  rw [hs,sample,filter_union,card_union_of_disjoint hd,
    card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),
    Nat.cast_add,Nat.cast_add]
  unfold sample at h₁ h₂
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

#print axioms sliced

theorem volume (hn : threshold ≤ N) :
    0.00011571492810199551530346668 * ((N:ℝ)/log N) ≤ ((ann N).card:ℝ) ∧
    ((ann N).card:ℝ) ≤ 0.00011571492810199551530346669 * ((N:ℝ)/log N) := by
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (box_sub hn))
  rw [Nat.cast_add] at hc
  let x : ℝ := (1-0.41175)/0.41175
  let y : ℝ := (1-edge)/edge
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by norm_num [y,edge]
  let z := (x-y)/(x+y)
  have hz := sum_range_sub_log_div_le (x:=z) (by norm_num [z,x,y,edge]) 5
  rw [show (1+z)/(1-z) = x/y by norm_num [z,x,y,edge],log_div hx.ne' hy.ne'] at hz
  norm_num [sum_range_succ,z,x,y,edge] at hz
  have ht : 210 / log N ≤ 210 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  rw [show 210 / log N = 120 / log N + 90 / log N by ring] at ht
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have h₁ : 0.00011571492810199551530346668 ≤
      (2*log x - 120/log N) - (2*log y + 90/log N) := by
    unfold x y edge
    linarith only [hl,hu,ht]
  have h₂ : (2*log x + 90/log N) - (2*log y - 120/log N) ≤
      0.00011571492810199551530346669 := by
    unfold x y edge
    linarith only [hl,hu,ht]
  have nn := div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hb : edge ≤ 0.5 := by norm_num [edge]
  have lo := A86N05.band_lower hn (a:=0.41175) le_rfl (by norm_num)
  have li := A86N05.band_lower hn ha hb
  rw [← C89N05.region_eq_band hn le_rfl] at lo
  rw [← C89N05.region_eq_band hn ha] at li
  change ((ann N).card:ℝ) + (region (abovePrimes N edge) (abovePrimes N edge) N).card =
    ((region (abovePrimes N 0.41175) (abovePrimes N 0.41175) N).card:ℝ) at hc
  dsimp only [x,y] at h₁ h₂
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ nn,hc,lo,C89N05.region_card hn ha hb]
  · linarith only [mul_le_mul_of_nonneg_right h₂ nn,hc,li,
      C89N05.region_card hn (a:=0.41175) le_rfl (by norm_num)]

theorem money (hn : threshold ≤ N) :
    0.0006416596421527953686403141 * H N + H N / 10^30 <
      L N * (ann N).card ∧
    rate N * (ann N).card + H N / 10^30 < 0.0009257194248159641242791724 * H N := by
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have lo := mul_le_mul_of_nonneg_left (volume hn).1 (show 0 ≤ L N by unfold L; positivity)
  have hi := mul_le_mul_of_nonneg_left (volume hn).2 (A90N09.rate_nn N)
  rw [show L N * (0.00011571492810199551530346668 * ((N:ℝ)/log N)) =
      5.545175999999 * 0.00011571492810199551530346668 * H N by unfold L H; ring] at lo
  rw [show rate N * (0.00011571492810199551530346669 * ((N:ℝ)/log N)) =
      8.000000000000000016 * 0.00011571492810199551530346669 * H N by unfold rate H; ring] at hi
  constructor <;> linarith only [lo,hi,P13.hpos (above hn)]

theorem first {x : ℕ × ℕ} (hx : x ∈ ann N) : x.1 ∈ outer N :=
  (mem_product.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).1

theorem interval (hn : threshold ≤ N) (he : Even N) :
    0.0006416596421527953686403141 * H N < ((sample N (ann N)).card:ℝ) ∧
    ((sample N (ann N)).card:ℝ) < 0.0009257194248159641242791724 * H N := by
  have h := sliced hn he (outer N)
  rw [show slice N (outer N) = ann N by exact filter_true_of_mem fun _ hx ↦ first hx] at h
  obtain ⟨a,b⟩ := money hn
  constructor <;> linarith only [h.1,h.2,a,b,P13.hpos (above hn)]

#print axioms interval

/-- Distinct prime outputs after imposing the same roughness as primeMass. -/
def outputs (N : ℕ) (T : Finset (ℕ × ℕ)) :=
  ((sample N T).filter fun x ↦ (rem N x).Prime).image (rem N)

def wins (N : ℕ) := outputs N (ann N) ∩ fitsRows N
def outside (N : ℕ) := fitsRows N \ outputs N (full N)
def accepted (N : ℕ) := (sample N (ann N)).filter fun x ↦ rem N x ∈ fitsRows N
def unpaid (N : ℕ) := (sample N (ann N)).filter fun x ↦ rem N x ∉ fitsRows N

theorem base_outputs (N : ℕ) : outputs N (box N) = rows N := by
  unfold outputs rows live sample B90N09.good survivors
  rw [filter_filter,filter_filter]
  exact congrArg (image (rem N)) (filter_congr fun x _ ↦ and_comm)

theorem data {x : ℕ × ℕ} (h : x ∈ full N) :
    x.1.Prime ∧ x.2.Prime ∧ x.1*x.2 ≤ N := by
  obtain ⟨hx,hu⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  exact ⟨(mem_filter.mp ha).2.1,(mem_filter.mp hb).2.1,hu⟩

theorem unique {x y : ℕ × ℕ} (hx : x ∈ full N) (hy : y ∈ full N)
    (he : rem N x = rem N y) : x = y ∨ x = y.swap := by
  obtain ⟨ha,hb,hu⟩ := data hx
  obtain ⟨hc,hd,hv⟩ := data hy
  unfold rem at he
  rcases A92N01.same_product ha hb hc hd (by omega) with h|h
  · exact .inl (Prod.ext h.1 h.2)
  exact .inr (Prod.ext h.1 h.2)

theorem flip_region {T : Finset ℕ} {x : ℕ × ℕ} (hx : x ∈ region T T N) :
    x.swap ∈ region T T N := by
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,?_⟩
  change x.2*x.1 ≤ N
  rwa [Nat.mul_comm]

theorem flip_ann {x : ℕ × ℕ} (hx : x ∈ ann N) : x.swap ∈ ann N := by
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨flip_region hx,fun h ↦ ho (by simpa using flip_region h)⟩

/-- Removing an entire symmetric square commutes with the image map,
    despite the two orientations. -/
theorem diff_outputs {T : Finset ℕ} (hs : region T T N ⊆ full N) :
    outputs N (full N \ region T T N) = outputs N (full N) \ outputs N (region T T N) := by
  ext p
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨x,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hx,hr⟩,hp⟩,rfl⟩,?_⟩
    intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    have ht := (mem_filter.mp (mem_filter.mp hy).1).1
    rcases unique hx (hs ht) e.symm with rfl|rfl
    · exact ho ht
    exact ho (flip_region ht)
  intro h
  obtain ⟨h,ho⟩ := mem_sdiff.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨hx,hr⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,
    fun ht ↦ ho (mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hr⟩,hp⟩,rfl⟩)⟩,
      hr⟩,hp⟩,rfl⟩

theorem image_eq (hn : threshold ≤ N) :
    outputs N (ann N) = outputs N (full N) \ rows N := by
  rw [← base_outputs]
  exact diff_outputs (T:=band N) (box_sub hn)

theorem shell_image (hn : threshold ≤ N) :
    outputs N (A93N11.shell N) =
    outputs N (ann N) \ outputs N (region (mid N) (mid N) N) := by
  have hs : region (mid N) (mid N) N ⊆ full N := filter_subset_filter _
    (product_subset_product (A93N11.nested hn) (A93N11.nested hn))
  have hi : rows N ⊆ outputs N (region (mid N) (mid N) N) := by
    rw [← base_outputs]
    exact image_subset_image (filter_subset_filter _ (filter_subset_filter _
      (filter_subset_filter _ (product_subset_product (nested hn) (nested hn)))))
  rw [image_eq hn]
  change outputs N (full N \ region (mid N) (mid N) N) = _
  rw [diff_outputs hs]
  ext p
  simp only [mem_sdiff]
  exact ⟨fun h ↦ ⟨⟨h.1,fun hx ↦ h.2 (hi hx)⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩

theorem fit_partition (hn : threshold ≤ N) :
    (outside N).card + (wins N).card + (hits N).card = D b170 N := by
  have hs : rows N ⊆ outputs N (full N) := by
    rw [← base_outputs]
    exact image_subset_image (filter_subset_filter _ (filter_subset_filter _ (box_sub hn)))
  have ht := card_sdiff_add_card_inter (fitsRows N) (outputs N (full N))
  have hu := card_sdiff_add_card_inter (fitsRows N ∩ outputs N (full N)) (rows N)
  have e : (fitsRows N ∩ outputs N (full N)) \ rows N = wins N := by
    rw [wins,image_eq hn]
    ext p
    simp only [mem_sdiff,mem_inter]
    tauto
  have f : (fitsRows N ∩ outputs N (full N)) ∩ rows N = hits N := by
    ext p
    simp only [hits,mem_inter]
    exact ⟨fun h ↦ ⟨h.2,h.1.1⟩,fun h ↦ ⟨⟨h.2,hs h.1⟩,h.1⟩⟩
  rw [e,f] at hu
  unfold outside
  change _ = (fitsRows N).card
  omega

#print axioms image_eq
#print axioms shell_image
#print axioms fit_partition

theorem accepted_full {x : ℕ × ℕ} (hx : x ∈ accepted N) : x ∈ full N :=
  (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1

theorem off {x : ℕ × ℕ} (hx : x ∈ accepted N) : x.1 ≠ x.2 := by
  have hfit := (mem_filter.mp (mem_filter.mp hx).2).2
  obtain ⟨hr,hq,hu⟩ := data (accepted_full hx)
  intro e
  apply P01.disjoint b170 (N - rem N x)
  refine ⟨hfit,x.1,x.2,hr,hq,e.le,Nat.sub_sub_self hu,?_⟩
  rw [e]
  exact rpow_lt_self_of_one_lt (by exact_mod_cast hq.one_lt) (by norm_num [b170])

theorem rem_flip (N : ℕ) (x : ℕ × ℕ) : rem N x.swap = rem N x := by
  change N-x.2*x.1 = N-x.1*x.2
  rw [Nat.mul_comm]

theorem flip_accepted {x : ℕ × ℕ} (h : x ∈ accepted N) : x.swap ∈ accepted N := by
  obtain ⟨h,hf⟩ := mem_filter.mp h
  obtain ⟨h,hr⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨flip_ann h,?_⟩,?_⟩
  · unfold rough at hr ⊢
    rwa [rem_flip]
  rwa [rem_flip]

theorem image_accepted (N : ℕ) : (accepted N).image (rem N) = wins N := by
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨mem_image.mpr ⟨x,mem_filter.mpr
      ⟨hx,(mem_filter.mp (mem_filter.mp hf).1).2⟩,rfl⟩,hf⟩
  intro hp
  obtain ⟨hp,hf⟩ := mem_inter.mp hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨(mem_filter.mp hx).1,hf⟩,rfl⟩

/-- Every accepted output has exactly two orientations. Square rows cannot fit. -/
theorem twice (N : ℕ) : (accepted N).card = 2 * (wins N).card := by
  let f (x : ℕ × ℕ) := (rem N x,decide (x.1 < x.2))
  have h : (accepted N).card = (wins N ×ˢ (univ : Finset Bool)).card := by
    apply card_bij (fun x _ ↦ f x)
    · intro x hx
      rw [← image_accepted]
      exact mem_product.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,mem_univ _⟩
    · intro x hx y hy hxy
      have he : rem N x = rem N y := congrArg Prod.fst hxy
      have hd : decide (x.1 < x.2) = decide (y.1 < y.2) := congrArg Prod.snd hxy
      have ht : x.1 < x.2 ↔ y.1 < y.2 := by simpa using hd
      rcases unique (accepted_full hx) (accepted_full hy) he with h|h
      · exact h
      rw [h] at ht
      change y.2 < y.1 ↔ y.1 < y.2 at ht
      have := off hy
      omega
    rintro ⟨p,b⟩ hp
    rw [← image_accepted] at hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_product.mp hp).1
    by_cases hb : decide (x.1 < x.2) = b
    · exact ⟨x,hx,Prod.ext rfl hb⟩
    refine ⟨x.swap,flip_accepted hx,Prod.ext (rem_flip N x) ?_⟩
    change decide (x.2 < x.1) = b
    have := off hx
    cases b <;> simp at hb ⊢ <;> omega
  simpa [Nat.mul_comm] using h

theorem total (hn : threshold ≤ N) :
    (sample N (ann N)).card + 2 * (hits N).card + 2 * (outside N).card =
      (unpaid N).card + 2 * D b170 N := by
  have h : (accepted N).card + (unpaid N).card = (sample N (ann N)).card :=
    card_filter_add_card_filter_not (fun x ↦ rem N x ∈ fitsRows N)
  have := fit_partition hn
  have ht := twice N
  omega

#print axioms twice
#print axioms total

/- On arbitrary first-coordinate sets, the two rectangles cost just two
   distribution errors in total. The discarded negative rows are a credit. -/
def line (N : ℕ) (f : ℕ × ℕ → ℝ) (r : ℕ) :=
  ∑ x ∈ (ann N).filter (fun x ↦ x.1 = r), f x

def credit (N : ℕ) (f : ℕ × ℕ → ℝ) :=
  ∑ r ∈ outer N, max 0 (-line N f r)

theorem credit_nn (N : ℕ) (f : ℕ × ℕ → ℝ) : 0 ≤ credit N f :=
  sum_nonneg fun _ _ ↦ le_max_left _ _

theorem line_sum (f : ℕ × ℕ → ℝ) {S : Finset ℕ} :
    ∑ r ∈ S, line N f r = ∑ x ∈ slice N S, f x := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=S)
    (fun _ hx ↦ (mem_filter.mp hx).2) f)
  refine sum_congr rfl fun r hr ↦ sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp only [mem_filter]
  exact ⟨fun h ↦ ⟨⟨h.1,h.2.symm ▸ hr⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩

theorem clip (N : ℕ) (f : ℕ × ℕ → ℝ) :
    ∃ S : Finset ℕ, (∑ x ∈ ann N, f x) + credit N f = ∑ x ∈ slice N S, f x := by
  refine ⟨(outer N).filter fun r ↦ 0 ≤ line N f r,?_⟩
  have ht := line_sum (N:=N) (S:=outer N) f
  rw [show slice N (outer N) = ann N by exact filter_true_of_mem fun _ hx ↦ first hx] at ht
  rw [← ht,credit,← sum_add_distrib,← line_sum,sum_filter]
  refine sum_congr rfl fun r _ ↦ ?_
  split
  · rename_i h
    rw [max_eq_left (neg_nonpos.mpr h),add_zero]
  · rename_i h
    rw [max_eq_right (neg_nonneg.mpr (le_of_not_ge h)),add_neg_cancel]

def low (N : ℕ) (x : ℕ × ℕ) : ℝ := L N - if x ∈ unpaid N then 1 else 0
def high (N : ℕ) (x : ℕ × ℕ) : ℝ := rough N x - rate N
def lowerCredit (N : ℕ) := credit N (low N)
def upperCredit (N : ℕ) := credit N (high N)

theorem low_sum (N : ℕ) :
    ∑ x ∈ ann N, low N x = L N * (ann N).card - (unpaid N).card := by
  have hs : unpaid N ⊆ ann N := (filter_subset _ _).trans (filter_subset _ _)
  unfold low
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,mul_comm]

theorem sample_sum (N : ℕ) (T : Finset (ℕ × ℕ)) :
    ∑ x ∈ T, rough N x = ((sample N T).card:ℝ) := by
  rw [sample,← sum_boole]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold rough siftInd
  split <;> norm_num

theorem high_sum (N : ℕ) (T : Finset (ℕ × ℕ)) :
    ∑ x ∈ T, high N x = ((sample N T).card:ℝ) - rate N * T.card := by
  unfold high
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sample_sum,mul_comm]

theorem low_le (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) :
    ∑ x ∈ slice N S, low N x ≤ ((accepted N).card:ℝ) + 2 * (H N / 10^241) := by
  have h : sample N (slice N S) ⊆ (slice N S ∩ unpaid N) ∪ accepted N := by
    intro x hx
    obtain ⟨hs,hr⟩ := mem_filter.mp hx
    have ht : x ∈ sample N (ann N) := mem_filter.mpr ⟨(mem_filter.mp hs).1,hr⟩
    by_cases hf : rem N x ∈ fitsRows N
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,hf⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨hs,mem_filter.mpr ⟨ht,hf⟩⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card h).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  unfold low
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_boole,filter_mem_eq_inter]
  linarith only [hc,(sliced hn he S).1]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.0006416596421527953686403141 * H N + lowerCredit N + H N / 10^31 <
      ((sample N (ann N)).card:ℝ) ∧
    ((sample N (ann N)).card:ℝ) + upperCredit N <
      0.0009257194248159641242791724 * H N := by
  obtain ⟨S,hs⟩ := clip N (low N)
  obtain ⟨T,ht⟩ := clip N (high N)
  rw [low_sum] at hs
  rw [high_sum,high_sum] at ht
  have h : (accepted N).card + (unpaid N).card = (sample N (ann N)).card :=
    card_filter_add_card_filter_not (fun x ↦ rem N x ∈ fitsRows N)
  have hc := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at hc
  unfold lowerCredit upperCredit
  constructor
  · linarith only [hs,hc,low_le hn he S,(money hn).1,P13.hpos (above hn)]
  linarith only [ht,(sliced hn he T).2,(money hn).2,P13.hpos (above hn)]

theorem account (hn : threshold ≤ N) (he : Even N) :
    0.0006416596421527953686403141 * H N + lowerCredit N + 2 * (hits N).card +
      2 * (outside N).card + H N / 10^31 < ((unpaid N).card:ℝ) + 2 * D b170 N ∧
    ((unpaid N).card:ℝ) + 2 * (wins N).card + upperCredit N <
      0.0009257194248159641242791724 * H N := by
  have ht := congrArg (Nat.cast (R:=ℝ)) (total hn)
  have hf := congrArg (Nat.cast (R:=ℝ)) (fit_partition hn)
  push_cast at ht hf
  constructor <;> linarith only [ht,hf,(improved hn he).1,(improved hn he).2]

#print axioms clip
#print axioms improved
#print axioms account

/-- Ordered composite remainders in the enlarged shell at the primeMass sieve level. -/
def failures (N : ℕ) := (sample N (ann N)).filter fun x ↦
  1 < rem N x ∧ ¬ (rem N x).Prime
def rejected (N : ℕ) := (unpaid N).filter fun x ↦ (rem N x).Prime

theorem failures_sub (N : ℕ) : failures N ⊆ unpaid N := by
  intro x hx
  obtain ⟨hx,_,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,fun h ↦ hp (mem_filter.mp (mem_filter.mp h).1).2⟩

theorem rejected_tail (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ rejected N) :
    rem N x ∈ A93N10.tailRows N edge := by
  obtain ⟨hx,pr⟩ := mem_filter.mp hx
  obtain ⟨hs,ho⟩ := mem_filter.mp hx
  have hi : rem N x ∈ outputs N (ann N) := mem_image.mpr ⟨x,mem_filter.mpr ⟨hs,pr⟩,rfl⟩
  have hf : x ∈ full N := (mem_sdiff.mp (mem_filter.mp hs).1).1
  obtain ⟨hr,hq,hu⟩ := data hf
  have hp : rem N x ∈ primes N := mem_filter.mpr ⟨mem_range.mpr
    (Nat.sub_lt (Nat.zero_lt_of_lt (above hn)) (Nat.mul_pos hr.pos hq.pos)),pr⟩
  have hb : rem N x ∈ A90N13.badRows N := by
    refine mem_filter.mpr ⟨hp,?_⟩
    have e : N-rem N x = x.1*x.2 := Nat.sub_sub_self hu
    rcases le_total x.1 x.2 with h|h
    · exact ⟨x.1,x.2,hr,hq,h,e,lt_of_not_ge fun hk ↦
        ho (mem_filter.mpr ⟨hp,Or.inr ⟨x.1,x.2,hr,hq,h,e,hk⟩⟩)⟩
    rw [Nat.mul_comm] at e
    exact ⟨x.2,x.1,hq,hr,h,e,lt_of_not_ge fun hk ↦
      ho (mem_filter.mpr ⟨hp,Or.inr ⟨x.2,x.1,hq,hr,h,e,hk⟩⟩)⟩
  obtain ⟨_,r,q,hr,hq,hl,e,hbad⟩ := mem_filter.mp hb
  rw [image_eq hn] at hi
  have hne := (mem_sdiff.mp hi).2
  have hrow : (r,q) ∉ good N := by
    intro hg
    have hback : rem N (r,q) = rem N x := by
      change N-r*q = rem N x
      rw [← e,Nat.sub_sub_self (mem_range.mp (mem_filter.mp hp).1).le]
    refine hne (mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨hg,?_⟩,hback⟩)
    have hw := (mem_filter.mp hs).2
    unfold rough at hw ⊢
    rwa [hback]
  refine mem_filter.mpr ⟨hp,le_of_not_gt fun h ↦ ?_⟩
  rw [e,Nat.cast_mul] at h
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have hc : (N:ℝ)^edge < r := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr hr.pos),log_rpow hN]
    exact A93N10.power_cut hn hr hq hbad h
  have hprod : r*q ≤ N := e.symm.trans_le (Nat.sub_le _ _)
  have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans hprod
  have h₁ : r ∈ band N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hl.trans hqn)),hr,hc⟩
  have h₂ : q ∈ band N := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,hc.trans_le (Nat.cast_le.mpr hl)⟩
  apply hrow
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,hprod⟩,?_⟩
  change (N-r*q).Prime
  rwa [← e,Nat.sub_sub_self (mem_range.mp (mem_filter.mp hp).1).le]

theorem rejected_bound (hn : threshold ≤ N) :
    ((rejected N).card:ℝ) ≤ 2 * A93N10.power N edge ∧
    ((rejected N).card:ℝ) ≤ 2 * (H N / 10^150) := by
  let T := A93N10.tailRows N edge
  have h : (rejected N).card ≤ (T ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun x ↦ (rem N x,decide (x.1 < x.2)))
    · exact fun _ hx ↦ mem_product.mpr ⟨rejected_tail hn hx,mem_univ _⟩
    intro x hx y hy he
    have subf : rejected N ⊆ full N := (filter_subset _ _).trans
      ((filter_subset _ _).trans ((filter_subset _ _).trans sdiff_subset))
    have hd : decide (x.1 < x.2) = decide (y.1 < y.2) := congrArg Prod.snd he
    have ht : x.1 < x.2 ↔ y.1 < y.2 := by simpa using hd
    rcases unique (subf hx) (subf hy) (congrArg Prod.fst he) with e|e
    · exact e
    rw [e] at ht ⊢
    change y.2 < y.1 ↔ y.1 < y.2 at ht
    exact Prod.ext (show y.2 = y.1 by omega) (show y.1 = y.2 by omega)
  rw [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h
  have hh := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left (A93N10.tail_card N edge) (by norm_num))
  refine ⟨hu,hu.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (Sector.tiny_bound hn)) (by norm_num))⟩
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast above hn)
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  unfold A93N10.power
  rw [← log_le_log_iff (by positivity) ht,log_rpow hN]
  exact (mul_le_mul_of_nonneg_right (by norm_num [edge,b170]) (log_natCast_nonneg N)).trans
    (D89N06.tiny_log_fine hn)

theorem small_error (hn : threshold ≤ N) :
    ((unpaid N).card:ℝ) ≤ (failures N).card + H N / 10^98 := by
  have h : unpaid N ⊆ (failures N ∪ rejected N) ∪ Product85.tiny N 1 := by
    intro x hx
    by_cases hp : (rem N x).Prime
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,hp⟩))
    have hs := (mem_filter.mp hx).1
    by_cases ht : 1 < rem N x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hs,ht,hp⟩))
    have hr : x ∈ full N := (mem_sdiff.mp (mem_filter.mp hs).1).1
    unfold full at hr
    rw [A93N11.base_eq hn] at hr
    exact mem_union_right _ (mem_filter.mpr ⟨hr,not_lt.mp ht⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card h).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (Product85.tiny_le N 1))))
  push_cast at hc
  linarith only [hc,(rejected_bound hn).2,A92N20.four_small hn,P13.hpos (above hn)]

#print axioms rejected_bound
#print axioms small_error

open A93N11 (shell excess)

/-- The part paid at the old sieve level and removed at the new one. -/
def removed (N : ℕ) := excess N \ failures N
/-- Composite payments and accepted orientations beyond the old shell. -/
def added (N : ℕ) := failures N \ shell N
def extraWins (N : ℕ) := accepted N \ shell N
def bridge (N : ℕ) := ann N \ shell N

theorem excess_eq (hn : threshold ≤ N) :
    failures N ∩ shell N = excess N ∩ failures N := by
  have h : failures N ∩ shell N ⊆ excess N := by
    intro x hx
    obtain ⟨hf,hs⟩ := mem_inter.mp hx
    obtain ⟨hf,ht,hp⟩ := mem_filter.mp hf
    obtain ⟨_,hr⟩ := mem_filter.mp hf
    obtain ⟨hb,ho⟩ := mem_sdiff.mp hs
    rw [A93N11.base_eq hn] at hb
    have hu : ∀ p ∈ A90N09.Joint.cutPrimes N, ¬ p ∣ rem N x := by
      unfold rough siftInd at hr
      split at hr
      · assumption
      norm_num at hr
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨hb,fun h ↦ hp (mem_filter.mp h).2⟩,ht,?_⟩,fun h ↦ ho (mem_inter.mp h).2⟩
    exact fun p hp ↦ hu p (U09.small_mono N
      (by norm_num : (0.166666:ℝ) ≤ 0.16666666666666666666) hp)
  refine Subset.antisymm (fun _ hx ↦ mem_inter.mpr ⟨h hx,(mem_inter.mp hx).1⟩) ?_
  intro x hx
  obtain ⟨hc,hf⟩ := mem_inter.mp hx
  obtain ⟨hc,hi⟩ := mem_sdiff.mp hc
  have hb := (mem_sdiff.mp (mem_filter.mp hc).1).1
  rw [← A93N11.base_eq hn] at hb
  exact mem_inter.mpr ⟨hf,mem_sdiff.mpr ⟨hb,fun he ↦ hi (mem_inter.mpr ⟨hc,he⟩)⟩⟩

theorem migration (hn : threshold ≤ N) :
    (failures N).card + (removed N).card = (excess N).card + (added N).card := by
  have h := card_sdiff_add_card_inter (failures N) (shell N)
  rw [excess_eq hn] at h
  have := card_sdiff_add_card_inter (excess N) (failures N)
  unfold added removed
  omega

theorem old_level (hn : threshold ≤ N) (he : Even N) :
    0.00064165964140726897193054 * H N + H N / 10^30 <
      ((sample N (shell N)).card:ℝ) ∧
    ((sample N (shell N)).card:ℝ) < 0.00092571942374039660871632 * H N := by
  have h₁ := rectangle hn he (S:=A93N11.strip N) (T:=outer N) sdiff_subset (Subset.refl _)
    (A88N05.band_above hn (by norm_num))
  have h₂ := rectangle hn he (A93N11.nested hn) (T:=A93N11.strip N)
    sdiff_subset (A93N11.band_strip hn)
  obtain ⟨hs,hd⟩ := A93N11.split_shell hn
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have lo := mul_le_mul_of_nonneg_left (Shell93.volume hn).1 (show 0 ≤ L N by unfold L; positivity)
  have hi := mul_le_mul_of_nonneg_left (Shell93.volume hn).2 (A90N09.rate_nn N)
  rw [show L N * (0.00011571492796754957585810 * ((N:ℝ)/log N)) =
      5.545175999999 * 0.00011571492796754957585810 * H N by unfold L H; ring,
      hs,card_union_of_disjoint hd,Nat.cast_add] at lo
  rw [show rate N * (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
      8.000000000000000016 * 0.00011571492796754957585811 * H N by unfold rate H; ring,
      hs,card_union_of_disjoint hd,Nat.cast_add] at hi
  rw [hs,sample,filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),Nat.cast_add]
  unfold sample at h₁ h₂
  constructor <;> linarith only [lo,hi,h₁.1,h₁.2,h₂.1,h₂.2,P13.hpos (above hn)]

theorem failures_interval (hn : threshold ≤ N) (he : Even N) :
    0.0006416596421527953686403141 * H N + lowerCredit N + 2 * (hits N).card +
      2 * (outside N).card < ((failures N).card:ℝ) + 2 * D b170 N ∧
    ((failures N).card:ℝ) + 2 * (wins N).card + upperCredit N <
      0.0009257194248159641242791724 * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (failures_sub N))
  constructor <;> linarith only [(account hn he).1,(account hn he).2,h,small_error hn,
    P13.hpos (above hn)]

theorem bridge_partition (hn : threshold ≤ N) :
    (extraWins N).card + (added N).card ≤ (sample N (bridge N)).card ∧
    ((sample N (bridge N)).card:ℝ) ≤ (extraWins N).card + ((added N).card:ℝ) + H N / 10^98 := by
  have h : sample N (bridge N) = (accepted N \ shell N) ∪ (unpaid N \ shell N) := by
    ext x
    simp only [sample,bridge,mem_filter,mem_sdiff,accepted,unpaid,mem_union]
    tauto
  have hd : Disjoint (accepted N) (unpaid N) :=
    disjoint_left.mpr fun _ ha hb ↦ (mem_filter.mp hb).2 (mem_filter.mp ha).2
  rw [h,card_union_of_disjoint (hd.mono sdiff_subset sdiff_subset)]
  unfold extraWins added
  have hc : (unpaid N \ shell N).card ≤ (failures N \ shell N).card +
      (unpaid N \ failures N).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro x hx
    obtain ⟨hu,ho⟩ := mem_sdiff.mp hx
    by_cases hf : x ∈ failures N
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hf,ho⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hu,hf⟩)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hc
  have he := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (failures_sub N))
  rw [Nat.cast_add] at hh he ⊢
  constructor
  · exact Nat.add_le_add_left (card_le_card (sdiff_subset_sdiff (failures_sub N) (Subset.refl _))) _
  linarith only [hh,he,small_error hn]

theorem shift_eq (hn : threshold ≤ N) :
    (sample N (bridge N)).card + (sample N (shell N)).card = (sample N (ann N)).card := by
  have h : sample N (bridge N) = sample N (ann N) \ sample N (shell N) := by
    ext x
    simp only [sample,bridge,mem_filter,mem_sdiff]
    tauto
  rw [h]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ (shell_sub hn))

/-- A single lower bound in the exact R93 cost coordinates. The max chooses
    where to cut the annulus without counting any accepted orientation twice. -/
def bonus (N : ℕ) := ((removed N).card:ℝ) + 2 * (outside N).card +
  max ((extraWins N).card:ℝ)
    ((0.0006416596421527953686403141 - 0.00064165964140726897193054) * H N +
      lowerCredit N - (added N).card)

theorem bonus_nn (N : ℕ) : 0 ≤ bonus N :=
  add_nonneg (by positivity) ((Nat.cast_nonneg _).trans (le_max_left _ _))

theorem old_lower (hn : threshold ≤ N) (he : Even N) :
    0.00064165964140726897193054 * H N + bonus N <
      Close93.cost N + 2 * D b170 N := by
  have hm := congrArg (Nat.cast (R:=ℝ)) (migration hn)
  have ht := congrArg (Nat.cast (R:=ℝ)) (total hn)
  have hs := congrArg (Nat.cast (R:=ℝ)) (shift_eq hn)
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (bridge_partition hn).1
  push_cast at hm ht hs hb
  unfold Close93.cost bonus
  rw [← add_assoc,add_max,max_lt_iff]
  constructor
  · linarith only [hm,ht,hs,hb,small_error hn,(old_level hn he).1,P13.hpos (above hn)]
  linarith only [hm,(failures_interval hn he).1]

#print axioms migration
#print axioms old_level
#print axioms failures_interval
#print axioms old_lower

/- Preserve the old roughness and both old endpoints for a like-for-like
   improvement of the R93 upper bound. Use A90N13.mass_bound on each rectangle. -/
section Legacy
open B89N05 (payment weight)
def oldRate (N : ℕ) :=
  (8.00003200012800053 + 8.000033195 * (1/10^40)) * CN N / log N

theorem old_rectangle (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    ((A93N11.hits N (region S T N)).card:ℝ) ≤
      oldRate N * (region S T N).card + H N / 10^241 := by
  have ho : PrimeBand (outer N) N := A88N05.band_above hn (by norm_num)
  have hr := hs.trans (A88N05.band_ready _ hn ho).range
  have unit (r : ℕ) (h : r ∈ outer N) : ∀ q, weight N q ≠ 0 → r.Coprime q := by
    have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
    have hv := log_le_log (rpow_pos_of_pos hN _) (Fine89.prime_cut hn le_rfl h)
    rw [log_rpow hN] at hv
    exact (B89N05.Flex.eligible hn (ho.point r h).1 hv).2
  have hc : B89N05.Flex.Compatible S T N := fun q hq ↦
    ⟨fun r h ↦ unit r (hs h) q hq,fun r h ↦ unit r (ht h) q hq⟩
  have id : ((A93N11.hits N (region S T N)).card:ℝ) =
      ∑ x ∈ region S T N, siftInd (B89N05.cutPrimes N) (N - x.1*x.2) := by
    unfold A93N11.hits siftInd
    rw [sum_boole]
  have h : (∑ x ∈ region S T N, payment N (weight N) x) ≤
      (∑ q ∈ B89N05.moduli N, weight N q * A88N05.corrected S T N (Product86.exceptionSet N) q) +
      H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (B89N05.Flex.distribution S T hn hb hr hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((A88N05.onAP S T N q).card:ℝ) * weight N q ≤ _
    rw [← abs_mul]
    linarith only [le_abs_self (weight N q * (((A88N05.onAP S T N q).card:ℝ) -
      A88N05.corrected S T N (Product86.exceptionSet N) q))]
  rw [B89N05.Flex.collect] at h
  rw [id]
  refine (sum_le_sum fun _ hx ↦ B89N05.Flex.dominates S T hn hx).trans ?_
  refine h.trans (add_le_add ?_ le_rfl)
  rw [oldRate,add_mul,add_div,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (A90N13.mass_bound hn he) (Nat.cast_nonneg _))
    (B89N05.Flex.exceptional_cost S T hn he)

theorem old_sieve (hn : threshold ≤ N) (he : Even N) :
    ((A93N11.hits N (shell N)).card:ℝ) < 0.00092572312663290314056007 * H N := by
  have h₁ := old_rectangle hn he (S:=A93N11.strip N) (T:=outer N) sdiff_subset
    (Subset.refl _) (A88N05.band_above hn (by norm_num))
  have h₂ := old_rectangle hn he (A93N11.nested hn) (T:=A93N11.strip N)
    sdiff_subset (A93N11.band_strip hn)
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  obtain ⟨hs,hd⟩ := A93N11.split_shell hn
  have hi := mul_le_mul_of_nonneg_left (Shell93.volume hn).2
    (show 0 ≤ oldRate N by unfold oldRate; positivity)
  rw [show oldRate N * (0.00011571492796754957585811 * ((N:ℝ)/log N)) =
    (8.00003200012800053 + 8.000033195 * (1/10^40)) * 0.00011571492796754957585811 *
      H N by unfold oldRate H; ring,hs,card_union_of_disjoint hd,Nat.cast_add] at hi
  rw [hs,A93N11.hits,filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),Nat.cast_add]
  unfold A93N11.hits at h₁ h₂
  linarith only [hi,h₁,h₂,P13.hpos (above hn)]

theorem old_upper (hn : threshold ≤ N) (he : Even N) :
    ((excess N).card:ℝ) + (accepted N ∩ shell N).card <
      0.00092572312663290314056007 * H N := by
  have hd : Disjoint (excess N) (accepted N ∩ shell N) := by
    apply disjoint_left.mpr
    intro x hc ha
    have hp := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_inter.mp ha).1).2).1).2
    have hb := (mem_filter.mp (mem_sdiff.mp hc).1).1
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,hp⟩)
  have hs : excess N ∪ (accepted N ∩ shell N) ⊆ A93N11.hits N (shell N) := by
    intro x hx
    rcases mem_union.mp hx with hc|ha
    · obtain ⟨hc,hi⟩ := mem_sdiff.mp hc
      obtain ⟨hh,_,hf⟩ := mem_filter.mp hc
      have hb := (mem_sdiff.mp hh).1
      rw [← A93N11.base_eq hn] at hb
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb,fun h ↦ hi (mem_inter.mpr ⟨hc,h⟩)⟩,hf⟩
    obtain ⟨ha,hs⟩ := mem_inter.mp ha
    have hr := (mem_filter.mp (mem_filter.mp ha).1).2
    unfold rough siftInd at hr
    split at hr
    · rename_i h
      exact mem_filter.mpr ⟨hs,fun p hp ↦ h p (U09.small_mono N
        (by norm_num : (0.166666:ℝ) ≤ 0.16666666666666666666) hp)⟩
    norm_num at hr
  have h := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
  rw [card_union_of_disjoint hd,Nat.cast_add] at h
  exact h.trans_lt (old_sieve hn he)
end Legacy

#print axioms old_sieve
#print axioms old_upper

/-- The added annulus has its own positive lower bound. Subtracting
    upper and lower sieve estimates for the two parent shells would lose it. -/
def thin (N : ℕ) := mid N \ band N

theorem thin_band (hn : threshold ≤ N) : PrimeBand (thin N) N := by
  have h : PrimeBand (mid N) N := A88N05.band_above hn (by norm_num)
  refine ⟨fun p hp ↦ h.point p (mem_sdiff.mp hp).1,?_⟩
  intro r hr s hs t ht hrt hts
  obtain ⟨hs,ho⟩ := mem_sdiff.mp hs
  refine mem_sdiff.mpr ⟨h.between r (mem_sdiff.mp hr).1 s hs t ht hrt hts,fun hm ↦ ho ?_⟩
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.1,
    (mem_filter.mp hm).2.2.trans_le (Nat.cast_le.mpr hts)⟩

theorem bridge_split (hn : threshold ≤ N) :
    bridge N = region (thin N) (mid N) N ∪ region (band N) (thin N) N ∧
    Disjoint (region (thin N) (mid N) N) (region (band N) (thin N) N) := by
  have hs : region (mid N) (mid N) N ⊆ full N := filter_subset_filter _
    (product_subset_product (A93N11.nested hn) (A93N11.nested hn))
  have h : bridge N = region (mid N) (mid N) N \ box N := by
    ext x
    change x ∈ (full N \ box N) \ (full N \ region (mid N) (mid N) N) ↔ _
    have hx : x ∈ region (mid N) (mid N) N → x ∈ full N := fun e ↦ hs e
    simp only [mem_sdiff]
    tauto
  constructor
  · rw [h]
    ext x
    unfold B90N09.box
    simp only [thin,region,mem_sdiff,mem_filter,mem_product,mem_union]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
      by_cases e : x.1 ∈ band N
      · exact Or.inr ⟨⟨e,hb,fun k ↦ hd ⟨⟨e,k⟩,hc⟩⟩,hc⟩
      exact Or.inl ⟨⟨⟨ha,e⟩,hb⟩,hc⟩
    · rintro (⟨⟨⟨ha,e⟩,hb⟩,hc⟩|⟨⟨ha,hb,e⟩,hc⟩)
      · exact ⟨⟨⟨ha,hb⟩,hc⟩,fun k ↦ e k.1.1⟩
      exact ⟨⟨⟨nested hn ha,hb⟩,hc⟩,fun k ↦ e k.1.2⟩
  exact disjoint_left.mpr fun _ a b ↦
    (mem_sdiff.mp (mem_product.mp (mem_filter.mp a).1).1).2
      (mem_product.mp (mem_filter.mp b).1).1

theorem bridge_interval (hn : threshold ≤ N) (he : Even N) :
    7.4552639670971e-13 * H N < ((added N).card:ℝ) + (extraWins N).card ∧
    ((added N).card:ℝ) + (extraWins N).card < 1.075567515563e-12 * H N := by
  have hs : thin N ⊆ outer N := sdiff_subset.trans (A93N11.nested hn)
  have h₁ := rectangle hn he hs (A93N11.nested hn) (A88N05.band_above hn (by norm_num))
  have h₂ := rectangle hn he (sub hn) hs (thin_band hn)
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (shell_sub hn))
  rw [Nat.cast_add] at hc
  change ((bridge N).card:ℝ) + (shell N).card = ((ann N).card:ℝ) at hc
  have v₁ : 0.00000000000013444593944535668 * ((N:ℝ)/log N) ≤ ((bridge N).card:ℝ) := by
    linarith only [hc,(volume hn).1,(Shell93.volume hn).2]
  have v₂ : ((bridge N).card:ℝ) ≤ 0.00000000000013444593944536669 * ((N:ℝ)/log N) := by
    linarith only [hc,(volume hn).2,(Shell93.volume hn).1]
  have hp : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have lo := mul_le_mul_of_nonneg_left v₁ (show 0 ≤ L N by unfold L; positivity)
  have hi := mul_le_mul_of_nonneg_left v₂ (A90N09.rate_nn N)
  obtain ⟨hb,hd⟩ := bridge_split hn
  rw [show L N * (0.00000000000013444593944535668 * ((N:ℝ)/log N)) =
      5.545175999999 * 0.00000000000013444593944535668 * H N by unfold L H; ring,
      hb,card_union_of_disjoint hd,Nat.cast_add] at lo
  rw [show rate N * (0.00000000000013444593944536669 * ((N:ℝ)/log N)) =
      8.000000000000000016 * 0.00000000000013444593944536669 * H N by unfold rate H; ring,
      hb,card_union_of_disjoint hd,Nat.cast_add] at hi
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (bridge_partition hn).1
  have hu := (bridge_partition hn).2
  rw [Nat.cast_add] at ha
  rw [hb,sample,filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),Nat.cast_add] at ha hu
  unfold sample at h₁ h₂
  constructor
  · linarith only [lo,hu,h₁.1,h₂.1,P13.hpos (above hn)]
  linarith only [hi,ha,h₁.2,h₂.2,P13.hpos (above hn)]

/-- Same cost, H, hits and target as Close93.simultaneous. -/
theorem compatible (hn : threshold ≤ N) (he : Even N) :
    0.00063478112540726897193054 * H N + bonus N <
      Close93.cost N + 2 * Close86.gap N ∧
    Close93.cost N + 2 * (hits N).card + (accepted N ∩ shell N).card <
      0.00092572312663290314056007 * H N := by
  constructor
  · unfold Close86.gap
    linarith only [old_lower hn he]
  unfold Close93.cost
  linarith only [old_upper hn he]

theorem residual (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    (0.00063478112540726897193054 * H N + bonus N < Close93.cost N ∧
     0.0006347811261527953686403141 * H N + lowerCredit N + 2 * (hits N).card +
       2 * (outside N).card < ((failures N).card:ℝ) ∧
     0.00029094200122563416862953 * H N >
       bonus N + 2 * (hits N).card + (accepted N ∩ shell N).card) := by
  rcases lt_or_ge ((3439258:ℝ)/10^12 * H N) (D b170 N:ℝ) with h|h
  · exact .inl h
  have hg : Close86.gap N ≤ 0 := sub_nonpos.mpr h
  obtain ⟨hl,hu⟩ := compatible hn he
  right
  exact ⟨by linarith only [hl,hg],by linarith only [h,(failures_interval hn he).1],
    by linarith only [hl,hu,hg]⟩

#print axioms bridge_interval
#print axioms bonus_nn
#print axioms compatible
#print axioms residual
