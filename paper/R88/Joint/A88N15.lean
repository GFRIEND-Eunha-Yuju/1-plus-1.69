import Close87
import C86N05
import C86N16

/-! The short first factor in a switched triple. For this band the
ordinary coprimality field of C86N05.Ready is not imposed. We estimate
the mass and region directly, for every subset of the product set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A88N15
open Finset Real Sift Charge55
open V04 (size)
open C86N05 (strip W strip_mass mulPair partners region outputs)
open private Article169.C86N05.image_le Article169.C86N05.tiny from C86N05
open private Article169.BG06.large from Route57.G06
variable {N m p r s t : ℕ} {a b l u : ℝ} {S : Finset ℕ}

def side (N : ℕ) (a b : ℝ) (r : ℕ) :=
  (strip N (a - size N r) (b - size N r)).filter fun s => 0.16675 ≤ size N s ∧ r*s ≤ N

def box (N : ℕ) (l u a b : ℝ) := (strip N l u).sigma (side N a b)
def products (N : ℕ) (l u a b : ℝ) := (box N l u a b).image mulPair
def area (l u a b : ℝ) := (u-l+1/10^14) * (b-a+1/10^14)

theorem mem_products :
    m ∈ products N l u a b ↔ ∃ r s, r ∈ primes N ∧ s ∈ primes N ∧
    l ≤ size N r ∧ size N r ≤ u ∧ 0.16675 ≤ size N s ∧
    a ≤ size N r + size N s ∧ size N r + size N s ≤ b ∧ r*s ≤ N ∧ r*s = m := by
  constructor
  · intro h
    obtain ⟨⟨r,s⟩,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hr,hs⟩ := mem_sigma.mp hx
    obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
    obtain ⟨hs,h3,h4⟩ := mem_filter.mp hs
    obtain ⟨hs,ha,hb⟩ := mem_filter.mp hs
    exact ⟨r,s,hr,hs,h1,h2,h3,(sub_le_iff_le_add'.mp ha),
      (le_sub_iff_add_le'.mp hb),h4,rfl⟩
  rintro ⟨r,s,hr,hs,h1,h2,h3,ha,hb,h4,rfl⟩
  exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hr,h1,h2⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hs,sub_le_iff_le_add'.mpr ha,le_sub_iff_add_le'.mpr hb⟩,
      h3,h4⟩⟩,rfl⟩

theorem support (hm : m ∈ products N l u a b) :
    0 < m ∧ m ≤ N ∧ a ≤ size N m ∧ size N m ≤ b := by
  obtain ⟨r,s,hr,hs,_,_,_,ha,hb,hN,rfl⟩ := mem_products.mp hm
  have hr' := (mem_filter.mp hr).2.pos
  have hs' := (mem_filter.mp hs).2.pos
  refine ⟨Nat.mul_pos hr' hs',hN,?_⟩
  rw [show size N (r*s) = size N r + size N s by
    unfold size; rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr hr').ne' (Nat.cast_pos.mpr hs').ne',add_div]]
  exact ⟨ha,hb⟩

theorem range_bound (hn : threshold ≤ N) (ha : 0.27 ≤ a) :
    products N l u a b ⊆ Ioc (Product85.w N) N := by
  intro m hm
  obtain ⟨hm0,hmN,hl,_⟩ := support hm
  refine mem_Ioc.mpr ⟨?_,hmN⟩
  by_contra! hh
  have h := log_le_log (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr hh)
  have hL := log_pos (Article169.BG06.large hn)
  linarith only [h,hL,(le_div_iff₀ hL).mp (ha.trans hl),Product85.w_upper hn]

theorem product_mass (hn : threshold ≤ N) (hl : 0.105 ≤ l) (hlu : l ≤ u)
    (hu : u ≤ 0.1345) (ha : 0.27 ≤ a) (hab : a ≤ b)
    (hs : S ⊆ products N l u a b) :
    l * (a-l) * (∑ m ∈ S, (m:ℝ)⁻¹) ≤ area l u a b := by
  have hpos : 0 ≤ l * (a-l) := mul_nonneg (by linarith) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
    (fun m _ _ => by positivity)) hpos) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (Article169.C86N05.image_le (box N l u a b) mulPair) hpos) ?_
  rw [mul_sum]
  refine le_trans (b := ∑ x ∈ box N l u a b, W N x.1 * W N x.2) (sum_le_sum ?_) ?_
  · intro x hx
    obtain ⟨hr,hs⟩ := mem_sigma.mp hx
    have h1 := (mem_filter.mp hr).2.1
    have h2 := (mem_filter.mp hs).2.1
    have h3 := (mem_filter.mp (mem_filter.mp hs).1).2.1
    have h : l * (a-l) ≤ size N x.1 * size N x.2 := by
      have h4 : l ≤ size N x.2 := by linarith only [h2,hlu,hu]
      have h5 : 0 ≤ l := by linarith
      linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h4),
        mul_le_mul_of_nonneg_left h3 h5]
    rw [mulPair,Nat.cast_mul,W,W,div_mul_div_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h (by positivity)
  rw [box,sum_sigma,area]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (strip_mass hn (by linarith only [hl] : 0.10 ≤ l) hlu)
    (by linarith only [hab] : 0 ≤ b-a+1/10^14))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  simp only [← mul_sum]
  have hr' := (mem_filter.mp hr).2
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ W N r from
    div_nonneg (by linarith only [hr'.1,hl]) (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
    show 0 ≤ W N p from div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
      (Nat.cast_nonneg _))) ?_
  refine (strip_mass hn (by linarith only [hr'.2,ha,hu] : 0.10 ≤ a-size N r)
    (by linarith only [hab] : a-size N r ≤ b-size N r)).trans_eq ?_
  ring

theorem partner_count (hn : threshold ≤ N) (hb : b ≤ 0.5882)
    (hm : m ∈ products N l u a b) :
    ((partners N m).card:ℝ) ≤ (1.00002/(1-b)) * ((N:ℝ)/log N) * (m:ℝ)⁻¹ := by
  have hN := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (support hm).1
  have he : log m ≤ b * log N := (div_le_iff₀ hL).mp (support hm).2.2.2
  have ht : (1-b) * log N ≤ log ((N:ℝ)/m) := by
    rw [log_div hN.ne' hm'.ne']; linarith only [he]
  have hy : 10^38 ≤ log ((N:ℝ)/m) := by
    linarith only [K15.huge hn,ht,mul_le_mul_of_nonneg_right hb hL.le]
  have h2 : 2 ≤ (N:ℝ)/m := by
    linarith only [hy,log_le_sub_one_of_pos (div_pos hN hm')]
  have hp := A86N16.prime_count h2 hy (partners N m) (fun t ht => by
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    refine ⟨(mem_filter.mp (mem_filter.mp h).1).2,(le_div_iff₀ hm').mpr ?_⟩
    rw [mul_comm]; exact_mod_cast h')
  have hpos : 0 < 1-b := by linarith only [hb]
  rw [show (1.00002/(1-b)) * ((N:ℝ)/log N) * (m:ℝ)⁻¹ = ((1.00002/(1-b))*((N:ℝ)/m))/log N by ring,le_div_iff₀ hL,div_mul_eq_mul_div,le_div_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (partners N m).card),
    hp,div_pos hN hm']

theorem region_mass (hn : threshold ≤ N) (hb : b ≤ 0.5882)
    (hs : S ⊆ products N l u a b) :
    ((region S N).card:ℝ) ≤ (1.00002/(1-b)) * ((N:ℝ)/log N) * ∑ m ∈ S, (m:ℝ)⁻¹ := by
  have heq : (region S N).card = ∑ m ∈ S, (partners N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun m hm => partner_count hn hb (hs hm)

#print axioms product_mass
#print axioms region_mass

/- The axes below are log r / log N and log(rs) / log N.
All endpoints are integer millionths. We round each cell upwards in
units of 10^(-12), using 10^(-12) for each endpoint error. -/
def X (i : ℕ) := 105000 + 250*i
def Z (j : ℕ) := 271250 + 250*j
def x (i : ℕ) : ℝ := (X i:ℝ) / 1000000
def z (j : ℕ) : ℝ := (Z j:ℝ) / 1000000
def cell (N i j : ℕ) := products N (x i) (x (i+1)) (z j) (z (j+1))

def price (w : ℕ → ℕ → ℕ) (i j : ℕ) :=
  if Z (j+1) < X i + 166750 then 0 else
    (250000001 * 250000001 * w i j) /
      (X i * (Z j - X i) * (1000000 - Z (j+1))) + 1

def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accumulate f n + f n

def grid (w : ℕ → ℕ → ℕ) :=
  accumulate (fun i => accumulate (price w i) 915) 118

def massW (_i j : ℕ) := 1000000 - Z (j+1)
def countW (_i _j : ℕ) := 1000020
def billW (i j : ℕ) := min (Z (j+1) - X i - 116500) 178000 * 1000020 / 1000000 + 1

set_option maxHeartbeats 105000000 in
private theorem mass_num : grid massW ≤ 205215996576 := by decide +kernel

set_option maxHeartbeats 105000000 in
private theorem count_num : grid countW ≤ 333408445677 := by decide +kernel

set_option maxHeartbeats 105000000 in
private theorem bill_num : grid billW ≤ 44682098010 := by decide +kernel

private theorem split_sum {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m)
    {A B T : Finset ℕ} (h : T ⊆ A ∪ B) :
    ∑ m ∈ T, f m ≤ ∑ m ∈ A, f m + ∑ m ∈ B, f m := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg h fun m _ _ => hf m) ?_
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun m _ => hf m)

private theorem cover {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m)
    (a : ℕ → ℝ) (F : ℝ → ℝ → Finset ℕ)
    (sub : ∀ l u v, F l v ⊆ F l u ∪ F u v)
    (n : ℕ) (hn : 0 < n) :
    ∑ m ∈ F (a 0) (a n), f m ≤
      ∑ i ∈ range n, ∑ m ∈ F (a i) (a (i+1)), f m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : n = 0
    · subst n
      simp
    exact (split_sum hf (sub _ (a n) _)).trans (add_le_add (ih (by omega)) le_rfl)

def full (N : ℕ) := products N 0.105 0.1345 0.27 0.5

theorem grid_cover (hs : S ⊆ full N) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ∑ m ∈ S, f m ≤ ∑ i ∈ range 118, ∑ j ∈ range 915, ∑ m ∈ cell N i j, f m := by
  have sub : S ⊆ products N (x 0) (x 118) (z 0) (z 915) := by
    intro m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,_,hb,hn,he⟩ := mem_products.mp (hs hm)
    refine mem_products.mpr ⟨r,s,hr,hs,?_,?_,h3,?_,?_,hn,he⟩ <;>
      norm_num [x,X,z,Z] <;> linarith only [h1,h2,h3,hb]
  refine (sum_le_sum_of_subset_of_nonneg sub fun m _ _ => hf m).trans ?_
  refine (cover hf x (fun l u => products N l u (z 0) (z 915)) ?_ 118 (by decide)).trans ?_
  · intro l u v m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp hm
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h,h3,ha,hb,hn,he⟩)
    exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h,h2,h3,ha,hb,hn,he⟩)
  refine sum_le_sum fun i _ => cover hf z (products N (x i) (x (i+1))) ?_ 915 (by decide)
  intro l u v m hm
  obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp hm
  rcases le_total (size N r + size N s) u with h|h
  · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,ha,h,hn,he⟩)
  exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,h,hb,hn,he⟩)

#print axioms grid_cover
#print axioms mass_num
#print axioms count_num
#print axioms bill_num

variable {i j : ℕ} {w : ℕ → ℕ → ℕ} {D : ℝ} {f : ℕ → ℝ}

private theorem x_bounds (hi : i < 118) :
    0.105 ≤ x i ∧ x i ≤ x (i+1) ∧ x (i+1) ≤ 0.1345 := by
  have h : (i:ℝ) ≤ 117 := by exact_mod_cast (show i ≤ 117 by omega)
  unfold x X
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) i]
  constructor <;> linarith only [h]

private theorem z_bounds (hj : j < 915) :
    0.27 ≤ z j ∧ z j ≤ z (j+1) ∧ z (j+1) ≤ 0.5 := by
  have h : (j:ℝ) ≤ 914 := by exact_mod_cast (show j ≤ 914 by omega)
  unfold z Z
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) j]
  constructor <;> linarith only [h]

private theorem rounded (hi : i < 118) (hj : j < 915)
    (h : X i + 166750 ≤ Z (j+1)) :
    (w i j:ℝ) / 1000000 * area (x i) (x (i+1)) (z j) (z (j+1)) ≤
      ((price w i j:ℝ)/10^12) * (x i * (z j-x i) * (1-z (j+1))) := by
  have hd : X i < Z j := by unfold X Z; omega
  have he : Z (j+1) < 1000000 := by unfold Z; omega
  have hp : 0 < X i * (Z j - X i) * (1000000 - Z (j+1)) :=
    Nat.mul_pos (Nat.mul_pos (by unfold X; omega) (by omega)) (by omega)
  have hq : 250000001 * 250000001 * w i j ≤
      X i * (Z j-X i) * (1000000-Z (j+1)) * price w i j := by
    rw [price,ite_eq_right (not_lt.mpr h)]
    exact (Nat.lt_mul_div_succ _ hp).le
  have hu := (Nat.cast_le (α:=ℝ)).mpr hq
  rw [Nat.cast_mul (X i * _ * _),Nat.cast_mul (X i * _),Nat.cast_mul (X i),
    Nat.cast_sub hd.le,Nat.cast_sub he.le] at hu
  push_cast at hu
  have ha : area (x i) (x (i+1)) (z j) (z (j+1)) ≤
      (250000001:ℝ)*250000001 / 10^24 := by
    have hx : x (i+1) - x i = 0.00025 := by unfold x X;push_cast;ring
    have hz : z (j+1) - z j = 0.00025 := by unfold z Z;push_cast;ring
    rw [area,hx,hz]
    norm_num
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (w i j:ℝ)/1000000)).trans ?_
  unfold x z
  linarith only [hu]

theorem cell_price (hn : threshold ≤ N) (hi : i < 118) (hj : j < 915) (hd : 0 ≤ D)
    (hf : ∀ m ∈ cell N i j, (1-z (j+1)) * f m ≤
      (w i j:ℝ)/1000000 * D * (m:ℝ)⁻¹) :
    ∑ m ∈ cell N i j, f m ≤ (price w i j:ℝ) / 10^12 * D := by
  by_cases h : X i + 166750 ≤ Z (j+1)
  · obtain ⟨hl,hlu,hu⟩ := x_bounds hi
    obtain ⟨ha,hab,hb⟩ := z_bounds hj
    have hM := product_mass hn hl hlu hu ha hab (Subset.refl (cell N i j))
    have hq := sum_le_sum hf
    rw [← mul_sum,← mul_sum] at hq
    have hr := rounded (w:=w) hi hj h
    have hx : 0 < x i * (z j - x i) := mul_pos (by linarith only [hl]) (by linarith only [ha,hlu,hu])
    have hz : 0 < 1-z (j+1) := by linarith only [hb]
    apply le_of_mul_le_mul_left _ (mul_pos hx hz)
    linarith only [mul_le_mul_of_nonneg_left hq hx.le,mul_le_mul_of_nonneg_right hr hd,
      mul_le_mul_of_nonneg_left hM (show 0 ≤ (w i j:ℝ)/1000000 * D by positivity)]
  have he : cell N i j = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
    obtain ⟨r,s,_,_,hr,_,hs,_,hb,_⟩ := mem_products.mp hm
    have hc : ((Z (j+1)):ℝ) < (X i:ℝ) + 166750 := by exact_mod_cast (lt_of_not_ge h)
    unfold x at hr
    unfold z at hb
    linarith only [hc,hr,hs,hb]
  rw [he,sum_empty]
  positivity

private theorem sum_acc (g : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, (g i:ℝ)) = (accumulate g n:ℝ) := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [sum_range_succ,ih,accumulate,Nat.cast_add]

theorem grid_bound (hn : threshold ≤ N) (hs : S ⊆ full N)
    (hf : ∀ m, 0 ≤ f m) (hd : 0 ≤ D)
    (hw : ∀ i < 118, ∀ j < 915, ∀ m ∈ cell N i j, (1-z (j+1)) * f m ≤
      (w i j:ℝ)/1000000 * D * (m:ℝ)⁻¹) :
    ∑ m ∈ S, f m ≤ (grid w:ℝ) / 10^12 * D := by
  refine (grid_cover hs hf).trans ?_
  have h := sum_le_sum (s:=range 118) fun i hi => sum_le_sum (s:=range 915) fun j hj =>
    cell_price (f:=f) (w:=w) hn (mem_range.mp hi) (mem_range.mp hj) hd
      (hw i (mem_range.mp hi) j (mem_range.mp hj))
  simp only [← sum_mul,← sum_div,sum_acc] at h
  exact h

theorem reciprocal_mass (hn : threshold ≤ N) (hs : S ⊆ full N) :
    ∑ m ∈ S, (m:ℝ)⁻¹ ≤ 0.205215996576 := by
  refine (grid_bound (w:=massW) hn hs (fun _ => by positivity) (show (0:ℝ) ≤ 1 by norm_num) ?_).trans ?_
  swap
  · have h : (grid massW:ℝ) ≤ 205215996576 := by exact_mod_cast mass_num
    linarith only [h]
  intro i _ j hj m _
  have hz : Z (j+1) ≤ 1000000 := by unfold Z; omega
  rw [massW,Nat.cast_sub hz,z]
  push_cast
  exact le_of_eq (by ring)

private theorem partner_scaled (hn : threshold ≤ N) (hj : j < 915)
    (hm : m ∈ cell N i j) :
    (1-z (j+1)) * ((partners N m).card:ℝ) ≤
      1.00002 * ((N:ℝ)/log N) * (m:ℝ)⁻¹ := by
  have hb := (z_bounds hj).2.2
  have h := partner_count hn (show z (j+1) ≤ 0.5882 by linarith only [hb]) hm
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by linarith only [hb] : 0 < 1-z (j+1))] at h
  rwa [mul_comm] 

theorem region_count (hn : threshold ≤ N) (hs : S ⊆ full N) :
    ((region S N).card:ℝ) ≤ 0.333408445677 * ((N:ℝ)/log N) := by
  have heq : (region S N).card = ∑ m ∈ S, (partners N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  rw [heq,Nat.cast_sum]
  refine (grid_bound (w:=countW) hn hs (fun _ => Nat.cast_nonneg _) hd ?_).trans ?_
  swap
  · apply mul_le_mul_of_nonneg_right _ hd
    have h : (grid countW:ℝ) ≤ 333408445677 := by exact_mod_cast count_num
    linarith only [h]
  intro i _ j hj m hm
  simpa only [countW,show ((1000020:ℕ):ℝ)/1000000 = 1.00002 by norm_num] using partner_scaled hn hj hm

#print axioms reciprocal_mass
#print axioms region_count

/-- Upper price for this pair, constant on a first-coordinate fibre.
The smaller prime is the unique first-band prime. -/
def unit (N m : ℕ) : ℝ := min 0.178 (max 0 (size N (m/m.minFac) - 0.1165))

theorem unit_nonneg (N m : ℕ) : 0 ≤ unit N m := le_min (by norm_num) (le_max_left _ _)

theorem second (pr : r.Prime) (ps : s.Prime) (hrs : r < s) :
    (r*s) / (r*s).minFac = s := by
  have hr : (r*s).minFac ≤ r := Nat.minFac_le_of_dvd pr.two_le (dvd_mul_right r s)
  have h := Nat.minFac_prime (show r*s ≠ 1 from (one_lt_mul_of_lt_of_le pr.one_lt ps.one_le).ne')
  have he : (r*s).minFac = r := by
    rcases h.dvd_mul.mp (Nat.minFac_dvd (r*s)) with h1|h2
    · exact (Nat.prime_dvd_prime_iff_eq h pr).mp h1
    exact False.elim (hrs.not_ge (by simpa [(Nat.prime_dvd_prime_iff_eq h ps).mp h2] using hr))
  rw [he,Nat.mul_div_cancel_left _ pr.pos]

theorem unit_eq (pr : r.Prime) (ps : s.Prime) (hrs : r < s) :
    unit N (r*s) = min 0.178 (max 0 (size N s - 0.1165)) := by
  rw [unit,second pr ps hrs]

private theorem unit_scaled (hi : i < 118) (hm : m ∈ cell N i j) :
    unit N m * 1.00002 ≤ (billW i j:ℝ)/1000000 := by
  obtain ⟨r,s,hr,hs,h1,h2,h3,_,hu,_,rfl⟩ := mem_products.mp hm
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hrs : r < s := by
    by_contra! hh
    have hx := div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ps.pos)
      (Nat.cast_le.mpr hh)) (log_natCast_nonneg N)
    change size N s ≤ size N r at hx
    linarith only [hx,h2,h3,(x_bounds hi).2.2]
  have hcost : unit N (r*s) ≤
      ((min (Z (j+1) - X i - 116500) 178000:ℕ):ℝ)/1000000 := by
    rw [unit_eq pr ps hrs,Nat.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000)]
    apply le_min
    · refine min_le_of_right_le (max_le (by positivity) ?_)
      have hz : X i + 116500 ≤ Z (j+1) := by unfold X Z; omega
      rw [Nat.cast_sub (by omega : 116500 ≤ Z (j+1)-X i),Nat.cast_sub (by omega : X i ≤ Z (j+1))]
      unfold x at h1
      unfold z at hu
      push_cast
      linarith only [h1,hu]
    exact min_le_of_left_le (by norm_num)
  have hc : min (Z (j+1) - X i - 116500) 178000 * 1000020 ≤ 1000000 * billW i j :=
    (Nat.lt_mul_div_succ _ (by decide : 0 < 1000000)).le
  have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
  push_cast at hc' hcost
  linarith only [hc',hcost]

theorem weighted_region (hn : threshold ≤ N) (hs : S ⊆ full N) :
    ∑ m ∈ S, unit N m * ((partners N m).card:ℝ) ≤ 0.044682098010 * ((N:ℝ)/log N) := by
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  refine (grid_bound (w:=billW) hn hs
    (fun m => mul_nonneg (unit_nonneg N m) (Nat.cast_nonneg _)) hd ?_).trans ?_
  · intro i hi j hj m hm
    have h := mul_le_mul_of_nonneg_left (partner_scaled hn hj hm) (unit_nonneg N m)
    have h' := mul_le_mul_of_nonneg_right (unit_scaled hi hm)
      (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)))
    linarith only [h,h']
  apply mul_le_mul_of_nonneg_right _ hd
  have h : (grid billW:ℝ) ≤ 44682098010 := by exact_mod_cast bill_num
  linarith only [h]

#print axioms weighted_region

open B86N11 (thin)
open A85N11 (adjusted)
open A79N07 (others)
open private Article169.C86N16.peel_side Article169.C86N16.split_pair
  Article169.C86N16.marked Article169.C86N16.room Article169.C86N16.raw from C86N16
open private Article169.A86N11.off_sub from A86N11

def triples (N : ℕ) := (thin N).filter fun p =>
  Base60.b N p = 1 ∧ (N-p).primeFactorsList.length = 3

theorem factors (hn : threshold ≤ N) (hp : p ∈ triples N) :
    p ∈ primes N ∧ A81N07.u N p = 0 ∧ ∃ r s t, r ∈ primes N ∧ s ∈ primes N ∧ t ∈ primes N ∧
      r < s ∧ s < t ∧ r*s*t = N-p ∧ 0.105 ≤ size N r ∧ size N r < 0.1345 ∧
      0.16675 ≤ size N s ∧ size N r + size N s < 0.56725 ∧
      adjusted N p + Base57.pay N s + Base57.pay N t = 0.178 := by
  obtain ⟨ht,hb,h3⟩ := mem_filter.mp hp
  have hl := (mem_filter.mp ht).1
  have hc := Support77.clean hn (mem_filter.mp hl).1
  have hbu := (mem_filter.mp ht).2
  have hsub := Article169.A86N11.off_sub hn hl
  obtain ⟨hpr,hsq,_⟩ := Cover78.geometry hn (Article169.C86N16.room hn ht)
  obtain ⟨r,he,hr,hprod,hsum⟩ := Article169.C86N16.peel_side hn ht
  obtain ⟨hr,hrl,hrh⟩ := hr.resolve_left (fun h => by have := he.mp h;omega)
  have hcard : (others N p).card = 2 := by
    have hj := BQ01.card (mem_inter.mp hc).1
    rw [others,card_sdiff_of_subset hsub,(BG19.clean_sizes hc).1,h3]
    omega
  obtain ⟨s,t,hst,ho⟩ := Article169.C86N16.split_pair hcard
  obtain ⟨hs,_,hsl⟩ := Article169.C86N16.marked hn ht (q:=s) (by rw [ho];simp)
  have hsl := hsl hb
  have htt := (Article169.C86N16.marked hn ht (q:=t) (by rw [ho];simp)).1
  have hrs : r < s := by
    by_contra! hh
    have he := div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr (mem_filter.mp hs).2.pos) (Nat.cast_le.mpr hh))
        (log_natCast_nonneg N)
    change size N s ≤ size N r at he
    linarith only [he,hrh,hsl]
  refine ⟨hpr,by omega,r,s,t,hr,hs,htt,hrs,hst,?_,hrl,hrh,hsl,?_,?_⟩
  · have e := prod_sdiff (f:=fun x : ℕ => x) hsub
    rw [Nat.prod_primeFactors_of_squarefree hsq,hprod] at e
    change (∏ q ∈ others N p, q) * r = N-p at e
    rw [ho,prod_pair hst.ne] at e
    linarith only [e]
  · have e := sum_sdiff (f := size N) hsub
    rw [(BG19.clean_sizes hc).2,hsum] at e
    change (∑ q ∈ others N p, size N q) + size N r = _ at e
    rw [ho,sum_pair hst.ne] at e
    have hlt : size N (N-p) < 1 := by
      have hpn := mem_range.mp (mem_filter.mp hpr).1
      have hpr' := (mem_filter.mp hpr).2
      rw [size,div_lt_one (log_pos (Article169.BG06.large hn))]
      exact log_lt_log (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpn))
        (Nat.cast_lt.mpr (Nat.sub_lt (hpr'.pos.trans hpn) hpr'.pos))
    have hsize : size N s ≤ size N t :=
      div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (mem_filter.mp hs).2.pos)
        (Nat.cast_le.mpr hst.le)) (log_natCast_nonneg N)
    linarith only [e,hlt,hsize,hrh]
  · have h := Article169.C86N16.raw hn ht
    rw [ho,sum_pair hst.ne] at h
    linarith only [h]

def firstTwo (n : ℕ) := n.minFac * (n/n.minFac).minFac
def key (N p : ℕ) := (firstTwo (N-p), (N-p)/firstTwo (N-p))

private theorem identify (pr : r.Prime) (ps : s.Prime) (pt : t.Prime)
    (hrs : r < s) (hst : s < t) (he : r*s*t = N-p) : key N p = (r*s,t) := by
  have hlt := Nat.minFac_le_of_dvd pr.two_le (dvd_mul_of_dvd_left (dvd_mul_right r s) t)
  have hst' := Nat.minFac_le_of_dvd ps.two_le (dvd_mul_right s t)
  have h := Nat.minFac_prime (show r*s*t ≠ 1 from
    (one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le pr.one_lt ps.one_le) pt.one_le).ne')
  have h1 : (r*s*t).minFac = r := by
    rcases h.dvd_mul.mp (Nat.minFac_dvd (r*s*t)) with h'|h'
    · rcases h.dvd_mul.mp h' with h''|h''
      · exact (Nat.prime_dvd_prime_iff_eq h pr).mp h''
      have := (Nat.prime_dvd_prime_iff_eq h ps).mp h''
      omega
    have := (Nat.prime_dvd_prime_iff_eq h pt).mp h'
    omega
  have h2 : (s*t).minFac = s := by
    have hp := Nat.minFac_prime (show s*t ≠ 1 from (one_lt_mul_of_lt_of_le ps.one_lt pt.one_le).ne')
    rcases hp.dvd_mul.mp (Nat.minFac_dvd (s*t)) with h'|h'
    · exact (Nat.prime_dvd_prime_iff_eq hp ps).mp h'
    have := (Nat.prime_dvd_prime_iff_eq hp pt).mp h'
    omega
  have hm : firstTwo (r*s*t) = r*s := by
    rw [firstTwo,h1,mul_assoc,Nat.mul_div_cancel_left _ pr.pos,h2]
  rw [key,← he,hm,Nat.mul_div_cancel_left _ (Nat.mul_pos pr.pos ps.pos)]

#print axioms factors
#print axioms identify

open A86N16 (divisorSum)
open A86N09 (weight)
open C86N05 (onAP rem)
def portion (N : ℕ) (S : Finset ℕ) := (triples N).filter fun p => firstTwo (N-p) ∈ S
def exceptional (N : ℕ) := (Icc 1 ⌊Sector.tiny N⌋₊).image (fun n => N-n) ∪
  range (A86N09.z N + 1)
def switched (N : ℕ) (S : Finset ℕ) :=
  ∑ q ∈ Product85.moduli N, weight N q * ∑ v ∈ onAP S N q, unit N v.1
def volume (N : ℕ) (S : Finset ℕ) := ∑ v ∈ region S N, unit N v.1

theorem volume_eq (N : ℕ) (S : Finset ℕ) :
    volume N S = ∑ m ∈ S, unit N m * ((partners N m).card:ℝ) := by
  unfold volume region
  rw [sum_filter,sum_product]
  refine sum_congr rfl fun m _ => ?_
  rw [← sum_filter]
  change ∑ _ ∈ partners N m, unit N m = _
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem volume_bound (hn : threshold ≤ N) (hs : S ⊆ full N) :
    volume N S ≤ 0.044682098010 * ((N:ℝ)/log N) :=
  (volume_eq N S).trans_le (weighted_region hn hs)

theorem switch (N : ℕ) (S : Finset ℕ) :
    (∑ v ∈ region S N, unit N v.1 * divisorSum N (weight N) (rem N v)) = switched N S := by
  unfold divisorSum switched
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [onAP,sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have h : (N : ZMod q) = (↑(v.1*v.2:ℕ) : ZMod q) ↔ q ∣ rem N v := by
    rw [ZMod.natCast_eq_natCast_iff,rem,Q10.dvd_sub_iff_modEq (mem_filter.mp hv).2]
    exact ⟨fun e ↦ e.symm,fun e ↦ e.symm⟩
  simp only [h]
  split <;> ring

theorem exceptional_card (hn : threshold ≤ N) :
    ((exceptional N).card:ℝ) ≤ 3 * (H N / 10^100) := by
  let T := (Icc 1 ⌊Sector.tiny N⌋₊).image (fun n => N-n)
  have ht : (T.card:ℝ) ≤ H N / 10^150 := by
    have h : T.card ≤ ⌊Sector.tiny N⌋₊ := card_image_le.trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr h).trans ((Nat.floor_le (by unfold Sector.tiny; positivity)).trans
      (Sector.tiny_bound hn))
  have hh := (Nat.cast_le (α:=ℝ)).mpr (card_union_le T (range (A86N09.z N+1)))
  rw [card_range,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hh
  change ((T ∪ range (A86N09.z N + 1)).card:ℝ) ≤ _
  linarith only [ht,hh,Product86.cutoff_small hn,P13.hpos (above hn)]

theorem key_facts (hn : threshold ≤ N) (hp : p ∈ portion N S) (hx : p ∉ exceptional N) :
    key N p ∈ region S N ∧ rem N (key N p) = p ∧ p.Prime ∧ A86N09.z N < p ∧
    adjusted N p = unit N (key N p).1 := by
  obtain ⟨htr,hS⟩ := mem_filter.mp hp
  obtain ⟨hpr,_,r,s,t,hr,hs,ht,hrs,hst,he,_,_,hsl,hstot,hcost⟩ := factors hn htr
  have hpn := mem_range.mp (mem_filter.mp hpr).1
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hz : A86N09.z N < p := lt_of_not_ge fun h =>
    hx (mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le h)))
  have htlarge : 0.41175 * log N < log t := by
    by_contra! hh
    have hlt : ((N-p:ℕ):ℝ) ≤ Sector.tiny N := by
      rw [← he]
      exact Article169.C86N05.tiny hn pr ps pt (by linarith only [hstot]) hh
    exact hx (mem_union_left _ (mem_image.mpr ⟨N-p,mem_Icc.mpr ⟨Nat.sub_pos_of_lt hpn,
        Nat.le_floor hlt⟩,Nat.sub_sub_self hpn.le⟩))
  have hk := identify pr ps pt hrs hst he
  have hmem : (key N p).1 ∈ S := hS
  rw [hk] at hmem ⊢
  have houter : t ∈ OffDiagonal.outer N := mem_filter.mpr ⟨ht,htlarge⟩
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hmem,houter⟩,he.trans_le (Nat.sub_le N p)⟩,
    ?_,(mem_filter.mp hpr).2,hz,?_⟩
  · change N-r*s*t = p
    rw [he,Nat.sub_sub_self hpn.le]
  change adjusted N p = unit N (r*s)
  have hsize : 0.41175 < size N t := (lt_div_iff₀ (log_pos (Article169.BG06.large hn))).mpr htlarge
  unfold Base57.pay Base57.y at hcost
  rw [max_eq_left (by linarith only [hsize] : 0.2945-size N t ≤ 0)] at hcost
  rw [unit_eq pr ps hrs,max_eq_right (by linarith only [hsl] : 0 ≤ size N s-0.1165)]
  rw [max_def] at hcost
  rw [min_def]
  split_ifs at hcost ⊢ <;> linarith

def kept (N : ℕ) (S : Finset ℕ) := portion N S \ exceptional N

theorem discard (hn : threshold ≤ N) (S : Finset ℕ) :
    Cut87.bill N (portion N S) ≤ (∑ p ∈ kept N S, adjusted N p) + H N / 10^100 := by
  let R := portion N S
  let E := R ∩ exceptional N
  let T := R \ exceptional N
  have hbad : ∑ p ∈ E, adjusted N p ≤ H N / 10^100 := by
    have h := sum_le_sum (s:=E) (g:=fun _ => (0.178:ℝ)) (f:=adjusted N) fun p hp => by
      have htr : p ∈ triples N := (mem_filter.mp (mem_inter.mp hp).1).1
      obtain ⟨_,_,r,s,t,_,_,_,_,_,_,_,_,_,_,hc⟩ := factors hn htr
      linarith only [hc,BG01.pay_nonneg N s,BG01.pay_nonneg N t]
    rw [sum_const,nsmul_eq_mul] at h
    have hh : (E.card:ℝ) ≤ (exceptional N).card := Nat.cast_le.mpr (card_le_card inter_subset_right)
    linarith only [h,hh,exceptional_card hn,P13.hpos (above hn)]
  have he : (∑ p ∈ T, adjusted N p) + ∑ p ∈ E, adjusted N p = Cut87.bill N (portion N S) := by
    rw [show T = R \ E by ext a; simp [T,E]]
    exact sum_sdiff (show E ⊆ R from inter_subset_left)
  rw [← he]
  exact add_le_add le_rfl hbad

theorem charged (hn : threshold ≤ N) (S : Finset ℕ) :
    Cut87.bill N (portion N S) ≤ switched N S + H N / 10^100 := by
  let R := portion N S
  let T := R \ exceptional N
  have ht : ∀ p ∈ T, key N p ∈ region S N ∧ rem N (key N p) = p ∧ p.Prime ∧
      A86N09.z N < p ∧ adjusted N p = unit N (key N p).1 := fun p hp =>
    key_facts hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hsub : T.image (key N) ⊆ region S N := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (ht p hp).1
  have hinj : Set.InjOn (key N) (↑T) := by
    intro p hp q hq he
    exact (ht p hp).2.1.symm.trans ((congrArg (rem N) he).trans (ht q hq).2.1)
  have hgood : ∑ p ∈ T, adjusted N p ≤ switched N S := by
    rw [← switch]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
      mul_nonneg (unit_nonneg N _) (Product86.nonnegative hn _)))
    rw [sum_image hinj]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,he,hp',hz,hu⟩ := ht p hp
    rw [he,C86N05.pay_prime hn hp' hz,mul_one,hu]
  exact (discard hn S).trans (add_le_add hgood le_rfl)

#print axioms volume_bound
#print axioms switch
#print axioms charged

/-- Remove the price from the error. The new test set only selects
first coordinates, leaving the outer prime prefix unchanged. -/
def fibre (N : ℕ) (K : ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ partners N m, (divisorSum N (weight N) (rem N (m,t)) - K)

def discrepancy (N : ℕ) (K : ℝ) (S : Finset ℕ) : ℝ :=
  (∑ q ∈ Product85.moduli N, weight N q * ((onAP S N q).card:ℝ)) -
    K * ((region S N).card:ℝ)

theorem plain (N : ℕ) (K : ℝ) (S : Finset ℕ) :
    discrepancy N K S = ∑ m ∈ S, fibre N K m := by
  rw [discrepancy,← C86N05.switch, mul_comm K, ← nsmul_eq_mul, ← sum_const,
      ← sum_sub_distrib,region,sum_filter,sum_product]
  refine sum_congr rfl fun m _ => ?_
  rw [fibre,partners,sum_filter]

theorem priced (N : ℕ) (K : ℝ) (S : Finset ℕ) :
    switched N S - K * volume N S = ∑ m ∈ S, unit N m * fibre N K m := by
  rw [← switch,volume,mul_sum,← sum_sub_distrib,region,sum_filter,sum_product]
  refine sum_congr rfl fun m _ => ?_
  rw [fibre,partners,mul_sum,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split <;> ring

theorem remove_price (N : ℕ) (K : ℝ) (S : Finset ℕ) :
    ∃ T ⊆ S, switched N S - K * volume N S ≤ 0.178 * discrepancy N K T := by
  refine ⟨S.filter (fun m => 0 ≤ fibre N K m),filter_subset _ _,?_⟩
  rw [priced,plain,sum_filter,mul_sum]
  refine sum_le_sum fun m _ => ?_
  split
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by assumption)
  · rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (unit_nonneg N m) (le_of_not_ge (by assumption))

theorem arbitrary_first (hn : threshold ≤ N) (hs : S ⊆ full N) :
    ∃ T ⊆ S, T ⊆ Ioc (Product85.w N) N ∧
      Cut87.bill N (portion N S) ≤ 0.357529058356537332 * H N +
        0.178 * discrepancy N (8.001617522 * CN N / log N) T := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := log_pos (Article169.BG06.large hn)
  let K := 8.001617522 * CN N / log N
  have hK : 0 ≤ K := by unfold K; positivity
  have hV : K * volume N S ≤ 0.35752905835653733122 * H N := by
    refine (mul_le_mul_of_nonneg_left (volume_bound hn hs) hK).trans_eq ?_
    unfold K H
    ring
  obtain ⟨T,hT,h⟩ := remove_price N K S
  refine ⟨T,hT,hT.trans (hs.trans (range_bound hn (by norm_num))),?_⟩
  change Cut87.bill N (portion N S) ≤ 0.357529058356537332 * H N + 0.178 * discrepancy N K T
  linarith only [h,hV,charged hn S,P13.hpos (above hn)]

#print axioms remove_price
#print axioms arbitrary_first

/-- The same removal can be made before applying any sieve, even if
distinct decompositions in the larger region have the same output. -/
def col (N m : ℕ) := (triples N \ exceptional N).filter fun p => firstTwo (N-p) = m

theorem by_first (N : ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ kept N S, f (firstTwo (N-p)) = ∑ m ∈ S, f m * ((col N m).card:ℝ) := by
  have hk : kept N S = (triples N \ exceptional N).filter fun p => firstTwo (N-p) ∈ S := by
    ext p
    simp [kept,portion,and_left_comm,and_comm]
  rw [hk,sum_filter]
  simp_rw [col,mul_comm (f _),← nsmul_eq_mul,← sum_const,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp

theorem count_outputs (hn : threshold ≤ N) (S : Finset ℕ) :
    (∑ m ∈ S, ((col N m).card:ℝ)) ≤ ((outputs S N).card:ℝ) := by
  have hs : kept N S ⊆ outputs S N := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨hv,he,pr,_⟩ := key_facts hn h1 h2
    exact mem_filter.mpr ⟨mem_image.mpr ⟨key N p,hv,he⟩,pr⟩
  have h := by_first N S (fun _ => 1)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.symm.trans_le (Nat.cast_le.mpr (card_le_card hs))

theorem direct (hn : threshold ≤ N) (K : ℝ) (S : Finset ℕ) :
    ∃ T ⊆ S, Cut87.bill N (portion N S) ≤ K * volume N S +
      0.178 * (((outputs T N).card:ℝ) - K * ((region T N).card:ℝ)) + H N / 10^100 := by
  let D (m : ℕ) := ((col N m).card:ℝ) - K * ((partners N m).card:ℝ)
  let T := S.filter fun m => 0 ≤ D m
  have he : (∑ p ∈ kept N S, adjusted N p) - K * volume N S =
      ∑ m ∈ S, unit N m * D m := by
    have h : (∑ p ∈ kept N S, adjusted N p) =
        ∑ p ∈ kept N S, unit N (firstTwo (N-p)) :=
      sum_congr rfl fun p hp => (key_facts hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2).2.2.2.2
    rw [h,by_first,volume_eq,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    unfold D
    ring
  have hd : ∑ m ∈ S, unit N m * D m ≤ 0.178 * ∑ m ∈ T, D m := by
    rw [show T = S.filter (fun m => 0 ≤ D m) from rfl,sum_filter,mul_sum]
    refine sum_le_sum fun m _ => ?_
    split
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by assumption)
    · rw [mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (unit_nonneg N m) (le_of_not_ge (by assumption))
  have hc : (region T N).card = ∑ m ∈ T, (partners N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  have hs : (∑ m ∈ T, D m) ≤ ((outputs T N).card:ℝ) - K * ((region T N).card:ℝ) := by
    unfold D
    rw [sum_sub_distrib,← mul_sum,hc,Nat.cast_sum]
    linarith only [count_outputs hn T]
  refine ⟨T,filter_subset _ _,?_⟩
  linarith only [discard hn S,he,hd,hs]

theorem output_bound (hn : threshold ≤ N) (hs : S ⊆ full N) {C : ℝ} (hC : 0 ≤ C) :
    ∃ T ⊆ S, T ⊆ Ioc (Product85.w N) N ∧
      Cut87.bill N (portion N S) ≤ (0.044682098010 * C + 1/10^100) * H N +
        0.178 * (((outputs T N).card:ℝ) - C * CN N / log N * ((region T N).card:ℝ)) := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := log_pos (Article169.BG06.large hn)
  let K := C * CN N / log N
  have hK : 0 ≤ K := by unfold K; positivity
  have hV : K * volume N S ≤ 0.044682098010 * C * H N := by
    refine (mul_le_mul_of_nonneg_left (volume_bound hn hs) hK).trans_eq ?_
    unfold K H
    ring
  obtain ⟨T,hT,h⟩ := direct hn K S
  refine ⟨T,hT,hT.trans (hs.trans (range_bound hn (by norm_num))),?_⟩
  unfold K at h hV
  linarith only [h,hV]

#print axioms direct
#print axioms output_bound

theorem portion_eq (hn : threshold ≤ N) :
    portion N (full N) = (triples N).filter fun p => size N (firstTwo (N-p)) ≤ 0.5 := by
  apply filter_congr
  intro p hp
  refine ⟨fun h => (support h).2.2.2,fun h => ?_⟩
  obtain ⟨_,_,r,s,t,hr,hs,ht,hrs,hst,he,h1,h2,h3,_,_⟩ := factors hn hp
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hk : firstTwo (N-p) = r*s := congrArg Prod.fst (identify pr ps pt hrs hst he)
  rw [hk] at h ⊢
  have h4 : r*s ≤ N := (Nat.le_mul_of_pos_right _ pt.pos).trans (he.trans_le (Nat.sub_le N p))
  refine mem_products.mpr ⟨r,s,hr,hs,h1,h2.le,h3,by linarith only [h1,h3],?_,h4,rfl⟩
  unfold size at *
  rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne',add_div] at h
  exact h

#print axioms portion_eq
end Article169.A88N15
