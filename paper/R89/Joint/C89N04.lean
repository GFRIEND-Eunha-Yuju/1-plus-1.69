import Close88
import A88N05
import A88N10
import A88N15

/-! R89. Volume of the switched three-prime region. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.C89N04
open Finset Real
open V04 (size)
open C86N05 (strip W)
open A88N05 (region abovePrimes partners)
variable {N m r s : ℕ} {a b : ℝ}

def S (N : ℕ) : Finset ℕ :=
  (((primes N) ×ˢ (primes N)).filter fun p =>
    100/1149 ≤ size N p.1 ∧ size N p.1 < 1/3 ∧
    1/3 ≤ size N p.2 ∧ size N p.1 + 2 * size N p.2 < 1 ∧
    p.1 * p.2 ≤ N).image fun p => p.1 * p.2

theorem mem_S :
    m ∈ S N ↔ ∃ r s, r ∈ primes N ∧ s ∈ primes N ∧
      100/1149 ≤ size N r ∧ size N r < 1/3 ∧
      1/3 ≤ size N s ∧ size N r + 2 * size N s < 1 ∧
      r*s ≤ N ∧ r*s = m := by
  constructor
  · intro h
    obtain ⟨⟨r,s⟩,hp,he⟩ := mem_image.mp h
    obtain ⟨h,ha,hb,hc,hd,hN⟩ := mem_filter.mp hp
    exact ⟨r,s,(mem_product.mp h).1,(mem_product.mp h).2,ha,hb,hc,hd,hN,he⟩
  rintro ⟨r,s,hr,hs,ha,hb,hc,hd,hN,he⟩
  exact mem_image.mpr ⟨(r,s),mem_filter.mpr ⟨mem_product.mpr ⟨hr,hs⟩,ha,hb,hc,hd,hN⟩,he⟩

theorem cover (hr : r ∈ primes N) (hs : s ∈ primes N)
    (ha : 100/1149 ≤ size N r) (hb : size N r < 1/3)
    (hc : 1/3 ≤ size N s) (hd : size N r + 2 * size N s < 1)
    (hN : r*s ≤ N) : r*s ∈ S N :=
  mem_S.mpr ⟨r,s,hr,hs,ha,hb,hc,hd,hN,rfl⟩

#print axioms mem_S
#print axioms cover

open private Article169.BE13.cut Article169.BE13.cut_mem from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15

/- The lower endpoint is below 0.10. Use the first moment as in C86N05
   with the same endpoint correction, starting instead at 0.087. -/
private theorem strip_mass_low (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ strip N a b, W N r ≤ b-a+1/10^14 := by
  have hL := log_pos (Article169.BG06.large hn)
  let c := a - 1/log N
  have hc : c * log N = a*log N-1 := by
    unfold c; rw [sub_mul,div_mul_cancel₀ _ hL.ne']
  have h0 : 0 ≤ c * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right ha hL.le,K15.huge hn]
  have hc' : c * log N ≤ b * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right hab hL.le]
  have hsub : strip N a b ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N c := by
    intro p hp
    obtain ⟨h,hl,hu⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp h).2
    rw [mem_sdiff,Article169.BE13.cut_mem hpr,Article169.BE13.cut_mem hpr]
    exact ⟨(div_le_iff₀ hL).mp hu,not_le.mpr
      (by linarith only [hc,(le_div_iff₀ hL).mp hl])⟩
  have mono : Article169.BE13.cut N c ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hc'))
  have heq (p : ℕ) : W N p = log p / (p:ℝ) / log N := by unfold W size; ring
  simp_rw [heq]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)).trans ?_
  rw [sum_sdiff_eq_sub mono]
  simp only [← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (c*log N)) / log N ≤ _
  rw [div_le_iff₀ hL]
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans hc')).2,hc,K15.huge hn]

/-- Enlarge the set of pairs to closed logarithmic strips for the upper sum. -/
private def ys (N r : ℕ) := strip N (1/3) ((1 - size N r)/2)
private def count (N m : ℕ) : ℝ := (partners (abovePrimes N (1/3)) N m).card
private def row (N r : ℕ) : ℝ := ∑ s ∈ ys N r, count N (r*s)

private lemma row_nonneg (N r : ℕ) : 0 ≤ row N r :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

private lemma reduction (N : ℕ) :
    ((region (S N) (abovePrimes N (1/3)) N).card : ℝ) ≤
      ∑ r ∈ strip N 0.087 (1/3), row N r := by
  have heq : (region (S N) (abovePrimes N (1/3)) N).card =
      ∑ m ∈ S N, (partners (abovePrimes N (1/3)) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  let T := (strip N 0.087 (1/3)).sigma (ys N)
  have hsub : S N ⊆ T.image C86N05.mulPair := by
    intro m hm
    obtain ⟨r,s,hr,hs,ha,hb,hc,hd,_,rfl⟩ := mem_S.mp hm
    refine mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_filter.mpr ⟨hr,le_trans (by norm_num : (0.087:ℝ) ≤ 100/1149) ha,hb.le⟩
    · exact mem_filter.mpr ⟨hs,hc,show size N s ≤ (1-size N r)/2 by linarith only [hd]⟩
  change (∑ m ∈ S N, count N m) ≤ _
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  refine (sum_image_le_of_nonneg (f := count N) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  unfold T
  rw [sum_sigma]
  exact le_rfl

/- The third prime is strictly above N^(1/3). A partner is strictly
   below N since the first coordinate is a product of two primes. -/
private lemma per_product (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime)
    (hz : 0 < 1 - size N r - size N s) :
    count N (r*s) ≤ 1.00002 * (N:ℝ) / (r*s:ℕ) /
      ((1-size N r-size N s) * log N) := by
  refine le_trans ?_ (A88N10.per_row hn pr ps hz)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨ht,hprod⟩ := mem_filter.mp ht
  obtain ⟨_,pt,htop⟩ := mem_filter.mp ht
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_lt_log (rpow_pos_of_pos hN _) htop
  rw [log_rpow hN] at hl
  have hm : 1 < r*s := pr.one_lt.trans_le (Nat.le_mul_of_pos_right _ ps.pos)
  have hlt : t < N := by
    have h := Nat.mul_lt_mul_of_pos_right hm pt.pos
    rw [one_mul] at h
    exact h.trans_le hprod
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,pt⟩,?_⟩,hprod⟩
  linarith only [hl,log_pos (Article169.BG06.large hn)]

/- For a ≤ x ≤ 1/3 and 1/3 ≤ y ≤ (1-x)/2 the minimum of
   x*y*(1-x-y) occurs at (a,1/3). -/
private def den (a : ℝ) := a * (1/3) * (2/3-a)

private lemma den_pos (ha : 0.087 ≤ a) (hu : a ≤ 1/3) : 0 < den a :=
  mul_pos (mul_pos (by linarith only [ha]) (by norm_num)) (by linarith only [hu])

private lemma den_bound {x y : ℝ} (ha : 0.087 ≤ a) (hl : a ≤ x) (hu : x ≤ 1/3)
    (hy : 1/3 ≤ y) (ht : y ≤ (1-x)/2) :
    den a ≤ x*y*(1-x-y) := by
  have h1 := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 2/3-x-a by linarith only [hl,hu])
  have h2 := mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 2/3-x-y by linarith only [ht,hu])
  unfold den
  linarith only [h1,mul_nonneg (show 0 ≤ x by linarith only [hl,ha]) h2]

#print axioms reduction
#print axioms per_product
#print axioms den_bound

private lemma pointwise (hn : threshold ≤ N) (ha : 0.087 ≤ a) (hu : b ≤ 1/3)
    (hr : r ∈ strip N a b) (hs : s ∈ ys N r) :
    den a * count N (r*s) ≤
      (1.00002 * (N:ℝ) / log N) * (W N r * W N s) := by
  obtain ⟨hr,hl,hb⟩ := mem_filter.mp hr
  obtain ⟨hs,hy,ht⟩ := mem_filter.mp hs
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hz : 0 < 1-size N r-size N s := by linarith only [hb,hu,ht]
  have hd := den_bound ha hl (hb.trans hu) hy ht
  have hL := log_pos (Article169.BG06.large hn)
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs0 : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ count N (r*s) from Nat.cast_nonneg _)).trans ?_
  have hd0 := (den_pos ha (hl.trans (hb.trans hu))).le.trans hd
  refine (mul_le_mul_of_nonneg_left (per_product hn pr ps hz) hd0).trans_eq ?_
  rw [Nat.cast_mul,W,W]
  field_simp

private def area (a b : ℝ) :=
  (b - a + 1/10^14) * ((1/3 - a)/2 + 1/10^14)

private lemma strip_bound (hn : threshold ≤ N) (ha : 0.087 ≤ a)
    (hab : a ≤ b) (hu : b ≤ 1/3) :
    den a * (∑ r ∈ strip N a b, row N r) ≤
      (1.00002 * (N:ℝ) / log N) * area a b := by
  have hL := log_pos (Article169.BG06.large hn)
  have hp : 0 ≤ 1.00002 * (N:ℝ) / log N := by positivity
  have hs : 0 ≤ (1/3 - a)/2 + 1/10^14 := by linarith only [hab,hu]
  unfold row area
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (strip_mass_low hn ha hab) hs) hp)
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨_,hl,hb⟩ := mem_filter.mp hr
  rw [mul_sum]
  refine (sum_le_sum (s := ys N r) fun s h => pointwise hn ha hu hr h).trans ?_
  rw [← mul_sum,← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (A88N10.W_nn _ _)) hp
  refine (C86N05.strip_mass hn (by norm_num : (0.10:ℝ) ≤ 1/3)
    (show 1/3 ≤ (1-size N r)/2 by linarith only [hb,hu])).trans ?_
  linarith only [hl]

#print axioms pointwise
#print axioms strip_bound

/- Cover [0.087,1/3] by 739 intervals of width 1/3000. After taking
   the minimum of the denominator and using both strip estimates,
   the contribution of strip i in units of N/log N is at most
     1.5001 * (1000-X i) / (X i * (2000-X i)).
   The integer price rounds this up in units of 10^(-9). -/
private def X (i : ℕ) := 261 + i
private def x (i : ℕ) : ℝ := (X i:ℝ) / 3000
private def price (i : ℕ) :=
  1500100000 * (1000 - X i) / (X i * (2000 - X i)) + 1

private theorem price_sum : A88N15.accumulate price 739 = 593705367 := by decide +kernel

private lemma grid_cover (N : ℕ) :
    ∑ r ∈ strip N 0.087 (1/3), row N r ≤
      ∑ i ∈ range 739, ∑ r ∈ strip N (x i) (x (i+1)), row N r := by
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (row_nonneg N) x (strip N) hsub 739 (by decide)
  rw [show x 0 = 0.087 by norm_num [x,X],show x 739 = 1/3 by norm_num [x,X]] at h
  exact h

variable {i : ℕ}

private lemma x_bounds (hi : i < 739) :
    0.087 ≤ x i ∧ x i ≤ x (i+1) ∧ x (i+1) ≤ 1/3 := by
  have h : (i:ℝ) ≤ 738 := by exact_mod_cast (show i ≤ 738 by omega)
  unfold x X
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) i]
  constructor <;> linarith only [h]

private lemma rounded (hi : i < 739) :
    1.00002 * area (x i) (x (i+1)) ≤ den (x i) * ((price i:ℝ) / 10^9) := by
  have hx : X i ≤ 999 := by unfold X; omega
  have hd : 0 < X i * (2000 - X i) := Nat.mul_pos (by unfold X; omega) (by omega)
  have hq : 1500100000 * (1000 - X i) ≤ X i * (2000 - X i) * price i :=
    (Nat.lt_mul_div_succ _ hd).le
  have h := (Nat.cast_le (α:=ℝ)).mpr hq
  rw [Nat.cast_mul 1500100000,Nat.cast_sub (show X i ≤ 1000 by omega),
    Nat.cast_mul (X i * _),Nat.cast_mul (X i),Nat.cast_sub (show X i ≤ 2000 by omega)] at h
  norm_num only [Nat.cast_ofNat] at h
  have hX : (X i:ℝ) ≤ 999 := by exact_mod_cast hx
  have hstep : x (i+1) - x i = 1/3000 := by unfold x X; push_cast; ring
  rw [area,hstep,den]
  unfold x
  linarith only [h,hX]

private lemma cell_bound (hn : threshold ≤ N) (hi : i < 739) :
    ∑ r ∈ strip N (x i) (x (i+1)), row N r ≤
      ((price i:ℝ) / 10^9) * ((N:ℝ) / log N) := by
  obtain ⟨ha,hab,hu⟩ := x_bounds hi
  apply le_of_mul_le_mul_left _ (den_pos ha (hab.trans hu))
  refine (strip_bound hn ha hab hu).trans ?_
  have h := mul_le_mul_of_nonneg_right (rounded hi)
    (div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N))
  rw [mul_div_assoc]
  linarith only [h]

#print axioms price_sum
#print axioms grid_cover
#print axioms rounded
#print axioms cell_bound

/-- The certified upper sum. Parity plays no role in the volume calculation. -/
theorem region_count_grid (hn : threshold ≤ N) :
    ((A88N05.region (S N) (A88N05.abovePrimes N (1/3)) N).card : ℝ) ≤
      0.593705367 * (N : ℝ) / Real.log N := by
  refine ((reduction N).trans (grid_cover N)).trans ?_
  have h := sum_le_sum (s := range 739) fun i hi => cell_bound hn (mem_range.mp hi)
  rw [← sum_mul,← sum_div,Article169.A88N15.sum_acc,price_sum] at h
  refine h.trans_eq ?_
  norm_num
  ring

-- Retain the named parity argument for the common R89 interface.
set_option linter.unusedVariables false in
/-- R89 switching volume for the exact set of products in mem_S. -/
theorem region_count (hn : threshold ≤ N) (he : Even N) :
    ((A88N05.region (S N) (A88N05.abovePrimes N (1/3)) N).card : ℝ) ≤
      0.60 * (N : ℝ) / Real.log N := by
  exact (region_count_grid hn).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (log_natCast_nonneg _))

#print axioms region_count_grid
#print axioms region_count
end Article169.C89N04

