import A97N13
import A96N12
import B95N16

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A98N13
open Finset Real A97N13
open A96N12 (bin unused)
open Square94 (part rest)
open private Article169.B95N16.least from B95N16
open private Article169.A94N20.eps from A94N20
variable {N m : ℕ}

def charged (N : ℕ) := exceptions N ∪ higher N
def opposite (N : ℕ) := (charged N).image fun m ↦ N-m
def missed (N : ℕ) := bin N 0.18 0.37426 \ opposite N
def returned (N : ℕ) : ℝ :=
  (missed N).card + ((unused N 0.18 0.37426).card:ℝ) + recovery N (stripe N) + outside N

theorem data (hn : threshold ≤ N) (h : m ∈ charged N) :
    m ∈ rest N ∧ m ∈ outputs N (stripe N) := by
  rcases mem_union.mp h with hm|hm
  · obtain ⟨hm,hp⟩ := mem_filter.mp hm
    obtain ⟨hg,ho,_⟩ := (membership hn).mp hm
    obtain ⟨ha,hs⟩ := mem_filter.mp (mem_filter.mp hg).1
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hp⟩,hs⟩,ho⟩
  exact ⟨(mem_sdiff.mp (mem_inter.mp hm).1).1,(mem_inter.mp hm).2⟩

theorem detect (hn : threshold ≤ N) : opposite N ⊆ bin N 0.18 0.37426 := by
  intro n h
  obtain ⟨m,hm,rfl⟩ := mem_image.mp h
  obtain ⟨hr,ho⟩ := data hn hm
  refine mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨m,hr,rfl⟩),?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ho
  obtain ⟨ha,hu⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hs,ht⟩ := mem_product.mp ha
  have hw := stripe_sub N hs
  have e := Article169.B95N16.least (Wide94.facts hn hw).1 (mem_filter.mp ht).2.1
    (Cover94.fits hn hw ht).1.le
  unfold A96N12.exponent C86N05.rem
  rw [Nat.sub_sub_self hu,e]
  exact ⟨(stripe_spec hs).1.le,(stripe_spec hs).2⟩

theorem count (hn : threshold ≤ N) :
    (quads N).card + (higher N).card + (missed N).card = (bin N 0.18 0.37426).card := by
  have hd : Disjoint (exceptions N) (higher N) := by
    refine disjoint_left.mpr fun m hm h ↦ ?_
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    have hk := (mem_filter.mp ((membership hn).mp hm).1).2
    obtain ⟨hr,hnot⟩ := mem_sdiff.mp (mem_inter.mp h).1
    exact hnot (mem_filter.mpr ⟨hr,Or.resolve_left hk hp⟩)
  have hi : (opposite N).card = (charged N).card := by
    apply card_image_of_injOn
    intro m hm n hn' e
    have a := A96N12.rest_lt hn (data hn hm).1
    have b := A96N12.rest_lt hn (data hn hn').1
    change N-m = N-n at e
    omega
  rw [risk_count hn,← card_union_of_disjoint hd,add_comm]
  change (missed N).card + (charged N).card = _
  rw [← hi]
  exact card_sdiff_add_card_eq_card (detect hn)

theorem price : B95N02.price 0.18 0.37426 < 8.01890626445243515 := by
  unfold B95N02.price Transfer95.coeff
  norm_num [A86N05.kernel,Article169.A94N20.eps]
  linarith only [endpoints.2,low_end.1]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    ((quads N).card:ℝ) + (higher N).card + (missed N).card +
      (unused N 0.18 0.37426).card < 8.01890626445243515 * H N := by
  rw [← Nat.cast_add,← Nat.cast_add,count hn]
  exact (A96N12.joint_bin hn he (by norm_num [Transfer95.a]) (by norm_num)
    (by norm_num)).trans_lt (mul_lt_mul_of_pos_right price (P13.hpos (above hn)))

theorem obstruction (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + returned N <
      (D b170 N:ℝ) + 2.46062743533074654427 * H N := by
  unfold returned
  linarith only [joint hn he,band_margin hn he]

#print axioms detect
#print axioms joint
#print axioms obstruction

/-- A fresh application of the reverse sieve on each successive subinterval
telescopes the primitive, but adds a positive endpoint error at every split. -/
theorem price_lower : 8.018906264452435148 < B95N02.price 0.18 0.37426 := by
  unfold B95N02.price Transfer95.coeff
  norm_num [A86N05.kernel,Article169.A94N20.eps]
  linarith only [endpoints.1,low_end.2]

theorem split_price (l u : ℝ) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    B95N02.price l u + 1/10^241 ≤ B95N02.price l t + B95N02.price t u := by
  have hp : 0 ≤ A86N05.kernel t := by
    have hh := sub_pos.mpr hu
    unfold A86N05.kernel
    positivity
  unfold B95N02.price Transfer95.coeff Article169.A94N20.eps
  linarith only [hp]

theorem subdivide (f : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, i ≤ n → 0 < f i ∧ f i < 1) :
    B95N02.price (f 0) (f (n+1)) + (n:ℝ)/10^241 ≤
      ∑ i ∈ range (n+1), B95N02.price (f i) (f (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have ht := h (n+1) le_rfl
    have hp := split_price (f 0) (f (n+1+1)) ht.1 ht.2
    linarith only [hp,ih (fun i hi ↦ h i (by omega))]

theorem split_barrier (f : ℕ → ℝ) (n : ℕ)
    (ha : f 0 = 0.18) (hb : f (n+1) = 0.37426)
    (h : ∀ i, i ≤ n → 0 < f i ∧ f i < 1) :
    2.46062743533074654227 + (n:ℝ)/10^241 <
      (∑ i ∈ range (n+1), B95N02.price (f i) (f (i+1))) - 5.55827882912168860573 := by
  have hs := subdivide f n h
  rw [ha,hb] at hs
  linarith only [hs,price_lower]

#print axioms split_barrier

end Article169.A98N13
