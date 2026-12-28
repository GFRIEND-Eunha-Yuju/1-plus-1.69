import Pooled92

/-! Use the distance to BOTH ends of the first prime band.
The lower bounds on nested intervals below exclude divisors of N. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12500000
open scoped Classical
namespace Article169.Interior93
open Finset Real Sift Charge55 R74Marked R74Quartic
open private Article169.R66A17.bounds from R66A17
open private Article169.R74Quartic.primes from R74Quartic
variable {N p : ℕ}
local notation "w" => ((0.105 : ℝ) - ordinary)
def shape (x : ℝ) := x * (w-x)
def cut (N : ℕ) (d : ℝ) := ∑ p ∈ band N, min (shape (g N p)) (shape d) * Z13.a p

theorem limits (h : p ∈ band N) : 0 ≤ g N p ∧ g N p ≤ w :=
  ⟨sub_nonneg.mpr (BM19.band_size h).1,sub_le_sub_right (BM19.band_size h).2.le _⟩

theorem weight_nn (h : p ∈ band N) : 0 ≤ Z13.a p :=
  one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (Article169.R74Quartic.primes p h).one_le))

theorem zero (N : ℕ) : cut N 0 = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨hl,hu⟩ := limits hp
  rw [show shape 0 = 0 by simp [shape],min_eq_right (show 0 ≤ shape (g N p) from mul_nonneg hl (sub_nonneg.mpr hu)),zero_mul]

theorem step (hn : threshold ≤ N) (c d : ℝ) (hc : 0 ≤ c) (hd : c ≤ d) (hw : 2*d ≤ w) :
    (shape d-shape c) * (2*((0.105-d-(ordinary+d))/(0.105+ordinary))-2/10^12) ≤
      cut N d - cut N c := by
  let a := ordinary + d
  let b := 0.105 - d
  let F := (primes (Cut.z N b) \ primes (Cut.z N a)).filter fun p => ¬ p ∣ N
  have ha : 0.01 ≤ a := by unfold a ordinary; linarith
  have hab : a ≤ b := by unfold a b; linarith
  have hb : b ≤ 1 := by unfold b; linarith
  have hab0 : 0 < a := by linarith only [ha]
  have hb0 := hab0.trans_le hab
  have hsum : 2*((b-a)/(0.105+ordinary))-2/10^12 ≤ ∑ p ∈ F, Z13.a p := by
    refine le_trans ?_ (BD11.interval_lower hn ha hab hb)
    have hx := Real.sum_range_le_log_div (div_nonneg (sub_nonneg.mpr hab)
      (by linarith only [hab,hab0] : 0 ≤ b+a))
      ((div_lt_one (by linarith only [hab,hab0] : 0 < b+a)).mpr (show b-a < b+a by linarith)) 1
    rw [show (1+(b-a)/(b+a))/(1-(b-a)/(b+a)) = b/a by
      rw [div_eq_iff (sub_pos.mpr ((div_lt_one (by linarith : 0 < b+a)).mpr (by linarith)) |>.ne')]
      field_simp [show 0 < b + a by linarith]
      ring] at hx
    norm_num [sum_range_succ] at hx
    rw [show (0.105:ℝ)+ordinary = b+a by unfold b a; ring]
    linarith only [hx]
  have hF : F ⊆ band N := by
    rw [band,BD11.band_eq hn (by decide : 0 < 16),
      show Range52.edge 0 = ordinary by norm_num [Range52.edge,Tables.edges,List.getD,ordinary],
      show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]]
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have mono {x y : ℝ} (h : x ≤ y) : primes (Cut.z N x) ⊆ primes (Cut.z N y) :=
      Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))
    intro p hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mono (by unfold b; linarith : b ≤ 0.105) h1,
      fun h => h2 (mono (by unfold a; linarith : ordinary ≤ a) h)⟩,hu⟩
  have hcd : shape c ≤ shape d := by
    unfold shape
    linarith only [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ w-d-c by linarith)]
  refine (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hcd)).trans ?_
  rw [mul_sum,cut,cut,← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hF (fun p hp _ =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_right (min_le_min_left _ hcd) (weight_nn hp))))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hl,hu⟩ := Article169.R66A17.bounds hn (a:=a) (b:=b) (mem_filter.mp hp).1
  have he : shape d ≤ shape (g N p) := by
    unfold shape g
    unfold a at hl
    unfold b at hu
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)]
  rw [min_eq_right he,min_eq_right (hcd.trans he),sub_mul]

theorem inside (hn : threshold ≤ N) :
    0.000009588584 ≤ ∑ p ∈ band N, shape (g N p) * Z13.a p := by
  have he : cut N 0.00896 ≤ ∑ p ∈ band N, shape (g N p) * Z13.a p :=
    sum_le_sum fun _ hp => mul_le_mul_of_nonneg_right (min_le_left _ _) (weight_nn hp)
  have h0 := step hn 0.00000 0.00056 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h1 := step hn 0.00056 0.00112 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h2 := step hn 0.00112 0.00168 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h3 := step hn 0.00168 0.00224 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h4 := step hn 0.00224 0.00280 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h5 := step hn 0.00280 0.00336 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h6 := step hn 0.00336 0.00392 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h7 := step hn 0.00392 0.00448 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h8 := step hn 0.00448 0.00504 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h9 := step hn 0.00504 0.00560 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h10 := step hn 0.00560 0.00616 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h11 := step hn 0.00616 0.00672 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h12 := step hn 0.00672 0.00728 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h13 := step hn 0.00728 0.00784 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h14 := step hn 0.00784 0.00840 (by norm_num) (by norm_num) (by norm_num [ordinary])
  have h15 := step hn 0.00840 0.00896 (by norm_num) (by norm_num) (by norm_num [ordinary])
  unfold shape at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  unfold ordinary at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  linarith only [he,zero N,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]

def tilt (N k p : ℕ) := g N p - shape (g N p) / den k

theorem tilt_nn (k : ℕ) (p : ℕ) (hp : p ∈ band N) : 0 ≤ tilt N k p := by
  obtain ⟨hl,_⟩ := limits hp
  rw [tilt,sub_nonneg,div_le_iff₀ (den_pos _),shape]
  apply mul_le_mul_of_nonneg_left _ hl
  unfold den
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (show 0 ≤ w by norm_num [ordinary])
  unfold ordinary at h ⊢
  linarith only [hl,h]

def price (k : ℕ) := 0.00163340617768 - 0.000009588584 / den k

theorem reduced (hn : threshold ≤ N) (k : ℕ) :
    (∑ p ∈ band N, tilt N k p * Z13.a p) ≤ price k := by
  simp only [tilt,sub_mul,sum_sub_distrib,div_mul_eq_mul_div,← sum_div]
  exact sub_le_sub (R71A14.moment_refined hn)
    (div_le_div_of_nonneg_right (inside hn) (den_pos _).le)

#print axioms inside
#print axioms reduced
end Article169.Interior93
