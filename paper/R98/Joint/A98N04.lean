import A97N04

/-! A finite angular pricing model. The three-factor calculation uses
45 steps and the four-factor calculation uses 12. This result concerns the
weights below. No lower bound for actual prime counts follows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
namespace Article169.A98N04
open Finset

def steps (n : ℕ) := if n = 3 then 45 else 12
def Q : ℕ := 1000000
def den (n j : ℕ) := (steps n)+n+(6-n)*(j+1)
def weight (n j : ℕ) := 6*((steps n)+n)*Q / den n j
def angle (n j : ℕ) : ℝ := (den n j:ℝ) / (6*((steps n)+(n:ℝ)))

def addTerms (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => addTerms f i + f i

def mass (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => if r = 0 then 1 else 0
  | k+1, r => if k = 0 then weight n r else addTerms (fun j => weight n j * mass n k (r-j)) (r+1)

theorem numeric3 : mass 3 3 (steps 3) = 34999456399187612196834 := by decide +kernel
theorem numeric4 : mass 4 4 (steps 4) = 128047266700493000478022797256 := by decide +kernel

lemma terms (f : ℕ → ℕ) (r : ℕ) : addTerms f r = ∑ j ∈ range r, f j := by
  induction r with
  | zero => simp [addTerms]
  | succ r ih => rw [addTerms,ih,sum_range_succ]
lemma mass_step (n k r : ℕ) : mass n (k+1) r =
    ∑ j ∈ range (r+1), weight n j * mass n k (r-j) := by
  rw [mass]
  split
  · rename_i e
    subst k
    rw [sum_eq_single_of_mem r (mem_range.mpr (Nat.lt_succ_self r))]
    · simp [mass]
    intro j hj h
    have := mem_range.mp hj
    simp [mass,show r-j ≠ 0 by omega]
  exact terms _ _

lemma down (n j : ℕ) : (weight n j:ℝ) ≤ Q * (angle n j)⁻¹ := by
  have hd : (0:ℝ) < den n j := by unfold den steps; split <;> positivity
  rw [angle,inv_div,← mul_div_assoc,le_div_iff₀ hd]
  have h := Nat.div_mul_le_self (6*((steps n)+n)*Q) (den n j)
  change weight n j * den n j ≤ _ at h
  rw [mul_comm (6*((steps n)+n))] at h
  exact_mod_cast h

/-- f is the sum of all charges at a vector. Only complete vectors
need cover one unit. Marks may include the minimum, or any other rank. -/
def cost (n : ℕ) (f : List ℕ → ℝ) : ℕ → ℕ → List ℕ → ℝ
  | 0, r, xs => if r = 0 then f xs else 0
  | k+1, r, xs => ∑ j ∈ range (r+1), (angle n j)⁻¹ * cost n f k (r-j) (j::xs)

def Covers (n : ℕ) (f : List ℕ → ℝ) :=
  ∀ xs : List ℕ, xs.length = n → xs.sum = (steps n) → 1 ≤ f xs

lemma dual (n : ℕ) (f : List ℕ → ℝ) (hf : Covers n f)
    (k r : ℕ) (xs : List ℕ) (hl : xs.length+k = n) (hs : xs.sum+r = (steps n)) :
    (mass n k r:ℝ) ≤ (Q:ℝ)^k * cost n f k r xs := by
  induction k generalizing r xs with
  | zero =>
    rw [mass,cost,pow_zero,one_mul]
    split
    · subst r
      simpa using hf xs (by simpa using hl) (by simpa using hs)
    · simp
  | succ k ih =>
    rw [mass_step,Nat.cast_sum,cost,mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    have h := ih (r-j) (j::xs) (by simp only [List.length_cons]; omega)
      (by simp only [List.sum_cons]; omega)
    rw [Nat.cast_mul]
    have h0 := (Nat.cast_nonneg _).trans h
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right (down n j) h0).trans_eq ?_
    rw [pow_succ]
    ring

def price (n : ℕ) (f : List ℕ → ℝ) :=
  8 * (1-(n:ℝ)/6)^(n-1) / ((n.factorial:ℝ)*(n-1).factorial) *
    cost n f n (steps n) [] / (if n = 3 then 1081 else 455)

theorem obstruction (f g : List ℕ → ℝ) (hf : Covers 3 f) (hg : Covers 4 g) :
    5.9752 < price 3 f + price 4 g := by
  have h := dual 3 f hf 3 (steps 3) [] rfl rfl
  have k := dual 4 g hg 4 (steps 4) [] rfl rfl
  rw [numeric3] at h
  rw [numeric4] at k
  unfold price
  norm_num [Q,Nat.factorial] at h k ⊢
  linarith only [h,k]

#print axioms obstruction
end Article169.A98N04
