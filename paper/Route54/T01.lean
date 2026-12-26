import Route53.Ideal53

noncomputable section
namespace Article169.T01
open Finset Sift Kernel53

variable {P R : Finset ℕ} {N d : ℕ} {w : Data} {up : Bool} {c D : ℝ}

/-- The indices needed by the kernel, ignoring zero weights. -/
def Covers (R P : Finset ℕ) (d : ℕ) (w : Data) : Prop :=
  d ∈ R ∧ ∀ q ∈ (modulus P).divisors, w q ≠ 0 → Nat.lcm d q ∈ R

/-- Testing at one coordinate combines all terms with that index. -/
def unitAt (r : ℕ) : Data := fun m => if m = r then 1 else 0

theorem tail_dot (h : Covers R P d w) (x : Data) :
    Kernel53.tail P d w x = ∑ r ∈ R, Kernel53.tail P d w (unitAt r) * x r := by
  simp only [Kernel53.tail, sum_mul]
  rw [sum_comm (s := R)]
  refine sum_congr rfl fun q hq => ?_
  by_cases hw : w q = 0
  · simp [hw]
  simp only [mul_assoc, sub_mul, ← mul_sum, sum_sub_distrib]
  simp [unitAt, ite_mul, h.1, h.2 q hq hw]

theorem test_dot (h : Covers R (small N c) d (coeff up N c D)) (x : Data) :
    test up N d c D x = ∑ r ∈ R, test up N d c D (unitAt r) * x r := by
  simp only [test, add_mul, sum_add_distrib]
  rw [tail_dot h x]
  congr 1
  simp only [unitAt, ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left h.1]
  exact mul_comm _ _

/-- With separated factors, product bounds suffice for the range. -/
theorem Covers.of_mul (hd : d ∈ R) (hc : d.Coprime (modulus P))
    (hm : ∀ q ∈ (modulus P).divisors, w q ≠ 0 → d * q ∈ R) : Covers R P d w := by
  refine ⟨hd, fun q hq hw => ?_⟩
  rw [(hc.of_dvd_right (Nat.mem_divisors.mp hq).1).lcm_eq_mul]
  exact hm q hq hw

theorem Covers.coprime (h : Covers R P d w) (hd : N.Coprime d)
    (hp : N.Coprime (modulus P)) :
    Covers (R.filter (fun r => N.Coprime r)) P d w := by
  refine ⟨mem_filter.mpr ⟨h.1, hd⟩, fun q hq hw => mem_filter.mpr ⟨h.2 q hq hw, ?_⟩⟩
  exact (hd.mul_right (hp.of_dvd_right (Nat.mem_divisors.mp hq).1)).of_dvd_right
    (Nat.lcm_dvd_mul _ _)

theorem test_dot_coprime (h : Covers R (small N c) d (coeff up N c D))
    (hd : N.Coprime d) (x : Data) :
    test up N d c D x = ∑ r ∈ R with N.Coprime r, test up N d c D (unitAt r) * x r :=
  test_dot (h.coprime hd (Sift.coprime (mem_powerset.mpr (Finset.Subset.refl _)))) x

end Article169.T01
