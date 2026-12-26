import Article169.Window

/-! Euler density comparison at strict real cutoffs for a finite set of primes. -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Density52
open Finset Real

def sectionV (P : Finset ℕ) (w : ℝ) := Q11.density (P.filter fun p : ℕ => (p : ℝ) < w)

/-- Omitting prime factors can only increase the product. -/
private theorem density_anti {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ p ∈ t, Nat.Prime p) :
    Q11.density t ≤ Q11.density s := by
  have hs := Q11.density_nonneg s (fun p h => ht p (hst h))
  have hd (p : ℕ) (h : p ∈ t \ s) : 1 ≤ (p : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (ht p (mem_sdiff.mp h).1).two_le
    linarith
  have hu : Q11.density (t \ s) ≤ 1 :=
    prod_le_one₀ (fun p h => sub_nonneg.mpr (div_le_self zero_le_one (hd p h)))
      (fun p h => sub_le_self _ (div_nonneg zero_le_one (zero_le_one.trans (hd p h))))
  have he : Q11.density (t \ s) * Q11.density s = Q11.density t := prod_sdiff hst
  exact he.symm.trans_le (mul_le_of_le_one_left hs hu)

/-- The integer window starts at the ceiling of w and ends strictly below z.
The comparison also covers vanishing prefix products. -/
theorem comparison {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) {w z : ℝ}
    (hw : 4 ≤ w) (hz : w ≤ z) :
    sectionV P w * (log w - 6.5) ≤ sectionV P z * log z := by
  let q := ⌈w⌉₊ - 1
  let n := ⌈z⌉₊ - 1
  let s := P.filter fun p : ℕ => (p : ℝ) < w
  let t := P.filter fun p : ℕ => (p : ℝ) < z
  have hw4 : 4 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil w)
  have hceil := Nat.ceil_mono hz
  have hq : 2 ≤ q := by unfold q; omega
  have hqn : q ≤ n := Nat.sub_le_sub_right hceil 1
  have hst : s ⊆ t := by
    intro p h
    obtain ⟨hP, hlt⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hP, hlt.trans_le hz⟩
  have hsub : t \ s ⊆ n.primesLE \ q.primesLE := by
    intro p h
    obtain ⟨ht, hs⟩ := mem_sdiff.mp h
    obtain ⟨hP, hlt⟩ := mem_filter.mp ht
    have hu : p < ⌈z⌉₊ := Nat.lt_ceil.mpr hlt
    have hl : ⌈w⌉₊ ≤ p := Nat.ceil_le.mpr (not_lt.mp fun h => hs (mem_filter.mpr ⟨hP, h⟩))
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by unfold n; omega, hp p hP⟩, ?_⟩
    intro hmem
    have := Nat.le_of_mem_primesLE hmem
    unfold q at this
    omega
  have hv : Window.V q n ≤ Q11.density (t \ s) :=
    density_anti hsub (fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hn0 : (0 : ℝ) < n := hq0.trans_le (Nat.cast_le.mpr hqn)
  have hlow : w ≤ 2 * (q : ℝ) := (Nat.le_ceil w).trans
    (by exact_mod_cast (show ⌈w⌉₊ ≤ 2 * q by unfold q; omega))
  have hhigh : (n : ℝ) < z := Nat.lt_ceil.mp (show n < ⌈z⌉₊ by unfold n; omega)
  have hl := log_le_log (by linarith only [hw] : 0 < w) hlow
  rw [log_mul (by norm_num) hq0.ne'] at hl
  have hbound : log w - 6.5 ≤ Q11.density (t \ s) * log z := by
    calc
      _ ≤ log q - 5.78 := by linarith only [hl, log_two_lt_d9]
      _ ≤ Window.V q n * log n := (Window.comparison hq hqn).1
      _ ≤ Window.V q n * log z :=
        mul_le_mul_of_nonneg_left (log_le_log hn0 hhigh.le) (Window.V_nonneg q n)
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (log_nonneg (by linarith only [hw, hz]))
  have hs := Q11.density_nonneg s (fun p h => hp p (mem_filter.mp h).1)
  have he : Q11.density (t \ s) * Q11.density s = Q11.density t := prod_sdiff hst
  refine (mul_le_mul_of_nonneg_left hbound hs).trans_eq ?_
  rw [← mul_assoc, mul_comm (Q11.density s), he]
  rfl

end Article169.Density52
