import Route53.Core53
import PreGen52

/-! The finite linear sieve as a linear functional on progression counts. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Kernel53
open Finset Sift Core53 Mertens52 GoldbachBelowTwo GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire

attribute [local irreducible] Mertens52.start Mertens52.eps

abbrev Data := ℕ → ℝ
def realAP (N : ℕ) : Data := ap N (fun _ => 1)
def level (N : ℕ) (c D : ℝ) := max (z N c) D
def factor (up : Bool) (N : ℕ) (c D : ℝ) :=
  let s := Real.log (level N c D) / Real.log (z N c)
  if up then buchstabF cBuchstab s + 25000 * eps
  else buchstabf cBuchstab s - 25000 * eps
def coeff (up : Bool) (N : ℕ) (c D : ℝ) :=
  if up then lamPreUpperGen start (small N c) (level N c D)
  else lamPreLowerGen start (z N c) (small N c) (level N c D)

def tail (P : Finset ℕ) (d : ℕ) (w : ℕ → ℝ) (x : Data) :=
  ∑ q ∈ (∏ p ∈ P, p).divisors, w q * (x (Nat.lcm d q) - gMul gShift q * x d)
def test (up : Bool) (N d : ℕ) (c D : ℝ) (x : Data) : ℝ :=
  x d * (Q11.density (small N c) * factor up N c D) +
    tail (small N c) d (coeff up N c D) x

theorem test_sub (up : Bool) (N d : ℕ) (c D : ℝ) (x y : Data) :
    test up N d c D (x-y) = test up N d c D x - test up N d c D y := by
  simp only [test,tail,Pi.sub_apply,sub_mul,mul_sub, sum_sub_distrib]
  ring

/-- The choice of the decomposition may depend on the row and on the subset. -/
structure Schedule where
  initial : ℝ
  cutoff : ℕ → ℝ
  base : ℝ
  third : ℕ → ℝ
  fourth : ℕ → ℕ → ℝ

def Direct (D : ℝ) : Schedule := ⟨ordinary,fun _ => ordinary,D,fun _ => D,fun _ _ => D⟩

def Valid (N : ℕ) (s : Schedule) : Prop :=
  0 < s.initial ∧ s.initial ≤ ordinary ∧
    ∀ q ∈ V04.band N s.initial ordinary, 0 < s.cutoff q ∧ s.cutoff q ≤ V04.size N q

theorem valid_direct (N : ℕ) (D : ℝ) : Valid N (Direct D) := by
  simp [Valid,Direct,V04.band,ordinary]

def opened (N d : ℕ) (s : Schedule) (x : Data) :=
  test false N d s.initial s.base x -
  (∑ q ∈ V04.band N s.initial ordinary, test true N (Nat.lcm d q) (s.cutoff q) (s.third q) x) +
  ∑ q ∈ V04.band N s.initial ordinary, ∑ l ∈ V04.band N (s.cutoff q) (V04.size N q),
    test false N (Nat.lcm (Nat.lcm d q) l) (V04.size N l) (s.fourth q l) x

theorem direct (N d : ℕ) (D : ℝ) (x : Data) :
    opened N d (Direct D) x = test false N d ordinary D x := by
  simp [opened,Direct,V04.band]

theorem opened_sub (N d : ℕ) (s : Schedule) (x y : Data) :
    opened N d s (x-y) = opened N d s x - opened N d s y := by
  simp only [opened,test_sub,sum_sub_distrib]
  abel

theorem multiply (N d q : ℕ) :
    V04.mark N q (V04.mark N d (fun _ => 1)) =
      V04.mark N (Nat.lcm d q) (fun _ => 1) := by
  funext p
  by_cases h : d ∣ N-p <;> by_cases k : q ∣ N-p <;>
    simp [V04.mark,Nat.lcm_dvd_iff,h,k]

theorem exact_decomposition (N d : ℕ) (s : Schedule) (hv : Valid N s) :
    V04.restricted N ordinary (fun _ => 1) d =
    V04.restricted N s.initial (fun _ => 1) d -
    (∑ q ∈ V04.band N s.initial ordinary,
      V04.restricted N (s.cutoff q) (fun _ => 1) (Nat.lcm d q)) +
    ∑ q ∈ V04.band N s.initial ordinary, ∑ l ∈ V04.band N (s.cutoff q) (V04.size N q),
      V04.restricted N (V04.size N l) (fun _ => 1) (Nat.lcm (Nat.lcm d q) l) := by
  have h := V04.decomposition (N:=N) (V04.mark N d (fun _ => 1)) hv.2.1 s.cutoff
    (fun q hq => (hv.2.2 q hq).2)
  simpa only [multiply,V04.sift_mark] using h

end Article169.Kernel53
