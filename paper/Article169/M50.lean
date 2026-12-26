import Article169.Net

/-! Common definitions for a fourth moment bound on the truncated Selberg mass. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.M50
open Finset Real Y15 Y05

def T (N : ℕ) : ℝ := 249/1000 * log N
def box (N : ℕ) := ((Level.cap N).primesLE.erase 2) ∪ X02.divisors N
def S (N : ℕ) := insert 2 (box N)
def t (N p : ℕ) : ℝ := if p ≤ Level.cap N then log p / T N else 0
def mu (N : ℕ) (s : Finset ℕ) := ∑ p ∈ s, t N p * a N p
def v (N p : ℕ) := t N p ^ 2 * a N p * (1 - a N p)
def c (N p : ℕ) := t N p ^ 3 * a N p * (1 - a N p) * (1 - 2*a N p)
def k (N p : ℕ) := t N p ^ 4 * a N p
def V (N : ℕ) (s : Finset ℕ) := ∑ p ∈ s, v N p
def C (N : ℕ) (s : Finset ℕ) := ∑ p ∈ s, c N p
def K (N : ℕ) (s : Finset ℕ) := ∑ p ∈ s, k N p
def y (N : ℕ) (s u : Finset ℕ) := (∑ p ∈ u, t N p) - mu N s
def A (N : ℕ) (s : Finset ℕ) := ∏ p ∈ s, (1 - a N p)⁻¹
def M (N : ℕ) (s : Finset ℕ) (j : ℕ) :=
  ∑ u ∈ s.powerset, g (a N) u * y N s u ^ j
def Q (x : ℝ) := (0.301 - 0.55*x + 0.15*x^2)^2
def F (x : ℝ) := ∑ p ∈ (⌊exp x⌋₊).primesLE, log p / (p:ℝ)
def W (N j : ℕ) := ∑ p ∈ (Level.cap N).primesLE, (2 / (p:ℝ)) * t N p ^ j
end Article169.M50
