import Mathlib

/-! Counting conventions of Guo–Li–Luo–Shen–Yan, §1. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169

def Fits (b : ℝ) (m : ℕ) : Prop :=
  m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r*q ∧ (r:ℝ) ≤ (q:ℝ)^b
def Two (m : ℕ) : Prop :=
  m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r*q
def Bad (b : ℝ) (m : ℕ) : Prop :=
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r*q ∧ (q:ℝ)^b < (r:ℝ)
def primes (N : ℕ) := (Finset.range N).filter Nat.Prime
def D (b : ℝ) (N : ℕ) := ((primes N).filter fun p => Fits b (N-p)).card
def D12 (N : ℕ) := ((primes N).filter fun p => Two (N-p)).card
def B (b : ℝ) (N : ℕ) := ((primes N).filter fun p => Bad b (N-p)).card
def E : ℕ → ℕ → ℕ
  | 0, t => t
  | j+1, t => 10 ^ E j t

def b170 : ℝ := 349999 / 500000
def bAll : ℝ := 2499 / 2500
def LL (b : ℝ) (N : ℕ) : Prop :=
  ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
    N = p + r*q ∧ (r:ℝ) ≤ (q:ℝ)^b

def OddPrime := {p : ℕ // p.Prime ∧ 2 < p}
def cFactor (p : ℕ) : ℝ := 1 - 1 / ((p:ℝ)-1)^2
def C2 : ℝ := ∏' p : OddPrime, cFactor p.val
def CN (N : ℕ) : ℝ :=
  C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
def H (N : ℕ) : ℝ := CN N * N / (Real.log N)^2

def signed (N : ℕ) (w : ℕ → ℝ) := ∑ p ∈ primes N, w (N-p)
def loss (N : ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ (primes N).filter (fun p => ¬ Two (N-p)), max (w (N-p)) 0

def freeTwo (m : ℕ) : Prop :=
  m.Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ m = r*q
def wedge (b : ℝ) (m : ℕ) : Prop :=
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ m = r*q ∧ (q:ℝ)^b < (r:ℝ)
def freeSum (N : ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ (primes N).filter (fun p => freeTwo (N-p)), w p
def wedgeSum (b : ℝ) (N : ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ (primes N).filter (fun p => wedge b (N-p)), w p

end Article169
