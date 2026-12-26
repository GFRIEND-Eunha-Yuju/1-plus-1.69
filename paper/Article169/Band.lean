import Article169.Thin

/-! A prime-counting representation of the new weight and a quadratic
minorant using only progressions of controlled modulus. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Band
open Finset Thin Sift

def whole (N : ℕ) := K05.base N (highStart N)
def solo (N q : ℕ) :=
  (pool N).filter fun p => q ∣ N-p ∧ ∀ r ∈ (primes (highStart N)).erase q, ¬ r ∣ N-p
def value (N q : ℕ) := 18 - V20.debit (Tables.level N q)
def raw (N : ℕ) := 18 * ((whole N).card:ℝ) +
    (∑ q ∈ latePrimes N, value N q * ((solo N q).card:ℝ)) - 18*((Cut.dead N).card:ℝ)
def points (N p : ℕ) := (primes (highStart N)).filter fun q => q ∣ N-p
def tariff (N q : ℕ) : ℝ :=
  if q < Cut.low N then 18 else max 9 (V20.debit (Tables.level N q))
def charge (N p : ℕ) := 18 - ∑ q ∈ points N p, tariff N q
def indicator (d m : ℕ) : ℝ := if d ∣ m then 1 else 0
def test (N D : ℕ) (w : Finset ℕ → ℝ) (p : ℕ) :=
  ∑ t ∈ Y15.family (Cut.low N) D, w t * indicator (modulus t) (N-p)
def minor (N D : ℕ) (w : Finset ℕ → ℝ) :=
  ∑ p ∈ pool N, charge N p * (test N D w p)^2
def entry (N d : ℕ) :=
  18 * ap N (fun _ => 1) d -
  ∑ q ∈ primes (highStart N), tariff N q * ap N (fun _ => 1) (Nat.lcm q d)
def form (N D : ℕ) (w : Finset ℕ → ℝ) :=
  ∑ s ∈ Y15.family (Cut.low N) D, ∑ t ∈ Y15.family (Cut.low N) D,
    w s * w t * entry N (Nat.lcm (modulus s) (modulus t))
def pay (N p : ℕ) :=
  (if p ∈ whole N then (18:ℝ) else 0) +
  ∑ q ∈ latePrimes N, if p ∈ solo N q then value N q else 0
end Article169.Band
