import Route58.Single58
import Route58.N19
import Route58.N15

/-! Counts involving a distinguished prime in the first band.
The untruncated weight is retained on complements with at least five factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Base59
open Finset Anchor57 Base57 Base58 BM19
def single (N : ℕ) := (clean N).filter fun p => (start N p).card = 1
def double (N : ℕ) := (clean N).filter fun p => (start N p).card = 2
def rest (N p : ℕ) := (N-p).primeFactors \ start N p
def loss (N j : ℕ) := ∑ p ∈ single N with (N-p).primeFactorsList.length = j, boosted N p
def net (N : ℕ) := ∑ p ∈ single N with 3 ≤ (N-p).primeFactorsList.length, boosted N p
def multi (N : ℕ) := ∑ p ∈ clean N with 2 ≤ (start N p).card, boosted N p
def pureMass (N : ℕ) := ∑ p ∈ single N, boosted N p
def active (N j : ℕ) := (Single58.once N).filter fun p => (N-p).primeFactorsList.length = j
end Article169.Base59
