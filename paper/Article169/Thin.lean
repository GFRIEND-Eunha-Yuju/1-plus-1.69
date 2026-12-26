import Article169.Shared
import Article169.Obstruction

/-! Clean, high-sector-free survivors split by the number of low marks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Thin
open Finset Tables
def core (N : ℕ) := (Exceptions.clean N).filter fun p => rough N (N-p) ∧ ¬Sector.high (N-p) N
def smallCount (N p : ℕ) := (V20.low N (N-p)).length
def rank (N p : ℕ) := (N-p).primeFactorsList.length
def few (N : ℕ) := (core N).filter fun p => smallCount N p ≤ 1
def many (N : ℕ) := (core N).filter fun p => 2 ≤ smallCount N p
def angles (N : ℕ) := (Angle.live N).filter fun p => smallCount N p ≤ 1
def main (N : ℕ) := ∑ p ∈ few N, W N (N-p)
def cost (N : ℕ) := ∑ p ∈ angles N, W N (N-p)
def piece (N i j : ℕ) := (angles N).filter fun p => rank N p = i ∧ smallCount N p = j
def term (N i j : ℕ) := ∑ p ∈ piece N i j, W N (N-p)
def gain (N : ℕ) := ∑ p ∈ many N, max (-W N (N-p)) 0
def highStart (N : ℕ) := Cut.z N 0.2945
def latePrimes (N : ℕ) := (primes (highStart N)) \ primes (Cut.low N)
def cell (N i : ℕ) := (few N).filter fun p => V20.low N (N-p) = [i]
def emptyCell (N : ℕ) := (few N).filter fun p => V20.low N (N-p) = []
end Article169.Thin
