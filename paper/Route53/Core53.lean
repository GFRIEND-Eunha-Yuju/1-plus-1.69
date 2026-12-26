import Route52.Book52
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.Core53
open Finset Tables Sift

def labels (f : ℕ → ℕ) (s : Finset ℕ) : List ℕ :=
  (s.toList.map f).insertionSort (· ≤ ·)
def matchCount (f : ℕ → ℕ) (s : Finset ℕ) (k : List ℕ) : ℕ :=
  (s.powerset.filter fun t => labels f t = k).card
def tag (N : ℕ) (k : List ℕ) (p : ℕ) :=
  if 100 ≤ k.headD 0 then coarse (level N p) else level N p
def low (N : ℕ) (s : Finset ℕ) := s.filter fun p => level N p < 16
def choices (N : ℕ) (k : List ℕ) :=
  (low N (primes N)).powerset.filter fun t => labels (tag N k) t = k
def obsSum (N : ℕ) (k : List ℕ) := ∑ t ∈ choices N k,
  V04.restricted N ordinary (fun _ => 1) (modulus t)
def expected (N m : ℕ) (k : List ℕ) :=
  matchCount (tag N k) (low N m.primeFactors) k
def tally (N : ℕ) (k : List ℕ) := ∑ p ∈ pool N,
  if rough N (N-p) then (expected N (N-p) k:ℝ) else 0
def pieces (N d : ℕ) := ((pool N).filter fun p => d ∣ N-p).image fun p => N-p
def z (N : ℕ) (c : ℝ) := (N:ℝ)^c

end Article169.Core53
