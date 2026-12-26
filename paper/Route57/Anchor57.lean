import Route57.Base57

/-! Select a prime of label zero. Only the remaining prime factors are debited. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Anchor57
open Finset Sift Tables Base57
def start (N p : ℕ) := (J12a.band N 0).filter fun r => r ∣ N-p
def side (N p r : ℕ) := ∑ q ∈ (N-p).primeFactors.erase r, pay N q
def weight (N p : ℕ) := ∑ r ∈ start N p, (0.265 - side N p r)
def mass (N : ℕ) := ∑ p ∈ V20.survivors N, weight N p
def pairs (N i : ℕ) := (J12a.band N 0 ×ˢ J12a.band N i).filter fun x => x.1 ≠ x.2
def bag (N i : ℕ) := (pairs N i).image fun x => ({x.1,x.2} : Finset ℕ)
def actual (N : ℕ) (x : ℕ × ℕ) :=
  V04.restricted N ordinary (fun _ => 1) (modulus {x.1,x.2})
def block (N i : ℕ) := ∑ x ∈ pairs N i, actual N x
def paid (N i : ℕ) := ∑ x ∈ pairs N i, pay N x.2 * actual N x
def levelD (N i : ℕ) := (N:ℝ)^(0.394899 - Range52.edge (i+1))
def err (N i : ℕ) (t : Finset ℕ) :=
  |Kernel53.test true N (modulus t) ordinary (levelD N i) (Kernel53.realAP N) -
    Ideal53.price true N (modulus t) ordinary (levelD N i) (T09.X N)|
def loss (N i : ℕ) := ∑ x ∈ pairs N i, err N i {x.1,x.2}
def survivors (N : ℕ) := (Base57.clean N).filter fun p => 0 < weight N p
def bad (N : ℕ) (j : ℕ) := (survivors N).filter fun p => (N-p).primeFactorsList.length = j
def charge (N j : ℕ) := ∑ p ∈ bad N j, weight N p
end Article169.Anchor57
