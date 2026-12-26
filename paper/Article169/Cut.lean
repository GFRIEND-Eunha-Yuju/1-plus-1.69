import Article169.M50

/-! Two cutoffs for the pooled sieve with slope one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Cut
open Finset Real

def z (N : ℕ) (b : ℝ) := ⌈(N:ℝ)^b⌉₊
def low (N : ℕ) := z N Sift.ordinary
def high (N : ℕ) := z N (0.16:ℝ)
def keep (N : ℕ) := (Sift.pool N).filter fun p => ¬Sector.high (N-p) N
def dead (N : ℕ) := (Sift.pool N).filter fun p => Sector.high (N-p) N
def remainder (N : ℕ) := ∑ p ∈ keep N, Tables.W N (N-p)
end Article169.Cut
