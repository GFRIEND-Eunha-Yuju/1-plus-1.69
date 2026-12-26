import Article169.G12
import Article169.G04
import Article169.F20

/-! Weighted progression sums used in the signed lower estimate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Weighted
open Finset Sift Real

def total (N d : ℕ) (w : Finset ℕ → ℝ) :=
  ∑ p ∈ pool N, log p * (Band.charge N p * (Band.test N d w p)^2)
def coeff (N d : ℕ) (w : Finset ℕ → ℝ) (q : ℕ) := G12.coeff N d w q
def interval (N d : ℕ) := Icc 1 (G12.level N d)
def coprime (N d : ℕ) := (interval N d).filter (fun q => q.Coprime N)
def smallLevel (N d : ℕ) : Prop := (G12.level N d:ℝ) ≤ (N:ℝ)^(0.498:ℝ)
def logAP (N q : ℕ) := ap N (fun p => log p) q
def x (N : ℕ) : ℝ := ((N-2:ℕ):ℝ)
def tau (q : ℕ) : ℝ := q.divisors.card
def model (N d : ℕ) (w : Finset ℕ → ℝ) :=
  ∑ q ∈ coprime N d, coeff N d w q * (x N / q.totient)
def psiErr (N d : ℕ) (w : Finset ℕ → ℝ) :=
  ∑ q ∈ coprime N d, coeff N d w q * (F20.psiAP (x N) q N - x N / q.totient)
end Article169.Weighted
