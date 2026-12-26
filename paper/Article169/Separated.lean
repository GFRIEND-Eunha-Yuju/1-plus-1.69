import Article169.Progression51
import Article169.G19
import Article169.G10

/-! Independent truncation levels for early and late prime penalties. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Separated
open Finset Sift Thin Band Real
abbrev Weights := Finset ℕ → ℝ
def earlyCharge (N p : ℕ) :=
  18 - 18 * ∑ q ∈ primes (Cut.low N), indicator q (N-p)
def lateCharge (N p : ℕ) (v : ℕ → ℕ → ℝ) :=
  ∑ q ∈ latePrimes N, tariff N q * indicator q (N-p) * (v q p)^2
def point (N p D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) :=
  earlyCharge N p * (test N D w p)^2 -
    lateCharge N p (fun q => test N (d q) (v q))
def score (N D : ℕ) (w : Weights) (d : ℕ → ℕ) (v : ℕ → Weights) :=
  ∑ p ∈ pool N, log p * point N p D w d v
def earlyForm (N D : ℕ) (w : Weights) (f : ℕ → ℝ) :=
  ∑ s ∈ Y15.family (Cut.low N) D, ∑ t ∈ Y15.family (Cut.low N) D,
    let b := Nat.lcm (modulus s) (modulus t)
    w s * w t * (18*f b - 18 * ∑ q ∈ primes (Cut.low N), f (Nat.lcm q b))
def lateForm (N : ℕ) (d : ℕ → ℕ) (v : ℕ → Weights) (f : ℕ → ℝ) :=
  ∑ q ∈ latePrimes N, tariff N q *
    ∑ s ∈ Y15.family (Cut.low N) (d q), ∑ t ∈ Y15.family (Cut.low N) (d q),
      v q s * v q t * f (Nat.lcm q (Nat.lcm (modulus s) (modulus t)))
def limit (N : ℕ) := ⌊(N:ℝ)^(0.499:ℝ)⌋₊
def earlyC (N D : ℕ) (w : Weights) (b : ℕ) := earlyForm N D w (fun a => if a=b then 1 else 0)
def lateC (N : ℕ) (d : ℕ → ℕ) (v : ℕ → Weights) (b : ℕ) := lateForm N d v (fun a => if a=b then 1 else 0)
def radius (N : ℕ) := ⌊(N:ℝ)^(0.205:ℝ)⌋₊
def adaptive (N q : ℕ) := Nat.sqrt (limit N / q)
def density (N b : ℕ) : ℝ := if b.Coprime N then Weighted.x N / b.totient else 0
def deficit (N D : ℕ) := (∑ q ∈ G19.early N, Z13.a q) -
  (∑ s ∈ G19.support N D, (s.card:ℝ) * Y05.g Z13.a s) / Z13.G (G19.support N D)
end Article169.Separated
