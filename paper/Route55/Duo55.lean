import Route54.Four54
import Route54.U14
import Route54.U17
import Route52.J12a

/-! The first three low bands and their unordered pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.Duo55
open Sift Tables Thin V20 Finset

def fee (i : ℕ) : ℤ := (debits.getD i 0 : ℕ)
def hits (s : List ℕ) := (s.filter (· < 3)).length
def value (s : List ℕ) : ℤ :=
  180000000 - (s.map fee).sum - 106500000 * ((hits s).choose 2 : ℤ)
def early (N : ℕ) := (G19.late N).filter fun q => level N q < 3
def duo (N : ℕ) := (early N).powersetCard 2
def moments (N : ℕ) : ℝ :=
  ∑ p ∈ survivors N, ((hits (low N (N-p))).choose 2 : ℝ)
def pairSum (N : ℕ) : ℝ :=
  ∑ t ∈ duo N, V04.restricted N ordinary (fun _ => 1) (modulus t)
def reciprocal (N : ℕ) : ℝ :=
  ∑ t ∈ duo N, 1 / ((modulus t).totient : ℝ)
def singles (N : ℕ) : ℝ :=
  ∑ i ∈ range 16, ((fee i : ℝ) / 10^7) * J12a.bandCount N i
def radius (N : ℕ) : ℝ := (N:ℝ)^(0.23089:ℝ)
end Article169.Duo55
