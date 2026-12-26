import Route57.Disjoint57
import Route57.M17
import Route57.M19

/-! The price of the 00-pair is reduced by the switching fee.
A third-order debit covers three or more first-band divisors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Base58
open Finset Sift Duo55 Anchor57
def tariff : List ℕ → ℤ
  | [0,0] => 53207549
  | [1,1] => 106415096
  | [0,1] | [1,0] => 49861635
  | [0,2] | [2,0] => 54753144
  | [1,2] | [2,1] => 5660375
  | [2,2] => 9666669
  | _ => 0
def rate (N : ℕ) (t : Finset ℕ) : ℝ :=
  (tariff (Core53.labels (Tables.level N) t) : ℝ) / 10^7
def weighted (N : ℕ) : ℝ :=
  ∑ t ∈ duo N, rate N t * V04.restricted N ordinary (fun _ => 1) (modulus t)
def triples (N : ℕ) := ∑ p ∈ V20.survivors N, ((start N p).card.choose 3 : ℝ)
def hot (N : ℕ) := (Base57.clean N).filter fun p => 0 < BM19.boosted N p
def removed (N : ℕ) := (hot N).filter fun p => 3 ≤ (N-p).primeFactorsList.length
def bill (N : ℕ) := ∑ p ∈ removed N, BM19.boosted N p
def bonus (N : ℕ) := ∑ p ∈ V20.survivors N, BM19.boosted N p
end Article169.Base58
