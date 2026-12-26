import Route59.Pool59
import Route59.P13
import Route59.P19
import Route59.P01
import Route59.P02

/-! Signed losses, grouped by the number of early factors outside the first band. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Base60
open Sift Tables Thin V20 Finset Anchor57 Base57 Base59 Duo55
def a (N p : ℕ) := (start N p).card
def h (N p : ℕ) := hits (V20.low N (N-p))
def b (N p : ℕ) := h N p - a N p
def other (N : ℕ) := early N \ J12a.band N 0
def mixed (N : ℕ) := ∑ p ∈ V20.survivors N, (a N p:ℝ) * b N p
def missed (N : ℕ) := ∑ p ∈ V20.survivors N, ((a N p).choose 2:ℝ) * b N p
def sidePairs (N : ℕ) := ∑ p ∈ V20.survivors N, ((b N p).choose 2:ℝ)
def hitsOne (N : ℕ) := ∑ p ∈ Base59.single N, (b N p:ℝ)
def debit (N : ℕ) := ∑ p ∈ Base59.single N, ∑ q ∈ rest N p, pay N q
def logGain (N : ℕ) := ∑ p ∈ Base59.single N, ∑ q ∈ start N p, (0.105 - V04.size N q)
def charge (N : ℕ) := 0.5775 * ((Band59.short N).card:ℝ) + Shift59.shiftedNet N 0.2945
def pairSum (N : ℕ) := ∑ t ∈ (other N).powersetCard 2,
  V04.restricted N Sift.ordinary (fun _ => 1) (modulus t)
def off (N p : ℕ) := (other N).filter fun q => q ∣ N-p
end Article169.Base60
