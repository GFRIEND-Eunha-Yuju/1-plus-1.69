import Route60.Pool60
import Route60.Q18
import Route60.Q20

/-! Mixed counts on a strip outside the three early bands. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.Base61
open Finset Base60 Anchor57 Base59 Base57
def middle (N p : ℕ) := (BQ12.strip N).filter fun q => q ∣ N-p
def c (N p : ℕ) := (middle N p).card
def cross (N : ℕ) := ∑ p ∈ V20.survivors N, (a N p:ℝ) * c N p
def triple (N : ℕ) := ∑ p ∈ V20.survivors N, ((a N p).choose 2:ℝ) * c N p
def sides (N : ℕ) := ∑ p ∈ V20.survivors N, (a N p:ℝ) * ((c N p).choose 2:ℝ)
def hits (N : ℕ) := ∑ p ∈ Base59.single N, (c N p:ℝ)
def midDebit (N : ℕ) := ∑ p ∈ Base59.single N, ∑ q ∈ middle N p, pay N q
def earlyDebit (N : ℕ) := ∑ p ∈ Base59.single N, ∑ q ∈ off N p, pay N q
def family (N : ℕ) :=
  ((J12a.band N 0).powersetCard 2 ×ˢ BQ12.strip N).image fun x => insert x.2 x.1
def incidence (N i : ℕ) (p : ℕ) := ((J12a.band N i).filter fun q => q ∣ N-p).card
def firstBlock (N : ℕ) := ∑ i ∈ Ico 3 7, block N i
def lateTriple (N i : ℕ) := ∑ p ∈ V20.survivors N, ((a N p).choose 2:ℝ) * incidence N i p
def solo (N i : ℕ) := ∑ p ∈ Base59.single N, (incidence N i p:ℝ)
end Article169.Base61
