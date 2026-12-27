import Switch88
/-! A signed excess argument transfers the switched estimate to every
weight in [0,1], paying the absolute error just once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Switch88
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod)
open Product85 (w U)
open Product86 (exceptionSet)
open A86N09 (weight cutPrimes)
open C86N05 (region onAP proj twist)
variable {N n q r u : ℕ} {S : Finset ℕ}

open C86N05 (rem partners)
open A86N16 (divisorSum)

theorem restrict (hs : Admissible S N) {T : Finset ℕ} (ht : T ⊆ S) :
    Admissible T N := ⟨ht.trans hs.range,fun m hm => hs.tag m (ht hm)⟩

theorem by_sign (f g : ℕ → ℝ) (e : ℝ) (hf : ∀ m ∈ S, 0 ≤ f m ∧ f m ≤ 1)
    (hg : ∀ T ⊆ S, ∑ m ∈ T, g m ≤ e) :
    ∑ m ∈ S, f m * g m ≤ e := by
  refine le_trans ?_ (hg (S.filter fun m => 0 ≤ g m) (filter_subset _ _))
  rw [sum_filter]
  refine sum_le_sum fun m hm => ?_
  split
  · exact mul_le_of_le_one_left (by assumption) (hf m hm).2
  · exact mul_nonpos_of_nonneg_of_nonpos (hf m hm).1 (by linarith)

theorem fibers (S : Finset ℕ) (N : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ region S N, f x = ∑ m ∈ S, ∑ t ∈ partners N m, f (m,t) := by
  unfold region partners
  simp only [sum_filter,sum_product]

def loadAt (N : ℕ) (x : ℕ × ℕ) := divisorSum N (weight N) (rem N x)
def rate (N : ℕ) := 8.001617522 * CN N / log N

theorem excess (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N) :
    ∑ m ∈ S, ∑ t ∈ partners N m, (loadAt N (m,t) - rate N) ≤ H N / 10^125 := by
  rw [← fibers S N (fun x => loadAt N x - rate N),sum_sub_distrib,
      sum_const,nsmul_eq_mul,mul_comm]
  unfold rate loadAt
  rw [C86N05.switch]
  linarith only [switched_average S hn he hs]

theorem weighted (hn : threshold ≤ N) (he : Even N) (hs : Admissible S N)
    (f : ℕ → ℝ) (hf : ∀ m ∈ S, 0 ≤ f m ∧ f m ≤ 1) :
    ∑ x ∈ region S N, f x.1 * loadAt N x ≤
    rate N * (∑ x ∈ region S N, f x.1) + H N / 10^125 := by
  have h := by_sign (S:=S) f (fun m => ∑ t ∈ partners N m, (loadAt N (m,t) - rate N))
    (H N/10^125) hf (fun T ht => excess hn he (restrict hs ht))
  simp only [mul_sum] at h
  rw [← fibers S N (fun x => f x.1 * (loadAt N x - rate N))] at h
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h
  linarith only [h]

#print axioms weighted
end Article169.Switch88
