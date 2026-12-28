import High100

/-! Arbitrary prices on the rows of the switched triangle.
The distribution error is paid once at the largest allowed price. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.Density101
open Finset Real
open A95N10 (S P term count u bill info d logpos cells)
open A88N05 (region)
open B95N20 (rate discrepancy)
variable {N : ℕ} {f : ℕ → ℝ} {C : ℝ}

def volume (N : ℕ) (f : ℕ → ℝ) := ∑ s ∈ S N, f s * (1/s:ℝ)
def applied (N : ℕ) (f : ℕ → ℝ) :=
  ∑ x ∈ region (S N) (A95N10.P N) N, f x.1 * term N x
def back (N : ℕ) (f : ℕ → ℝ) :=
  ∑ s ∈ S N, f s * u N s * max 0 (-discrepancy N s)
def mass (N : ℕ) (f : ℕ → ℝ) := ∑ s ∈ S N, f s * (u N s * count N s)
def scale (N : ℕ) := 1.00000000000000000000000000000000001 * (N:ℝ) / log N
def rowSlack (N : ℕ) (f : ℕ → ℝ) := scale N * volume N f - mass N f

theorem reindex (N : ℕ) (f : ℕ → ℝ) :
    applied N f = ∑ s ∈ S N, f s * (u N s * bill N s) := by
  have h : ∑ s ∈ S N, ∑ x ∈ region {s} (A95N10.P N) N, f x.1 * term N x =
      applied N f := by
    simpa [applied] using Clip94.fibers N (S N) (A95N10.P N) (fun _ ↦ True)
      (fun x => f x.1 * term N x)
  rw [← h]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [bill,mul_sum,mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [term,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]

theorem nonneg (hn : threshold ≤ N) (hf : ∀ s ∈ S N, 0 ≤ f s) :
    0 ≤ volume N f ∧ 0 ≤ back N f ∧ 0 ≤ rowSlack N f := by
  refine ⟨sum_nonneg fun s hs => mul_nonneg (hf s hs) (by positivity),?_,?_⟩
  · exact sum_nonneg fun s hs => mul_nonneg
      (mul_nonneg (hf s hs) (B95N20.dp.le.trans (info hn hs).2.2.1)) (le_max_left _ _)
  rw [rowSlack,sub_nonneg,volume,mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [mul_left_comm (scale N)]
  exact mul_le_mul_of_nonneg_left (A95N10.row hn hs) (hf s hs)

theorem transfer (hn : threshold ≤ N) (he : Even N)
    (hc : 0 ≤ C) (hf : ∀ s ∈ S N, f s ∈ Set.Icc 0 C) :
    applied N f + back N f ≤ rate N * mass N f + C * (H N / 10^241) := by
  let T := (S N).filter fun s => 0 ≤ discrepancy N s
  have ht := mul_le_mul_of_nonneg_left
    (B95N20.transfer hn he (show T ⊆ S N from filter_subset _ _)) hc
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [reindex,back,mass,← sum_add_distrib,mul_sum]
  unfold T
  rw [sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s hs => ?_
  have hu := (mul_le_of_le_one_right (hf s hs).1 (info hn hs).2.2.2).trans (hf s hs).2
  by_cases h : 0 ≤ discrepancy N s
  · rw [ite_eq_left h,max_eq_left (neg_nonpos.mpr h)]
    have hi := mul_le_mul_of_nonneg_right hu h
    unfold discrepancy at hi ⊢
    linarith only [hi]
  rw [ite_eq_right h,max_eq_right (neg_nonneg.mpr (le_of_not_ge h)),discrepancy]
  exact le_of_eq (by ring)

def priceFactor : ℝ := 8.00000000000000000032000000000000013

theorem scalar (hn : threshold ≤ N) (he : Even N) :
    rate N * scale N + A94N20.densitySave N ≤ priceFactor * H N := by
  have hm : A94N20.densitySave N + rate N * ((N:ℝ)/log N) = A94N20.coeff * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold scale priceFactor
  rw [mul_div_assoc,mul_left_comm]
  unfold A94N20.coeff A94N20.massCap A94N20.excCap at hm
  linarith only [hm,P13.hpos (above hn),A94N20.densitySave_nn hn he]

def rebate (N : ℕ) (f : ℕ → ℝ) :=
  back N f + rate N * rowSlack N f + A94N20.densitySave N * volume N f

theorem rebate_nn (hn : threshold ≤ N) (he : Even N) (hf : ∀ s ∈ S N, 0 ≤ f s) :
    0 ≤ rebate N f := by
  obtain ⟨hv,hb,hr⟩ := nonneg hn hf
  exact add_nonneg (add_nonneg hb (mul_nonneg (B95N20.rate_nn hn he) hr))
    (mul_nonneg (A94N20.densitySave_nn hn he) hv)

theorem weighted (hn : threshold ≤ N) (he : Even N)
    (hc : 0 ≤ C) (hf : ∀ s ∈ S N, f s ∈ Set.Icc 0 C) :
    applied N f + rebate N f ≤
      priceFactor * H N * volume N f + C * (H N / 10^241) := by
  have hv := (nonneg hn (f:=f) (fun s hs => (hf s hs).1)).1
  have h := mul_le_mul_of_nonneg_right (scalar hn he) hv
  unfold rebate rowSlack
  linarith only [h,transfer hn he hc hf]

#print axioms transfer
#print axioms weighted
end Article169.Density101
