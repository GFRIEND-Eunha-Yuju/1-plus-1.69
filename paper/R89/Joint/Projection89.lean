import A88N05
import Weight88
/-! Sieve at any complete prime interval, allowing a single
nonunit divisor in the first coordinate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Shift89
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod)
open Product85 (w U)
open Product86 (exceptionSet)
open A86N09 (weight cutPrimes)
open A88N05 (PrimeBand region onAP proj twist)
variable {N n q r u : ℕ} (S B : Finset ℕ)

open Switch88 (atom total test Tagged Admissible single_cost tau moment)

open A88N05 (model corrected)
open private Article169.A86N20.combine from A86N20

def full (N q : ℕ) := ((region S B N).card + ∑ p ∈ atMod (capN N) q, proj S B N p) / (q.totient:ℝ)

theorem atom_eq (N : ℕ) (p : Pair) :
    proj S B N p = ∑ x ∈ region S B N, atom N (x.1*x.2) p := by
  simp only [proj,A88N05.raw,twist,mul_sum,Complex.re_sum,atom]

theorem full_eq (N q : ℕ) :
    full S B N q = ∑ x ∈ region S B N, total N (x.1*x.2) q / (q.totient:ℝ) := by
  simp_rw [full,atom_eq,total]
  rw [sum_comm (s:=atMod (capN N) q),← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]

theorem test_eq (N q : ℕ) :
    ((onAP S B N q).card:ℝ) = ∑ x ∈ region S B N, test N (x.1*x.2) q := by
  rw [← mul_one ((onAP S B N q).card:ℝ),← nsmul_eq_mul,← sum_const,onAP,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have hi : ((N:ZMod q) = ((x.1*x.2:ℕ):ZMod q)) ↔ q ∣ N-x.1*x.2 := by
    rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (mem_filter.mp hx).2]
  simp only [test,hi]

theorem deviation (hq : q ∈ slice N) :
    |full S B N q - model S B N q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, if U N < p.1 then ‖twist S B N p.2‖ else 0 := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp hq).1).1)
  rw [full,model,A88N05.small,← sub_div,abs_div,abs_of_pos hp,inv_mul_eq_div,
    add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases h : U N < p.1
  · rw [ite_eq_left h, ite_eq_left h,sub_zero]
    unfold proj A88N05.raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  simp [h]

theorem high (hn : threshold ≤ N) (hb : PrimeBand B N) (hs : S ⊆ Ioc (w N) N) (he : Even N) :
    ∑ q ∈ slice N, |full S B N q - model S B N q| ≤ (N:ℝ) / (10^25 * log N ^ 4) := by
  exact (sum_le_sum fun q hq => deviation S B hq).trans (A88N05.prime_tail S B hn hb hs he)

theorem distribution (hn : threshold ≤ N) (hb : PrimeBand B N) (he : Even N) (hs : S ⊆ Ioc (w N) N) :
    ∑ q ∈ Product85.moduli N, |full S B N q - corrected S B N (exceptionSet N) q| ≤
      H N / 10^241 := by
  have hm := (sum_le_sum fun q (hq : q ∈ slice N) =>
    A88N05.row_error S B hq (exceptionSet N)).trans
    (A88N05.ordinary_sharp S B hn he (A88N05.character S B hn hb hs))
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => abs_nonneg _)) ?_
  refine le_trans ?_ (((add_le_add (high S B hn hb hs he) hm).trans
    (Article169.A86N20.combine hn)).trans (A86N20.error_H hn))
  rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => abs_sub_le _ _ _

#print axioms distribution
end Article169.Shift89
