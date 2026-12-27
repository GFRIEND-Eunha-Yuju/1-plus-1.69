import Prefix86
import A86N01
import A86N03
import A86N12
import A86N20

/-! A uniform distribution theorem for the outer product. The Page set
depends only on N. Its cardinality is at most one even though both the
first prime and the second prime endpoint vary. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Product86
open Real Finset LeanLab.PNTPort Product85
open A80N05 (Pair low)
open A86N20 (coefficient retained corrected)
variable {N : ℕ} {p : Pair} {x : ℝ}

def exceptionSet (N : ℕ) := (low N N).filter (fun p => ∃ z, Page81.Candidate N p z)

theorem unique (hn : threshold ≤ N) : (exceptionSet N).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp r hr
  obtain ⟨_,z,hz⟩ := mem_filter.mp hp
  obtain ⟨_,w,hw⟩ := mem_filter.mp hr
  exact (Page81.unique hn hz hw).1

theorem large_exception (hn : threshold ≤ N) (hp : p ∈ exceptionSet N) : 10^100 ≤ p.1 := by
  obtain ⟨_,z,hz⟩ := mem_filter.mp hp
  exact Page81.large hn hz

theorem psi (hn : threshold ≤ N) (hp : p ∈ low N N) (hexc : p ∉ exceptionSet N)
    (hx : (N:ℝ) ^ (0.41175:ℝ) ≤ x) :
    ‖BV.psiChi x p.2‖ ≤ 0.12 * x / log x ^ 14 := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hu := log_le_log (by positivity) hx
  rw [log_rpow hN] at hu
  have hl : 0.41 * log N ≤ log x := by linarith only [hu,log_natCast_nonneg N]
  have hl' : 0 < log x := by linarith only [hl,Grid80.tall hn]
  have hq := (A80N05.in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have : NeZero p.1 := ⟨by omega⟩
  have h : ¬ ∃ z, B81N09.Near N p x z := by
    rintro ⟨z,hz⟩
    exact hexc (mem_filter.mpr ⟨hp,z,hz.1⟩)
  have hb : ‖BV.psiChi x p.2 - Prime82.smooth p x‖ ≤ 0.01 * x / log x ^ 14 :=
    A86N01.unsmooth_range hn hx0 hl p.2
  refine (norm_le_norm_sub_add _ (Prime82.smooth p x)).trans
    ((add_le_add hb (A86N12.regular_sum hn hx0 hl hp h)).trans ?_)
  rw [← add_div,← add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hx0.le)
    (by positivity)

theorem character (hn : threshold ≤ N) (hp : p ∈ low N N) (hexc : p ∉ exceptionSet N) :
    ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 :=
  ordinary hn p.2 (A86N03.endpoint hn p.2 fun _ hx _ => psi hn hp hexc hx)

theorem distribution (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ moduli N, |((onAP N q).card:ℝ) - corrected N (exceptionSet N) q| ≤
      (N:ℝ) / (10^102 * log N ^ 3) :=
  A86N20.distribution hn he fun _ hp hexc => character hn hp hexc

theorem sieve (hn : threshold ≤ N) (he : Even N)
    {z : ℕ} {a : ℕ → ℝ} (ha : Upper N z a) :
    (OffDiagonal.count N:ℝ) ≤ (z:ℝ) + 1 + (coefficient N a 1 * (region N).card +
      retained N (exceptionSet N) a + (N:ℝ) / (10^102 * log N ^ 3)) / 2 :=
  A86N20.sieve hn he ha fun _ hp hx => character hn hp hx

theorem single (hn : threshold ≤ N) {z : ℂ} (hz : Page81.Candidate N p z) :
    exceptionSet N = {p} := by
  have hp : p ∈ exceptionSet N := mem_filter.mpr ⟨(mem_filter.mp hz.1).1,z,hz⟩
  exact eq_singleton_iff_unique_mem.mpr ⟨hp,fun _ h => card_le_one.mp (unique hn) _ h _ hp⟩

theorem residual (hn : threshold ≤ N) (a : ℕ → ℝ) :
    retained N (exceptionSet N) a = 0 ∨
      ∃ p z, Page81.Candidate N p z ∧ 10^100 ≤ p.1 ∧
        retained N (exceptionSet N) a = coefficient N a p.1 * proj N p := by
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · left; simp [A86N20.retained,h]
  obtain ⟨hp,z,hz⟩ := mem_filter.mp h
  right
  refine ⟨p,z,hz,Page81.large hn hz,?_⟩
  rw [A86N20.retained,single hn hz,inter_eq_right.mpr (singleton_subset_iff.mpr hp),
      sum_singleton]

#print axioms psi
#print axioms distribution
#print axioms sieve
#print axioms residual
end Article169.Product86
