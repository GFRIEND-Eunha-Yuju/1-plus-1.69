import Mixed84
import Price84

/-! The 190-row lower bound for the corrected model. The retained
credit is common to the ordinary and exceptional branches. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
open scoped Classical
namespace Article169.Sieve84
open Finset Real Sift Charge55
open A81N17 (pairCredit splitSaving)
open A79N17 (singleCredit)
open A80N17 (wideErr)
open B76N17 (singleErr)
variable {N : ℕ} {L : Finset ℕ} {Y : ℝ}

def saved (N : ℕ) := singleCredit N + pairCredit N + 5.3881809 * A78N06.tripleSlack N +
  20.8522542 * A78N17.plus00 N + splitSaving N +
  7.1096750 * wideErr N + 3.1474108 * singleErr N

theorem nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ saved N := by
  have hp : 0 ≤ wideErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold saved
  linarith only [hp,hs,A79N17.singleCredit_nonneg N,A78N17.plus_nonneg N,
    A81N17.pairCredit_nonneg N,A78N06.tripleSlack_nonneg hn he,A81N17.splitSaving_nonneg hn he]

theorem corrected (hM : Bias79.Model N L Y) (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      saved N + 0.022400499999820224005 * Bias79.hard N (modulus L) Y -
      0.000032722143155 * H N -
      18.00000000000018 * Bias79.error N (modulus L) Y ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [Mixed84.joint_error hM hn he, Price84.directional hM hn he]

theorem regular (hn : threshold ≤ N) (he : Even N) :
    66.587100635527746096 * (H N + 0.999999999999 * (H N / log N)) +
      saved N - 18.00000000000018 * totalErr N ≤ Budget64.S N := by
  have hf : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold saved
  linarith only [A81N17.sieve_signed hn he, A77N10.window_nonneg N,hf]

def main (N : ℕ) := 66.58371991338459 * H N +
  66.587100635461 * (H N / log N) + saved N

theorem paid (hn : threshold ≤ N) (he : Even N) {d : ℕ}
    (hd : Squarefree d) (hy : |Y| ≤ T09.X N) (hx : 10^20 ≤ d)
    (hb : Bias79.error N d Y ≤ 0.000186 * H N) : main N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold main
  by_cases hs : d.primeFactors ⊆ small N ordinary
  · have hq : modulus d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hd
    have hM : Bias79.Model N d.primeFactors Y := ⟨hs,by rwa [hq],hy⟩
    have hu := corrected hM hn he
    rw [hq] at hu
    have hk : 0 ≤ Bias79.hard N d Y := sum_nonneg fun _ _ => abs_nonneg _
    linarith only [hp,hh,hb,hk,hu]
  linarith only [hp,hh,hb,regular hn he,Conductor79.outside hn he hs Y]

theorem signed (hn : threshold ≤ N) (he : Even N) : main N < Budget64.S N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
    exact paid hn he hd hy hx hb
  have hp := P13.hpos (above hn)
  unfold main
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),regular hn he,
    Floor82.plain_error hn he (.inl ⟨h,rfl⟩)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.58371991338459 * H N < Budget64.S N := by
  have h := signed hn he
  unfold main at h
  linarith only [h,nonneg hn he,div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.542371076 ∧ Budget64.rowFee N < 1.542371076 := by
  have hp := P13.hpos (above hn)
  have hs : Budget64.rowFee N < 1.542371076 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

#print axioms corrected
#print axioms signed
#print axioms positive
#print axioms improved
