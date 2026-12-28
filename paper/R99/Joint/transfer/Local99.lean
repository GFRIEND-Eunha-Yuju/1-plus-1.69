import Gap99
import A99N08

/-! Local criteria before maximizing over cuts. In particular, no comparison
between the density of primes and the target count is assumed. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.Local99
open Real Finset
open A97N11 (cuts gross)
open A96N11 (Block cell)
open A99N08 (survivors demand)
open A99N12.Fine (shellCash)
variable {N : ℕ} {b : Block}

theorem raw (N : ℕ) (b : Block) :
    demand N b - (((cell N b).filter (A94N19.screened N)).card:ℝ) =
    gross N b + A97N11.fee N := by
  unfold demand gross A95N11.net
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  ring

theorem local_count (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N) :
    demand N b - (survivors N b).card + shellCash N / 2 +
      (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + 1.101e-219 * H N := by
  have hp : ({b} : Finset Block) ⊆ cuts N := singleton_subset_iff.mpr hb
  have hh : A97N11.stable N {b} := by simp [A97N11.stable]
  have h := Boundary99.le_best hp
  rw [Boundary99.estimate,A97N11.stable_value hh,sum_singleton,card_singleton,
    Nat.cast_one,Boundary99.saving] at h
  unfold A99N12.Fine.fee at h
  linarith only [raw N b,A99N08.remove hn hb,h,Power99.boundary hn he,
    (Power99.small hn).2.2,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N) :
    demand N b < (survivors N b).card + (D b170 N:ℝ) + 1.101e-219 * H N := by
  have hs : 0 ≤ shellCash N := le_max_left _ _
  linarith only [local_count hn he hb,hs,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

theorem forced (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0)
    (hb : b ∈ cuts N) : demand N b < (survivors N b).card + 1.101e-219 * H N := by
  simpa [hz] using margin hn he hb

theorem positive (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    (hm : (survivors N b).card + 1.101e-219 * H N ≤ demand N b) : 0 < D b170 N :=
  Nat.pos_of_ne_zero fun hz ↦ (not_lt.mpr hm) (forced hn he hz hb)

theorem article
    (h : ∀ N : ℕ, Even N → threshold ≤ N → ∃ b ∈ cuts N,
       (survivors N b).card + (3439258/10^12 + 1.101e-219) * H N ≤ demand N b) :
    Statement312 := by
  intro N he hn
  obtain ⟨b,hb,hm⟩ := h N he hn
  linarith only [margin hn he hb,hm]

#print axioms raw
#print axioms local_count
#print axioms margin
#print axioms forced
#print axioms positive
#print axioms article
end Article169.Local99
