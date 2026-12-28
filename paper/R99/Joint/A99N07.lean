import Gap98
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A99N07
open Finset Real
open A93N11 (shell strip outer mid)
open A95N11 (rate net)
open A94N19 (tight)
open A97N11 (shellBest shellOffer shellCash joint)
variable {N : ℕ}

/-- Use the complementary box to cap the area paid at the old shell price. -/
theorem shell_upper (hn : threshold ≤ N) :
    ((shell N).card:ℝ) < 0.00011571492796755 * ((N:ℝ)/log N) := by
  have ha := A97N12.area_le hn
  unfold A95N19.area A97N12.exactVol at ha
  have hl := log_natCast_nonneg N
  linarith only [ha,B95N11.volume hn,show 0 ≤ (N:ℝ)/log N by positivity]

/-- The old price loses more than the largest possible repricing of the shell. -/
theorem tilt_loss (hn : threshold ≤ N) (he : Even N) :
    rate * (CN N / log N) * (shell N).card - (tight N).card +
      (A94N19.gain N - 0.0000000000000001157149279125 * H N) <
      A94N19.best N - 6e-26 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hu := mul_le_mul_of_nonneg_left (shell_upper hn).le
    (by positivity : 0 ≤ CN N / log N)
  rw [show CN N / log N * (0.00011571492796755 * ((N:ℝ)/log N)) =
    0.00011571492796755 * H N by unfold H; ring] at hu
  have hp := A95N11.low_price hn he
  rw [mul_div_assoc] at hp
  rw [A94N19.best_eq]
  unfold rate
  linarith only [hu,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) (shell N).card),
    P13.hpos (above hn)]

def rejection (N : ℕ) :=
  A97N12.secondary N + (shellBest N - B95N11.bonus N)

theorem cancel (N : ℕ) :
    Gap98.rest N = A95N19.exclusions N + ((B95N17.bad N).card:ℝ) +
      joint N + H N / 10^98 + rejection N / 2 := by
  have hw : (∑ x ∈ Extent94.box N, net N x) =
      rate * (CN N / log N) * (Extent94.box N).card +
      Composite94.saved N - (Composite94.wide N).card := by
    unfold net
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    unfold Composite94.saved Composite94.wide
    ring
  unfold Gap98.rest A96N11.supplement A97N12.clipped A97N11.gain A97N11.rebate
    A97N11.best rejection
  linarith only [hw,A97N12.primary_eq N]

theorem rejection_cap (hn : threshold ≤ N) (he : Even N) :
    rejection N ≤ shellCash N + 2 * A97N11.fee N := by
  have h : rejection N = rate * (CN N / log N) * (shell N).card -
      (tight N).card + shellBest N := by
    unfold rejection
    linarith only [A97N12.secondary_eq hn]
  rw [h,shellBest,add_max,max_le_iff]
  constructor
  · apply sub_le_iff_le_add.mp
    unfold shellCash
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    unfold net
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    unfold tight shellOffer A94N19.negativeSaved
    exact le_of_eq (by ring)
  · have hc : A94N19.best N - 2 * (H N / 10^241) ≤ shellCash N :=
      (le_max_right _ _).trans (le_max_right _ _)
    unfold A97N11.fee
    linarith only [hc,tilt_loss hn he,P13.hpos (above hn)]

theorem rest_cap (hn : threshold ≤ N) (he : Even N) :
    Gap98.rest N + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + A95N19.exclusions N + 1.17e-98 * H N := by
  have hp := A97N11.prime_lower hn he
  unfold A97N11.primePrice at hp
  have hs := rejection_cap hn he
  unfold A97N11.fee at hs
  rw [cancel]
  linarith only [hp,hs,B95N17.bad_tiny hn,P13.hpos (above hn)]

theorem joint_nn (N : ℕ) : 0 ≤ joint N := by
  have h := A97N11.value_le (N:=N) (empty_subset _)
  simpa [A97N11.value,A97N11.overlap,A97N11.load] using h

theorem secondary_cap (hn : threshold ≤ N) (he : Even N) :
    A97N12.secondary N ≤ rejection N ∧
    rejection N < 2 * (D b170 N:ℝ) + 3.21e-99 * H N := by
  refine ⟨le_add_of_nonneg_right (sub_nonneg.mpr (A97N11.shell_le hn he)),?_⟩
  have hp := A97N11.prime_lower hn he
  unfold A97N11.primePrice at hp
  have hs := rejection_cap hn he
  unfold A97N11.fee at hs
  linarith only [hp,hs,joint_nn N,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card,P13.hpos (above hn)]

/-- The two clipping rebates alone must be large unless the prime count
is already large. This is before charging the signed net of the shell. -/
def gross (N : ℕ) := A95N11.rebate N (strip N) (outer N) +
  A95N11.rebate N (mid N) (strip N)

theorem gross_floor (hn : threshold ≤ N) (he : Even N) :
    1.157e-25 * H N < gross N + 2 * (D b170 N:ℝ) := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hs := mul_le_mul_of_nonneg_left (B95N11.shell_volume hn)
    (show 0 ≤ CN N / log N by positivity)
  rw [show CN N / log N * (0.00011571492796754957585810881 * ((N:ℝ)/log N)) =
    0.00011571492796754957585810881 * H N by unfold H; ring] at hs
  have hx := mul_le_mul_of_nonneg_right (A96N11.extra_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  have hu : (∑ x ∈ shell N, A96N11.adjusted N x) ≤ rejection N := by
    have h : (∑ x ∈ shell N, A96N11.adjusted N x) ≤
        (∑ x ∈ shell N, net N x) + A96N11.score N (strip N,outer N) +
          A96N11.score N (mid N,strip N) := by
      rw [A94N19.shell_sum hn,A94N19.shell_sum hn (net N)]
      have aux (S T : Finset ℕ) :
          (∑ x ∈ A88N05.region S T N, A96N11.adjusted N x) ≤
          (∑ x ∈ A88N05.region S T N, net N x) + A96N11.score N (S,T) := by
        refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
        rw [← A94N19.rows,← A94N19.rows N S T (net N),A96N11.offer,← sum_add_distrib]
        refine sum_le_sum fun r _ ↦ ?_
        unfold A96N11.bid
        rw [add_sub_cancel]
        exact le_max_left _ _
      linarith only [aux (strip N) (outer N),aux (mid N) (strip N)]
    have hb : shellOffer N ≤ shellBest N := le_max_left _ _
    unfold shellOffer A94N19.negativeSaved at hb
    unfold net at h
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
    have heq := A97N12.secondary_eq hn
    unfold tight at heq
    unfold rejection
    linarith only [heq,h,hb]
  unfold A96N11.adjusted at hu
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  have hg : 0 ≤ (∑ x ∈ shell N, net N x) + gross N := by
    rw [A94N19.shell_sum hn,gross]
    have aux (S T : Finset ℕ) : 0 ≤ (∑ x ∈ A88N05.region S T N, net N x) +
        A95N11.rebate N S T := by
      rw [← A97N12.score_eq]
      exact (A96N17.kept_nn _ _ _).trans (A97N12.score_ge N S T)
    linarith only [aux (strip N) (outer N),aux (mid N) (strip N)]
  linarith only [hs,hx,hu,hg,(secondary_cap hn he).2,P13.hpos (above hn)]

#print axioms tilt_loss
#print axioms cancel
#print axioms rejection_cap
#print axioms rest_cap
#print axioms secondary_cap
#print axioms gross_floor
end Article169.A99N07
