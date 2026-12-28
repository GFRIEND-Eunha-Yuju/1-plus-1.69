import Gap97
import A97N12
noncomputable section
namespace Article169.A98N12
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
variable {N : ℕ}

def recovered (N : ℕ) := A97N12.unspent N + A97N11.gain N
def cap : ℝ := 0.000003439258000000000000006861417356
def farRate : ℝ := 2.086567759589232816427130357660792
def barrier : ℝ := 2.086564320331232816427130350799374644

theorem fee_window (hn : threshold ≤ N) :
    Gap97.fee N + recovered N ∈ Set.Ioo ((cap - 1/10^36) * H N) (cap * H N) := by
  obtain ⟨hl,hu⟩ := A97N12.interval hn
  unfold A97N12.cap at hl hu
  unfold Gap97.fee recovered A97N11.increment cap
  constructor <;> linarith only [hl,hu]

theorem joint_gap (hn : threshold ≤ N) (he : Even N) :
    Gap97.deficit N + recovered N < cap * H N ∧ Gap97.deficit N < cap * H N := by
  have h : Gap97.deficit N ≤ Gap97.fee N := le_trans (min_le_left _ _) (min_le_left _ _)
  have hp : 0 < recovered N := add_pos_of_nonneg_of_pos (A97N12.unspent_nn N) (A97N11.gain_pos hn he)
  constructor <;> linarith only [h,hp,(fee_window hn).2]

def switchPrice (N : ℕ) := farRate * H N - Gap97.fee N

theorem switch_window (hn : threshold ≤ N) :
    switchPrice N - recovered N ∈ Set.Ioo (barrier * H N) ((barrier + 1/10^36) * H N) := by
  obtain ⟨hl,hu⟩ := fee_window hn
  unfold cap at hl hu
  unfold switchPrice barrier farRate
  constructor <;> linarith only [hl,hu]

theorem far_obstruction (hn : threshold ≤ N)
    (hc : Gap97.credit N ≤ barrier * H N + recovered N) :
    Gap97.deficit N = min (Gap97.fee N) (A97N07.deficit N) ∧
    ∀ w : ℝ, 0 < w → Gap97.fee N <
      (1-w) * Gap97.fee N + w * (farRate * H N - Gap97.credit N) := by
  have h := (switch_window hn).1
  unfold switchPrice at h
  have d : Gap97.fee N < farRate * H N - Gap97.credit N := by linarith only [h,hc]
  refine ⟨min_eq_left ((min_le_left _ _).trans d.le),?_⟩
  intro w hw
  linarith only [mul_lt_mul_of_pos_left d hw]

#print axioms joint_gap
#print axioms switch_window
#print axioms far_obstruction

/-- Charge the direct Chen branch after removing the shared hit count. -/
def direct (N : ℕ) := (B b170 N:ℝ) - Score97.savedCredit N -
  0.76685464909613648126939 * H N

def mass (N : ℕ) := B90N09.primeMass N / 2 + A93N10.defect N +
  ((A95N18.supplement N).card:ℝ) + (B95N17.bad N).card +
  A96N11.supplement N + A95N19.exclusions N + A97N12.clipped N +
  A97N11.gain N - Score97.savedCredit N

theorem direct_identity (hn : threshold ≤ N) :
    direct N + recovered N = mass N - 0.76685464909613648126939 * H N := by
  unfold direct recovered mass A97N12.unspent
  linarith only [A93N10.bad_exact hn]

theorem direct_window (hn : threshold ≤ N) :
    mass N - (direct N - Gap97.fee N) ∈
      Set.Ioo (0.766858088354136481269390006861417355 * H N)
        (0.766858088354136481269390006861417356 * H N) := by
  obtain ⟨hl,hu⟩ := fee_window hn
  unfold cap at hl hu
  constructor <;> linarith only [hl,hu,direct_identity hn]

theorem direct_strict (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - direct N < (D b170 N:ℝ) ∧
    direct N < farRate * H N - Gap97.credit N := by
  have h := Score97.chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  unfold direct farRate Gap97.credit
  constructor <;> linarith only [h,B95N09.two_price hn he]

/-- Any gain from the far branch requires this stronger prime-mass estimate. -/
theorem mass_obstruction (hn : threshold ≤ N) (he : Even N)
    (hm : 0.766858088354136481269390006861417356 * H N ≤ mass N) :
    Gap97.fee N < direct N ∧
    Gap97.deficit N = min (Gap97.fee N) (A97N07.deficit N) := by
  have h : Gap97.fee N < direct N := by linarith only [hm,(direct_window hn).2]
  exact ⟨h,min_eq_left ((min_le_left _ _).trans (h.trans (direct_strict hn he).2).le)⟩

#print axioms direct_window
#print axioms direct_strict
#print axioms mass_obstruction
end Article169.A98N12
