import Route60.Pool60
import R62_Q03
import R62_Q05
import R62_Q08

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
open scoped Classical

namespace Article169.R63Q13

open Article169

/-- The scalar conclusions that are actually available from the checked
Route60 and R62 producers.  The symbols are deliberately abstracted because
none of the checked producers identifies these quantities with the missing
branch bounds. -/
def CheckedScalarInterface
    (h f s a sh lg sg d z t o c v r q : ℝ) : Prop :=
  0 < h ∧
  0 ≤ f ∧ 0 ≤ s ∧ 0 ≤ a ∧ 0 ≤ sh ∧ 0 ≤ lg ∧ 0 ≤ sg ∧ 0 ≤ d ∧
  0 ≤ z ∧ 0 ≤ t ∧ 0 ≤ o ∧ 0 ≤ c ∧ 0 ≤ v ∧ 0 ≤ r ∧ 0 ≤ q ∧
  f = z + 18 * o - c - v ∧
  lg ≤ sg ∧
  sg < 2.0692325365 * h ∧
  q ≤ 5.253439218 * h ∧
  60.91243913292 * h + 5.3207547 * r < t ∧
  z + 18 * o + 5.3207547 * r - t < 114.494803631 * h ∧
  z + 18 * o + c ≤ 186.819001 * h ∧
  0.73315919865 * h < 0.5775 * sh + s ∧
  s + 0.5595322 * sh < 1.11971445122 * h ∧
  s < 1.11971445122 * h ∧
  0.5775 * lg - d < (0.5775 * 2.0692325365) * h ∧
  a < 2.0692325365 * h ∧
  0.58291576863 * h < sh + a ∧
  0.58584965117 * h < sh + a

/-- The exact branch predicates after the scalar abstraction. -/
def FirstTarget (h f : ℝ) : Prop :=
  f ≤ 60.91237722627 * h

def SecondTarget (h s : ℝ) : Prop :=
  s ≤ 0.73315721247 * h

def ThirdTarget (h a : ℝ) : Prop :=
  a ≤ 0.58584621191 * h

/-- The two producer-level premises isolated in R62. -/
def FirstBalance (h z c v r q : ℝ) : Prop :=
  z + 38.68592337772 * h ≤ c + v + 5.3207547 * r + 18 * q

def ActualPrimeTarget (h lg d : ℝ) : Prop :=
  0.5775 * lg - d ≤ 0.73315721247 * h

/-- Exact rational arithmetic records the three relevant gaps. -/
theorem first_target_gap :
    (60.91237722627 : ℝ) < 60.91243913292 := by
  norm_num

theorem second_target_gap :
    (0.73315721247 : ℝ) < 1.11971445122 := by
  norm_num

theorem third_target_gap :
    (0.58584621191 : ℝ) < 2.0692325365 := by
  norm_num

theorem checked_bridge_first {N : ℕ}
    (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hc : (OffDiagonal.count N : ℝ) + BQ06.credit N +
      (Q06.diagonal N).card ≤ 5.253439218 * H N)
    (hbala : R62Q03.balance N) :
    Pool60.sufficient N := by
  exact Or.inl (R62Q03.firstBranch_of_charged hn hc hbala)

theorem checked_bridge_second {N : ℕ}
    (hactual : R62Q05.actualPrimeBound N) :
    Pool60.sufficient N := by
  exact Or.inr (Or.inl (R62Q05.shiftedNet_of_actualPrimeBound hactual))

theorem checked_bridge_third {N : ℕ}
    (hactive : ((Base59.active N 3).card : ℝ) +
      ((Base59.active N 4).card : ℝ) ≤ 0.58584621191 * H N) :
    Pool60.sufficient N := by
  exact Or.inr (Or.inr hactive)

/-- A fully checked scalar interface can coexist with failure of all three
Pool60 branches.  Every decimal is an exact rational in Lean.  This is an
interface countermodel, so it does not assert that these values arise from an
actual integer N. -/
theorem all_checked_interfaces_allow_all_three_fail :
    ∃ h f s a sh lg sg d z t o c v r q : ℝ,
      CheckedScalarInterface h f s a sh lg sg d z t o c v r q ∧
      ¬ FirstTarget h f ∧
      ¬ SecondTarget h s ∧
      ¬ ThirdTarget h a ∧
      ¬ FirstBalance h z c v r q ∧
      ¬ ActualPrimeTarget h lg d := by
  refine ⟨1, 70, 0.8, 0.6, 0.1, 2, 2, 0, 70, 70, 0, 0, 0, 0, 0, ?_⟩
  constructor
  · norm_num [CheckedScalarInterface]
  · constructor
    · norm_num [FirstTarget]
    · constructor
      · norm_num [SecondTarget]
      · constructor
        · norm_num [ThirdTarget]
        · constructor
          · norm_num [FirstBalance]
          · norm_num [ActualPrimeTarget]

/-- Consequently, exact arithmetic over the checked scalar directions cannot
prove the disjunction defining Pool60.sufficient.  One of the missing
producer estimates must add a new coupling inequality. -/
theorem no_scalar_forcing :
    ¬ (∀ h f s a sh lg sg d z t o c v r q : ℝ,
        CheckedScalarInterface h f s a sh lg sg d z t o c v r q →
        (FirstTarget h f ∨ SecondTarget h s ∨ ThirdTarget h a)) := by
  intro hforce
  obtain ⟨h, f, s, a, sh, lg, sg, d, z, t, o, c, v, r, q,
      hfacts, hf, hs, ha, _, _⟩ := all_checked_interfaces_allow_all_three_fail
  rcases hforce h f s a sh lg sg d z t o c v r q hfacts with h₁ | h₂ | h₃
  · exact hf h₁
  · exact hs h₂
  · exact ha h₃

end Article169.R63Q13
