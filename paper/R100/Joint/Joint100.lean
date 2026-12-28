import Box100
import A100N07
import A100N10
import A100N12
import A100N16

/-! Count the wide and shell regions together. All lower bounds on
one region compete by maximum, not by addition. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 512
namespace Article169.Joint100
open Real Finset
open Cover94 (primeBox primeShell)
open A99N12.Fine (shellCash)
open A100N12 (packed)
open A100N16 (optimum)
open A100N10 (broad raw clean liftBox)
open A94N19 (tight negativeSaved)
open Composite94 (saved wide)
variable {N : ℕ}

def value (N : ℕ) := Box100.price N + shellCash N / 2

theorem window (hn : threshold ≤ N) (he : Even N) :
    ((primeBox N).card:ℝ) + (primeShell N).card / 2 - value N ∈
      Set.Icc (-(1e-241 + 1e-300) * H N) ((3e-241 + 2e-300) * H N) := by
  have h := Box100.two_sided hn he
  have s := A100N07.shellCash_bounds hn he
  unfold value
  constructor <;> linarith only [h.1,h.2,s.1,s.2,P13.hpos (above hn)]

def other (N : ℕ) := A95N19.exclusions N + (A93N10.hits N).card + (A95N18.supplement N).card

theorem other_nn (N : ℕ) : 0 ≤ other N := by
  unfold other A95N19.exclusions
  positivity

theorem price_bound (hn : threshold ≤ N) (he : Even N) :
    value N + other N < (D b170 N:ℝ) + (1e-241 + 4e-300) * H N := by
  unfold other
  linarith only [(window hn he).1,Power99.count hn,P13.hpos (above hn)]

def wideBound (N : ℕ) := max (Box100.price N - H N / 10^241)
  (Boundary99.best N - shellCash N / 2 - 2)

def sideBound (N : ℕ) :=
  max (shellCash N / 2 - H N / 10^300)
    (max (packed N / 2 - H N / 10^241 - 2) (optimum N - H N / 10^241 - 4 * (H N / 10^300)))

theorem wide_cap (hn : threshold ≤ N) (he : Even N) :
    wideBound N ≤ ((primeBox N).card:ℝ) := by
  refine max_le (Box100.two_sided hn he).1 ?_
  obtain ⟨P,hp,h⟩ := Boundary99.attained N
  unfold Boundary99.estimate at h
  linarith only [h,Boundary99.family_bound hn he hp,Composite94.wide_live hn]

theorem side_cap (hn : threshold ≤ N) (he : Even N) :
    sideBound N ≤ ((primeShell N).card:ℝ) / 2 := by
  refine max_le ?_ (max_le ?_ ?_)
  · linarith only [(A100N07.shellCash_bounds hn he).2,P13.hpos (above hn)]
  · linarith only [A100N12.shell_transfer hn he,A99N12.shell_small hn]
  obtain ⟨S,hs,h⟩ := A100N16.attained N
  linarith only [h,A100N16.prime_lower hn he hs,A100N16.half_shell hn hs,A100N16.four hn]

def net (N : ℕ) := wideBound N + sideBound N + other N

theorem count (hn : threshold ≤ N) (he : Even N) :
    net N ≤ (D b170 N:ℝ) + 2 * (H N / 10^300) := by
  unfold net other
  linarith only [wide_cap hn he,side_cap hn he,Power99.count hn]

theorem precision (hn : threshold ≤ N) (he : Even N) :
    ((primeBox N).card:ℝ) + (primeShell N).card / 2 + other N - net N ∈
      Set.Icc 0 ((4e-241 + 3e-300) * H N) := by
  have hw : Box100.price N - H N / 10^241 ≤ wideBound N := le_max_left _ _
  have hs : shellCash N / 2 - H N / 10^300 ≤ sideBound N := le_max_left _ _
  have h := (window hn he).2
  unfold value at h
  unfold net
  constructor
  · linarith only [wide_cap hn he,side_cap hn he]
  linarith only [hw,hs,h]

theorem wide_floor (hn : threshold ≤ N) (he : Even N) :
    6.946456282888364453383836369567007018557 * H N + saved N + liftBox N <
      wideBound N + (clean N).card + A95N19.exclusions N := by
  have h : Boundary99.best N - shellCash N / 2 - 2 ≤ wideBound N := le_max_right _ _
  linarith only [h,A100N10.broad_lower hn he,A100N10.lower (A100N10.broad_cut hn),
    A100N10.clean_bound hn,A100N12.four hn,P13.hpos (above hn)]

theorem side_floor (hn : threshold ≤ N) (he : Even N) :
    0.00064165980855523320927443829151739727752 * H N +
      negativeSaved N + A100N12.debt N < 2 * sideBound N + (tight N).card := by
  have h : packed N / 2 - H N / 10^241 - 2 ≤ sideBound N :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hu := mul_le_mul_of_nonneg_right (A100N12.unit_floor hn he)
    (Nat.cast_nonneg (α:=ℝ) (A93N11.shell N).card)
  linarith only [h,A100N12.scale hn,hu,A100N12.identity hn,A100N12.four hn,P13.hpos (above hn)]

def costs (N : ℕ) := ((clean N).card:ℝ) + (tight N).card / 2
def refunds (N : ℕ) := saved N + liftBox N + (negativeSaved N + A100N12.debt N) / 2 +
  (A93N10.hits N).card + (A95N18.supplement N).card

theorem cost_bound (hn : threshold ≤ N) (he : Even N) :
    6.946777112792642069988473588712765717195 * H N + refunds N <
      costs N + (D b170 N:ℝ) := by
  have h := count hn he
  unfold net other at h
  unfold costs refunds
  linarith only [h,wide_floor hn he,side_floor hn he,P13.hpos (above hn)]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    costs N ≤ 6.946773673534642069988473588712765717195 * H N + refunds N) :
    Statement312 := by
  intro N he hn
  linarith only [cost_bound hn he,h N he hn]

#print axioms window
#print axioms price_bound
#print axioms count
#print axioms precision
#print axioms cost_bound
#print axioms article
end Article169.Joint100
