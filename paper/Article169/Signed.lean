import Article169.P01
import Article169.P02
import Article169.P03
import Article169.P14
import Article169.P15

/-! §3.12. All three analytic bounds below refer to the same N and the same weight. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169
def R : ℝ := 66042479488916429880849833 / 700000000000000000000000
def P : ℝ := 6326261122411904740243015076585264978411 / 125000000000000000000000000000000000000
def A : ℝ := 1145352555484476613653 / 1000000000000000000000
def badCost : ℝ := 6633776680679/10^12 * Real.log (500000/349999)
def fee : ℝ := 2*10^(-5:ℤ) + 1/10^6 + (3/10^7)/18 * (7393281823/10^7)
def threshold : ℕ := E 7 14000
def Statement312 : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ)

theorem signed_to_count (N : ℕ) (w : ℕ → ℝ)
    (hw : ∀ m, Two m → w m ≤ 18) :
    (signed N w - loss N w) / 18 - B b170 N ≤ (D b170 N:ℝ) := by
  have h := P03.aggregate N w hw
  rw [P01.split b170, Nat.cast_add] at h
  linarith only [h]

/-- Numeric certificate with no analytic inputs. -/
theorem margin :
    (3439258:ℝ)/10^12 < (R-P-A)/18 - 1/25000 - badCost ∧
    (R-P-A)/18 - 1/25000 - badCost < (3439259:ℝ)/10^12 := by
  unfold R P A badCost
  rw [P15.prelog]
  exact P14.compare

/-- A more general transfer allows different rows and even different fees. -/
theorem transfer (N : ℕ) (w : ℕ → ℝ) (r p a f b c : ℝ)
    (hH : 0 < H N) (hw : ∀ m, Two m → w m ≤ 18)
    (hr : r * H N ≤ signed N w) (hp : loss N w ≤ (p+a) * H N)
    (hb : (B b170 N:ℝ) ≤ b * H N) (hf : 0 ≤ f)
    (gap : c < (r-p-a)/18 - f - b) : c * H N < (D b170 N:ℝ) := by
  have h := mul_lt_mul_of_pos_right gap hH
  linarith only [h, mul_nonneg hf hH.le, hr, hp, hb, signed_to_count N w hw]

/-- The fee is split among the three estimates to avoid charging it twice. -/
structure Estimates (N : ℕ) (w : ℕ → ℝ) (er ep eb : ℝ) : Prop where
  cap : ∀ m, Two m → w m ≤ 18
  rows : (R - 18*er) * H N ≤ signed N w
  positive : loss N w ≤ (P + A + 18*ep) * H N
  excluded : (B b170 N:ℝ) ≤ (badCost + eb) * H N
  errors : er + ep + eb ≤ fee

theorem count_of_estimates {N : ℕ} {w : ℕ → ℝ} {er ep eb : ℝ}
    (hH : 0 < H N) (h : Estimates N w er ep eb) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply transfer N w (R-18*er) (P+A) (18*ep) 0 (badCost+eb) _ hH
    h.cap h.rows h.positive h.excluded le_rfl
  have hfee : fee < 1/25000 := P15.fee
  linarith only [margin.1, h.errors, hfee]

end Article169
