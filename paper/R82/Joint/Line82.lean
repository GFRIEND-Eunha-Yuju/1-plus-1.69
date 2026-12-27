import B81N05
import B81N09
import B81N04

/-! Uniform bounds on the three finite edges, for both choices of the
left abscissa. The same primitive pair is used on every edge. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
open scoped Classical Real
namespace Article169.Line82
open Real A80N05 B81N09
open A78N12 (node)
open Complex (I Rectangle)
open DirichletCharacter (LFunction)
variable {N k : ℕ} {p : Pair} {s : ℂ} {X : ℝ}

lemma box (hy : 10^38 ≤ log X) (hs : s ∈ Rectangle
    ((a N p X : ℂ) - I*(T X)) ((b X : ℂ) + I*(T X))) :
    a N p X ≤ s.re ∧ s.re ≤ b X ∧ |s.im| ≤ T X := by
  have e : a N p X ≤ b X := (bounds N p hy).2.2.2.le.trans (sides hy).1.le
  have t : -T X ≤ T X := by linarith only [height_min hy]
  simp [Rectangle,Complex.mem_reProdIm,Set.uIcc_of_le e,Set.uIcc_of_le t] at hs
  exact ⟨hs.1.1,hs.1.2,abs_le.mpr hs.2⟩

def ratio (p' : Pair) [NeZero p'.1] (s : ℂ) :=
  ‖deriv (LFunction p'.2) s / LFunction p'.2 s‖

theorem left (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1]
    (t : ℝ) (ht : |t| ≤ T (node N k)) :
    ratio p ((a N p (node N k):ℂ) + t*I) ≤ log (node N k)^2 := by
  have hy := (node_size hn hk).2
  have h := bounds N p hy
  refine (B81N05.derivative_strip hn hk hp ?_ ?_ ?_
    (fun _ hz => left_gap hn hy hz t)).2
  · simpa [w,L] using h.1
  · simpa using h.2.2.2.le.trans (show (1:ℝ) ≤ 2 by norm_num)
  · simpa [T] using ht

theorem horizontal (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1]
    (σ : ℝ) (hσ : a N p (node N k) ≤ σ) (hσ' : σ ≤ b (node N k)) :
    ratio p ((σ:ℂ) + (T (node N k):ℂ)*I) ≤ log (node N k)^2 ∧
    ratio p ((σ:ℂ) + -(T (node N k):ℂ)*I) ≤ log (node N k)^2 := by
  have hy := (node_size hn hk).2
  have ht : 0 ≤ T (node N k) := by linarith only [height_min hy]
  have hl := (bounds N p hy).1.trans hσ
  have hu := hσ'.trans (sides hy).2.1
  constructor
  · refine (B81N05.derivative_strip hn hk hp ?_ ?_ ?_
      (fun _ hz => (horizontal_gap hn hy hz σ).1)).2
    · simpa [w,L] using hl
    · simpa using hu
    · simp [abs_of_nonneg ht]; exact le_rfl
  rw [neg_mul,← sub_eq_add_neg]
  refine (B81N05.derivative_strip hn hk hp ?_ ?_ ?_
    (fun _ hz => (horizontal_gap hn hy hz σ).2)).2
  · simpa [w,L] using hl
  · simpa using hu
  · simp [abs_of_nonneg ht]; exact le_rfl

theorem right (hn : threshold ≤ N) (hk : k ≠ 0) (p : Pair) [NeZero p.1] (t : ℝ) :
    ratio p ((b (node N k):ℂ) + t*I) ≤ log (node N k)^2 := by
  simpa only [b,one_div,ratio] using B81N04.right_node p.2 hn hk t

