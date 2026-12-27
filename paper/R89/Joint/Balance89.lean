import Embedding89
import C89N01
import C89N05
import C89N06

/-! A uniform accounting inequality for prime or semiprime complements.
The parameter a controls the two orientations of the excluded semiprime.
The height is the original article threshold throughout. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Chen89
open Finset Real
open C89N03 (M T)
variable {N : ℕ}

theorem triples (hn : threshold ≤ N) (he : Even N) :
    ((T N).card:ℝ) ≤ (8.001617522 * 0.593705367 + 1/10^99) * H N :=
  Shift89.bounded hn he (C89N04.region_count_grid hn)

theorem first (hn : threshold ≤ N) (he : Even N) :
    (2 * 12.89930042792842606211199999623 - 8.001617522 * 0.593705367 - 1/10^98)
      * H N < 2 * (D12 N:ℝ) + M N := by
  linarith only [C89N03.chen hn he,C89N01.survivors_lower_strong hn he,
    triples hn he,P13.hpos (above hn)]

theorem discarded (hn : threshold ≤ N) (he : Even N) {a b : ℝ}
    (hb : 0 ≤ b) (ha : 0.41175 ≤ a) (ha' : a ≤ 0.5)
    (hcut : (1+b) * a ≤ b * (1 - 47647/1399996000)) :
    2 * (B b N:ℝ) ≤ (8.001617522 * (2 * log ((1-a)/a)) + 1/10^37) * H N := by
  have h := C89N06.bridge_scaled hn hb hcut
  have h' := C89N05.survivors_bound hn he ha ha'
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hu : 90 / log N ≤ 90 / 10^40 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  linarith only [h,h',hp,mul_le_mul_of_nonneg_right hu hp.le]

theorem balance (hn : threshold ≤ N) (he : Even N) {a b c : ℝ}
    (hb : 0 ≤ b) (ha : 0.41175 ≤ a) (ha' : a ≤ 0.5)
    (hcut : (1+b) * a ≤ b * (1 - 47647/1399996000))
    (hc : log ((1-a)/a) ≤ c) :
    (2 * 12.89930042792842606211199999623 - 8.001617522 * (0.593705367 + 2*c)
      - 1/10^36) * H N < 2 * (D b N:ℝ) + M N := by
  have h := first hn he
  rw [P01.split b, Nat.cast_add] at h
  have hp := P13.hpos (above hn)
  linarith only [h,hp,discarded hn he hb ha ha' hcut,mul_le_mul_of_nonneg_right hc hp.le]

theorem standard {b c : ℝ} (hn : threshold ≤ N) (hc : 0 ≤ c)
    (h : c * H N < (D b N:ℝ)) : GoldbachBelowTwo.LiLiu b N :=
  (Nero.positive b N).mp (Nat.cast_pos.mp ((mul_nonneg hc (P13.hpos (above hn)).le).trans_lt h))

#print axioms triples
#print axioms first
#print axioms discarded
#print axioms balance
#print axioms standard
end Article169.Chen89
