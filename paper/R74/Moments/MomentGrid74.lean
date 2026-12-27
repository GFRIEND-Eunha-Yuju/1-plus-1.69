import MomentPrice74
import R74Quartic
import Triples74

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace Article169.MomentGrid74
open Finset Sift Charge55 Real Duo55 Filter MomentPrice74
variable {N : ℕ}

-- The 144-cell triple and marked quartic bounds replace two prices.
def cost144 (d : Shift) : ℝ :=
  (12.9023389317 * (0.025164090197377 * d.total + 0.00160891918284432 * d.zzz) +
    0.13961568348096627 * d.side + 0.034966124298198 * d.zxx +
    0.046502305868881 * d.xzz + 0.008836846216273 * d.xxx +
    0.027059116485093 * d.xyy + 0.045980433897535 * d.yzz +
    0.026649175398349 * d.yxx + 0.001812725960232 * d.zzzz) / 10^7

/-- The fixed fee cap admits no decrease of the leading price. -/
theorem optimal144 (d : Shift) (h : MomentPrice74.Fits (219681 * 55) d) : 0 ≤ cost144 d := by
  have h0 := h 3 0 1 (by decide)
  rw [show extra (219681 * 55) 3 0 1 = 0 from by decide +kernel] at h0
  have h1 := h 3 2 0 (by decide)
  rw [show extra (219681 * 55) 3 2 0 = 0 from by decide +kernel] at h1
  have h2 := h 3 0 0 (by decide)
  rw [show extra (219681 * 55) 3 0 0 = 0 from by decide +kernel] at h2
  have h3 := h 4 1 0 (by decide)
  rw [show extra (219681 * 55) 4 1 0 = 0 from by decide +kernel] at h3
  have h4 := h 1 1 5 (by decide)
  rw [show extra (219681 * 55) 1 1 5 = 0 from by decide +kernel] at h4
  have h5 := h 1 0 10 (by decide)
  rw [show extra (219681 * 55) 1 0 10 = 0 from by decide +kernel] at h5
  have h6 := h 0 11 0 (by decide)
  rw [show extra (219681 * 55) 0 11 0 = 0 from by decide +kernel] at h6
  have h7 := h 1 4 1 (by decide)
  rw [show extra (219681 * 55) 1 4 1 = 0 from by decide +kernel] at h7
  have h8 := h 3 8 0 (by decide)
  rw [show extra (219681 * 55) 3 8 0 = 0 from by decide +kernel] at h8
  have h9 := h 3 3 3 (by decide)
  rw [show extra (219681 * 55) 3 3 3 = 0 from by decide +kernel] at h9
  norm_num [changeAt, Nat.choose] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold cost144
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- With no reservation penalty, even the idealized ten-price improvement is tiny. -/
theorem unpenalized144 (d : Shift) (h : MomentPrice74.Fits 0 d) : -(13 / 10^11 : ℝ) < cost144 d := by
  have h0 := h 3 4 2 (by decide)
  rw [show extra 0 3 4 2 = 0 from by decide +kernel] at h0
  have h1 := h 4 1 0 (by decide)
  rw [show extra 0 4 1 0 = 2 from by decide +kernel] at h1
  have h2 := h 1 2 2 (by decide)
  rw [show extra 0 1 2 2 = 0 from by decide +kernel] at h2
  have h3 := h 1 1 4 (by decide)
  rw [show extra 0 1 1 4 = 0 from by decide +kernel] at h3
  have h4 := h 4 0 0 (by decide)
  rw [show extra 0 4 0 0 = 0 from by decide +kernel] at h4
  have h5 := h 0 11 0 (by decide)
  rw [show extra 0 0 11 0 = 0 from by decide +kernel] at h5
  have h6 := h 3 2 0 (by decide)
  rw [show extra 0 3 2 0 = 0 from by decide +kernel] at h6
  have h7 := h 1 0 10 (by decide)
  rw [show extra 0 1 0 10 = 0 from by decide +kernel] at h7
  have h8 := h 2 1 1 (by decide)
  rw [show extra 0 2 1 1 = 0 from by decide +kernel] at h8
  have h9 := h 3 0 1 (by decide)
  rw [show extra 0 3 0 1 = 0 from by decide +kernel] at h9
  norm_num [changeAt, Nat.choose] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold cost144
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

theorem limit (d : Shift) (p : ℕ) (h : MomentPrice74.Fits p d) :
    63.57654753533298471843 - cost144 d + 0.16988773441762 < R - 18 * 1.699998 := by
  have hz : MomentPrice74.Fits 0 d := by
    intro z x y hl
    apply le_trans (h z x y hl)
    apply add_le_add_left
    apply Int.cast_le.mpr
    unfold extra
    dsimp only
    have hx : Tail66.gain (z+x+y) z x y - (p:ℤ) ≤
        Tail66.gain (z+x+y) z x y - (↑(0:ℕ):ℤ) := by omega
    gcongr
  unfold R
  linarith only [unpenalized144 d hz]

end Article169.MomentGrid74
