import MomentActual74

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace Article169.MomentRange74
open MomentPrice74 MomentGrid74

-- Vary the quartic price at fixed 144-cell triple prices, including the ideal price zero.
def price (q : ℝ) (d : Shift) : ℝ :=
  cost144 d + (q - 0.001812725960232) * d.zzzz / 10^7

/-- The fixed fee cap admits no decrease of the leading price. -/
private theorem capZero (d : Shift) (h : MomentPrice74.Fits (219681 * 55) d) : 0 ≤ price 0 d := by
  have h0 := h 3 2 0 (by decide)
  rw [show extra (219681 * 55) 3 2 0 = 0 from by decide +kernel] at h0
  have h1 := h 1 1 5 (by decide)
  rw [show extra (219681 * 55) 1 1 5 = 0 from by decide +kernel] at h1
  have h2 := h 3 2 6 (by decide)
  rw [show extra (219681 * 55) 3 2 6 = 0 from by decide +kernel] at h2
  have h3 := h 3 0 0 (by decide)
  rw [show extra (219681 * 55) 3 0 0 = 0 from by decide +kernel] at h3
  have h4 := h 3 1 0 (by decide)
  rw [show extra (219681 * 55) 3 1 0 = 0 from by decide +kernel] at h4
  have h5 := h 1 0 10 (by decide)
  rw [show extra (219681 * 55) 1 0 10 = 0 from by decide +kernel] at h5
  have h6 := h 3 0 1 (by decide)
  rw [show extra (219681 * 55) 3 0 1 = 0 from by decide +kernel] at h6
  have h7 := h 3 7 1 (by decide)
  rw [show extra (219681 * 55) 3 7 1 = 0 from by decide +kernel] at h7
  have h8 := h 3 3 3 (by decide)
  rw [show extra (219681 * 55) 3 3 3 = 0 from by decide +kernel] at h8
  norm_num [changeAt, Nat.choose] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  unfold price cost144
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- With no reservation penalty, even the idealized ten-price improvement is tiny. -/
private theorem noFeeZero (d : Shift) (h : MomentPrice74.Fits 0 d) : 0 ≤ price 0 d := by
  have h0 := h 3 0 0 (by decide)
  rw [show extra 0 3 0 0 = 0 from by decide +kernel] at h0
  have h1 := h 1 1 4 (by decide)
  rw [show extra 0 1 1 4 = 0 from by decide +kernel] at h1
  have h2 := h 3 0 1 (by decide)
  rw [show extra 0 3 0 1 = 0 from by decide +kernel] at h2
  have h3 := h 3 2 6 (by decide)
  rw [show extra 0 3 2 6 = 0 from by decide +kernel] at h3
  have h4 := h 3 1 0 (by decide)
  rw [show extra 0 3 1 0 = 0 from by decide +kernel] at h4
  have h5 := h 3 2 0 (by decide)
  rw [show extra 0 3 2 0 = 0 from by decide +kernel] at h5
  have h6 := h 3 3 3 (by decide)
  rw [show extra 0 3 3 3 = 0 from by decide +kernel] at h6
  have h7 := h 1 0 10 (by decide)
  rw [show extra 0 1 0 10 = 0 from by decide +kernel] at h7
  have h8 := h 3 7 1 (by decide)
  rw [show extra 0 3 7 1 = 0 from by decide +kernel] at h8
  norm_num [changeAt, Nat.choose] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  unfold price cost144
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem optimal {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 0.001812725960232)
    (d : Shift) (h : MomentPrice74.Fits (219681 * 55) d) : 0 ≤ price q d := by
  have hz := capZero d h
  unfold price at *
  by_cases hd : 0 ≤ d.zzzz
  · linarith only [hz, mul_nonneg hq hd]
  · linarith only [optimal144 d h, mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) (le_of_not_ge hd)]

theorem any_fee {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 0.001812725960232)
    (d : Shift) (p : ℕ) (h : MomentPrice74.Fits p d) : -(13/10^11 : ℝ) < price q d := by
  have h0 : MomentPrice74.Fits 0 d := by
    intro z x y hl
    apply le_trans (h z x y hl)
    apply add_le_add_left
    apply Int.cast_le.mpr
    unfold extra
    dsimp only
    have hx : Tail66.gain (z+x+y) z x y - (p:ℤ) ≤
        Tail66.gain (z+x+y) z x y - (↑(0:ℕ):ℤ) := by omega
    gcongr
  have hz := noFeeZero d h0
  unfold price at *
  by_cases hd : 0 ≤ d.zzzz
  · linarith only [hz, mul_nonneg hq hd]
  · linarith only [unpenalized144 d h0,
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) (le_of_not_ge hd)]

def leading (q : ℝ) : ℝ :=
  63.5765475353329847184299121342423560584 + 11.4294179 * (0.001812725960232 - q)

theorem envelope :
    leading 0.0018127252336441469372391 = 63.5765475436374609321480013881224660584 := by
  norm_num [leading]

theorem barrier {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 0.001812725960232)
    (d : Shift) (p : ℕ) (h : MomentPrice74.Fits p d) :
    leading q - price q d + 0.14916 < R - 18 * 1.699998 := by
  unfold leading R
  linarith only [hq, any_fee hq hu d p h]

theorem envelope_gap (d : Shift) (p : ℕ) (h : MomentPrice74.Fits p d) :
    leading 0.0018127252336441469372391 - price 0.0018127252336441469372391 d +
      0.16988772611315 < R - 18 * 1.699998 := by
  rw [envelope]
  unfold R
  linarith only [any_fee (q := 0.0018127252336441469372391) (by norm_num) (by norm_num) d p h]

end Article169.MomentRange74
