import MomentBudget74

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Article169.MomentPrice74

/-- Changes to the ten deductions, in units of 10^(-7). Pair prices stay fixed. -/
structure Shift where
  total : ℝ
  side : ℝ
  zzz : ℝ
  zxx : ℝ
  xzz : ℝ
  xxx : ℝ
  xyy : ℝ
  yzz : ℝ
  yxx : ℝ
  zzzz : ℝ

def extra (p z x y : ℕ) : ℤ :=
  let e := z + x + y
  max (Tail70.gain e z x y) (Tail66.gain e z x y - (p : ℤ)) +
    53207547 * ((z - 1).choose 3 : ℤ) -
    (Tail70.gain e z x y + 53207547 * (z.choose 4 : ℤ))

def changeAt (d : Shift) (z x y : ℕ) : ℝ :=
  ((z+x+y).choose 3 : ℝ) * d.total + ((z * (x+y).choose 2 : ℕ) : ℝ) * d.side +
  (z.choose 3 : ℝ) * d.zzz + ((z * x.choose 2 : ℕ) : ℝ) * d.zxx +
  ((x * z.choose 2 : ℕ) : ℝ) * d.xzz + (x.choose 3 : ℝ) * d.xxx +
  ((x * y.choose 2 : ℕ) : ℝ) * d.xyy + ((y * z.choose 2 : ℕ) : ℝ) * d.yzz +
  ((y * x.choose 2 : ℕ) : ℝ) * d.yxx + (z.choose 4 : ℝ) * d.zzzz

def Fits (p : ℕ) (d : Shift) : Prop :=
  ∀ z x y : ℕ, z + x + y ≤ 11 → 0 ≤ (extra p z x y : ℝ) + changeAt d z x y

/-- Only the H coefficient. The shared scale is evaluated at the coefficient
of H in R71A08.base_tight, with the two R74 triple mass prices. -/
def cost (d : Shift) : ℝ :=
  (12.9023389317 * (0.025164090197377 * d.total + 0.001608923366003996712 * d.zzz) +
    0.13961568348096627 * d.side + 0.034966124298198 * d.zxx +
    0.046502305868881 * d.xzz + 0.008836846216273 * d.xxx +
    0.027059116485093 * d.xyy + 0.045980433897535 * d.yzz +
    0.026649175398349 * d.yxx + 0.0019562254443 * d.zzzz) / 10^7

def unchanged : Shift := ⟨0,0,0,0,0,0,0,0,0,0⟩

theorem baseline : Fits (219681 * 55) unchanged ∧ cost unchanged = 0 := by
  refine ⟨?_, by norm_num [cost, unchanged]⟩
  intro z x y hs
  have hx : 0 ≤ extra (219681 * 55) z x y := by
    unfold extra
    dsimp only
    by_cases hz : z ≤ 4
    · have hi : z.choose 4 = (z-1).choose 3 := by interval_cases z <;> rfl
      rw [hi]
      exact sub_nonneg.mpr (add_le_add_left (le_max_left _ _) _)
    · have ha := MomentSwitch74.high ⟨z-5, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ (by dsimp; omega)
      dsimp only at ha
      rw [Nat.sub_add_cancel (by omega : 5 ≤ z)] at ha
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      apply sub_nonneg.mpr
      apply le_trans _ (add_le_add_left (le_max_right _ _) _)
      linarith only [ha]
  simpa [changeAt, unchanged] using (show (0:ℝ) ≤ (extra (219681 * 55) z x y : ℝ) by exact_mod_cast hx)

/-- The fixed fee cap admits no decrease of the leading price. -/
theorem optimal (d : Shift) (h : Fits (219681 * 55) d) : 0 ≤ cost d := by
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
  unfold cost
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- With no reservation penalty, even the idealized ten-price improvement is tiny. -/
theorem unpenalized (d : Shift) (h : Fits 0 d) : -(13 / 10^11 : ℝ) < cost d := by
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
  unfold cost
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

end Article169.MomentPrice74
