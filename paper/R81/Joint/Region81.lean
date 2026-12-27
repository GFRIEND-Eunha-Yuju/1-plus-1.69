import Page81

/-! Uniform strip for all low primitive characters, with a common
exception across heights. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000
open scoped Classical
namespace Article169.Region81
open Finset Real A80N05 A81N05 Page81 LeanLab.PNTPort.DirichletZF
variable {N : ℕ} {p : Pair} {z : ℂ} {T : ℝ}

def height (N : ℕ) (T : ℝ) :=
  max (log (18 * cutoff N ^ 2)) (log (6 * cutoff N * (T + 3)))

def width (N : ℕ) (T : ℝ) := 1 / (5200000 * height N T)

lemma positive (hn : threshold ≤ N) : 0 < log (18 * cutoff N ^ 2) :=
  log_pos (by nlinarith only [cutoff_ge hn])

theorem strip (hn : threshold ≤ N) (hp : p ∈ low N N) (hz : Root p z)
    (ht : |z.im| ≤ T) (hl : 1 - width N T < z.re) : Candidate N p z := by
  have ha := (mem_filter.mp hp).1
  have hb : (p.1:ℝ) ≤ cutoff N := (mem_filter.mp hp).2
  have t := (abs_nonneg z.im).trans ht
  have q := cutoff_ge hn
  have l := positive hn
  have h₁ : log (18 * cutoff N ^ 2) ≤ height N T := le_max_left _ _
  have h₂ : log (6 * cutoff N * (T + 3)) ≤ height N T := le_max_right _ _
  have hpos := l.trans_le h₁
  have d : width N T ≤ radius (cutoff N) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [l,h₁])
  have g : 1 / (800000 * height N T) ≤ radius (cutoff N) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [l,h₁])
  have h : ¬ (p.2^2 ≠ 1 ∨ 1 / (800000 * height N T) ≤ |z.im|) := by
    intro h
    obtain ⟨ins,zz⟩ := hz
    have lim : log (Bt p.1 z.im) ≤ height N T := by
      have hv := Z_pos
      have hp0 : 0 < p.1 := NeZero.pos p.1
      refine le_trans (log_le_log ?_ ?_) h₂
      · unfold Bt; positivity
      · unfold Bt
        calc
          _ ≤ 2 * cutoff N * (T + 3) * 3 := by
            have hh := Z_le
            gcongr
          _ = _ := by ring
    exact (not_le.mpr hl) (high_zero (principal_excluded ha) zz lim h)
  push Not at h
  exact ⟨mem_filter.mpr ⟨hp,h.1⟩,hz,by linarith only [hl,d],h.2.le.trans g⟩

theorem isolate (hn : threshold ≤ N) (he : Even N) (h : Candidate N p z) :
    10^100 ≤ p.1 ∧ Squarefree p.1 ∧ p.1.Coprime N ∧ p.2^2 = 1 ∧
    z.im = 0 ∧ 1/2 < z.re ∧ z.re < 1 ∧
    (∃ _inst : NeZero p.1, analyticOrderNatAt (fShift p.2 0) (z-3/2) = 1) ∧
    ∀ r ∈ low N N, ∀ w : ℂ, Root r w → ∀ y : ℝ, |w.im| ≤ y →
      1 - width N y < w.re → p = r ∧ z = w := by
  obtain ⟨hp,hq⟩ := mem_filter.mp h.1
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hi,hl,hu⟩ := real_box hn h.1 h.2.1 h.2.2
  refine ⟨Page81.large hn h,(active_real he ha hq).1,(mem_filter.mp ha).2,hq,hi,hl,hu,?_,
    fun r hr w hw _ ht hl => unique hn h (strip hn hr hw ht hl)⟩
  obtain ⟨i,hz⟩ := h.2.1
  have q := cutoff_ge hn
  have t : (p.1:ℝ) ≤ cutoff N ^ 2 := (show (p.1:ℝ) ≤ cutoff N from hb).trans
    (by nlinarith only [q])
  exact ⟨i,simple_shift (principal_excluded ha) (radius_pos q) (fits t) hz h.2.2⟩

theorem small_free (hn : threshold ≤ N) (hp : p ∈ low N N) (hb : p.1 < 10^100)
    (hz : Root p z) (ht : |z.im| ≤ T) : z.re ≤ 1 - width N T :=
  le_of_not_gt fun hl => (not_le.mpr hb) (Page81.large hn (strip hn hp hz ht hl))

