import Article169.Threshold
import Route54.Prefix54

/-!
R62-Q02 audit.

The file records the kernel-checked tower facts and the exact logical status of
the eventual threshold.  An eventual statement supplies a cutoff, but the
cutoff is upward closed.  Consequently there cannot be a theorem saying that
every cutoff is at most the printed threshold.  The missing statement needed
by the article is a specific cutoff bound at the printed threshold.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
open Filter

namespace Article169.R62Q02

def cutoffFor (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ N : ℕ, n ≤ N → P N

theorem threshold_def : threshold = E 7 14000 := rfl

theorem tower_facts_checked :
    Even threshold ∧ 4 ≤ threshold ∧
      4600 < Real.log threshold ∧ CN threshold = C2 * (4 / 3) :=
  tower_facts

theorem threshold_even : Even threshold :=
  tower_facts_checked.1

theorem threshold_ge_four : 4 ≤ threshold :=
  tower_facts_checked.2.1

theorem threshold_log_lower : (4600 : ℝ) < Real.log threshold :=
  tower_facts_checked.2.2.1

theorem threshold_cn_identity : CN threshold = C2 * (4 / 3) :=
  tower_facts_checked.2.2.2

theorem eventual_has_cutoff {P : ℕ → Prop} (h : ∀ᶠ N : ℕ in atTop, P N) :
    ∃ n₀ : ℕ, cutoffFor P n₀ := by
  rcases (eventually_atTop.1 h) with ⟨n₀, hn₀⟩
  exact ⟨n₀, hn₀⟩

theorem cutoff_mono {P : ℕ → Prop} {a b : ℕ}
    (hab : a ≤ b) (ha : cutoffFor P a) : cutoffFor P b := by
  intro N hN
  exact ha N (hab.trans hN)

theorem cutoff_additive {P : ℕ → Prop} {a t : ℕ}
    (ha : cutoffFor P a) : cutoffFor P (a + t + 1) := by
  apply cutoff_mono (P := P) (a := a) (b := a + t + 1)
  omega
  exact ha

theorem additive_cutoff_is_strict {a t : ℕ} : t < a + t + 1 := by
  omega

theorem cutoff_above_threshold {P : ℕ → Prop} {a : ℕ}
    (ha : cutoffFor P a) :
    cutoffFor P (a + threshold + 1) := by
  exact cutoff_additive (t := threshold) ha

theorem cutoff_above_threshold_is_strict {a : ℕ} :
    threshold < a + threshold + 1 := by
  exact additive_cutoff_is_strict (a := a) (t := threshold)

theorem no_universal_cutoff_upper_bound {P : ℕ → Prop} {a : ℕ}
    (ha : cutoffFor P a) :
    ¬ (∀ n : ℕ, cutoffFor P n → n ≤ threshold) := by
  intro hall
  have hbig : cutoffFor P (a + threshold + 1) :=
    cutoff_above_threshold ha
  have hle : a + threshold + 1 ≤ threshold :=
    hall (a + threshold + 1) hbig
  have hgt : threshold < a + threshold + 1 :=
    cutoff_above_threshold_is_strict (a := a)
  exact (Nat.not_lt_of_ge hle) hgt

theorem prefix_eventual_has_cutoff :
    ∃ n₀ : ℕ, cutoffFor Prefix54.Uniform n₀ :=
  eventual_has_cutoff Prefix54.eventual

theorem prefix_has_cutoff_above_threshold :
    ∃ n₀ : ℕ, cutoffFor Prefix54.Uniform n₀ ∧ threshold < n₀ := by
  obtain ⟨a, ha⟩ := prefix_eventual_has_cutoff
  refine ⟨a + threshold + 1, cutoff_above_threshold ha, ?_⟩
  exact cutoff_above_threshold_is_strict (a := a)

theorem prefix_no_all_cutoffs_below_threshold :
    ¬ (∀ n : ℕ, cutoffFor Prefix54.Uniform n → n ≤ threshold) := by
  obtain ⟨a, ha⟩ := prefix_eventual_has_cutoff
  exact no_universal_cutoff_upper_bound ha

theorem threshold_cutoff_implies_eventual {P : ℕ → Prop}
    (h : cutoffFor P threshold) : ∀ᶠ N : ℕ in atTop, P N := by
  exact eventually_atTop.2 ⟨threshold, h⟩

end Article169.R62Q02

