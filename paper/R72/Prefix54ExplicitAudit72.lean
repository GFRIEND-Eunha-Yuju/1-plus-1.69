import Route54.Prefix54

/-!
R72 audit of the explicit printed cutoff for Prefix54.eventual.

The existing theorem Prefix54.eventual is an atTop statement. This file
separates the resulting existential cutoff from the stronger statement at the
printed value E 7 14000. No theorem below treats an existential cutoff as
that printed value.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
open Filter

namespace Article169.Prefix54ExplicitAudit72

open Article169

def cutoffFor (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ N : ℕ, n ≤ N → P N

def ExplicitAtPrintedThreshold : Prop :=
  ∀ N : ℕ, threshold ≤ N → Prefix54.Uniform N

theorem threshold_def : threshold = E 7 14000 := rfl

theorem eventual_gives_some_cutoff :
    ∃ n₀ : ℕ, cutoffFor Prefix54.Uniform n₀ := by
  rcases (eventually_atTop.1 Prefix54.eventual) with ⟨n₀, hn₀⟩
  exact ⟨n₀, hn₀⟩

theorem explicit_iff_cutoff_at_printed_threshold :
    ExplicitAtPrintedThreshold ↔ cutoffFor Prefix54.Uniform threshold := by
  rfl

theorem cutoff_at_printed_threshold_implies_eventual
    (h : cutoffFor Prefix54.Uniform threshold) :
    ∀ᶠ N : ℕ in atTop, Prefix54.Uniform N := by
  exact eventually_atTop.2 ⟨threshold, h⟩

/-- The target statement at the printed threshold is a separate obligation. -/
theorem explicit_obligation :
    ExplicitAtPrintedThreshold ↔
      (∀ N : ℕ, E 7 14000 ≤ N → Prefix54.Uniform N) := by
  rfl

/--
An eventual statement alone does not imply validity from an arbitrary fixed
threshold. This is a generic filter fact, so it does not assert that the
actual Uniform predicate fails at the printed threshold.
-/
theorem eventual_alone_does_not_imply_fixed_threshold :
    ¬ (∀ P : ℕ → Prop,
        (∀ᶠ N : ℕ in atTop, P N) →
        ∀ N : ℕ, threshold ≤ N → P N) := by
  intro h
  let P : ℕ → Prop := fun N => threshold < N
  have hP : ∀ᶠ N : ℕ in atTop, P N := by
    filter_upwards [eventually_ge_atTop (threshold + 1)] with N hN
    dsimp [P]
    omega
  have hbad : threshold < threshold := h P hP threshold le_rfl
  exact (Nat.lt_irrefl threshold) hbad

/--
Cutoffs are upward closed. Hence an eventual witness can always be replaced
by a larger cutoff. This shows why the witness supplied by eventually_atTop
has no canonical upper bound in the current interface.
-/
theorem cutoff_shifted_upward (n₀ t : ℕ)
    (h₀ : cutoffFor Prefix54.Uniform n₀) :
    cutoffFor Prefix54.Uniform (n₀ + t + 1) := by
  intro N hN
  apply h₀ N
  omega

theorem no_universal_cutoff_upper_bound :
    ¬ (∀ n : ℕ, cutoffFor Prefix54.Uniform n → n ≤ threshold) := by
  obtain ⟨n₀, h₀⟩ := eventual_gives_some_cutoff
  intro hall
  have hbig := cutoff_shifted_upward n₀ threshold h₀
  have hle : n₀ + threshold + 1 ≤ threshold := hall _ hbig
  omega

/--
The missing producer has exactly this type. It is intentionally left as a
specification, with no proof term.
-/
def RequiredPrefix54Producer : Prop :=
  ∀ N : ℕ, Even N → threshold ≤ N → Prefix54.Uniform N

theorem required_producer_is_stronger_than_eventual :
    RequiredPrefix54Producer → ∀ᶠ N : ℕ in atTop, Even N → Prefix54.Uniform N := by
  intro h
  filter_upwards [eventually_ge_atTop threshold] with N hN he
  exact h N he hN

end Article169.Prefix54ExplicitAudit72
