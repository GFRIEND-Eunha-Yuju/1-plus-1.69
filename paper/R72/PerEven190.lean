import Article169.Pricing

/-!
# Per-even sieve estimate in the current Lean interface

This file is a source-level bridge for the row-by-row route. The old article
interface supplies `RowsAt`, `AngularBounds`, and `Upper` for each even
`N`. The current interface packages the same three obligations as
`FiniteSieve.At`. All analytic bounds remain explicit inputs. No article
claim is introduced as an axiom here.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
noncomputable section
open scoped Classical
namespace Article169.R72
open Article169 Article169.Tables Article169.FiniteSieve Article169.Pricing

/-- The row-by-row estimate required separately for every sufficiently large
    even integer. This is the current kernel-facing form of the article's
    per-even sieve input. -/
def PerEvenEstimate : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ∃ skip : Bool, FiniteSieve.At skip N

/-- The original article-facing formulation of the same three estimates. -/
def ArticlePerEvenEstimate : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ skip : Bool,
    FiniteSieve.RowsAt skip N ∧
    Pricing.AngularBounds N (FiniteSieve.angularFee skip) ∧
    Pricing.Upper N (FiniteSieve.exclusionFee skip)

/-- The numerical error allocation is proved in the current source and is
    independent of the per-even analytic witness. -/
theorem error_budget (skip : Bool) :
    Budget.reserve skip + FiniteSieve.angularFee skip +
      (FiniteSieve.exclusionFee skip + 1 / 10 ^ 99) ≤ 1 / 25000 := by
  exact FiniteSieve.budget skip

/-- Translate the old article-facing three estimates into the current At
    structure. -/
theorem article_to_current (h : ArticlePerEvenEstimate) : PerEvenEstimate := by
  intro N he hn
  obtain ⟨skip, hrows, hangle, hupper⟩ := h N he hn
  refine ⟨skip, ⟨hrows, ?_, ?_⟩⟩
  · exact Pricing.to_angle hn
      (by cases skip <;> norm_num [FiniteSieve.angularFee]) hangle
  · exact Pricing.to_upper hn hupper

/-- The finite sieve lemma closes the exact per-even counting estimate once the
    three analytic witnesses have been supplied. -/
theorem per_even_count (h : PerEvenEstimate) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (3439258 : ℝ) / 10 ^ 12 * H N < (D b170 N : ℝ) := by
  intro N he hn
  obtain ⟨skip, hs⟩ := h N he hn
  exact FiniteSieve.count_of_three hn hs

/-- The corresponding integer conclusion, with the exponent written in the
    current b170 interface. -/
theorem per_even_exponent (h : PerEvenEstimate) (N : ℕ)
    (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r * q ∧ r ^ 500000 ≤ q ^ 349999 := by
  exact FiniteSieve.exponent h N he hn

/-- The source ledger has 191 entries, including the rough row. This records
    the exact finite table used by the per-even route. -/
theorem ledger_shape :
    Tables.rows.length = 191 ∧
    (Tables.rows.map Tables.Row.key).Nodup ∧
    (Tables.rows.filter (fun r => r.before != r.price)).length = 8 ∧
    Tables.rows.all (fun r => decide (r.before ≤ r.price)) = true := by
  exact Tables.shape

/-- The article-facing estimate is sufficient for the current estimate and the
    error budget is discharged without an additional assumption. -/
theorem article_to_count (h : ArticlePerEvenEstimate) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (3439258 : ℝ) / 10 ^ 12 * H N < (D b170 N : ℝ) := by
  exact per_even_count (article_to_current h)

#print axioms error_budget
#print axioms article_to_current
#print axioms per_even_count
#print axioms per_even_exponent
#print axioms ledger_shape
#print axioms article_to_count
end Article169.R72
