import PerEven190
import Route52.J18a

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
noncomputable section
open scoped Classical
namespace Article169.R72
open Article169 Article169.Tables Article169.FiniteSieve Article169.Pricing Article169.Budget Article169.Bonferroni Article169.Angle Article169.OffDiagonal Article169.Sift

/-! A producer-shaped interface for the three analytic certificates.

This structure keeps the witness  shared by , , and
. It is deliberately a data object rather than a theorem name so that a
future proof must provide all three certificates for the same even N.
-/
structure PerEvenCertificates (N : ℕ) : Type where
  skip : Bool
  rows : FiniteSieve.RowsAt skip N
  angular : Pricing.AngularBounds N (FiniteSieve.angularFee skip)
  upper : Pricing.Upper N (FiniteSieve.exclusionFee skip)

def PerEvenProducer : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → Nonempty (PerEvenCertificates N)

/-- A genuine producer object closes the current  interface pointwise. -/
theorem perEvenEstimate_of_producer (h : PerEvenProducer) : PerEvenEstimate := by
  intro N he hn
  obtain ⟨c⟩ := h N he hn
  refine ⟨c.skip, ?_⟩
  exact ⟨c.rows,
    Pricing.to_angle hn (by cases c.skip <;> norm_num [FiniteSieve.angularFee]) c.angular,
    Pricing.to_upper hn c.upper⟩

/-- The same producer gives the explicit lower bound at each even N. -/
theorem perEvenCount_of_producer (h : PerEvenProducer) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (3439258 : ℝ) / 10 ^ 12 * H N < (D b170 N : ℝ) :=
  per_even_count (perEvenEstimate_of_producer h)

/-- The 190-row object currently present in the source, including its exact
    arithmetic certificates. -/
structure Row190LedgerFacts : Prop where
  shape : Tables.rows.length = 191 ∧
    (Tables.rows.map Tables.Row.key).Nodup ∧
    (Tables.rows.filter (fun r => r.before != r.price)).length = 8 ∧
    Tables.rows.all (fun r => decide (r.before ≤ r.price)) = true
  beforeTotal : (Tables.rows.map fun r => (r.amp : ℤ) * r.before).sum =
    66025118829353320772141833
  priceTotal : Tables.value Tables.rows = 66042479488916429880849833
  cutoff : (Tables.rows.tail.map Tables.Row.amp).sum +
      ((Tables.rows.filter (fun r => r.key == [2001])).map Tables.Row.amp).sum +
      Tables.penalties.length * Tables.penalties.headD 0 = 7393281823
  twenty : Tables.penalties.length = 20 ∧
    Tables.penalties.sum + Tables.penalties.headD 0 ≤
      Tables.penalties.length * Tables.penalties.headD 0
  bands : Tables.edges.length = 25 ∧ Tables.edges.Pairwise (· < ·) ∧
    Tables.edges[0]? = some (100 / 1149) ∧
    Tables.edges[24]? = some (41175 / 100000)

def row190LedgerFacts : Row190LedgerFacts where
  shape := Tables.shape
  beforeTotal := Tables.before
  priceTotal := Tables.total
  cutoff := Tables.cutoff
  twenty := Tables.twenty
  bands := Tables.bands

/-- The source table facts are finite data checks. They do not quantify over N
    and therefore do not themselves provide a . -/
theorem row190_shape_is_finite_data :
    Tables.rows.length = 191 ∧
    (Tables.rows.map Tables.Row.key).Nodup ∧
    (Tables.rows.filter (fun r => r.before != r.price)).length = 8 ∧
    Tables.rows.all (fun r => decide (r.before ≤ r.price)) = true :=
  row190LedgerFacts.shape

/-- Exact expansion of the row obligation. -/
theorem rowsAt_expanded (skip : Bool) (N : ℕ) :
    FiniteSieve.RowsAt skip N ↔
      ((∃ i : ℕ, (Budget.mainPrice - Budget.toll) * H N ≤
        Bonferroni.lower N Sift.ordinary i (fun _ => 1)) ∧
       (∃ j : ℕ, (Budget.nextPrice - Budget.toll) * H N ≤
        Bonferroni.lower N Sift.shifted j (fun _ => 1)) ∧
       (∀ r ∈ Tables.rows, Budget.active skip r → ∃ k : ℕ,
        ((r.price : ℝ) / Budget.den - 329 / 10 ^ 9) * H N ≤
          Bonferroni.lower N Sift.ordinary k ( Sift.weight N r))) := by
  rfl

/-- Exact expansion of the angular obligation. -/
theorem angularBounds_expanded (N : ℕ) (e : ℝ) :
    Pricing.AngularBounds N e ↔
      ((∀ i : ℕ, 3 ≤ i → i < 12 →
          Angle.reduced N (Pricing.charge N) i ≤ (Angle.p i + e / 2) * H N) ∧
       (∀ i : ℕ, i < 20 →
          (∑ q ∈ Angle.live N, Pricing.charge N i (N - q)) ≤
            (Angle.a i + e / 2) * H N)) := by
  rfl

/-- Exact expansion of the exclusion obligation. -/
theorem upper_expanded (N : ℕ) (e : ℝ) :
    Pricing.Upper N e ↔
      (OffDiagonal.count N : ℝ) ≤
        (Pricing.adjusted * Real.log (500000 / 349999) + e) * H N := by
  rfl

/-- The finite ledger theorem is available independently of the three
    per-even analytic producers. -/
theorem row190_ledger_is_available : Nonempty Row190LedgerFacts :=
  ⟨row190LedgerFacts⟩


/-- The two finite switch fees used by the target interface. -/
theorem exclusionFee_values :
    FiniteSieve.exclusionFee false = 1 / 10 ^ 5 ∧
    FiniteSieve.exclusionFee true = 4 / 10 ^ 6 := by
  norm_num [FiniteSieve.exclusionFee]

/-- The available J18a upper certificate has a much larger fee than the
    target exclusion fee. This numeric fact prevents an accidental coercion
    of that certificate into the target interface. -/
theorem j18a_fee_not_target :
    ¬ ((10.205094 : ℝ) ≤ (1 / 10 ^ 5 : ℝ)) := by
  norm_num


/-- A real source theorem for the exclusion count is available at the older
    fee 10.205094. -/
theorem j18a_upper_available {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    Pricing.Upper N 10.205094 :=
  Article169.J18a.upper hn he

end Article169.R72
