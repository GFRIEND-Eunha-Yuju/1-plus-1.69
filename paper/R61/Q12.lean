import R61.Base61

/-! Exact finite-set transpositions for the strip and the first-band factors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
open scoped Classical

namespace Article169.Base61
open Finset Base60 Anchor57 Base59 Base57

variable {N i p q : ℕ}

/-- Swap a survivor sum and a divisibility-filtered factor sum. -/
private theorem sum_filter_transpose (S T : Finset ℕ) (N : ℕ)
    (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ S, ∑ q ∈ T.filter (fun q => q ∣ N - p), f p q) =
      ∑ q ∈ T, ∑ p ∈ S.filter (fun p => q ∣ N - p), f p q := by
  simp only [sum_filter]
  rw [sum_comm]

private theorem card_filter_transpose (S T : Finset ℕ) (N : ℕ) :
    (∑ p ∈ S, ((T.filter (fun q => q ∣ N - p)).card : ℝ)) =
      ∑ q ∈ T, ((S.filter (fun p => q ∣ N - p)).card : ℝ) := by
  calc
    (∑ p ∈ S, ((T.filter (fun q => q ∣ N - p)).card : ℝ)) =
        ∑ p ∈ S, ∑ q ∈ T.filter (fun q => q ∣ N - p), (1 : ℝ) := by
      apply sum_congr rfl
      intro p hp
      simp
    _ = ∑ q ∈ T, ∑ p ∈ S.filter (fun p => q ∣ N - p), (1 : ℝ) :=
      sum_filter_transpose S T N (fun _ _ => 1)
    _ = ∑ q ∈ T, ((S.filter (fun p => q ∣ N - p)).card : ℝ) := by
      apply sum_congr rfl
      intro q hq
      simp

/-- The strip factors may be summed by factor first. -/
theorem strip_sum_transpose (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ V20.survivors N, ∑ q ∈ middle N p, f p q) =
      ∑ q ∈ BQ12.strip N,
        ∑ p ∈ (V20.survivors N).filter (fun p => q ∣ N - p), f p q := by
  simpa only [middle] using
    (sum_filter_transpose (V20.survivors N) (BQ12.strip N) N f)

/-- The first-band factors may be summed by factor first. -/
theorem band_sum_transpose (N i : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ V20.survivors N,
      ∑ q ∈ (J12a.band N i).filter (fun q => q ∣ N - p), f p q) =
      ∑ q ∈ J12a.band N i,
        ∑ p ∈ (V20.survivors N).filter (fun p => q ∣ N - p), f p q := by
  exact sum_filter_transpose (V20.survivors N) (J12a.band N i) N f

/-- The cross term transposes from survivors to strip factors. -/
theorem cross_transpose (N : ℕ) :
    cross N =
      ∑ q ∈ BQ12.strip N,
        ∑ p ∈ (V20.survivors N).filter (fun p => q ∣ N - p), (a N p : ℝ) := by
  unfold cross c
  calc
    (∑ p ∈ V20.survivors N, (a N p : ℝ) * (middle N p).card) =
        ∑ p ∈ V20.survivors N, ∑ q ∈ middle N p, (a N p : ℝ) := by
          apply sum_congr rfl
          intro p hp
          rw [sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ q ∈ BQ12.strip N,
        ∑ p ∈ (V20.survivors N).filter (fun p => q ∣ N - p), (a N p : ℝ) :=
      strip_sum_transpose N (fun p _ => (a N p : ℝ))

/-- The total strip debit can be charged one strip factor at a time. -/
theorem midDebit_transpose (N : ℕ) :
    midDebit N =
      ∑ q ∈ BQ12.strip N,
        (pay N q : ℝ) *
          ((Base59.single N).filter (fun p => q ∣ N - p)).card := by
  unfold midDebit
  calc
    (∑ p ∈ Base59.single N, ∑ q ∈ middle N p, pay N q) =
        ∑ q ∈ BQ12.strip N,
          ∑ p ∈ (Base59.single N).filter (fun p => q ∣ N - p), pay N q :=
      (by
        simpa only [middle] using
          (sum_filter_transpose (Base59.single N) (BQ12.strip N) N
            (fun _ q => pay N q)))
    _ = ∑ q ∈ BQ12.strip N,
        (pay N q : ℝ) *
          ((Base59.single N).filter (fun p => q ∣ N - p)).card := by
      apply sum_congr rfl
      intro q hq
      rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The strip hit count transposes to the number of single anchors per factor. -/
theorem hits_transpose (N : ℕ) :
    hits N =
      ∑ q ∈ BQ12.strip N,
        (((Base59.single N).filter (fun p => q ∣ N - p)).card : ℝ) := by
  simpa only [hits, c, middle] using
    (card_filter_transpose (Base59.single N) (BQ12.strip N) N)

/-- The third-moment strip factor transposes without approximation. -/
theorem triple_transpose (N : ℕ) :
    triple N =
      ∑ q ∈ BQ12.strip N,
        ∑ p ∈ (V20.survivors N).filter (fun p => q ∣ N - p),
          ((a N p).choose 2 : ℝ) := by
  unfold triple c
  calc
    (∑ p ∈ V20.survivors N,
        ((a N p).choose 2 : ℝ) * (middle N p).card) =
        ∑ p ∈ V20.survivors N,
          ∑ q ∈ middle N p, ((a N p).choose 2 : ℝ) := by
      apply sum_congr rfl
      intro p hp
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ q ∈ BQ12.strip N,
        ∑ p ∈ (V20.survivors N).filter (fun p => q ∣ N - p),
          ((a N p).choose 2 : ℝ) :=
      strip_sum_transpose N (fun p _ => ((a N p).choose 2 : ℝ))

/-- The incidence factor in a fixed first band transposes exactly. -/
theorem lateTriple_transpose (N i : ℕ) :
    lateTriple N i =
      ∑ q ∈ J12a.band N i,
        ∑ p ∈ (V20.survivors N).filter (fun p => q ∣ N - p),
          ((a N p).choose 2 : ℝ) := by
  unfold lateTriple incidence
  calc
    (∑ p ∈ V20.survivors N,
        ((a N p).choose 2 : ℝ) *
          ((J12a.band N i).filter (fun q => q ∣ N - p)).card) =
        ∑ p ∈ V20.survivors N,
          ∑ q ∈ (J12a.band N i).filter (fun q => q ∣ N - p),
            ((a N p).choose 2 : ℝ) := by
      apply sum_congr rfl
      intro p hp
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ q ∈ J12a.band N i,
        ∑ p ∈ (V20.survivors N).filter (fun p => q ∣ N - p),
          ((a N p).choose 2 : ℝ) :=
      band_sum_transpose N i (fun p _ => ((a N p).choose 2 : ℝ))

/-- The single-anchor incidence factor transposes exactly. -/
theorem solo_transpose (N i : ℕ) :
    solo N i =
      ∑ q ∈ J12a.band N i,
        (((Base59.single N).filter (fun p => q ∣ N - p)).card : ℝ) := by
  simpa only [solo, incidence] using
    (card_filter_transpose (Base59.single N) (J12a.band N i) N)

/-- The first-block sum is the corresponding sum of first-band incidences. -/
theorem firstBlock_transpose (N : ℕ) :
    firstBlock N =
      ∑ i ∈ Ico 3 7, ∑ p ∈ V20.survivors N,
        (a N p : ℝ) * incidence N i p := by
  unfold firstBlock
  apply sum_congr rfl
  intro i hi
  have hi' : 3 ≤ i ∧ i < 7 := mem_Ico.mp hi
  rw [BQ13.block_hits N (by omega : i ≠ 0)]
  rfl

end Article169.Base61
