import Article71

/-! Pascadi, Lemma 3.9 (the two discrete estimates only).  The sieve is
conditional on a given orthonormal system; the zero trace supplies the data.
The tests in the input are supported on the printed open-closed interval. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve
namespace GoldbachBelowTwo.Hydra051.Cut59
open WitnessMove Paper39

/-- P26, pp. 14–15 (3.14)–(3.15) and p. 18, Lemma 3.9, at the two cusps
with μ = 1/q. The constant is uniform in both sectors, charts and bases.
`P.rho` is the coefficient of √y K_{iκ}(2π n y) e(nx); `holColumn` already
includes n^(-(k-1)/2). Neither clause asserts existence of a basis. -/
def Raw39 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R,
  σ = 1 ∨ σ = sigmaCusp q 1 → ∀ Y : ℝ, 1/2 ≤ Y → ∀ X : ℝ, 1/2 ≤ X →
  ∀ a : ℕ → ℂ, (∀ n : ℕ, a n ≠ 0 → X < (n:ℝ) ∧ (n:ℝ) ≤ 2*X) →
  let R := |C| * (Y^2 + X^(1+δ)/q) * (∑' n : ℕ, ‖a n‖^2)
  (∀ (P : Book) (b : AtM P q σ),
    form22 (mc17 b.basis.discrete Y) (mW P) (fun i n => P.rho i σ n) X a ≤ R) ∧
  (∀ (F : Maa) (K : HolData), Petersson (areaAt q) q K →
    form22 (hc17 (table F K) Y) (holWeight (table F K)) (holColumn F K σ) X a ≤ R)

/-- No sieve or point estimate is used to select the two charts. -/
theorem frame39_of_source72 (tr : Source62) {q : ℕ} (hq : 1 ≤ q) :
    ∃ (F : Maa) (K : HolData), AtM (table F K) q 1 ∧
      AtM (table F K) q (sigmaCusp q 1) ∧ Petersson (areaAt q) q K := by
  obtain ⟨F,K,b,ei,ew,p,_⟩ := tr q hq false 0
    (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (0:ℂ)) from contDiff_const)
    (by simp [HasCompactSupport, tsupport]) (by simp [tsupport]) 1 1 one_pos one_pos
  exact ⟨F,K,⟨b,fun i => ei.read (b.pos i) K⟩,⟨b,fun i => ew.read (b.pos i) K⟩,p⟩

private def restrict39 (X : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ dyadic X then a n else 0

private theorem restrict39_support {X : ℝ} (hX : 1/2 ≤ X) (a : ℕ → ℂ) (n : ℕ)
    (hn : restrict39 X a n ≠ 0) : X < (n:ℝ) ∧ (n:ℝ) ≤ 2*X := by
  apply (dyadic_ends n hX).mp
  by_contra h
  exact hn (if_neg h)

private theorem restrict39_norm (X : ℝ) (a : ℕ → ℂ) :
    (∑' n : ℕ, ‖restrict39 X a n‖^2) = ∑ n ∈ dyadic X, ‖a n‖^2 := by
  rw [tsum_eq_sum (s := dyadic X)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [restrict39, if_pos hn]
  · intro n hn
    simp [restrict39, hn]

private theorem restrict39_form {ι : Type} (S : Finset ι) (W : ι → ℝ)
    (x : ι → ℕ → ℂ) (X : ℝ) (a : ℕ → ℂ) :
    form22 S W x X (restrict39 X a) = form22 S W x X a := by
  unfold form22
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (∑ n ∈ dyadic X, restrict39 X a n * x i n) =
      ∑ n ∈ dyadic X, a n * x i n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [restrict39, if_pos hn]
  rw [e]

/-- The same zero-test table suffices for both existential witnesses of
`Local39`. Truncation costs no constant and keeps the endpoint X = 1/2. -/
theorem local39_of_raw72 (tr : Source62) (r : Raw39) : WitnessMove.Local39 := by
  intro δ hδ
  obtain ⟨C,bands⟩ := r δ hδ
  refine ⟨C,?_⟩
  intro q hq σ hσ Y hY X hX a
  obtain ⟨F,K,bi,bw,p⟩ := frame39_of_source72 tr hq
  have b : AtM (table F K) q σ := by
    rcases hσ with rfl | rfl
    · exact bi
    · exact bw
  obtain ⟨hm,hh⟩ := bands q hq σ hσ Y (by linarith) X hX
    (restrict39 X a) (restrict39_support hX a)
  refine ⟨⟨table F K,b,?_⟩,⟨F,K,p,?_⟩⟩
  · simpa only [restrict39_form, restrict39_norm] using hm (table F K) b
  · simpa only [restrict39_form, restrict39_norm] using hh F K p

#print axioms frame39_of_source72
#print axioms local39_of_raw72
end GoldbachBelowTwo.Hydra051.Cut59
