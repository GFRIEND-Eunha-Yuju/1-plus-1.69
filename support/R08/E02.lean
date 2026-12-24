import Direct7
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E02

variable {q m : ℕ}

/-- Fix the order of the two signs of every incoming cusp once for both charts. -/
def enum (q : ℕ) [NeZero q] : Fin (Nat.card (Both q)) ≃ Both q :=
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  (Finite.equivFin (Both q)).symm

def U (q : ℕ) [NeZero q] : Family (Nat.card (Both q)) :=
  fun t j ↦ ReadLine.actual q t (enum q j)

/-- The sign changes the spectral parameter only. The frequency is unchanged. -/
def signedRows (q : ℕ) [NeZero q] (X : Unscaled q) (t : ℝ) (i : Both q) : ℤ → ℂ :=
  X (if i.2 then -t else t) ((seedEquiv q).symm i.1)

def c (q : ℕ) [NeZero q] : Coeff (Nat.card (Both q)) :=
  fun t j ↦ signedRows q (infinityW q) t (enum q j)

def d (q : ℕ) [NeZero q] : Coeff (Nat.card (Both q)) :=
  fun t j ↦ signedRows q (frickeRows (infinityW q)) t (enum q j)

/-- Both expansions on the original index, including the central parameter. -/
theorem actual_pair (q : ℕ) [NeZero q] (t : ℝ) (i : Both q) :
    Fourier t (ReadLine.actual q t i) (signedRows q (infinityW q) t i) ∧
    Fourier t (fun z ↦ ReadLine.actual q t i (fricke q (NeZero.pos q) • z))
      (signedRows q (frickeRows (infinityW q)) t i) := by
  obtain ⟨s,b⟩ := i
  obtain ⟨a,rfl⟩ := (seedEquiv q).surjective s
  have hw (r : ℝ) : Review205.wave critical (seedEquiv q a) r =
      fun z ↦ Regular60.E a z (spectral r) := funext (Regular60.wave a r)
  cases b
  · simpa only [ReadLine.actual, signedRows, Bool.false_eq_true, ↓reduceIte,
      Equiv.symm_apply_apply, hw] using C19.paired_all a t
  · obtain ⟨hl,hr⟩ := C19.paired_all a (-t)
    simpa only [ReadLine.actual, signedRows, ↓reduceIte, Equiv.symm_apply_apply, hw,
      neg_neg] using And.intro hl.neg hr.neg

/-- The paired AtChart fields of T17Data with one fixed family for every test. -/
theorem charts (q : ℕ) [NeZero q] :
    AtChart (U q) 1 (c q) ∧ AtChart (U q) (fricke q (NeZero.pos q)) (d q) := by
  constructor
  · intro t j
    simp only [one_smul]
    exact (actual_pair q t (enum q j)).1
  · exact fun t j ↦ (actual_pair q t (enum q j)).2

/-- Original square mean, with the index type explicit and the same majorant. -/
def SquareOn {ι : Type} (X : ℝ → ι → ℤ → ℂ) : Prop :=
  ∃ D : ℕ → ℝ → ℝ, (∀ i x, 0 ≤ D i x) ∧
    (∀ B : ℕ, 1 ≤ B → ∃ C : ℝ, ∀ k : ℕ, IntegrableOn (D k) (Set.Ioc (0:ℝ) B) ∧
      (∫ x in Set.Ioc (0:ℝ) B, D k x) ≤ C * (k:ℝ)^(1/2:ℝ)) ∧
    (∀ᵐ t : ℝ, 0 < t → ∀ i, ∀ k : ℕ, k ≠ 0 →
      ‖2 * (Real.sqrt k : ℂ) * X t i (Review101.idx false k)‖^2 ≤ D k t)

theorem square_reindex {ι : Type} (e : Fin m ≃ ι) (X : ℝ → ι → ℤ → ℂ) :
    Square (fun t j ↦ X t (e j)) ↔ SquareOn X := by
  constructor
  · rintro ⟨D,hn,hi,h⟩
    refine ⟨D,hn,hi,?_⟩
    filter_upwards [h] with t ht hp i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ht hp j
  · rintro ⟨D,hn,hi,h⟩
    refine ⟨D,hn,hi,?_⟩
    filter_upwards [h] with t ht hp j
    exact ht hp (e j)

theorem square_iff (q : ℕ) [NeZero q] :
    Square (c q) ↔ SquareOn (signedRows q (infinityW q)) :=
  square_reindex (enum q) _

/-- Reading a nonzero mode agrees with the old column on the positive half-axis. -/
theorem printed_eq_col (q : ℕ) [NeZero q] {a : SL2R} {X : Coeff (Nat.card (Both q))}
    (h : AtChart (U q) a X) {t : ℝ} (ht : 0 < t) {n : ℤ} (hn : n ≠ 0)
    (j : Fin (Nat.card (Both q))) :
    printed X n t j = col q a n t (enum q j) := by
  rw [← readAll h hn, read_col ht a hn]
  rfl

/-- The same permutation acts on both entries of the mixed product. -/
theorem mixed_product (q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t)
    {h n : ℤ} (hh : h ≠ 0) (hn : n ≠ 0) :
    FoldPairs.product (printed (c q) h) (printed (d q) n) t =
      ∑' i : Both q, conj (col q 1 h t i) * col q (fricke q (NeZero.pos q)) n t i := by
  let f := fun i : Both q ↦ conj (col q 1 h t i) * col q (fricke q (NeZero.pos q)) n t i
  refine Eq.trans ?_ ((enum q).tsum_eq f)
  rw [tsum_fintype]
  unfold FoldPairs.product
  apply Finset.sum_congr rfl
  intro j _
  rw [printed_eq_col q (charts q).1 ht hh, printed_eq_col q (charts q).2 ht hn]

/-- The unscaled positive modes on Both are exactly the original rawI modes. -/
theorem signed_eq_rawI (q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t)
    (i : Both q) {n : ℤ} (hn : n ≠ 0) :
    signedRows q (infinityW q) t i n = RealCut68.rawI q t i n := by
  obtain ⟨j,rfl⟩ := (enum q).surjective i
  change c q t j n = col q 1 n t (enum q j) / contScale t n
  rw [← printed_eq_col q (charts q).1 ht hn]
  apply (eq_div_iff (RealCut68.scale_ne t hn)).mpr
  unfold printed fromW contScale
  rw [mul_comm, Real.sqrt_div (Nat.cast_nonneg _), Complex.ofReal_div, div_mul_eq_mul_div]

/-- Direct export on the old Both-indexed raw table. No value at t = 0 is needed. -/
theorem square_rawI_iff (q : ℕ) [NeZero q] :
    Square (c q) ↔ SquareOn (RealCut68.rawI q) := by
  rw [square_iff]
  have hs (t : ℝ) (ht : 0 < t) (i : Both q) (k : ℕ) (hk : k ≠ 0) :=
    signed_eq_rawI q ht i (n := Review101.idx false k) (Int.natCast_ne_zero.mpr hk)
  constructor
  · rintro ⟨D,hn,hi,h⟩
    refine ⟨D,hn,hi,?_⟩
    filter_upwards [h] with t ht hp i k hk
    rw [← hs t hp i k hk]
    exact ht hp i k hk
  · rintro ⟨D,hn,hi,h⟩
    refine ⟨D,hn,hi,?_⟩
    filter_upwards [h] with t ht hp i k hk
    rw [hs t hp i k hk]
    exact ht hp i k hk

#print axioms actual_pair
#print axioms charts
#print axioms square_reindex
#print axioms square_iff
#print axioms printed_eq_col
#print axioms mixed_product
#print axioms signed_eq_rawI
#print axioms square_rawI_iff
end E02
end R8
end GoldbachBelowTwo.Hydra051.Independent
