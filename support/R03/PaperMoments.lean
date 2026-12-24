import ForumAxis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

/-- Topacogullari (2.6), weight zero, epsilon = 1/2. The sum over
cusps is taken inside the integral; the integrand is nonnegative. -/
def Continuous26 {m : ℕ} (q : ℕ) (c : Coeff m) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Bool, ∀ n : ℕ, 1 ≤ n → ∀ V : ℝ, 1 ≤ V →
    let a := fun t => ∑ i, (n:ℝ) * ‖c t i (Review101.idx b n)‖^2 / Real.cosh (Real.pi*t)
    IntegrableOn a (Icc (-V) V) ∧
      (∫ t in Icc (-V) V, a t) ≤ C * Real.sqrt ((q:ℝ)*n*V) * V

theorem signed_norm {m : ℕ} (c : Coeff m) (b : Bool) (n : ℕ) (t : ℝ) :
    squareCol (printed c (Review101.idx b n)) t =
      ∑ i, (n:ℝ) * ‖c t i (Review101.idx b n)‖^2 / Real.cosh (Real.pi*t) := by
  apply Finset.sum_congr rfl
  intro i _
  have en : (Review101.idx b n).natAbs = n := by cases b <;> simp [Review101.idx]
  rw [printed, fromW, norm_div, div_pow, norm_mul, mul_pow, en, measureFactor,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Real.cosh_pos _).le]

theorem moment26 {q m : ℕ} {c : Coeff m} (s : Continuous26 q c) : SignedMoment c := by
  obtain ⟨C,hC,h⟩ := s
  refine ⟨C * Real.sqrt q,?_⟩
  intro b n hn V hV
  rw [funext (signed_norm c b n)]
  obtain ⟨hi,hb⟩ := h b n hn V hV
  refine ⟨hi,hb.trans ?_⟩
  have hp : 0 ≤ V := zero_le_one.trans hV
  have hv : Real.sqrt V ≤ V := by
    nlinarith [Real.sq_sqrt hp,Real.sqrt_nonneg V]
  rw [Real.sqrt_mul (by positivity : 0 ≤ (q:ℝ)*n), Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_eq_rpow]
  calc
    _ ≤ C * (Real.sqrt q * Real.sqrt n * V) * V := by gcongr
    _ = _ := by ring

/-- Lemma 2.7, first line, at infinity for the principal character and
epsilon = 1. All exceptional parameters remain in the norm cutoff. -/
def Discrete27 (q : ℕ) (T : Maa) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Bool, ∀ n : ℕ, 1 ≤ n → ∀ V : ℝ, 1 ≤ V →
    ∀ S : Finset ℕ, (∀ i, i ∈ S ↔ ‖spec (T.ev i)‖ ≤ V) →
      (∑ i ∈ S, (n:ℝ) * ‖T.rhoW i 1 (Review101.idx b n)‖^2 /
        (Complex.cosh (Real.pi * spec (T.ev i))).re) ≤
      C * (V^2 + ((q:ℝ)*n*V) * Real.sqrt (q.gcd n) * Real.sqrt n / q)

theorem discrete27 {q : ℕ} {T : Maa} {H : HolData} (dt : (table T H).Discrete)
    (hp : ∀ i, 0 < T.ev i) (s : Discrete27 q T) : DiscreteBound dt := by
  obtain ⟨C,hC,h⟩ := s
  intro b n hn
  let A := ((q:ℝ)*n)*Real.sqrt (q.gcd n)*Real.sqrt n/q
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨C * (1+A),?_⟩
  intro V hV
  have hs := h b n hn V hV (mc17 dt V) (fun i => mc17_iff dt (hp i) hV)
  refine le_trans (le_trans (le_of_eq ?_) hs) ?_
  · apply Finset.sum_congr rfl
    intro i _
    have hw : (Complex.cosh (Real.pi * spec (T.ev i))).re = (mWeight (T.ev i))⁻¹ := by
      have hw := congrArg (fun u : ℂ ↦ (u⁻¹).re) (Audit236.spectral_weight (T.ev i))
      simpa only [← Complex.ofReal_inv, Complex.ofReal_re, inv_inv] using hw.symm
    rw [hw, div_eq_mul_inv, inv_inv]
    ring
  · calc
      _ = C * (V^2 + A*V) := by unfold A; ring
      _ ≤ C * (V^2 + A*V^2) := by
        have : V ≤ V^2 := by nlinarith
        exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left this hA) _) hC
      _ = _ := by ring

#print axioms signed_norm
#print axioms moment26
#print axioms discrete27
end GoldbachBelowTwo.Hydra051.Independent
