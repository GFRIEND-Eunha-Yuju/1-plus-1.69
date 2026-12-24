import TwoRoot75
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
open FoldPairs FoldPairs.ReadLine FoldPairs.RaySum Review208


variable {q m : ℕ} {t : ℝ} {w : ℍ → ℂ} {ρ : ℤ → ℂ}

/-- Whittaker expansion with the two constant waves, on the original row. -/
def Fourier (t : ℝ) (w : ℍ → ℂ) (ρ : ℤ → ℂ) : Prop :=
  ∃ (A : ℝ → ℤ → ℂ) (p r : ℂ),
    (∀ v : ℍ, HasSum (fun d : ℤ => A v.im d * eAdd ((d:ℝ)*v.re)) (w v)) ∧
    (∀ y : ℝ, 0 < y → ∀ d : ℤ, d ≠ 0 → A y d = ρ d * Wzero t y d.natAbs) ∧
    (∀ y : ℝ, 0 < y → A y 0 = dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r y)

def SmoothRow (q : ℕ) (w : ℍ → ℂ) : Prop :=
  (∀ y : ℍ, w (rayGamma q • y) = w y) ∧ (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w) (y : ℂ))

theorem paired (s : SmoothRow q w) (a : Fourier t w ρ) (B : ℝ)
    (h : ∀ k : ℕ, k ≠ 0 → ‖2 * (Real.sqrt k : ℂ) * ρ (Review101.idx false k)‖^2 ≤ B * (k:ℝ)^2) :
    ReadLine.Full q t w := by
  obtain ⟨A,p,r,hs,hW,h0⟩ := a
  refine ⟨s.1,s.2,p,r,Real.sqrt B,Split31.paired hs hW h0,?_⟩
  intro i ine
  rw [Split31.mode_eq hs hW false (Nat.pos_of_ne_zero ine)]
  have hu := h i ine
  have hz : 0 ≤ B := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hu)
    (by have : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero ine
        positivity)
  simpa only [Real.sqrt_mul hz,Real.sqrt_sq (Nat.cast_nonneg i)] using Real.le_sqrt_of_sq_le hu

/-- Read the coefficient on any chart from the full expansion. -/
theorem readChart (a : SL2R) (expn : Fourier t (fun z => w (a • z)) ρ)
    {d : ℤ} (hd : d ≠ 0) : readAt a t d w = fromW d t (ρ d) := by
  obtain ⟨A,p,r,hs,hW,_⟩ := expn
  apply read_T hd
  have h := (Split31.reads_at hs t d).2.trans (hW _ (Nat.cast_pos.mpr (testHeight_pos t)) d hd)
  simpa only [sampled,pt,one_smul] using h

abbrev Family (m : ℕ) := ℝ → Fin m → ℍ → ℂ
abbrev Coeff (m : ℕ) := ℝ → Fin m → ℤ → ℂ

def printed (c : Coeff m) (d : ℤ) (t : ℝ) (i : Fin m) := fromW d t (c t i d)

def AtChart (U : Family m) (a : SL2R) (c : Coeff m) : Prop :=
  ∀ t i, Fourier t (fun z => U t i (a • z)) (c t i)

theorem readAll {U : Family m} {a : SL2R} {c : Coeff m} (r : AtChart U a c)
    {d : ℤ} (hd : d ≠ 0) : ReadLine.column U a d = printed c d := by
  funext t i
  exact readChart a (r t i) hd

/-- A square mean for the positive Whittaker coefficients on compact intervals.
The majorant is for only one paper and never has to control the other family. -/
def Square (c : Coeff m) : Prop :=
  ∃ D : ℕ → ℝ → ℝ, (∀ i x, 0 ≤ D i x) ∧
    (∀ B : ℕ, 1 ≤ B → ∃ C : ℝ, ∀ k : ℕ, IntegrableOn (D k) (Set.Ioc (0:ℝ) B) ∧
      (∫ x in Set.Ioc (0:ℝ) B, D k x) ≤ C * (k:ℝ)^(1/2:ℝ)) ∧
    (∀ᵐ t : ℝ, 0 < t → ∀ i, ∀ k : ℕ, k ≠ 0 →
      ‖2 * (Real.sqrt k : ℂ) * c t i (Review101.idx false k)‖^2 ≤ D k t)

theorem fromSquare {U : Family m} {c : Coeff m} (r : AtChart U 1 c)
    (h : ∀ᵐ t : ℝ, 0 < t → ∀ i, SmoothRow q (U t i)) (b : Square c) :
    ∀ᵐ t : ℝ, 0 < t → ∀ i, ReadLine.Full q t (U t i) := by
  obtain ⟨D,nn,hd,bound⟩ := b
  filter_upwards [h,bound,Row32.positive_axis D nn hd] with t hs hm hp ht i
  obtain ⟨B,hB⟩ := hp ht
  have a : Fourier t (U t i) (c t i) := by simpa only [one_smul] using r t i
  exact paired (hs ht i) a B (fun k hk => (hm ht i k hk).trans (hB k hk))

def ClassicalRows (q : ℕ) : Prop :=
  ∀ᵐ t : ℝ, 0 < t → ∀ i : Both q, SmoothRow q (ReadLine.actual q t i) ∧
    ∃ (ρ : ℤ → ℂ) (B : ℝ), Fourier t (ReadLine.actual q t i) ρ ∧
    ∀ k : ℕ, k ≠ 0 → ‖2 * (Real.sqrt k : ℂ) * ρ (Review101.idx false k)‖^2 ≤ B * (k:ℝ)^2

theorem reference (c : ClassicalRows q) :
    ∀ᵐ t : ℝ, 0 < t → ∀ i, ReadLine.Full q t (ReadLine.actual q t i) := by
  filter_upwards [c] with t h ht i
  obtain ⟨s,ρ,B,f,b⟩ := h ht i
  exact paired s f B b

#print axioms fromSquare
#print axioms reference
#print axioms readAll
end GoldbachBelowTwo.Hydra051.Independent
