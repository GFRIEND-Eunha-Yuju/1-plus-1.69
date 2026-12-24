import Page151
import B4Maass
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

open Projective59 SeriesBridge LongBar66 T17Bridge74

namespace B13
open GoldbachBelowTwo.Hydra051
open Z216.Fold.Print.T17 (lineAt)
variable {q m : ℕ} {T ε : ℝ} {A : Book}

/-- Size of the non-diagonal term at infinity, before the epsilon loss. -/
def error27 (q m : ℕ) : ℝ := Real.sqrt (q.gcd m) * Real.sqrt m / q

def Window (q : ℕ) (T : ℝ) (m : ℕ) : Prop :=
  error27 q m ≤ T^2 * (m:ℝ)^(7/32:ℝ)

/-- Identify the printed column even though its expansion is specified only
for the measured frequency and only inside the closed cutoff. -/
theorem identify (a : AtM A q 1) (hT : 1 ≤ T) (hm : 0 < m)
    {F : Maa} {K : HolData} {S : Finset ℕ} (b : (table F K).BasisAt q)
    (cut : ∀ i, i ∈ S ↔ ‖spec (F.ev i)‖ ≤ T)
    (col : ∀ i ∈ S, ∀ w : ℍ, Z216.Fold.Print.T17.mode (lineAt (F.form i) w) m =
      F.rhoW i 1 m * (2 * (Real.sqrt m : ℂ)) *
        Z216.Fold.Print.T17.radial (spec (F.ev i)) m w) :
    B4.moment A.ev A.form (mc17 a.basis.discrete T) m =
      ∑ i ∈ S, (m:ℝ) * ‖F.rhoW i 1 m‖^2 / (Complex.cosh (Real.pi * spec (F.ev i))).re := by
  have g := a.on_target b K
  rw [B4.rotate a g T hm]
  have eqS : mc17 g.basis.discrete T = S := Finset.ext fun i ↦
    (mc17_iff g.basis.discrete (g.basis.pos i) hT).trans (cut i).symm
  unfold B4.moment
  refine Finset.sum_congr eqS fun i hi ↦ ?_
  have e : F.rhoW i 1 m = B4.rhoInfinity (F.ev i) (F.form i) m := by
    apply (B4.unique704 g i hm (F.rhoW i 1 m)).mp
    intro w
    rw [B4.radial_scale _ _ hm, ← mul_assoc]
    exact col i hi w
  rw [e]
  rfl

/-- Uniform on every genuine basis with its infinity expansion. The old
mixed trace and its analytic convergence hypotheses are unnecessary. -/
theorem raw (p : Transfer38.Printed27) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 1 ≤ m →
      ∀ (A : Book) (a : AtM A q 1),
      B4.moment A.ev A.form (mc17 a.basis.discrete T) m ≤
        M * (T^2 + ((q:ℝ)*T*m)^ε * error27 q m) := by
  obtain ⟨M, _, bound⟩ := p ε hε
  refine ⟨|M|, abs_nonneg _, ?_⟩
  intro q hq T hT m hm A a
  obtain ⟨F,K,S,b,_,cut,col,est,_⟩ := bound q hq T hT m hm
  rw [identify a hT hm b cut col]
  rw [mul_right_comm (q:ℝ) (m:ℝ) T, mul_assoc _ (Real.sqrt _) (Real.sqrt _),
    mul_div_assoc] at est
  have ht : 0 < T := zero_lt_one.trans_le hT
  exact est.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity))

theorem absorb (hq : 1 ≤ q) (hT : 1 ≤ T) (hm : 1 ≤ m) (hε : 0 < ε)
    (hw : Window q T m) :
    T^2 + ((q:ℝ)*T*m)^ε * error27 q m ≤
      2 * (((q:ℝ)*T*m)^ε * T^2 * (m:ℝ)^(2*(7/64):ℝ)) := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp := Real.one_le_rpow
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq' hT) hm') hε.le
  have ht : 0 < T := zero_lt_one.trans_le hT
  rw [show (2*(7/64):ℝ) = 7/32 by norm_num, two_mul]
  apply add_le_add
  · exact (le_mul_of_one_le_left (sq_nonneg T) hp).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hm' (by norm_num)))
  · rw [mul_assoc _ (T^2)]
    exact mul_le_mul_of_nonneg_left hw (by positivity)

theorem on_window (p : Transfer38.Printed27) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 1 ≤ m →
      Window q T m → ∀ (A : Book) (a : AtM A q 1),
      B4.moment A.ev A.form (mc17 a.basis.discrete T) m ≤
        C * ((q:ℝ)*T*m)^ε * T^2 * (m:ℝ)^(2*(7/64):ℝ) := by
  obtain ⟨M,hM,h⟩ := raw p hε
  refine ⟨2*M, by positivity, ?_⟩
  intro q hq T hT m hm hw A a
  refine (h q hq T hT m hm A a).trans ?_
  refine (mul_le_mul_of_nonneg_left (absorb hq hT hm hε hw) hM).trans ?_
  exact le_of_eq (by ring)

/-- The BHM lower line on the requested closed window, including all
exceptional rows. One reference ONB at q suffices for every T and m. -/
theorem printed_window (p : Transfer38.Printed27) (s : P39.Selected39) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q →
      ∃ F : Review207.Budget.Fold.Journal.Family, PeterssonONB q F ∧
      ∀ T : ℝ, 1 ≤ T → ∀ m : ℕ, 1 ≤ m → Window q T m →
      ∀ S : Finset ℕ, (∀ i, i ∈ S ↔ ‖spec (F.ev i)‖ ≤ T) →
      B4.moment F.ev F.form S m ≤
        C * ((q:ℝ)*T*m)^ε * T^2 * (m:ℝ)^(2*(7/64):ℝ) := by
  intro ε hε
  obtain ⟨C,_,h⟩ := on_window p hε
  refine ⟨C, ?_⟩
  intro q hq
  obtain ⟨A,_,a,_⟩ := P39.chart_basis s hq (w:=q) (σ:=1) (Or.inl ⟨rfl,rfl⟩)
  refine ⟨A.fullList a.basis.discrete, a.basis.canonical.full_onb a.basis.full, ?_⟩
  intro T hT m hm hw S cut
  have e : S = mc17 a.basis.discrete T := Finset.ext fun i ↦
    (cut i).trans (mc17_iff a.basis.discrete (a.basis.pos i) hT).symm
  rw [e]
  exact h q hq T hT m hm hw A a

#print axioms identify
#print axioms raw
#print axioms printed_window
end B13
end GoldbachBelowTwo.Hydra051.Independent
