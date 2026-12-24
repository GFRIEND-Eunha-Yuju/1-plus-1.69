import JointFinal
import T24PrintedBridge
import Transfer38
import A11Sieve
import MichelA13
import BHM14
import KSParameter15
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

variable {q : ℕ} [NeZero q]


/-- The second and third bounds in Topacogullari 2.4, in each sign. -/
def Topa24 : Prop :=
  Audit235.Printed2 false ∧ Audit235.Printed2 true ∧
  Audit235.Printed3 false ∧ Audit235.Printed3 true

theorem estimate24 (u : Topa24) : LockTrace60.expectedT :=
  T24Projection.expected_of_printed u.1 u.2.1 u.2.2.1 u.2.2.2

/-- Upper line of BHM (2.15), with a separate positive-index expansion
of each form in an area-normalized basis. -/
def Upper215 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C : ℝ, ∀ z : ℕ, 1 ≤ z →
    ∃ (H : HolData) (ρ : (k : ℕ) → Fin (H.dim k) → ℕ → ℂ),
      Petersson (areaAt z) z H ∧
      (∀ k : ℕ, 2 ≤ k → Even k → ∀ i, BHM14.Expansion704 k (H.form k i) (ρ k i)) ∧
      ∀ T : ℕ, 2 ≤ T → ∀ m : ℕ, 1 ≤ m →
        BHM14.moment H ρ T m ≤ C * ((z : ℝ) * T * m) ^ d * (T : ℝ) ^ 2

def Exceptional17 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ (C : Book) (t : ℕ → ℂ), C.BasisAt q ∧
    ∀ j : ℕ, 0 < C.ev j → C.ev j < 1/4 →
      t j ^ 2 = (C.ev j : ℂ) - 1/4 ∧
      ∃ u : ℝ, Complex.I * t j = (u : ℂ) ∧ 0 ≤ u ∧ u ≤ 7/64

theorem six_inputs (u : Topa24) (z : Joint23) (d : P39.DI15) (s : P39.Pascadi39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) :
    LockTrace60.expectedT ∧ Concrete23 ∧ Projection.Lemma39 ∧ Projection.Lemma38 ∧
    MichelRaw72 ∧ BHMRaw72 ∧ ParameterBound := by
  have t24 := estimate24 u
  have ks := parameterBound_of_topa15 k
  have sieve := P39.toLemma39 d s
  have mix := concrete_of_joint t24 sieve g ks z
  exact ⟨t24,mix,sieve,Transfer38.lemma38_of_printed27 mix r,
    MichelA13.michelRaw72 mix m,BHM14.raw72_of_bhm h,ks⟩

#print axioms six_inputs
#print GoldbachBelowTwo.Hydra051.Independent.Joint23
#print GoldbachBelowTwo.Hydra051.Independent.P39.Pascadi39
#print GoldbachBelowTwo.Hydra051.Independent.Topa24
#print GoldbachBelowTwo.Hydra051.Independent.Transfer38.Printed27
#print GoldbachBelowTwo.Hydra051.Independent.MichelA13.ENS215
#print GoldbachBelowTwo.Hydra051.Independent.Upper215
#print GoldbachBelowTwo.Hydra051.Independent.Exceptional17
end GoldbachBelowTwo.Hydra051.Independent
