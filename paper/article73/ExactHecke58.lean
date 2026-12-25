import ExactStrip57
import Correspondence58
import Forward58
import Pack58
import HolLaw58
import MaaLaw58
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Hecke58
open Shift56 Column51 Single49 Axis53

/-- The scalar slash normalisation and the pairing use the same integral matrices. -/
theorem sheets {q p : ℕ} (hq : 1 ≤ q) (hp : p.Prime) (hc : p.Coprime q) :
    Nonempty (HolLaw58.Sheets q p) := by
  refine ⟨{ M := Hecke57.mat hp, pack := Hecke57.pack hp,
            perm := Hecke57.forward hp hc, Z := Hecke57.center hp,
            zdet := Hecke57.center_det hp, zact := Hecke57.center_smul hp,
            zden := ?_, mdet := Hecke57.mat_det hp, law := Hecke57.actual hq hp hc }⟩
  intro z
  simpa only [Complex.ofReal_natCast] using Hecke57.center_denom hp z

/-- Both bases follow from the original fixed table. No assumption of Hecke
    diagonality of that table itself is required. -/
theorem hol_of_fixed (fixed : MaaAux57.Fixed) : HolLaw58.GoalH := by
  apply HolLaw58.fhol_of_sheets (HolLaw58.frames_of_fixed fixed)
  exact fun _ hq _ hp hc => sheets hq hp hc

theorem maa_of_fixed (fixed : MaaAux57.Fixed) : MaaAux57.GoalM := by
  apply MaaLaw58.build fixed
  intro q hq p hp hc
  exact ⟨Hecke57.mat hp, Hecke57.center hp, Hecke57.center_smul hp,
    Hecke57.pack_zero hp, Hecke57.actual hq hp hc⟩

/-- Same precise integer conclusion as Strip57; both Hecke basis inputs removed. -/
theorem exact_hecke58
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (raw : RawInput)
    (fixed : ∀ d : ℝ, 0 < d → ∃ A B M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ z : ℕ, 1 ≤ z → ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
        Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d ∧
        Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d ∧
        Joint41.Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           let x := Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) h
           let y := Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) h
           x ≤ rhs27 A d Y z 1 z h ∧ y ≤ rhs27 B d Y z 1 z h ∧
           OldBlock z h (7/64) (Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false)) ∧
           OldBlock z h 0 (Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1))) ∧
        Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            FoldPairs.density z b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : P26 firstValue) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact Direct57.exact_strip57 T24 raw fixed grh (maa_of_fixed fixed) (hol_of_fixed fixed) ks

#print axioms sheets
#print axioms hol_of_fixed
#print axioms maa_of_fixed
#print axioms exact_hecke58
end Hecke58
end GoldbachBelowTwo.Hydra051
