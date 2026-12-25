import SingleColumn51
import BMTransfer53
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
namespace Axis53
open Column51 Single49

open Review207.Budget.Fold.Journal Z216.Fold.Print.T17
open Review207.Scalar216 (CuspValues P26 gap_iff_theta)

theorem ks_atoms53 (ks : P26 firstValue) :
    ∀ q : ℕ, 1 ≤ q → ∀ a ∈ CuspValues q, 975/4096 ≤ a := by
  have nn : ∀ q : ℕ, 1 ≤ q → 0 ≤ firstValue q := by
    intro q _
    unfold firstValue
    exact Real.sInf_nonneg (fun _ ha => ha.1.le)
  intro q hq a ha
  have lb : BddBelow (CuspValues q) := ⟨0, fun _ hx => hx.1.le⟩
  exact ((Review207.Paper.p26_nn nn).mp ks q hq).trans (csInf_le lb ha)

theorem ks_all53 (ks : P26 firstValue) :
    ∀ q : ℕ, 1 ≤ q → ∀ D : Family, PeterssonONB q D →
      ∀ i, 975/4096 ≤ D.ev i := by
  intro q hq D hd i
  have nz : D.form i ≠ 0 := by
    obtain ⟨R, hr, _⟩ := hd.realization
    have unit := hd.pair hr i i
    intro h0
    simp [h0, _root_.Review207.Budget.Fold.Journal.pairing, Weight216.overTile] at unit
  exact ks_atoms53 ks q hq (D.ev i)
    ⟨hd.pos i, _, _, hd.cusp i, nz, (spec_sq _).symm⟩

/-- Direct bound on the raw integral at height one, with analytic data
on the genuine coset series. No boundary equation or auxiliary table. -/
def RawInput : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ m : ℕ, 0 < m →
    ∃ (α : Type) (_ : Fintype α) (J : α ≃ Review205.Seeds q) (E : α → Review208.Series),
    (∀ i, ContinuesCosets (J i) (E i) ∧
      (∀ (k : ℕ) (t : ℝ), Continuous fun x : ℝ => E i ((1:SL2R) • Review208.horizontal k x) (Review208.spectral t)) ∧
      (∀ k : ℕ, 0 < k → MeromorphicOn (Axis53.A (E i) m k) Set.univ) ∧
      (∀ k : ℕ, 0 < k → ∀ s : ℂ, 1 < s.re →
        Axis53.A (E i) m k s * Axis53.W m 1 s = Axis53.A (E i) m 1 s * Axis53.W m k s)) ∧
    Projected C δ q m (fun i t => Axis53.A (E i) m 1 (Review208.spectral t))

theorem recover (raw : RawInput) : Columns := by
  intro δ hδ
  obtain ⟨C,hC,h⟩ := raw δ hδ
  refine ⟨C,hC,?_⟩
  intro q hq m hm
  obtain ⟨α,fi,J,E,hE,price⟩ := h q hq m hm
  exact supply hq hm J E hE price

theorem exact_axis53
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (raw : RawInput)
    (fixed : ∀ d : ℝ, 0 < d → ∃ A B C D M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ z : ℕ, 1 ≤ z → ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
        Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d ∧
        Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d ∧
        Joint41.Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           let x := Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) h
           let y := Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) h
           x ≤ rhs27 A d Y z 1 z h ∧ y ≤ rhs27 B d Y z 1 z h ∧
           x ≤ C * ((z:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*(7/64):ℝ) ∧
           y ≤ D * ((z:ℝ)*h*Y)^d * Y^2) ∧
        Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            FoldPairs.density z b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (Fma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset 0 p (D.form i) = c • D.form i)
    (Fhol : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset k.val p (K.form k.val i) = c • K.form k.val i)
    (ks : P26 firstValue)
    (p12 : InfinityBlock44.Printed) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have rows : Printed44.Rows := by
    intro q hq
    obtain ⟨D, hd, _⟩ := Fma q hq
    refine ⟨D, hd, ?_⟩
    intro i _
    exact gap_iff_theta.mp (ks_all53 ks q hq D hd i)
  exact Column51.exact_columns51 T24 (recover raw) fixed grh Fma Fhol rows p12

#print axioms ks_atoms53
#print axioms ks_all53
#print axioms recover
#print axioms exact_axis53
end Axis53
end GoldbachBelowTwo.Hydra051
