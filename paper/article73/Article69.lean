import Article68
import Standard69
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
namespace Cut59
open Shift56 Column51 Single49 Axis53
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
open Review207.Scalar216 (gap_iff_theta)
open Review189 Review161 PairRead60 Gauge62
open RealCut68

/-- As in Trace68, with only spatial differentiability and the full-height
symmetric expansion left for the standard waves. The other rows remain live. -/
def Trace69 : Prop :=
  ∀ (z : ℕ) [NeZero z] [Fintype (Review205.Seeds z)], ∀ b : Bool, ∀ f : ℝ → ℂ,
    ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
    ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
      Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
      ∃ (T : Maa) (H : HolData) (dt : (table T H).Discrete) (a : ℕ)
        (r : ℝ → Fin a → ℤ → ℂ) (U : ℝ → Fin a → ℍ → ℂ),
      Expansion T 1 ∧ Expansion T (sigmaCusp z 1) ∧
      (∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) ∧
      Windows T F h (fun j => densityII h r (Review101.idx true (j+1)))
        (fun j => densityII h (rawI z) (Review101.idx true (j+1))) ∧
      (∀ᵐ t : ℝ, 0 < t → (∀ i, Live z (1/4+t^2) (r t i) (U t i)) ∧
        (∀ i, WindowRows61.RegularRow z t i)) ∧
      (b = false → (∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (H.form k.val i)) ∧
        totalII T H dt z h r ∧ totalII F K base.discrete z h (rawI z)) ∧
      Tendsto (joint T H dt z h n b f (signal z h n b r U)) atTop (𝓝 (geom z b h n f))

theorem restore69 (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (s : ℂ),
    0 < s.re → s.re < 1 → LFunction χ s = 0 → s.re = 1 / 2)
    (tr : Trace69) : Trace68 := by
  intro q z fin b f hf hc hs h n hh hn
  obtain ⟨F,K,base,ei,ew,pe,T,H,dt,a,r,U,ti,tw,ct,win,rows,pos,trc⟩ :=
    tr q b f hf hc hs h n hh hn
  refine ⟨F,K,base,ei,ew,pe,T,H,dt,a,r,U,ti,tw,ct,win,?_,pos,trc⟩
  have reg : ∀ᵐ t : ℝ, 0 < t → ∀ i, WindowRows61.RegularRow q t i := by
    filter_upwards [rows] with t row ht
    exact (row ht).2
  filter_upwards [rows, Standard69.standardRows grh reg] with t row std ht
  exact ⟨(row ht).1, std ht⟩

theorem exact_article69
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (trace : Trace69) (sieve : Local39)
    (R27 : Local27) (H28 : Local28)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_article68 T24 (restore69 grh trace) sieve R27 H28 grh ks

#print axioms restore69
#print axioms exact_article69
end Cut59
end GoldbachBelowTwo.Hydra051
