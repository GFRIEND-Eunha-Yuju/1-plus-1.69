import SwapM62
import SwapH62
import SwapPt62
import FlipTrace62
import Estimate62
import KSBook62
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

/-- One arbitrary frame with a companion per level. Neither estimates nor
trace formulas are required of this pair. -/
def Frame62 : Prop := ∀ q : ℕ, 0 < q → ∃ (F : Maa) (K : HolData),
  (table F K).BasisAt q ∧ Expansion F 1 ∧ Petersson (areaAt q) q K ∧ Joint41.Chart q F K

/-- The constants are uniform in the level but the frame can depend on the entire test. -/
def Sieve62 : Prop := ∀ d : ℝ, 0 < d → ∃ M P : ℝ, 0 < M ∧ 0 < P ∧
  ∀ q : ℕ, 0 < q → ∀ Y : ℝ, 1 ≤ Y → ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
  ∃ (G : Maa) (L : HolData) (gb : (table G L).BasisAt q),
    Expansion G 1 ∧ Petersson (areaAt q) q L ∧
    Audit236.energy (mc17 gb.discrete Y) (mW (table G L)) (rm17 (table G L) 1 false) N a ≤
      rhs26 M d Y N q 1 q * l2sq N a ∧
    Audit236.energy (hc17 (table G L) Y) (wh17 (table G L)) (rh17 (table G L) 1) N a ≤
      rhs26 P d Y N q 1 q * l2sq N a

/-- Point estimates have their own frames and uniform constants. -/
def Points62 : Prop := ∀ d : ℝ, 0 < d → ∃ A B : ℝ,
  ∀ q : ℕ, 0 < q → ∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
  ∃ (G : Maa) (L : HolData) (gb : (table G L).BasisAt q),
    Expansion G 1 ∧ Petersson (areaAt q) q L ∧
    PointNeed A d Y q h (7/64)
      (Audit236.point (mc17 gb.discrete Y) (mW (table G L)) (rm17 (table G L) 1 false)) ∧
    PointNeed B d Y q h 0
      (Audit236.point (hc17 (table G L) Y) (wh17 (table G L)) (rh17 (table G L) 1))

/-- The standard continuous contribution is fixed. The discrete frame may depend
on the direction, test function and both indices and carries no estimates. -/
def Signed62 : Prop := ∀ q : ℕ, 0 < q → ∀ b : Bool, ∀ f : ℝ → ℂ,
  ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
  ∃ (G : Maa) (L : HolData), (table G L).BasisAt q ∧ Expansion G 1 ∧
    Expansion G (sigmaCusp q 1) ∧ Petersson (areaAt q) q L ∧
    ((∑' i, mBook (table G L) q b h n f (realLine false f 0) i) +
      (if b then 0 else ∑' k : Weights b, ∑ i, hBook (table G L) q h n f k.val i)) +
      eisPair f q b h n = geom q b h n f

/-- Assemble independent spectral systems. The two slots of each individual
trace must still come from the same functions. -/
theorem exact_split62
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (frame : Frame62)
    (sieve : Sieve62)
    (points : Points62)
    (signed : Signed62)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  refine exact_printed62 T24 ?_ grh ks
  intro d hd
  obtain ⟨M,P,hM,hP,ls⟩ := sieve d hd
  obtain ⟨A,B,ps⟩ := points d hd
  refine ⟨A,B,M,P,hM,hP,?_⟩
  intro q hq
  let _ : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨U,K,ub,ui,pe,uc⟩ := frame q hq
  obtain ⟨F,base,ei,ej,ch,_,_,_⟩ := FlipTrace62.complete hq ub ui uc
  have ma : Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) q q M d := by
    intro Y hy N hn a
    obtain ⟨G,L,gb,gi,pl,mu,_⟩ := ls q hq Y hy N hn a
    exact (Estimate62.energy_eq hq base ei pe gb gi pl Y N a).1.trans_le mu
  have hol : Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) q q P d := by
    intro Y hy N hn a
    obtain ⟨G,L,gb,gi,pl,_,hu⟩ := ls q hq Y hy N hn a
    exact (Estimate62.energy_eq hq base ei pe gb gi pl Y N a).2.trans_le hu
  refine ⟨F,K,base,ma,hol,ch,?_,ei,ej,pe,?_⟩
  · intro h hh Y hy
    obtain ⟨G,L,gb,gi,pl,pm,ph⟩ := ps q hq h hh Y hy
    exact ⟨SwapPt62.maa hh base ei gb gi pm,
      SwapPt62.hol (F := F) (G := G) hq hh pe pl ph⟩
  · intro b f hf hc hs h n hh hn
    obtain ⟨G,L,gb,gi,gj,pl,e⟩ := signed q hq b f hf hc hs h n hh hn
    have m := SwapM62.total base ma ch ei ej T24 ks b f hf hc hs h n hh hn G L gb gi gj
    have k := SwapH62.total hq pe pl F G hh hn b f
    exact (congrArg (fun u : ℂ ↦ u + eisPair f q b h n) (congrArg₂ (· + ·) m k)).trans e

#print axioms exact_split62
end Cut59
end GoldbachBelowTwo.Hydra051
