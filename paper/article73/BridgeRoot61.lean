import WindowRows61
import Power61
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

open WindowRows61 PhaseRows61
/-! A second, conditional route to the *same* endpoint. It reconstructs the actual
`fixed` binder from a signed table with its own continuous rows. Only the negative
windows compare to the standard density. This is not an assertion that such a
table exists, nor is `regular` a consequence of integer-height identities. -/
theorem exact_bridge61
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (regular : ∀ (z : ℕ) [NeZero z], ∀ᵐ t : ℝ, 0 < t → ∀ i, RegularRow z t i)
    (books : ∀ d : ℝ, 0 < d → ∃ A B M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ (z : ℕ) [NeZero z], ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
        Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d ∧
        Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d ∧
        Joint41.Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           PointNeed A d Y z h (7/64) (Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false)) ∧
           PointNeed B d Y z h 0 (Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1))) ∧
        Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
        ∃ (m : ℕ) (L : ℕ → ℝ → Fin m → ℂ) (r : ℝ → Fin m → ℤ → ℂ),
        (∀ᵐ t : ℝ, 0 < t → ∀ i, ContWRow z (1/4+t^2) (r t i)) ∧
        (∀ h : ℕ, 0 < h → ∀ j : ℕ, windowsAgree (marked z (L h) r (Review101.idx true (j+1)))
          (FoldPairs.density z true h (j+1))) ∧
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        Summable (mBook (table F K) z b h n f (realLine false f 0)) ∧
        (b = false → Summable (fun k : Weights b => ∑ i, hBook (table F K) z h n f k.val i)) ∧
        ((∑' i, mBook (table F K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑' k : Weights b, ∑ i, hBook (table F K) z h n f k.val i)) +
          halfValue (marked z (L h) r (Review101.idx b n)) b f = geom z b h n f)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  refine exact_trace60 T24 ?_ grh ks
  intro d hd
  obtain ⟨A,B,M,P,hM,hP,levels⟩ := books d hd
  refine ⟨A,B,M,P,hM,hP,?_⟩
  intro z hz
  letI : NeZero z := ⟨Nat.ne_of_gt hz⟩
  obtain ⟨F,K,base,ma,hol,ch,pt,ei,ej,pe,m,L,r,rows,neg,tr⟩ := levels z
  refine ⟨F,K,base,ma,hol,ch,pt,ei,ej,pe,?_⟩
  intro b f hf hc hs h n hh hn
  obtain ⟨hm,hk,eq⟩ := tr b f hf hc hs h n hh hn
  exact WindowRows61.sameWindow base T24 grh hh hn hf hc hs (regular z)
    (Power61.of_grh grh z) rows (neg h hh) hm hk eq

#print axioms exact_bridge61
end Cut59
end GoldbachBelowTwo.Hydra051
