import Cosets21
import S27
import S28
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Multiplicity21
open Cosets21 Review208
def count (a b T : ℝ) : ℝ :=
  (1 + 2 * (Real.sqrt (b / a) / (a*T))) * (1 + 2 * Real.sqrt (b/a))

theorem bound {q : ℕ} {σ : SL2R} {hσ : IsScalingMatrix q σ}
    (hr : Cosets21.rows σ q) {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hT : 0 < T)
    (z : ℍ) (S : Set (Cosets hσ))
    (h : ∀ i ∈ S, (Cosets21.point i z).im ∈ Icc (a*T) (b*T)) :
    ∃ s : Finset (Cosets hσ), (s : Set (Cosets hσ)) = S ∧ (s.card:ℝ) ≤ count a b T := by
  by_cases he : S.Nonempty
  · obtain ⟨v,hv⟩ := he
    have e (i : Cosets hσ) : ∃ c d : ℤ,
        ent (move i v) 1 0 = (c:ℝ) ∧ ent (move i v) 1 1 = (d:ℝ) := by
      have a' := hr _ (inGamma0_mul i.out.property (inGamma0_inv v.out.property))
      simpa only [Cosets21.move,mul_assoc] using a'
    choose c d hc hd using e
    have mon : Set.InjOn (fun i => (c i,d i)) S := by
      intro i _ j _ q'
      apply Cosets21.inj v i j
      · rw [hc,hc,show c i = c j from congrArg Prod.fst q']
      · rw [hd,hd,show d i = d j from congrArg Prod.snd q']
    have r (i) (hi : i ∈ S) := Cell28.geometric_row_estimate (g := move i v)
      (z := Cosets21.point v z) ha hab hT (h v hv).1 (h v hv).2
      (by rw [Cosets21.compare];exact (h i hi).1)
    refine Cell27.row_count (x := (Cosets21.point v z).re) (R := Real.sqrt (b/a)/(a*T))
      (L := Real.sqrt (b/a)) mon (by positivity) (by positivity) ?_ ?_
    · intro i hi
      rw [← hc]; exact (r i hi).1
    · intro i hi
      rw [← hc,← hd];exact (r i hi).2
  · refine ⟨∅,by simp [Set.not_nonempty_iff_eq_empty.mp he],?_⟩
    simp only [Finset.card_empty,Nat.cast_zero]
    unfold count
    positivity
#print axioms bound
end Multiplicity21
end R21
end GoldbachBelowTwo.Hydra051.Independent
