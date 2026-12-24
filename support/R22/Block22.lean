import Select22
import Norm22
import Profile22
import Push21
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
namespace R22
open R21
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
namespace Block22
open Review208 Null22 Atom22 R17.Orbital
variable {q : ℕ} [NeZero q] {n : ℕ} {F H : ℝ → ℂ}

def goodPart (q : ℕ) [NeZero q] (n : ℕ) (F H : ℝ → ℂ) (y x : ℝ) :=
  Orbital.series q true (Orbital.wave 1 (Kuz.signed true n) (Profile22.profile n F H y)) x *
      eAdd (-(Kuz.signed true n : ℝ)*x)

theorem continuous_part {y : ℝ} (h : Good q true (Profile22.profile n F H y)) :
    Continuous (goodPart q n F H y) := by
  unfold goodPart
  simp_rw [Orbital.pointwise h]
  refine N14.continuous_tsum _ (Orbital.cont_block h 1 (Kuz.signed true n)) (h.2.subset ?_)
  rintro c ⟨x,hx⟩
  by_contra hc
  have hz : ∀ t, Profile22.profile n F H y c.val t = 0 := fun t => by
    by_contra he
    exact hc ⟨t,he⟩
  exact hx (by simp [Orbital.block,Orbital.piece,hz])

theorem summable (hf : FoldPairs.test F) (z : ℍ) :
    Summable (fun i : Left q => Atom22.atom n F H (realM i) z) := by
  have hs := ((Norm22.abs_sum (q := q) one_pos hf false (fricke q (NeZero.pos q) • z)).of_norm).mul_right
    (conj (Cell29.G (Period21.shape H n true) (Kuz.signed true n) z))
  convert hs using 1
  funext i
  simp only [Atom22.atom,realM,mul_smul,Period21.term,Cosets21.point,Period21.chart,
    TwoCusps.chart,Bool.false_eq_true,↓reduceIte,inv_one,one_mul,Cell29.G]

theorem split_point (q : ℕ) [NeZero q] (hn : 0 < n) (hf : FoldPairs.test F) (H : ℝ → ℂ)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Cross22.cross q n F H (Strip22.point x y) =
      singular q n F H y x + goodPart q n F H y x := by
  let z := Strip22.point x y
  have h := summable (q := q) (n := n) (H := H) hf z
  rw [Atom22.expanded]
  change (∑' i : Left q, Atom22.atom n F H (realM i) z) = _
  rw [← h.tsum_subtype_add_tsum_subtype_compl (exceptional q)]
  refine congrArg (fun a : ℂ => singular q n F H y x + a) ?_
  unfold goodPart Orbital.series
  rw [← (Select22.index q).tsum_eq (fun i => Atom22.atom n F H (realM i.val) z),← tsum_mul_right]
  refine tsum_congr fun r => ?_
  rw [Select22.value]
  exact Profile22.identity hn F H _ r.property.2.1 hy x

theorem slice (hn : 0 < n) (hf : FoldPairs.test F) {y : ℝ} (hy : 0 < y)
    (h : Good q true (Profile22.profile n F H y)) :
    (∫ x in Ico (0:ℝ) 1, Cross22.cross q n F H (Strip22.point x y)) =
      ∑' c : Orbital.Mod q true, kloostermanSum q 1 (TwoCusps.chart q true) 1 (Kuz.signed true n)
        c.val * ∫ t, Profile22.profile n F H y c.val t := by
  obtain ⟨hs,hz⟩ := Null22.zero (q := q) hn F H hy
  simp_rw [split_point q hn hf H hy]
  rw [integral_add (hs.integrableOn_Icc.mono_set Ico_subset_Icc_self)
      ((continuous_part h).integrableOn_Icc.mono_set Ico_subset_Icc_self),
    hz,zero_add,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact Orbital.coefficient h 1 (Kuz.signed true n)

#print axioms continuous_part
#print axioms summable
#print axioms split_point
#print axioms slice
end Block22
end R22
end GoldbachBelowTwo.Hydra051.Independent
