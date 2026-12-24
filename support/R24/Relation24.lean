import Phase24
import Support24
import V13
import V14
import V17
import Front23
import Finish22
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
namespace R24
open R23
open R22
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
namespace Relation24
open AnglePlus24 R17.Orbital
variable {q n : ℕ} [NeZero q] {g : ℝ → ℂ}
theorem same (n : ℕ) (g : ℝ → ℂ) (r : Orbital.Reps q true) (z : ℍ) :
    AnglePlus24.atom n g (Null22.realM (Select22.index q r).val) z =
      AnglePlus24.atom n g (r.val * TwoCusps.chart q true) z := by
  obtain ⟨u,hu,a,b⟩ := Unit13.rows r
  obtain ⟨h,e⟩ := Unit14.shift r z
  rw [AnglePlus24.atom,AnglePlus24.atom,h,e,rot_same _ _ z hu a b]
theorem point (q : ℕ) [NeZero q] (hn : 0 < n) (hg : FoldPairs.test g)
    {y : ℝ} (hy : 0 < y) (x : ℝ) :
    AnglePlus24.full q n g (Strip22.point x y) = Orbital.series q true (wave 1 (Kuz.signed false n)
      (AnglePlus24.profile n g y)) x * eAdd (-(Kuz.signed false n:ℝ) * x) := by
  rw [AnglePlus24.full,Unit17.sum (q := q) (fun M => AnglePlus24.atom n g M (Strip22.point x y))
    (fun M hc => AnglePlus24.zero n hg M hc _) (fun r => same n g r _), Orbital.series,← tsum_mul_right]
  apply tsum_congr
  intro r
  exact Phase24.identity hn hg _ r.property.2.1 hy x

def kl (q : ℕ) [NeZero q] (n : ℕ) (c : Orbital.Mod q true) :=
  kloostermanSum q 1 (TwoCusps.chart q true) 1 (Kuz.signed false n) c.val

theorem slice (q : ℕ) [NeZero q] (hn : 0 < n) (hg : FoldPairs.test g) {y : ℝ} (hy : 0 < y) :
    (∫ x in Ico (0:ℝ) 1, AnglePlus24.full q n g (Strip22.point x y)) =
      ∑' c : Orbital.Mod q true, kl q n c * ∫ t, AnglePlus24.profile n g y c.val t := by
  simp_rw [point q hn hg hy]
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact Orbital.coefficient (Support24.good q hn hg hy) 1 (Kuz.signed false n)
#print axioms same
#print axioms point
#print axioms slice
end Relation24
end R24
end GoldbachBelowTwo.Hydra051.Independent
