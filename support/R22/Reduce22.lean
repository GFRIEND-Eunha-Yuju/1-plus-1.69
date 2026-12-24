import Support22
import Vertical22
import T27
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
namespace Reduce22
open R17.Orbital
variable {q : ℕ} [NeZero q] {n : ℕ} {F H : ℝ → ℂ}

def kl (q : ℕ) [NeZero q] (n : ℕ) (c : Orbital.Mod q true) :=
  kloostermanSum q 1 (TwoCusps.chart q true) 1 (Kuz.signed true n) c.val

theorem comparison (q : ℕ) [NeZero q] (n : ℕ) (g : ℝ → ℂ) :
  (∑' c : Orbital.Mod q true, kl q n c * ((c.val:ℂ)⁻¹ * g (Profile22.line n c.val))) =
   ∑' c : AdmC q, H10.geoWeight q true 1 n c * g (Q06.A q 1 n / (c.val:ℝ)) := by
  refine Eq.trans ?_ ((N06.side q true true 1 n g).trans ?_)
  · rw [N06.normalized_side]
    apply tsum_congr
    intro c
    simp only [kl,Profile22.line,Nat.cast_one,one_mul,div_eq_mul_inv,mul_assoc]
  · change Kuz.geo q true 1 n g = _
    rw [H10.geo_eq_tsum]
    refine tsum_congr fun c => ?_
    change H10.geoWeight q true 1 n c * g (Sampling.node q 1 n c) = _
    rw [Q06.node_eq_div]

theorem vertical_reduce (hn : 0 < n) (hf : FoldPairs.test F) (hh : FoldPairs.test H)
    (slice : ∀ y : ℝ, 0 < y → Good q true (Profile22.profile n F H y) →
      (∫ x in Ico (0:ℝ) 1, Cross22.cross q n F H (Strip22.point x y)) =
        ∑' c : Orbital.Mod q true, kl q n c * ∫ t, Profile22.profile n F H y c.val t) :
    Strip22.rect q n F H = OrbitSum19.read q 1 n (fun u w => F u * H w) := by
  obtain ⟨A,hA⟩ := Support22.common (q:=q) hn hf hh
  let s := (N05.small q true A).toFinset
  let U (c : Orbital.Mod q true) (y : ℝ) := ∫ t : ℝ, Profile22.profile n F H y c.val t
  have off (c : Orbital.Mod q true) (hc : c ∉ s) (y : ℝ) (hy : 0<y) : U c y=0 := by
    have z : ∀ t, Profile22.profile n F H y c.val t = 0 := by
      intro t
      by_contra e
      exact hc ((N05.small q true A).mem_toFinset.mpr ((hA y hy).2 c ⟨t,e⟩))
    simp [U,z]
  have hi (c : Orbital.Mod q true) : IntegrableOn (fun y => U c y / (y:ℂ)^2) (Ioi 0) :=
    Vertical22.integrable hn (N05.val_pos q true c) hf hh
  have t := Piece27.integral_tsum_mul_div_sq_of_finset (kl q n) U s off hi
  refine Eq.trans ?_ (t.trans (Eq.trans ?_
    (comparison q n (Heights19.geometric (fun u w => F u * H w)))))
  · unfold Strip22.rect
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    exact congrArg (fun a : ℂ => a / (y:ℂ)^2) (slice y hy (hA y hy).1)
  · refine tsum_congr fun c => ?_
    exact congrArg (fun z => kl q n c * z) (Vertical22.mass hn (N05.val_pos q true c) hf hh)

#print axioms comparison
#print axioms vertical_reduce
end Reduce22
end R22
end GoldbachBelowTwo.Hydra051.Independent
