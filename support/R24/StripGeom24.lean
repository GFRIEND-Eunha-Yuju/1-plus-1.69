import Relation24
import Vertical24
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
namespace StripGeom24
open AnglePlus24 Relation24 R17.Orbital
variable {q n : ℕ} [NeZero q] {g : ℝ → ℂ}

theorem comparison (q : ℕ) [NeZero q] (n : ℕ) (g : ℝ → ℂ) :
    (∑' c : Orbital.Mod q true, kl q n c * ((c.val:ℂ)⁻¹ * g (Profile22.line n c.val))) =
      Kuz.geo q false 1 n g := by
  refine Eq.trans ?_ (N06.side q true false 1 n g)
  rw [N06.normalized_side]
  apply tsum_congr
  intro c
  simp only [kl,Profile22.line,Nat.cast_one,one_mul,div_eq_mul_inv,mul_assoc]

theorem actual (q : ℕ) [NeZero q] (hn : 0 < n) (hg : FoldPairs.test g) :
    AnglePlus24.strip q n g = Kuz.geo q false 1 n g := by
  let s := (Unit15.support q n hg).toFinset
  let U (c : Orbital.Mod q true) (y : ℝ) := ∫ t : ℝ, AnglePlus24.profile n g y c.val t
  have off (c : Orbital.Mod q true) (hc : c ∉ s) (y : ℝ) (_ : 0<y) : U c y=0 := by
    have z : g (Profile22.line n c.val) = 0 := by
      by_contra e
      exact hc ((Unit15.support q n hg).mem_toFinset.mpr e)
    simp only [U,Support24.vanish n y _ z,integral_zero]
  have hi (c : Orbital.Mod q true) : IntegrableOn (fun y => U c y / (y:ℂ)^2) (Ioi 0) :=
    Vertical24.integrable hn (N05.val_pos q true c) g
  have t := Piece27.integral_tsum_mul_div_sq_of_finset (kl q n) U s off hi
  refine Eq.trans ?_ (t.trans (Eq.trans ?_ (comparison q n g)))
  · unfold AnglePlus24.strip
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    exact congrArg (fun a : ℂ => a / (y:ℂ)^2) (slice q hn hg hy)
  · refine tsum_congr fun c => ?_
    exact congrArg (fun z => kl q n c * z) (Vertical24.mass hn (N05.val_pos q true c) g)

open R18.ClassicalTrace
def Same : Prop :=
  ∀ (q : ℕ) [NeZero q] (n : ℕ), 0 < n → ∀ g, FoldPairs.test g →
    ∃ A : Frame q true, Tendsto (spect A false 1 n g) atTop (𝓝 (AnglePlus24.strip q n g))

theorem row_iff : Same ↔ Frames21.Row false := by
  unfold Same Frames21.Row
  refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun n =>
    forall_congr' fun hn => forall_congr' fun g => forall_congr' fun hg => ?_
  rw [actual q hn hg]
#print axioms comparison
#print axioms actual
#print axioms row_iff
end StripGeom24
end R24
end GoldbachBelowTwo.Hydra051.Independent
