import BoundR34
import Z34U10
import Z34U11
import Z34U12
import Z34U15
import Z34U16
import SplitR33
import SourcesR32
import Z30U24
import FinalR30
import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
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
namespace R34
open R33
open R32 R31
open R30
open R29
open R28
open R27
open R26
open R25
open R24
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
namespace MassR34
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open TermsR34 BoundR34
set_option maxHeartbeats 590000

theorem control (J : Incident q) (j l : J.ι) (x : ℝ) (s w : HalfPlane)
    (hw : w.1 = (s.1.re:ℂ)) :
    (∀ n : ℕ, ‖J.E j (ExplicitR33.curve J l n x) s.1 / SeedR33.powY n s.val‖ ≤
      (J.E j (ExplicitR33.curve J l 0 x) w.1).re) ∧
    Tendsto (fun n : ℕ => J.E j (ExplicitR33.curve J l n x) s.1 / SeedR33.powY n s.val)
      atTop (𝓝 (delta j l)) := by
  have hp := Lemma11.positive J j s w hw (ExplicitR33.curve J l 0 x)
  have hh := BoundR34.major J j l x s
  have he := fun n => (BoundR34.total J j l x s n).tsum_eq
  simp_rw [← he,← hp.tsum_eq]
  exact ⟨Lemma10.norm_row_tsum_le _ _ hp.summable hh,
    Lemma10.row_tsum (delta j l) (Quotient.mk (parabolicRel (J.hs j)) (Lemma09.unitG q))
      _ _ hp.summable hh (fun i => by
        by_cases hi : i = Quotient.mk (parabolicRel (J.hs j)) (Lemma09.unitG q) <;>
          simpa only [hi, ↓reduceIte] using TermsR34.tends J j l x s i)⟩

theorem limit (q : ℕ) [NeZero q] (j l : (FixedR33.incident q).ι) (s : HalfPlane) :
    Tendsto (fun n : ℕ => SeedR33.hor (FixedR33.incident q) j l n s /
      SeedR33.powY n s.val) atTop (𝓝 (delta j l)) := by
  obtain ⟨w,hw⟩ := Lemma11.major s
  let J := FixedR33.incident q
  have ht := fun x => control J j l x s w hw
  simp_rw [← Lemma15.hor]
  exact Lemma16.integral_limit_div (fun n x => J.E j (ExplicitR33.curve J l n x) s.1)
    (fun n => SeedR33.powY n s.val) (fun x => (J.E j (ExplicitR33.curve J l 0 x) w.1).re)
    (delta j l) (fun n => Lemma12.continuous q j l s n)
    (Complex.continuous_re.comp (Lemma12.continuous q j l w 0))
    (fun n x => (ht x).1 n) (fun x => (ht x).2)

#print axioms control
#print axioms limit
end MassR34
end R34
end GoldbachBelowTwo.Hydra051.Independent
