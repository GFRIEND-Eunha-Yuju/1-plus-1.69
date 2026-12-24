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
namespace Lemma01
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- For positive stiffness, zero initial data force the oscillator to vanish. -/
theorem energy_zero (f g : ℝ → ℂ) (k : ℝ) (hk : 0 < k)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (-(k : ℂ) * f x) x)
    (h0 : f 0 = 0) (h1 : g 0 = 0) (x : ℝ) : f x = 0 := by
  have hE : ‖g x‖ ^ 2 + k * ‖f x‖ ^ 2 = 0 := by
    simpa [h0, h1] using R32.Lemma03.energy_const f g k hf hg x 0
  by_contra hfx
  have hpos : 0 < ‖g x‖ ^ 2 + k * ‖f x‖ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hk (pow_pos (norm_pos_iff.mpr hfx) 2))
  exact hpos.ne' hE

#print axioms energy_zero

/-- Two oscillators with the same positive stiffness and initial data agree. -/
theorem uniq (f g F G : ℝ → ℂ) (k : ℝ) (hk : 0 < k)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (-(k : ℂ) * f x) x)
    (hF : ∀ x, HasDerivAt F (G x) x) (hG : ∀ x, HasDerivAt G (-(k : ℂ) * F x) x)
    (h0 : f 0 = F 0) (h1 : g 0 = G 0) (x : ℝ) : f x = F x := by
  apply sub_eq_zero.mp
  refine energy_zero (f - F) (g - G) k hk (fun t ↦ (hf t).sub (hF t)) ?_
    (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1) x
  intro t
  rw [Pi.sub_apply, mul_sub]
  exact (hg t).sub (hG t)

#print axioms uniq

end Lemma01
end R34
end GoldbachBelowTwo.Hydra051.Independent
