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
namespace R32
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
namespace Lemma12
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 R28.FieldR28 R28.PartialR28 R28.PartsR28
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Recover the orbit mean by undoing the exponential factor in the scaled edge value. -/
theorem base_mean {q : ℕ} [NeZero q] (J : Incident q) (F : ℍ → ℂ)
    (r : AtlasR27.Base J.ι) (c : ℂ) (hf : Continuous F)
    (h : (∫ x, EdgeR27.scaled J F ((Fintype.equivFin J.ι).symm r.1) x
      (2 * Real.pi * r.2) - c ∂CollarR26.dx) = 0) :
    (∫ x, F (OrbitR27.point J r x) ∂CollarR26.dx) = (Real.exp (Real.pi * r.2) : ℂ) * c := by
  have hi := (IncomingR27.interval J F hf r).integrable (by norm_num)
  change (∫ x, (Real.exp (-(2 * Real.pi * r.2) / 2) : ℂ) * F (OrbitR27.point J r x) - c
    ∂CollarR26.dx) = 0 at h
  rw [integral_sub (hi.const_mul _) (integrable_const c), R27.Lemma03.mean_const,
    integral_const_mul, sub_eq_zero] at h
  rw [← h, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show Real.pi * r.2 + -(2 * Real.pi * r.2) / 2 = 0 by ring,
    Real.exp_zero, Complex.ofReal_one, one_mul]

#print axioms base_mean

end Lemma12
end R32
end GoldbachBelowTwo.Hydra051.Independent
