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
namespace Lemma08
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 R28.FieldR28 R28.PartialR28 R28.PartsR28
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- At equal frequencies the mixed terms cancel for every complex matrix. -/
theorem diag_flux {ι : Type} [Fintype ι] (p : ι → ι → ℂ) (j k : ι) (n : ℕ) (t : ℝ) :
    let b := fun i l => delta i l * FourierR26.osc n t + p i l * FourierR26.osc (-(n:ℝ)) t
    let d := fun i l => ((t:ℂ) * Complex.I) *
      (delta i l * FourierR26.osc n t - p i l * FourierR26.osc (-(n:ℝ)) t)
    (∑ l, (b j l * conj (d k l) - d j l * conj (b k l))) =
      (2 * (t:ℂ) * Complex.I) * ((∑ l, p j l * conj (p k l)) - delta j k) := by
  have cd (a b : ι) : conj (delta a b) = delta a b := by simp [delta, apply_ite]
  have hd : (∑ l, delta j l * delta k l) = delta j k := by
    simp [delta]
  have cancelOsc (a b : ℂ) (x : ℝ) :
      (a * FourierR26.osc x t) * (b * conj (FourierR26.osc x t)) = a * b := by
    rw [mul_mul_mul_comm, ← FourierR26.osc_sub, sub_self]
    simp [FourierR26.osc]
  dsimp only
  simp only [map_mul, map_sub, map_add, Complex.conj_ofReal, Complex.conj_I, cd,
    FluxR26.scalar, sub_self, zero_mul, add_zero, cancelOsc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd]
  ring

#print axioms diag_flux

end Lemma08
end R32
end GoldbachBelowTwo.Hydra051.Independent
