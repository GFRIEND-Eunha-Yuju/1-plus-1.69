import GroundR34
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
namespace R35
open R34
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
namespace Lemma13
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Uniform bounds for the lifted oscillations give a single bound on the cylinder. -/
theorem small {q : ℕ} [NeZero q] (J : Incident q)
    (bd : ∀ j, ∀ᵐ t : ℝ, 0 < t → ∀ l,
      let F := WaveR28.lift J (RealizationR27.E J j t) l
      ∃ C : ℝ, ∀ u, 0 ≤ u → ∀ x ∈ Icc (0 : ℝ) 1,
        Real.exp (u / 2) * ‖F u x - ∫ y, F u y ∂CollarR26.dx‖ ≤ C) :
    OscR33.Small J := by
  intro j
  filter_upwards [bd j] with t hb ht
  choose C hC using hb ht
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨B, ?_⟩
  filter_upwards [OscR33.pos J] with r hr
  rcases r with ⟨i, y⟩
  change 0 < y at hr
  obtain ⟨l, rfl⟩ := (Fintype.equivFin J.ι).surjective i
  have hx : ∀ᵐ x ∂CollarR26.dx, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hx] with x hcx
  let E := RealizationR27.E J j t
  change ‖E (ExplicitR33.curve J l y x) - ∫ z, E (ExplicitR33.curve J l y z) ∂CollarR26.dx‖ ≤ B
  have hpoint : E (ExplicitR33.curve J l y x) =
      (Real.exp (Real.pi * y) : ℂ) * WaveR28.lift J E l (2 * Real.pi * y) x := by
    simp only [ExplicitR33.curve, OrbitR27.point, Equiv.symm_apply_apply, WaveR28.lift,
      EdgeR27.scaled, EdgeR27.point, VolumeR27.height]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show Real.pi * y + -(2 * Real.pi * y) / 2 = 0 by ring,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [R34.Lemma03.wave J E l y, hpoint, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    show Real.pi * y = 2 * Real.pi * y / 2 by ring]
  exact (hC l (2 * Real.pi * y) (by positivity) x ⟨hcx.1.le, hcx.2⟩).trans
    (hB (Set.mem_range_self l))

#print axioms small

end Lemma13
end R35
end GoldbachBelowTwo.Hydra051.Independent
