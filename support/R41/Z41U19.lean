import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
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
namespace R41
open R40
open R39
open R38
open R37
open R36
open R35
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
namespace Lemma19
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

theorem dense {q : ℕ} [NeZero q] {G : ℍ → ℂ} {o : Bool}
    (h : KernelR40.Silent q o G)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ U : ℍ → ℂ, CuspR25.Smooth q U ∧
      eLpNorm (U - G) 2 (areaAt q) < ENNReal.ofReal ε) :
    G =ᵐ[areaAt q] (0 : ℍ → ℂ) := by
  have hg := h.auto.two
  refine hg.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp ?_)
  by_contra hne
  obtain ⟨U, hu, hlt⟩ := happ _ (norm_pos_iff.mpr hne)
  have hort := h.cusp U hu
  rw [← CuspOrtR25.pair_L2 hu.mem hg] at hort
  have hd : ‖hg.toLp G - hu.mem.toLp U‖ < ‖hg.toLp G‖ := by
    rw [norm_sub_rev, ← MemLp.toLp_sub, Lp.norm_toLp]
    have he := (ENNReal.toReal_lt_toReal (hu.mem.sub hg).eLpNorm_ne_top
      ENNReal.ofReal_ne_top).mpr hlt
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at he
  have hs := pow_lt_pow_left₀ hd (norm_nonneg _) (show (2 : ℕ) ≠ 0 by decide)
  rw [@norm_sub_sq ℂ, hort, map_zero, mul_zero, sub_zero] at hs
  exact (not_lt_of_ge (le_add_of_nonneg_right (sq_nonneg _))) hs

#print axioms dense
end Lemma19
end R41
end GoldbachBelowTwo.Hydra051.Independent
