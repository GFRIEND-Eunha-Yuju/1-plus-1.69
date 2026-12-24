import StripR39
import Z39U17
import Z39U10
import Z39U11
import Z39U09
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
namespace R39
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
namespace Lemma26
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 RepR39
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x

/-- Localize before removing the weight, so each test may have its own null set. -/
theorem unweight {q n : ℕ} [NeZero q] {X Y : ℍ → ℂ} (hn : 0 < n)
    (h : ∀ H, FoldPairs.test H →
      StripR39.weight q true n X H =ᵐ[volume.restrict (Ioi (0 : ℝ))]
        StripR39.weight q true n Y H) :
    Reading23.hor q true n X =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      Reading23.hor q true n Y := by
  apply Lemma17.local_ae (fun x => Reading23.hor q true n X x = Reading23.hor q true n Y x)
  intro y hy
  obtain ⟨g, hg, hc, hs, hone⟩ := Lemma11.bump y hy
  have hU : {x | g x = 1} ∩ Ioi (0 : ℝ) ∈ 𝓝 y :=
    inter_mem hone (Ioi_mem_nhds hy)
  obtain ⟨U, hsub, hopen, hyU⟩ := mem_nhds_iff.mp hU
  refine ⟨U, hopen, hyU, ?_⟩
  have htest := h _ (Lemma10.rescale hn g hg hc hs)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub.trans inter_subset_right)
    htest.eventually, ae_restrict_mem hopen.measurableSet] with x hw hx
  have hx1 : g x = 1 := (hsub hx).1
  have hxpos : 0 < x := (hsub hx).2
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
  have hsqrt : (Real.sqrt x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hxpos).ne'
  rw [StripR39.weight, StripR39.weight, Lemma10.radial hn g x, hx1, Complex.ofReal_one,
    mul_one, div_eq_mul_inv, div_eq_mul_inv] at hw
  exact mul_right_cancel₀ hsqrt (mul_right_cancel₀ (inv_ne_zero (pow_ne_zero 2 hx0)) hw)

#print axioms unweight

/-- Multiplying back by the same weight works for any function H. -/
theorem reweight {q n : ℕ} [NeZero q] {X Y : ℍ → ℂ}
    (h : Reading23.hor q true n X =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      Reading23.hor q true n Y) :
    ∀ H, StripR39.weight q true n X H =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      StripR39.weight q true n Y H := by
  intro H
  exact (h.mul (Filter.EventuallyEq.refl _ (fun y : ℝ => conj (Period21.shape H n true y)))).div
    (Filter.EventuallyEq.refl _ (fun y : ℝ => (y : ℂ) ^ 2))

#print axioms reweight

end Lemma26
end R39
end GoldbachBelowTwo.Hydra051.Independent
