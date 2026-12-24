import SeriesR28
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
namespace R28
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
namespace Lemma28
open SeriesR28 EKLimit

theorem atom_der {c : Coef} (h : Rapid c) (t : ℝ) (j : ℕ) (m : ℤ) (z : ℂ) (hz : 0 < z.im) :
    HasFDerivAt (atom c t j m)
      (form (atom (cx c) t j m z) (atom (cy c) t (j + 1) m z)) z := by
  by_cases hm : m = 0
  · subst m
    have hzero : atom c t j 0 = fun _ ↦ 0 := by
      funext w
      simp [SeriesR28.atom, h.1]
    rw [hzero]
    refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) z).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [form_apply, SeriesR28.atom, cx, cy, h.1]
  have hn := Int.natAbs_pos.mpr hm
  have hx : 0 < freq m * z.im := by
    unfold SeriesR28.freq
    positivity
  have hk := (EKLimit.kMoment_hasDerivAt t j hx).scomp z.im
    ((hasDerivAt_id' z.im).const_mul (freq m))
  have hp := (((hasDerivAt_id' z.re).const_mul (2 * Real.pi * (m : ℝ))).ofReal_comp.mul_const
    Complex.I).cexp
  rw [mul_one] at hk hp
  have hy := hk.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
  have hr := hp.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
  refine ((hy.mul hr).const_mul (c m)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  change c m * (kMoment t j (freq m * z.im) * (v.re • (Spatial70.phase m z * freqX m)) +
    Spatial70.phase m z * (v.im • (freq m • kMoment t (j + 1) (freq m * z.im)))) = _
  rw [form_apply]
  simp only [SeriesR28.atom, cx, cy, Complex.real_smul]
  ring

#print axioms atom_der

end Lemma28
end R28
end GoldbachBelowTwo.Hydra051.Independent
