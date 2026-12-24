import SeedR33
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
namespace R33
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
namespace BackR33
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open SeedR33
set_option maxHeartbeats 630000
theorem analytic_id {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ t, f (spectral t) = g (spectral t)) : f = g := by
  have hs : Continuous spectral := by
    unfold spectral
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hm : Set.MapsTo spectral {0}ᶜ {spectral 0}ᶜ := by
    intro t ht he
    change spectral t = spectral 0 at he
    have hi := congrArg Complex.im he
    norm_num [spectral] at hi
    exact ht hi
  have ht := (hs.continuousWithinAt (x:=0)).tendsto_nhdsWithin hm
  refine AnalyticOnNhd.eq_of_frequently_eq (𝕜:=ℂ) (z₀:=spectral 0)
    (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z) ?_
  intro neg
  obtain ⟨t,ne⟩ := (ht.eventually neg).exists
  exact ne (h t)

theorem recover (A : Frame q true) (a : LowerR33.Remainder A.J) : Seed A.J := by
  generalize he : A.J = J
  have h : ∀ (j l : J.ι) (y t : ℝ),
      ExplicitR33.mean J j l y t = PlaneR32.wave0 (ExplicitR33.coeff J) j l t y := by
    subst J
    intro j l y t
    exact congrFun (WavesR33.all_heights A a j l y) t
  intro j l y _ s
  let R : ℂ → ℂ := fun w =>
    delta j l * powY y w * Packet60.D q w +
      (num J j l 0 w - delta j l * Packet60.D q w) * powY y (1-w)
  have hr : Differentiable ℂ R := by
    have hp : Differentiable ℂ (powY y) :=
      (differentiable_id.const_mul _).cexp
    have hn : Differentiable ℂ (fun w => powY y (1-w)) :=
      hp.comp (differentiable_const _ |>.sub differentiable_id)
    exact ((hp.const_mul _).mul (Packet60.entire_D q)).add
      (((entire J j l 0).sub ((Packet60.entire_D q).const_mul _)).mul hn)
  have e : num J j l y = R := by
    refine analytic_id (entire _ _ _ _) hr ?_
    intro t
    have hc : val J j l y (spectral t) =
        delta j l * powY y (spectral t) +
          (val J j l 0 (spectral t) - delta j l) * powY y (1 - spectral t) := by
      rw [axis_val,axis_val,(pow_axis y t).1,(pow_axis y t).2,h j l y t]
      unfold PlaneR32.wave0 PlaneR32.value ExplicitR33.coeff
      ring
    unfold val at hc
    have hd := Regular60.denominator q t
    dsimp only [R]
    field_simp [hd] at hc
    linear_combination hc
  rw [← half,← half]
  unfold val
  rw [e]
  dsimp only [R]
  field_simp [Packet60.D_ne q s.2]

#print axioms analytic_id
#print axioms recover
end BackR33
end R33
end GoldbachBelowTwo.Hydra051.Independent
