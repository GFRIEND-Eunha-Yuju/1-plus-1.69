import WeakR28
import RibbonR28
import Z28U50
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
namespace TestR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true}
open EdgeR27 WeakR28 RibbonR28

variable (J : Incident q) (a : AtlasR27.Atlas q J.ι)
/-- The gluing needed for this route. No spectral data enter the two limits. -/
def Cut (N : ℕ) := ∃ χ : ℕ → ℂ → ℂ, (∀ n, Nice (χ n)) ∧
  (∀ h : ℍ → ℂ, Continuous h → Space23.invariant q h →
    Tendsto (fun n => ∫ w : ℍ, h w * χ n w) atTop
      (𝓝 (∫ z in AtlasR27.D a N, h z ∂areaAt q))) ∧
  (∀ f g : ℍ → ℂ, Space23.invariant q f → Space23.invariant q g →
    ContDiffOn ℝ ∞ (up f) D18.U → ContDiffOn ℝ ∞ (up g) D18.U →
    Tendsto (fun n => WeakR28.flux (χ n) f g - ((n:ℂ)+1) *
      ∫ u in level N..(level N + 1/((n:ℝ)+1)), RibbonR28.shell J f g u) atTop (𝓝 0))

theorem reg {f : ℍ → ℂ} {s : ℝ} (hf : SmoothEigen s (up f)) : Continuous f := by
  have h := hf.sm.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    (fun z => z.im_pos)
  simpa only [WeakR28.up,Function.comp_def,UpperHalfPlane.ofComplex_apply] using h

theorem apply_cut {N : ℕ} (h : Cut J a N) {s t : ℝ} {f g : ℍ → ℂ}
    (fi : Space23.invariant q f) (gi : Space23.invariant q g)
    (hf : SmoothEigen s (up f)) (hg : SmoothEigen t (up g)) :
    ((s:ℂ)-(t:ℂ)) * DecomposeR27.gram a N f g = EdgeR27.wr J f g N := by
  obtain ⟨χ,hχ,hv,hd⟩ := h
  have c : Continuous (fun w => f w * conj (g w)) := (reg hf).mul (reg hg).star
  have hi : Space23.invariant q (fun w => f w * conj (g w)) := by
    intro γ e w
    simp only [fi γ e,gi γ e]
  have v := (hv _ c hi).const_mul ((s:ℂ)-(t:ℂ))
  have p := Lemma50.thin _ (RibbonR28.cont J hf hg) (level N)
  have ql := (hd _ _ fi gi hf.sm hg.sm).add p
  rw [zero_add, RibbonR28.at_level J hf hg] at ql
  apply tendsto_nhds_unique v
  apply ql.congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [sub_add_cancel,WeakR28.compact _ (hχ n) _ _ hf hg]

def Glue := ∀ᶠ N in atTop, Cut J a N
theorem green (h : Glue J a) {s t : ℝ} {f g : ℍ → ℂ}
    (fi : Space23.invariant q f) (gi : Space23.invariant q g)
    (hf : SmoothEigen s (up f)) (hg : SmoothEigen t (up g)) :
    EdgeR27.Green J a f g ((s:ℂ)-(t:ℂ)) := by
  filter_upwards [h] with N hn
  exact apply_cut J a hn fi gi hf hg

#print axioms apply_cut
#print axioms green
end TestR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
