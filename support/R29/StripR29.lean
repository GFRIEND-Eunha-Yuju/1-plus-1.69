import StackR29
import Z29U34
import Z29U35
import Z29U36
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
namespace R29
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
namespace StripR29
open R18.ClassicalTrace FanR29 Lemma14
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {f g : ℍ → ℂ}
variable {a b : ℝ}

open GeoR29 PlateR29
attribute [local instance] Packet24.finite_area CollarR26.finite_x
variable (P : Fans J) {H : ℍ → ℂ}

open StackR29
def weight (u : ℝ) : ℂ := (2*(Real.pi:ℂ))*(Real.exp (-2*Real.pi*u):ℂ)
def rowAvg (P : Fans J) (H : ℍ → ℂ) (i : Tile q) (u : ℝ) :=
  ∫ x in GeoR29.left..GeoR29.right,
    row i.val H (D18.xy x ((wid P i:ℝ)*Real.exp (2*Real.pi*u))) / (wid P i:ℂ)
def avg (J : Incident q) (H : ℍ → ℂ) (l : J.ι) (u : ℝ) :=
  ∫ x,H (EdgeR27.point J l x (2*Real.pi*u)) ∂CollarR26.dx

theorem inner (F : ℂ → ℂ) (hF : ContinuousOn F D18.U) :
    ContinuousOn (fun y ↦ ∫ x in GeoR29.left..GeoR29.right, F (D18.xy x y)) (Set.Ici 1) := by
  have hxy : Continuous (fun p : Set.Ici (1:ℝ) × ℝ ↦ D18.xy p.2 p.1.val) := by
    unfold D18.xy
    fun_prop
  have hc := hF.comp_continuous hxy fun p ↦
    (show D18.xy p.2 p.1.val ∈ D18.U by simpa [D18.U,D18.xy] using (zero_lt_one.trans_le p.1.property))
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (y : Set.Ici (1:ℝ)) (x : ℝ) ↦ F (D18.xy x y.val))
    hc GeoR29.left GeoR29.right

theorem delta (hc : Continuous H) (i : Tile q) {M N : ℕ} (hm : M ≤ N) :
    T P H N i - T P H M i =
      ∫ u in (M:ℝ)..N, weight u * rowAvg P H i u := by
  have hh : Continuous (fun w : ℍ => H (i.val • w)) := hc.comp (continuous_const_smul (i.val : GL (Fin 2) ℝ))
  let F := row i.val H
  let G := fun z : ℂ => F z / (z.im:ℂ)^2
  have hf : ContinuousOn F D18.U := by
    apply hh.comp_continuousOn'
    apply UpperHalfPlane.ofComplex.continuousOn.mono
    rw [UpperHalfPlane.ofComplex, OpenPartialHomeomorph.symm_source,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have hg : ContinuousOn G D18.U := Lemma24.continuousOn_density hh
  have hw : (1:ℝ) ≤ wid P i := by exact_mod_cast (show 1 ≤ wid P i from P.pos _)
  have ha := StackR29.hi P M i
  have hab : FanR29.height P (EdgeR27.level M) i ≤ FanR29.height P (EdgeR27.level N) i :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by positivity))) (by positivity)
  rw [one P hc,one P hc]
  unfold volumeTile
  rw [Lemma34.diff G hg _ _ ha hab,Lemma35.flip G hg _ _ ha hab]
  have aux := Lemma36.vertical _ (wid P i) M N (zero_lt_one.trans_le hw) (by positivity)
    (Nat.cast_le.mpr hm) (inner F hf) hw
  unfold G rowAvg weight FanR29.height EdgeR27.level
  simp only [show ∀ x y, (D18.xy x y).im = y by intros; simp [D18.xy],intervalIntegral.integral_div]
  exact aux
#print axioms inner
#print axioms delta
end StripR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
