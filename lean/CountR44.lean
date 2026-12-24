import RawR44
import CommonR43
import Operator10
import SelectedR42
import PhaseR42
import PairedR41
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
namespace R44
open R43
open R42
open R41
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
namespace CountR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

/-- Weyl's law stated for the Laplace eigenvalue, with multiplicity. -/
def Weyl (A : RawR44.Atlas) : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ c : ℝ, 0 < c ∧
    Tendsto (fun x : ℝ => (Nat.card {i : (A q).ι // (A q).lam i ≤ x} : ℝ) / x)
      atTop (𝓝 c)

theorem change {ι : Type} (e : ι → ℝ) (p : ∀ i, 0 < e i)
    {c : ℝ} (v : Tendsto (fun x : ℝ => (Nat.card {i : ι // e i ≤ x} : ℝ) / x)
      atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => (Nat.card {i : ι // ‖spec (e i)‖ ≤ t} : ℝ) / t^2)
      atTop (𝓝 c) := by
  have hsq : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hx : Tendsto (fun t : ℝ => t^2 + 1/4) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right (by norm_num)) hsq
  have r : Tendsto (fun t : ℝ => (t^2 + 1/4) / t^2) atTop (𝓝 1) := by
    have z := (tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_const_nhds.div_atTop hsq : Tendsto (fun t : ℝ => (1/4:ℝ)/t^2) atTop (𝓝 0))
    rw [add_zero] at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [add_div,div_self (by positivity : t^2 ≠ 0)]
  have z := (v.comp hx).mul r
  rw [mul_one] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have ha : 1 ≤ t^2 + (1:ℝ)/4 := by nlinarith
  have hc : {i : ι // e i ≤ t^2 + 1/4} = {i : ι // ‖spec (e i)‖ ≤ t} := by
    apply congrArg Subtype
    funext i
    apply propext
    simpa only [add_sub_cancel_right,Real.sqrt_sq (by linarith : 0 ≤ t)] using
      (Lemma01.cutoff ha (p i)).symm
  simp only [Function.comp_apply,hc]
  field_simp

theorem count (A : RawR44.Atlas) (s : Weyl A) (k : RawR44.Gap A) : RawR44.Count A := by
  intro q inst
  obtain ⟨c,hc,v⟩ := s q
  exact ⟨c,hc,change (A q).lam (SpaceR44.pos (A q) (k q)) v⟩

/-- An arbitrary positive rescaling of the metric may change the constant. -/
theorem scale {ι : Type} (e : ι → ℝ) {a c : ℝ} (ha : 0 < a)
    (v : Tendsto (fun x : ℝ => (Nat.card {i : ι // a * e i ≤ x} : ℝ) / x)
      atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => (Nat.card {i : ι // e i ≤ x} : ℝ) / x)
      atTop (𝓝 (a*c)) := by
  have g := (v.comp (tendsto_id.atTop_mul_const ha)).const_mul a
  apply g.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have h : {i : ι // a * e i ≤ t * a} = {i : ι // e i ≤ t} := by
    apply congrArg Subtype
    funext i
    exact propext (by rw [mul_comm t, mul_le_mul_iff_right₀ ha])
  simp only [Function.comp_apply,id,h]
  field_simp

#print axioms change
#print axioms count
#print axioms scale
end CountR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
