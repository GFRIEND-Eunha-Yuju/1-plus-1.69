import Z28U01
import Z28U02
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
namespace InteriorR28
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
variable {H H1 H2 L L1 L2 : ℝ → ℝ} {c B u : ℝ}
def factor (c : ℝ) := (17+2*c) + 4*c*(1+c)
theorem fac_pos (c : ℝ) (hc : 0 ≤ c) : 0 ≤ factor c := by unfold factor;positivity
theorem local_bound (hc : 0 ≤ c) (hB : 0 ≤ B)
    (dh : ∀ y, HasDerivAt H (H1 y) y) (dh1 : ∀ y, HasDerivAt H1 (H2 y) y)
    (dl : ∀ y, HasDerivAt L (L1 y) y) (dl1 : ∀ y, HasDerivAt L1 (L2 y) y)
    (e : ∀ y, 2 * L y - 2 * c * H y ≤ H2 y)
    (k : ∀ y, -(2*c*(1+c)) * H y ≤ L2 y + (1+c) * H2 y)
    (h : ∀ y ∈ Icc (u-2) (u+2), 0 ≤ H y ∧ H y ≤ B) : L u ≤ factor c * B := by
  let K := fun y => L y + (1+c)*H y
  let K1 := fun y => L1 y + (1+c)*H1 y
  let K2 := fun y => L2 y + (1+c)*H2 y
  have get (v : ℝ) (hv : u-2 ≤ v) (hv' : v+1 ≤ u+2) :
      ∃ y ∈ Icc v (v+1), K y ≤ (17+2*c)*B := by
    have hm : ∀ y ∈ Icc v (v+1), 0 ≤ H y ∧ H y ≤ B :=
      fun y hy => h y ⟨hv.trans hy.1,hy.2.trans hv'⟩
    obtain ⟨y,hy,h2⟩ := Lemma01.small_second (fun x _ => dh x) (fun x _ => dh1 x) hm
    have hb := (hm y hy).2
    refine ⟨y,hy,?_⟩
    unfold K
    linarith only [h2,e y,hb,mul_le_mul_of_nonneg_left hb hc]
  obtain ⟨a,ha,ha'⟩ := get (u-2) le_rfl (by linarith)
  obtain ⟨b,hb,hb'⟩ := get (u+1) (by linarith) (by linarith)
  have hd : ∀ y, HasDerivAt K (K1 y) y :=
    fun y => (dl y).add ((dh y).const_mul (1+c))
  have hd1 : ∀ y, HasDerivAt K1 (K2 y) y :=
    fun y => (dl1 y).add ((dh1 y).const_mul (1+c))
  have hmiddle : ∀ y ∈ Icc a b, -(2*c*(1+c)*B) ≤ K2 y := by
    intro y hy
    have hw := (h y ⟨ha.1.trans hy.1,hy.2.trans (by linarith [hb.2])⟩).2
    rw [← neg_mul]
    exact (mul_le_mul_of_nonpos_left hw (neg_nonpos.mpr (by positivity))).trans (k y)
  have hbnd := Lemma02.convex_bound (x:=u) (by linarith [ha.2]) (by linarith [hb.1])
    ha.1 (by linarith [hb.2]) (fun y _ => hd y) (fun y _ => hd1 y)
    hmiddle (by positivity) ha' hb'
  have hp : 0 ≤ (1+c)*H u := mul_nonneg (by positivity) (h u ⟨by linarith,by linarith⟩).1
  unfold K at hbnd
  unfold factor
  linarith only [hbnd,hp]
#print axioms local_bound
end InteriorR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
