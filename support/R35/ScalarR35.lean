import Z35U01
import Z35U02
import Z35U03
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
namespace ScalarR35
set_option maxHeartbeats 550000
variable {f g w v : ℝ → ℝ} {A m T : ℝ}

theorem bounded (nf : ∀ x, 0 ≤ f x) (h : ∀ x, HasDerivAt f (g x) x)
    (bd : ∀ x, T ≤ x → f x ≤ A * Real.exp (m*x))
    (d : ∀ x, T ≤ x → ∃ r, HasDerivAt g r x ∧ 4 * (Real.exp (m+1)+1) * f x ≤ r) :
    ∀ x, T ≤ x → f x ≤ f T := by
  have hg : MonotoneOn g (Ici T) := by
    refine Lemma02.mono h fun x hx => ?_
    obtain ⟨r,hr,hle⟩ := d x hx
    exact ⟨r,hr,le_trans (mul_nonneg (by positivity) (nf x)) hle⟩
  intro x hx
  by_contra! hh
  have hp : 0 < g x := lt_of_not_ge fun hn => hh.not_ge (Lemma02.left h hg le_rfl hx hn)
  apply Lemma03.no_growth (lt_of_le_of_lt (nf T) hh) (fun y hy => bd y (hx.trans hy))
  intro y hy
  have hty := hx.trans hy
  have hgy := hp.le.trans (hg hx hty hy)
  have hj := Lemma01.quadratic (a:=y) (b:=y+1) (c:=4*(Real.exp (m+1)+1)*f y)
      (by linarith) h (by
        intro z hz
        obtain ⟨r,hr,hle⟩ := d z (hty.trans hz.1)
        exact ⟨r,hr,le_trans (mul_le_mul_of_nonneg_left (Lemma02.right h hg hty hz.1 hgy)
          (by positivity)) hle⟩)
  rw [show y+1-y = 1 by ring, one_pow, mul_one] at hj
  linarith only [hj,nf ((y+(y+1))/2)]

theorem interval (nf : ∀ x, 0 ≤ f x) (h : ∀ x, HasDerivAt f (g x) x)
    (bd : ∀ x, T ≤ x → f x ≤ A)
    (d : ∀ x, T ≤ x → ∃ r, HasDerivAt g r x ∧ Real.exp (2*x) * w x ≤ r)
    {u a b : ℝ} (hta : T ≤ a) (hab : b-a=1) (hua : u ≤ 2*a)
    (hw : 0 ≤ w u) (hw' : ∀ x ∈ Icc a b, w u ≤ w x) :
    Real.exp u * w u ≤ 8*A := by
  have hj := Lemma01.quadratic (a:=a) (b:=b) (c:=Real.exp u*w u) (by linarith) h (by
    intro z hz
    obtain ⟨r,hr,hle⟩ := d z (hta.trans hz.1)
    exact ⟨r,hr,le_trans (mul_le_mul (Real.exp_le_exp.mpr (by linarith [hz.1]))
      (hw' z hz) hw (Real.exp_pos _).le) hle⟩)
  rw [hab, one_pow, mul_one] at hj
  linarith only [hj,nf ((a+b)/2),bd a hta,bd b (by linarith)]

theorem force (nf : ∀ x, 0 ≤ f x) (nw : ∀ x, 0 ≤ w x)
    (h : ∀ x, HasDerivAt f (g x) x) (hw : ∀ x, HasDerivAt w (v x) x)
    (bd : ∀ x, T ≤ x → f x ≤ A)
    (d : ∀ x, T ≤ x → ∃ r, HasDerivAt g r x ∧ Real.exp (2*x) * w x ≤ r)
    (dv : ∀ x, T ≤ x → ∃ r, HasDerivAt v r x ∧ 0 ≤ r)
    {u : ℝ} (hu : T+2 ≤ u) (ht : 0 ≤ T) : Real.exp u * w u ≤ 8*A := by
  have hv := Lemma02.mono hw dv
  rcases le_total 0 (v u) with hp|hn
  · exact interval nf h bd d (a:=u) (b:=u+1) (by linarith) (by ring) (by linarith)
      (nw u) fun x hx => Lemma02.right hw hv (by linarith) hx.1 hp
  · exact interval nf h bd d (a:=u-1) (b:=u) (by linarith) (by ring) (by linarith)
      (nw u) fun x hx => Lemma02.left hw hv (by linarith [hx.1]) hx.2 hn

#print axioms bounded
#print axioms force
end ScalarR35
end R35
end GoldbachBelowTwo.Hydra051.Independent
