import Z27U11
import Z27U10
import Z27U12
import Z27U09
import Z27U08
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
namespace R27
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
namespace UniformR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open R26.LocalBoundR26
theorem add4 (a b c d : ℂ) :
    ‖a+b+c+d‖ ≤ ‖a‖ + (‖b‖ + ‖c‖ + ‖d‖) := by
  refine (norm_add_le _ _).trans ?_
  have h := norm_add_le (a+b) c
  have j := norm_add_le a b
  linarith

theorem kernel (P : Scattering ι) (j : ι) (hs : Band S) (N : ℕ) :
    ∃ B : ℝ, ∀ᵐ p ∂sqμ S, ‖ms P j j N p‖ ≤ B := by
  obtain ⟨B,hb⟩ := Lemma11.K3 P j j hs
  refine ⟨4 * Real.pi * (N:ℝ) + B, ?_⟩
  unfold sqμ at *
  filter_upwards [hb,R26.Lemma04.off_diag S] with p h he
  rw [ScatterR26.expand P j j N p he]
  refine (add4 _ _ _ _).trans ?_
  simp only [norm_mul,delta,ite_true,norm_one,one_mul,FourierR26.unit]
  exact add_le_add (Lemma10.K_bound N p) h

theorem bounded (q : ℕ) (F : ℝ → ℍ → ℂ) (h : ∀ᵐ t ∂volume.restrict S, MemLp (F t) 2 (areaAt q))
    (B : ℝ) (hB : ∀ᵐ p ∂sqμ S, ‖∫ z, F p.1 z * conj (F p.2 z) ∂areaAt q‖ ≤ B) :
    ∀ᵐ t ∂volume.restrict S, (∫ z, ‖F t z‖^2 ∂areaAt q) ≤ B := by
  letI := Lemma09.separable q
  let u := fun t => if h : MemLp (F t) 2 (areaAt q) then h.toLp (F t) else 0
  have hi : ∀ᵐ x ∂volume.restrict S, ∀ᵐ y ∂volume.restrict S, ‖inner ℂ (u y) (u x)‖ ≤ B := by
    filter_upwards [h,Measure.ae_ae_of_ae_prod hB] with x hx hg
    filter_upwards [h,hg] with y hy he
    simp only [u,dif_pos hx,dif_pos hy]
    rw [Lemma12.l2_pair _ _ _ hx hy]
    exact he
  have hd := Lemma08.diagonal _ u (fun x y => ‖inner ℂ y x‖)
    (continuous_snd.inner continuous_fst).norm B hi
  filter_upwards [h,hd] with x hx he
  simp only [u,dif_pos hx,Lemma12.l2_self] at he
  exact he
#print axioms add4
#print axioms kernel
#print axioms bounded
end UniformR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
