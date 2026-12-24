import PrincipalR26
import LocalBoundR26
import DecayR26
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
namespace R26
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
namespace IntegratedR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 LocalBoundR26
theorem sum_four {μ : Measure (ℝ × ℝ)} {u v w x y : ℝ × ℝ → ℂ}
    (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ) (hx : Integrable x μ)
    (e : ∀ᵐ p ∂μ, u p + v p + w p + x p = y p) :
    (∫ p, u p ∂μ) + (∫ p, v p ∂μ) + (∫ p, w p ∂μ) + (∫ p, x p ∂μ) = ∫ p, y p ∂μ := by
  have a := integral_add hu hv
  have b := integral_add (hu.add hv) hw
  have c := integral_add ((hu.add hv).add hw) hx
  simp only [Pi.add_apply] at a b c
  rw [← a, ← b, ← c]
  exact integral_congr_ae e

theorem shuffle (a d u x y z f g h : ℂ) :
    d * (a * u) + x * (a * f) + y * (a * g) + z * (a * h) =
      a * (d * u + x * f + y * g + z * h) := by ring

theorem limit (P : Scattering ι) (j k : ι) (hs : Band S) (b : ℝ → ι → ℂ) (hb : SpectrumR25.Sq S b) :
    Tendsto (fun N => ∫ p, tensor (fun t => b t j) (fun t => b t k) (ms P j k N) p ∂sqμ S) atTop
      (𝓝 (delta j k * (2*(Real.pi:ℂ) * ↑(∫ t in S, ‖b t j‖^2)))) := by
  let := PrincipalR26.finite hs.seg
  have hi := fun i => (hb i).integrable (by norm_num)
  have L : Tendsto (fun N => delta j k * ∫ p,
      tensor (fun t => b t j) (fun t => b t k) (FourierR26.dirichletK N) p ∂sqμ S) atTop
      (𝓝 (delta j k * (2*(Real.pi:ℂ) * ↑(∫ t in S, ‖b t j‖^2)))) := by
    by_cases he : j = k
    · subst k
      simpa only [delta, ite_true, one_mul, tensor, sqμ] using PrincipalR26.main hs.seg (hb j)
    · simp [delta, he]
  obtain ⟨hd,hp,hm⟩ := three P j k hs _ _ (hi j) (hi k)
  have hl := ((L.add (DecayR26.decay hs.seg.1 (-1) 1 (by norm_num) hd)).add
    (DecayR26.decay hs.seg.1 1 1 (by norm_num) hp)).add
    (DecayR26.decay hs.seg.1 (-1) (-1) (by norm_num) hm)
  simp only [add_zero] at hl
  refine hl.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  have h0 := (FubiniR26.pair_main N (hi j) (hi k)).1.const_mul (delta j k)
  have h1 := DecayR26.oscillate hd N (-1) 1
  have h2 := DecayR26.oscillate hp N 1 1
  have h3 := DecayR26.oscillate hm N (-1) (-1)
  rw [← integral_const_mul]
  refine sum_four h0 h1 h2 h3 ?_
  filter_upwards [Lemma04.off_diag S] with p he
  simp only [tensor]
  rw [ScatterR26.expand P j k N p he]
  exact shuffle _ _ _ _ _ _ _ _ _

#print axioms limit
end IntegratedR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
