import LimitR34
import Z34U09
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
namespace R34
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
namespace TermsR34
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open Review189 Review208 LimitR34
set_option maxHeartbeats 600000
def vals (J : Incident q) (j l : J.ι) (x : ℝ) (s : HalfPlane) (n : ℕ)
    (i : Cosets (J.hs j)) := cosetTerm (J.hs j) (J.σ l • z x n) s i / SeedR33.powY n s.val

theorem diag (J : Incident q) (j l : J.ι) (x : ℝ) (s : HalfPlane) (γ : GammaAt q)
    (hc : ent ((J.σ j)⁻¹ * γ.1 * J.σ l) 1 0 = 0) (n : ℕ) :
    vals J j l x s n (Quotient.mk _ γ) = 1 := by
  unfold vals
  rw [Lemma09.cosetTerm_of_zero J j l γ hc, Lemma07.scale s _ _ (z x n).im_pos]
  have hi : (z x (n:ℝ)).im = VolumeR27.height n := by simp [z, hpt, UpperHalfPlane.im]
  rw [hi,div_self (VolumeR27.pos _).ne',Complex.ofReal_one,Complex.one_cpow]

theorem sigma (J : Incident q) (j l : J.ι) (x : ℝ) (s : HalfPlane) (γ : GammaAt q) (n : ℕ) :
    vals J j l x s n (Quotient.mk _ γ) = LimitR34.ratio ((J.σ j)⁻¹ * γ.1 * J.σ l) x s n := by
  unfold LimitR34.ratio
  rw [mul_smul]
  rfl

theorem tends (J : Incident q) (j l : J.ι) (x : ℝ) (s : HalfPlane)
    (i : Cosets (J.hs j)) :
    Tendsto (fun n => vals J j l x s n i) atTop
      (𝓝 (if i = Quotient.mk _ (Lemma09.unitG q) then delta j l else 0)) := by
  refine Quotient.inductionOn i ?_
  intro γ
  by_cases hc : ent ((J.σ j)⁻¹ * γ.1 * J.σ l) 1 0 = 0
  · obtain ⟨h1,h2⟩ := (Lemma09.diagonal J j l γ).mp hc
    simp only [diag J j l x s γ hc,ite_eq_left h2,ScatterR26.delta,ite_eq_left h1]
    exact tendsto_const_nhds
  · have hn := mt (Lemma09.diagonal J j l γ).mpr hc
    have hv : (if (Quotient.mk _ γ : Cosets (J.hs j)) = Quotient.mk _ (Lemma09.unitG q)
        then delta j l else 0) = 0 := by
      unfold ScatterR26.delta
      split_ifs <;> tauto
    rw [hv]
    simp only [sigma]
    exact vanishes _ x s hc

#print axioms diag
#print axioms sigma
#print axioms tends
end TermsR34
end R34
end GoldbachBelowTwo.Hydra051.Independent
