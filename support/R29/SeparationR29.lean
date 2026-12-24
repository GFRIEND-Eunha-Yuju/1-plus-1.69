import FanR29
import Z29U14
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
namespace SeparationR29
open R18.ClassicalTrace FanR29 Lemma14
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {f g : ℍ → ℂ}
variable {a b : ℝ}

variable (P : Fans J)
theorem unpack (hf : Space23.invariant q f) (l : J.ι) (k : Fin (P.n l)) (x u : ℝ) :
    row (P.e ⟨l,k⟩).val f (D18.xy x (P.n l*Real.exp u)) =
      RibbonR28.line J f l (FanR29.coord (P.n l) (P.c l) k x) u := by
  obtain ⟨γ,hγ,he⟩ := P.orbit l k x u
  change f ((P.e ⟨l,k⟩).val • UpperHalfPlane.ofComplex
    ((high (P.n l) (P.pos l) x u:ℍ):ℂ)) = _
  rw [UpperHalfPlane.ofComplex_apply,he,hf _ hγ]
  rfl

theorem across (hf : Space23.invariant q f) (l : J.ι) (k j : Fin (P.n l))
    (h : ∀ x, FanR29.coord (P.n l) (P.c l) k (x+1) = FanR29.coord (P.n l) (P.c l) j x ∨
      FanR29.coord (P.n l) (P.c l) k (x+1) = FanR29.coord (P.n l) (P.c l) j x + 1) :
    ∀ z : ℂ, 0 < z.im → row (P.e ⟨l,j⟩).val f z = row (P.e ⟨l,k⟩).val f (z+1) := by
  intro z hz
  let u := Real.log (z.im / (P.n l:ℝ))
  have hn : (0:ℝ)<P.n l := by exact_mod_cast P.pos l
  have hy : (P.n l:ℝ)*Real.exp u = z.im := by
    rw [show Real.exp u = _ from Real.exp_log (div_pos hz hn),mul_div_cancel₀ _ hn.ne']
  have hxy : D18.xy z.re (P.n l * Real.exp u) = z := by
    rw [hy]
    exact Complex.re_add_im z
  have hxy1 : D18.xy (z.re+1) (P.n l * Real.exp u) = z+1 := by
    refine Eq.trans ?_ (congrArg (fun v : ℂ => v+1) hxy)
    simp only [D18.xy, Complex.ofReal_add, Complex.ofReal_one]
    ring
  refine (congrArg (row (P.e ⟨l,j⟩).val f) hxy.symm).trans ?_
  rw [unpack P hf, ← hxy1, unpack P hf]
  rcases h z.re with e | e
  · rw [e]
  · rw [e]
    have h0 := Lemma23.scaled_periodic J hf l u (FanR29.coord (P.n l) (P.c l) j z.re)
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-u/2)).ne') h0).symm
#print axioms unpack
#print axioms across
end SeparationR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
