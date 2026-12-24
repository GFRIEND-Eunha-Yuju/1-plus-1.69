import Z28U36
import Z28U37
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
namespace CoordR28
open SeriesR28
def R (y : ℝ) := (Real.sqrt y : ℂ)
theorem project (G GX GY GXX GYY P Q : ℂ → ℂ)
    (h : ∀ z : ℂ, 0 < z.im → HasFDerivAt G (form (GX z) (GY z)) z)
    (hx : ∀ z : ℂ, 0 < z.im → HasFDerivAt GX (form (GXX z) (P z)) z)
    (hy : ∀ z : ℂ, 0 < z.im → HasFDerivAt GY (form (Q z) (GYY z)) z)
    (x y : ℝ) (hp : 0 < y) :
    D18.coord (fun z : ℂ => R z.im * G z) x y =
      -(y:ℂ)^2 * (R y * GXX (D18.xy x y) +
        (deriv (deriv R) y * G (D18.xy x y) + 2 * deriv R y * GY (D18.xy x y) +
          R y * GYY (D18.xy x y))) := by
  have im (a b : ℝ) : (D18.xy a b).im = b := by simp [D18.xy]
  have d1 : deriv (fun u => G (D18.xy u y)) = fun u => GX (D18.xy u y) := by
    funext u
    exact (Lemma36.hx (h (D18.xy u y) (by rw [im];exact hp))).deriv
  have d2 : deriv (fun u => GX (D18.xy u y)) x = GXX (D18.xy x y) :=
    (Lemma36.hx (hx (D18.xy x y) (by rw [im];exact hp))).deriv
  let f (u : ℝ) := G (D18.xy x u)
  have df (u : ℝ) (hu : 0 < u) : HasDerivAt f (GY (D18.xy x u)) u :=
    Lemma36.hy (h (D18.xy x u) (by rw [im];exact hu))
  have ev : deriv f =ᶠ[𝓝 y] fun u => GY (D18.xy x u) := by
    filter_upwards [lt_mem_nhds hp] with u hu
    exact (df u hu).deriv
  have ddf : HasDerivAt (deriv f) (GYY (D18.xy x y)) y :=
    (Lemma36.hy (hy (D18.xy x y) (by rw [im];exact hp))).congr_of_eventuallyEq ev
  have eq := Lemma37.vprod R f y Lemma37.sqrt_hr (Lemma37.sqrt_hr2 y hp)
    (fun u hu => (df u hu).differentiableAt) ddf.differentiableAt hp
  rw [(df y hp).deriv,ddf.deriv] at eq
  unfold D18.coord
  simp only [im]
  rw [deriv_const_mul_field',d1,deriv_const_mul_field,d2]
  exact congrArg (fun e => -(y:ℂ)^2 * (R y * GXX (D18.xy x y) + e)) eq
#print axioms project
end CoordR28
end R28
end GoldbachBelowTwo.Hydra051.Independent
