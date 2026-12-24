import Journal16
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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Pairing
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz
open scoped Matrix
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]

theorem preserve {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (p : Aᴴ * A = 1)
    (x y : ι → ℂ) :
    star (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,p,Matrix.one_mulVec]

def leftK (J : Incident q) (t : ℝ) (h : ℕ) (j : J.ι) : ℂ :=
  Spatial.priceCoeff (J.X t j) h
def rightK (J : Incident q) (w b : Bool) (t : ℝ) (n : ℕ) (j : J.ι) : ℂ :=
  Spatial.priceCoeff ((if w then J.Y else J.X) t j) (Kuz.signed b n)

theorem scales (J : Incident q) (w b : Bool) (t : ℝ) (h n : ℕ) :
    leftK J t h = (2:ℂ) • H12.X J t h ∧
    rightK J w b t n = (2:ℂ) • (if w then H12.Y J b t n else K14.YI J b t n) := by
  constructor
  · funext i
    simp only [leftK,Spatial.priceCoeff,Int.natAbs_natCast,H12.X,Pi.smul_apply,smul_eq_mul]
    ring
  · funext i
    cases w <;> simp only [rightK, Spatial.priceCoeff,H17.abs_signed, H12.Y,K14.YI,
      Bool.false_eq_true, ↓reduceIte,Pi.smul_apply,smul_eq_mul] <;> ring

def pairW (J : Incident q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ) (t : ℝ) :=
  (star (H12.X J t h) ⬝ᵥ (if w then H12.Y J b t n else K14.YI J b t n)) *
    (kernel151 b f t / (Real.cosh (Real.pi * t) : ℂ))

theorem unscaled (J : Incident q) (w b : Bool) (h n : ℕ) {f : ℝ → ℂ}
    (hf : FoldPairs.test f) :
    TwoCusps.integral J w b h n f =
    (1/(4*Real.pi):ℂ) * ∫ t : ℝ, pairW J w b h n f t := by
  cases w
  · exact (K15.integral_eq Proven.topa J b hf h n).2
  · rw [TwoCusps.integral,Kuz.normalized]
    exact H12.continuous_eq J b h n (kernel151 b f) (H12.term_integrable J b Proven.topa hf h n)

def pairK (J : Incident q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ)
    (U : ℝ → Matrix J.ι J.ι ℂ) (t : ℝ) : ℂ :=
  (star ((U t) *ᵥ leftK J t h) ⬝ᵥ ((U t) *ᵥ rightK J w b t n)) *
    (Kuz.transform b f t / (Real.cosh (Real.pi * t) : ℂ))

theorem four (J : Incident q) (w b : Bool) (h n : ℕ) (f : ℝ → ℂ)
    (U : ℝ → Matrix J.ι J.ι ℂ) (t : ℝ) (u : (U t)ᴴ * U t = 1) :
    pairK J w b h n f U t = 4 * pairW J w b h n f t := by
  obtain ⟨x,y⟩ := scales J w b t h n
  rw [pairK, preserve _ u,x,y,Kuz.normalized,pairW,star_smul,star_ofNat,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem normalized (J : Incident q) (w b : Bool) (h n : ℕ) {f : ℝ → ℂ}
    (hf : FoldPairs.test f) (U : ℝ → Matrix J.ι J.ι ℂ)
    (u : ∀ᵐ t : ℝ, (U t)ᴴ * U t = 1) :
    (1/(16*Real.pi):ℂ) * (∫ t : ℝ, pairK J w b h n f U t) =
      TwoCusps.integral J w b h n f := by
  have a : pairK J w b h n f U =ᵐ[volume] fun t => 4 * pairW J w b h n f t :=
    u.mono fun t ht => four J w b h n f U t ht
  rw [integral_congr_ae a,integral_const_mul, unscaled J w b h n hf]
  ring
#print axioms preserve
#print axioms scales
#print axioms unscaled
#print axioms four
#print axioms normalized
end Pairing

end R16
end GoldbachBelowTwo.Hydra051.Independent
