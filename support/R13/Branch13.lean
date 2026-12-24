import Grid13
import J01
import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Cusp
open J01
variable {q : ℕ} [NeZero q] {I : Type}
def Rat (U : I → SL2R) := ∀ r, ∃ a : ℝ, a ≠ 0 ∧ ∀ i j, ∃ n : ℤ, a * ent (U r) i j = n
def matrix (σ τ : SL2R) (U : I → SL2R) (u : I × GammaAt q) : SL2R :=
  σ⁻¹ * sheet U u * τ
def Edge (q : ℕ) (σ τ : SL2R) (U : I → SL2R) :=
  {r : I // ∃ δ : GammaAt q, ent (matrix σ τ U (r,δ)) 1 0 = 0}

instance edgeFinite {q : ℕ} {σ τ : SL2R} {U : I → SL2R} [Fintype I] :
    Fintype (Edge q σ τ U) := by unfold Edge; infer_instance

variable {σ τ : SL2R} {U V : I → SL2R}
namespace Edge
variable (a : Edge q σ τ U)
def rep : I × GammaAt q := (a.val,a.property.choose)
def mat := matrix σ τ U a.rep
omit [NeZero q] in
theorem upper : ent a.mat 1 0 = 0 := a.property.choose_spec
def scale := dil a.mat
omit [NeZero q] in
theorem pos : 0 < a.scale := dil_pos a.upper
omit [NeZero q] in
theorem top (g : GammaAt q) (hg : ent (matrix σ τ U (a.val,g)) 1 0 = 0) :
    ent (σ⁻¹ * g.val * a.rep.2.val⁻¹ * σ) 1 0 = 0 := by
  have v := upper_mul hg (upper_inv a.upper)
  rw [show matrix σ τ U (a.val,g) * a.mat⁻¹ = σ⁻¹ * g.val * a.rep.2.val⁻¹ * σ by
    unfold mat matrix sheet rep;dsimp only;group] at v
  exact v
end Edge

omit [NeZero q] in
theorem same {r : I} {γ δ : GammaAt q}
    (x : ent (matrix σ τ U (r,γ)) 1 0 = 0) (y : ent (matrix σ τ U (r,δ)) 1 0 = 0) :
    ent (σ⁻¹ * γ.val * δ.val⁻¹ * σ) 1 0 = 0 := by
  have v := upper_mul x (upper_inv y)
  rwa [show matrix σ τ U (r,γ) * (matrix σ τ U (r,δ))⁻¹ = σ⁻¹ * γ.val * δ.val⁻¹ * σ by
    unfold matrix sheet;dsimp only;group] at v

variable (J : Incident q) (i : J.ι) (U : I → SL2R)
abbrev Tile := Σ j : J.ι, Edge q (J.σ i) (J.σ j) U × Cosets (J.hs j)
def path (t : Tile J i U) := sheet U t.2.1.rep * t.2.2.out.val
variable {U}

theorem exists_path (g : Grid q U V) (t : Tile J i U) :
    ∃ u : I × GammaAt q, sheet U u = path J i U t :=
  g.pull ⟨t.2.1.rep,rfl⟩ t.2.2.out.property

def lift (g : Grid q U V) (t : Tile J i U) : I × GammaAt q := (exists_path J i g t).choose

theorem lift_eq (g : Grid q U V) (t : Tile J i U) :
    sheet U (lift J i g t) = path J i U t := (exists_path J i g t).choose_spec

def dest (g : Grid q U V) (t : Tile J i U) : I × Cosets (J.hs i) :=
  ((lift J i g t).1,Quotient.mk _ (lift J i g t).2)

theorem value (g : Grid q U V) (j : J.ι) (a : Edge q (J.σ i) (J.σ j) U)
    (x : Cosets (J.hs j)) (z : ℍ) (s : HalfPlane) :
    cosetTerm (J.hs i) (U (dest J i g ⟨j,a,x⟩).1 • z) s (dest J i g ⟨j,a,x⟩).2 =
      (a.scale : ℂ)^s.val * cosetTerm (J.hs j) z s x := by
  let t : Tile J i U := ⟨j,a,x⟩
  let u := lift J i g t
  have m : ((J.σ i)⁻¹ * u.2.val) * U u.1 = a.mat * ((J.σ j)⁻¹ * x.out.val) := by
    rw [mul_assoc]
    change (J.σ i)⁻¹ * sheet U (lift J i g t) = _
    rw [lift_eq]
    change (J.σ i)⁻¹ * (sheet U a.rep * x.out.val) =
      ((J.σ i)⁻¹ * sheet U a.rep * J.σ j) * ((J.σ j)⁻¹ * x.out.val)
    group
  have y : cosetTerm (J.hs j) z s x =
      (((((J.σ j)⁻¹ * x.out.val) • z : ℍ).im : ℂ)^s.val) :=
    congrArg (cosetTerm (J.hs j) z s) (Quotient.out_eq x).symm
  rw [y]
  change (((((J.σ i)⁻¹ * u.2.val) • (U u.1 • z) : ℍ).im : ℂ)^s.val) = _
  rw [← mul_smul,m,mul_smul,im_smul a.upper,Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg a.pos.le (UpperHalfPlane.im_pos _).le _

#print axioms same
#print axioms lift_eq
#print axioms value
end Cusp
end R13
end GoldbachBelowTwo.Hydra051.Independent
