import Branch13
import J10
import J15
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
variable {q : ℕ} [NeZero q] {I : Type} {U V : I → SL2R}
variable {σ τ : SL2R}

theorem Edge.translated (a : Edge q σ τ U) (hσ : IsScalingMatrix q σ) (n : ℤ) :
    ∃ u : I × GammaAt q, u.1 = a.val ∧ ent (matrix σ τ U u) 1 0 = 0 ∧
      0 < ent (matrix σ τ U u) 0 0 ∧ shift (matrix σ τ U u) = shift a.mat + n ∧
      dil (matrix σ τ U u) = a.scale := by
  obtain ⟨k,_,h,hu,hp,hs,hd⟩ := J10.exists_pos_shifted_branch hσ a.upper n
  let δ : GammaAt q := ⟨σ * k * σ⁻¹ * a.rep.2.val,inGamma0_mul h a.rep.2.property⟩
  let u := (a.val,δ)
  have e : matrix σ τ U u = k * a.mat := by
    unfold Edge.mat matrix sheet
    change σ⁻¹ * (σ * k * σ⁻¹ * a.rep.2.val * U a.val) * τ =
      k * (σ⁻¹ * (a.rep.2.val * U a.val) * τ)
    group
  refine ⟨u,rfl,?_⟩
  rw [e]
  exact ⟨hu,hp,hs,hd⟩

theorem decode (hσ : IsScalingMatrix q σ) {u : I × GammaAt q}
    (h : ent (matrix σ τ U u) 1 0 = 0) :
    ∃ (a : Edge q σ τ U) (n : ℤ), dil (matrix σ τ U u) = a.scale ∧
      shift (matrix σ τ U u) = shift a.mat + n := by
  let a : Edge q σ τ U := ⟨u.1,u.2,h⟩
  let k := matrix σ τ U u * a.mat⁻¹
  have up : ent k 1 0 = 0 := upper_mul h (upper_inv a.upper)
  have hm : InGamma0 q (σ * k * σ⁻¹) := by
    rw [show σ * k * σ⁻¹ = u.2.val * a.rep.2.val⁻¹ by
      unfold k Edge.mat matrix sheet
      change σ * (σ⁻¹ * (u.2.val * U u.1) * τ * (σ⁻¹ * (a.rep.2.val * U u.1) * τ)⁻¹) * σ⁻¹ = _
      group]
    exact inGamma0_mul u.2.property (inGamma0_inv a.rep.2.property)
  obtain ⟨n,hn⟩ := J10.eq_N_or_neg_N hσ up hm
  obtain ⟨hs,hd⟩ := J10.signed_shift hn
  refine ⟨a,n,?_⟩
  rw [show matrix σ τ U u = k * a.mat by unfold k;group,
    dil_mul up a.upper,shift_mul up a.upper,hs,hd,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

abbrev Row (q : ℕ) (σ τ : SL2R) (U : I → SL2R) (r : ℝ) :=
  {a : Edge q σ τ U // a.scale = r}

def offset {r : ℝ} (a : Row q σ τ U r) := shift a.val.mat

theorem unique (g : Grid q U V) (hσ : IsScalingMatrix q σ) (τ : SL2R) (r : ℝ) :
    Function.Injective (fun t : Row q σ τ U r × ℤ => offset t.1 + t.2) := by
  rintro ⟨a,n⟩ ⟨b,m⟩ h
  change shift a.val.mat + n = shift b.val.mat + m at h
  obtain ⟨u,hu,tu,pu,su,du⟩ := a.val.translated hσ n
  obtain ⟨v,hv,tv,pv,sv,dv⟩ := b.val.translated hσ m
  have e := J15.eq_of_dil_shift tu tv pu pv (by rw [du,dv,a.property,b.property])
    (by rw [su,sv,h])
  unfold matrix at e
  have uv := g.inj (mul_left_cancel (mul_right_cancel e))
  have ab : a = b := Subtype.ext (Subtype.ext (hu.symm.trans ((congrArg Prod.fst uv).trans hv)))
  subst b
  have nm : n = m := by exact_mod_cast (show (n:ℝ) = (m:ℝ) by linarith only [h])
  rw [nm]

theorem inverse_shift (g : Grid q U V) (hσ : IsScalingMatrix q σ) (hτ : IsScalingMatrix q τ)
    (r : ℝ) (a : Row q σ τ U r) (n : ℤ) :
    ∃ (b : Row q τ σ V r⁻¹) (m : ℤ), offset b + m = -(r⁻¹)*(offset a + n) := by
  obtain ⟨u,_,tu,_,su,du⟩ := a.val.translated hσ n
  obtain ⟨v,hv⟩ := (g.pair _).mp ⟨u,rfl⟩
  have e : matrix τ σ V v = (matrix σ τ U u)⁻¹ := by
    unfold matrix
    rw [hv]
    group
  obtain ⟨b,m,db,sb⟩ := decode hτ (u:=v) (τ:=σ) (U:=V) (by rw [e];exact upper_inv tu)
  rw [e,dil_inv tu,du,a.property] at db
  refine ⟨⟨b,db.symm⟩,m,?_⟩
  rw [e,shift_inv tu,du,su,a.property] at sb
  exact sb.symm

#print axioms Edge.translated
#print axioms decode
#print axioms unique
#print axioms inverse_shift
end Cusp
end R13
end GoldbachBelowTwo.Hydra051.Independent
