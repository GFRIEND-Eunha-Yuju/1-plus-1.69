import Branch13
import J08
import J02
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
variable (J : Incident q) (i : J.ι)
def proj (r : I × GammaAt q) := (r.1, Quotient.mk (parabolicRel (J.hs i)) r.2)

theorem proj_imp {r s : I × GammaAt q} (h : proj J i r = proj J i s) (U : I → SL2R) :
    ent ((J.σ i)⁻¹ * sheet U r * (sheet U s)⁻¹ * J.σ i) 1 0 = 0 := by
  have v := (J08.coset_mk_eq_iff (J.hs i) r.2 s.2).mp (congrArg Prod.snd h)
  have e : r.1 = s.1 := congrArg (@Prod.fst I (Cosets (J.hs i))) h
  rw [show (J.σ i)⁻¹ * sheet U r * (sheet U s)⁻¹ * J.σ i =
      (J.σ i)⁻¹ * r.2.val * s.2.val⁻¹ * J.σ i by unfold sheet; rw [e]; group]
  exact v

theorem inject (g : Grid q U V) : Function.Injective (dest J i g) := by
  rintro ⟨j,a,x⟩ ⟨k,b,y⟩ h
  have v := proj_imp J i (r:=lift J i g ⟨j,a,x⟩) (s:=lift J i g ⟨k,b,y⟩) h U
  rw [lift_eq,lift_eq] at v
  have e := upper_mul (upper_mul (upper_inv a.upper) v) b.upper
  have l : ent ((J.σ j)⁻¹ * x.out.val * y.out.val⁻¹ * J.σ k) 1 0 = 0 := by
    convert e using 2
    unfold path Edge.mat matrix
    dsimp only
    group
  have u : j = k := J.hi j k ⟨x.out.val * y.out.val⁻¹,
    inGamma0_mul x.out.property (inGamma0_inv y.out.property),
    by rwa [← mul_assoc (J.σ j)⁻¹]⟩
  subst k
  have xy := (J08.coset_eq_iff_out (J.hs j) x y).mpr l
  subst y
  have eq : (lift J i g ⟨j,a,x⟩).1 = (lift J i g ⟨j,b,x⟩).1 := congrArg (@Prod.fst I (Cosets (J.hs i))) h
  let L := lift J i g ⟨j,a,x⟩
  let R := lift J i g ⟨j,b,x⟩
  let δ : GammaAt q := ⟨L.2.val * R.2.val⁻¹ * b.rep.2.val,
    inGamma0_mul (inGamma0_mul L.2.property (inGamma0_inv R.2.property)) b.rep.2.property⟩
  have d : sheet U a.rep = sheet U (b.val,δ) := by
    suffices w : sheet U a.rep * x.out.val = sheet U (b.val,δ) * x.out.val from mul_right_cancel w
    change path J i U ⟨j,a,x⟩ = _
    rw [← lift_eq J i g]
    have t : R.2.val * U R.1 = b.rep.2.val * U b.val * x.out.val := lift_eq J i g ⟨j,b,x⟩
    change L.2.val * U L.1 = L.2.val * R.2.val⁻¹ * b.rep.2.val * U b.val * x.out.val
    change L.1 = R.1 at eq
    rw [eq]
    calc
      _ = L.2.val * R.2.val⁻¹ * (R.2.val * U R.1) := by group
      _ = _ := by rw [t]; group
  have ab : a = b := Subtype.ext (congrArg Prod.fst (g.inj d))
  rw [ab]

theorem cover (g : Grid q U V) (rat : Rat V) (r : I × GammaAt q) :
    ∃ (j : J.ι) (x : Cosets (J.hs j)),
      ent ((J.σ i)⁻¹ * sheet U r * x.out.val⁻¹ * J.σ j) 1 0 = 0 := by
  obtain ⟨s,e⟩ := (g.pair _).mp ⟨r,rfl⟩
  obtain ⟨j,γ,hγ,t⟩ := J02.incident_pushforward J (J.hs i) (rat s.1)
  let δ : GammaAt q := ⟨γ * s.2.val⁻¹,inGamma0_mul hγ (inGamma0_inv s.2.property)⟩
  let x := Quotient.mk (parabolicRel (J.hs j)) δ
  have a := (J08.coset_mk_eq_iff (J.hs j) δ x.out).mp (Quotient.out_eq x).symm
  have b : ent ((J.σ j)⁻¹ * δ.val * (sheet U r)⁻¹ * J.σ i) 1 0 = 0 := by
    rw [← e]
    convert t using 2
    unfold sheet δ
    dsimp only
    group
  refine ⟨j,x,?_⟩
  have w := upper_mul (upper_inv b) a
  convert w using 2
  group

theorem onto (g : Grid q U V) (rat : Rat V) : Function.Surjective (dest J i g) := by
  rintro ⟨u,c⟩
  let r := (u,c.out)
  obtain ⟨j,x,h⟩ := cover J i g rat r
  obtain ⟨⟨v,γ⟩,e⟩ := g.pull ⟨r,rfl⟩ (inGamma0_inv x.out.property)
  have hv : ent (matrix (J.σ i) (J.σ j) U (v,γ)) 1 0 = 0 := by
    unfold matrix
    rw [e, ← mul_assoc]
    exact h
  let a : Edge q (J.σ i) (J.σ j) U := ⟨v,γ,hv⟩
  let l := lift J i g ⟨j,a,x⟩
  let δ : GammaAt q := ⟨a.rep.2.val * γ.val⁻¹ * c.out.val,
    inGamma0_mul (inGamma0_mul a.rep.2.property (inGamma0_inv γ.property)) c.out.property⟩
  have eq : l = (u,δ) := by
    apply g.inj
    rw [show l = lift J i g ⟨j,a,x⟩ from rfl,lift_eq]
    change a.rep.2.val * U v * x.out.val = a.rep.2.val * γ.val⁻¹ * c.out.val * U u
    change γ.val * U v = c.out.val * U u * x.out.val⁻¹ at e
    calc
      _ = a.rep.2.val * γ.val⁻¹ * (γ.val * U v) * x.out.val := by group
      _ = _ := by rw [e]; group
  refine ⟨⟨j,a,x⟩,?_⟩
  change proj J i l = (u,c)
  rw [eq]
  refine Prod.ext rfl (Eq.trans ?_ (Quotient.out_eq c))
  apply (J08.coset_mk_eq_iff (J.hs i) δ c.out).mpr
  have t := same a.upper hv
  convert t using 2
  change (J.σ i)⁻¹ * (a.rep.2.val * γ.val⁻¹ * c.out.val) * c.out.val⁻¹ * J.σ i = _
  group
  rfl

#print axioms inject
#print axioms cover
#print axioms onto
end Cusp
end R13
end GoldbachBelowTwo.Hydra051.Independent
