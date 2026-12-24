import Inv12
import Forum11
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace InvPair
open H13
variable {q p : ℕ}

def fwd (hp : 0 < p) (t : Sheets q p) := cast t.2 * H13.upper p hp t.1
def rev (hp : 0 < p) (t : Sheets q p) := cast t.2 * starBranch q p hp t.1

theorem fwd_inj (hq : 0 < q) (hp : 0 < p) : Function.Injective (fwd (q:=q) hp) := by
  rintro ⟨i,g⟩ ⟨j,h⟩ he
  change cast g * H13.upper p hp i = cast h * H13.upper p hp j at he
  have eq : i = j := upper_distinct hq hp
    (inGamma0_mul (inGamma0_inv (mem_cast g)) (mem_cast h))
    (by rw [mul_assoc,← he,inv_mul_cancel_left])
  subst j
  rw [injective (mul_right_cancel he)]

theorem rev_inj (hq : 0 < q) (hp : 0 < p) : Function.Injective (rev (q:=q) hp) := by
  rintro ⟨i,g⟩ ⟨j,h⟩ he
  change cast g * starBranch q p hp i = cast h * starBranch q p hp j at he
  have eq : i = j := Fin.ext (star_distinct hq hp i.isLt j.isLt
    (inGamma0_mul (inGamma0_inv (mem_cast g)) (mem_cast h))
    (by rw [mul_assoc,← he,inv_mul_cancel_left]))
  subst j
  rw [injective (mul_right_cancel he)]

theorem forward (_hq : 0 < q) (hp : 0 < p) (hd : p ∣ q) (t : Sheets q p) :
    ∃ r : Sheets q p, rev hp r = (fwd hp t)⁻¹ := by
  obtain ⟨g,hg,s⟩ := shift_mem q t.1
  obtain ⟨b,hb,δ,hδ,e⟩ := star_cover hp hd (inGamma0_inv (mem_cast t.2))
  obtain ⟨d,he⟩ := preimage (inGamma0_mul (inGamma0_inv hg) hδ)
  refine ⟨(⟨b,hb⟩,d),?_⟩
  change cast d * starBranch q p hp b = (cast t.2 * H13.upper p hp t.1)⁻¹
  rw [he,mul_assoc,← e,s p hp,mul_inv_rev,mul_inv_rev,mul_assoc]

theorem back (hq : 0 < q) (hp : 0 < p) (hd : p ∣ q) (r : Sheets q p) :
    ∃ t : Sheets q p, fwd hp t = (rev hp r)⁻¹ := by
  let W := fricke q hq
  have ff (b : ℕ) : W * starBranch q p hp b * W⁻¹ = H13.upper p hp b := by
    rw [← fricke_branch hq]
    unfold W
    group
  have w0 : W * (H13.upper p hp 0)⁻¹ * W⁻¹ = H13.upper p hp 0 := by
    have e : starBranch q p hp 0 = (H13.upper p hp 0)⁻¹ := by
      have sh : H13.shear q 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [H13.shear,intSL]
      rw [starBranch,sh,mul_one]
    rw [← e,ff]
  obtain ⟨b,hb,δ,hδ,e⟩ := star_cover hp hd (conj_mem hq (inGamma0_inv (mem_cast r.2)))
  have hg : InGamma0 q (W * δ * W⁻¹) := by
    have one : InGamma0 q 1 := by exact ⟨1, by intro i j; fin_cases i <;> fin_cases j <;> simp [ent], by simp⟩
    have d := Reverse64.sandwich hq one
    rw [mul_one] at d
    have k := inGamma0_mul (Reverse64.sandwich hq hδ) (inGamma0_inv d)
    change InGamma0 q (W * δ * W * (W * W)⁻¹) at k
    rwa [show W * δ * W⁻¹ = W * δ * W * (W * W)⁻¹ by group]
  have u : H13.upper p hp 0 * (cast r.2)⁻¹ = W * δ * W⁻¹ * H13.upper p hp b := by
    calc
      _ = W * ((H13.upper p hp 0)⁻¹ * (W⁻¹ * (cast r.2)⁻¹ * W)) * W⁻¹ := by
        nth_rw 1 [← w0]
        group
      _ = W * δ * W⁻¹ * (W * starBranch q p hp b * W⁻¹) := by rw [e];group
      _ = _ := by rw [ff]
  obtain ⟨d,he⟩ := preimage (inGamma0_mul (inGamma0_inv (shear_mem q r.1)) hg)
  refine ⟨(⟨b,hb⟩,d),?_⟩
  change cast d * H13.upper p hp b = (cast r.2 * starBranch q p hp r.1)⁻¹
  rw [mul_inv_rev,H13.star_inv,he,mul_assoc,mul_assoc _ (H13.upper p hp 0),u]

theorem pair (hq : 0 < q) (hp : 0 < p) (hd : p ∣ q) :
    ∃ e : Equiv.Perm (Sheets q p), ∀ t, rev hp (e t) = (fwd hp t)⁻¹ := by
  choose u hu using forward hq hp hd
  refine ⟨Equiv.ofBijective u ⟨?_,?_⟩,hu⟩
  · intro a b e
    exact fwd_inj hq hp (inv_injective ((hu a).symm.trans (by rw [e,hu])))
  · intro a
    obtain ⟨b,h⟩ := back hq hp hd a
    exact ⟨b,rev_inj hq hp (by rw [hu,h,inv_inv])⟩

#print axioms pair
end InvPair
end R12
end GoldbachBelowTwo.Hydra051.Independent
