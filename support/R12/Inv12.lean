import H13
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
abbrev GroupAt (q : ℕ) := ↥(CongruenceSubgroup.Gamma0 q)
abbrev Sheets (q p : ℕ) := Fin p × GroupAt q
variable {q p : ℕ}

def cast (g : GroupAt q) : SL2R := (g.val : SL2R)
theorem mem_cast (g : GroupAt q) : InGamma0 q (cast g) := by
  have t := g.property
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at t
  exact ⟨g.val.val,fun _ _ => rfl,t⟩

theorem injective : Function.Injective (cast (q:=q)) := by
  intro g h e
  apply Subtype.ext
  ext i j
  have c := congrArg (fun a : SL2R => ent a i j) e
  change (g.val.val i j:ℝ) = (h.val.val i j:ℝ) at c
  exact_mod_cast c

theorem preimage {g : SL2R} (hg : InGamma0 q g) : ∃ δ : GroupAt q, cast δ = g := by
  obtain ⟨M, hM, hd⟩ := hg
  have det : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two, ent] using g.property
  rw [hM, hM, hM, hM] at det
  let δ : SL(2, ℤ) := ⟨M, by rw [Matrix.det_fin_two]; exact_mod_cast det⟩
  have hδ : δ ∈ CongruenceSubgroup.Gamma0 q := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  refine ⟨⟨δ,hδ⟩,?_⟩
  ext i j
  exact (hM i j).symm

theorem conj_mem (hq : 0 < q) {g : SL2R} (hg : InGamma0 q g) :
    InGamma0 q ((fricke q hq)⁻¹ * g * fricke q hq) := by
  have id : InGamma0 q (1 : SL2R) := by
    exact ⟨1, by intro i j; fin_cases i <;> fin_cases j <;> simp [ent], by simp⟩
  have u := Reverse64.sandwich hq id
  rw [mul_one] at u
  have e := inGamma0_mul (inGamma0_inv u) (Reverse64.sandwich hq hg)
  rw [show (fricke q hq * fricke q hq)⁻¹ * (fricke q hq * g * fricke q hq) =
    (fricke q hq)⁻¹ * g * fricke q hq by group] at e
  exact e

theorem shift_mem (q b : ℕ) : ∃ g : SL2R, InGamma0 q g ∧
    ∀ (p : ℕ) (hp : 0 < p), H13.upper p hp b = H13.upper p hp 0 * g := by
  let T := intSL 1 (b:ℤ) 0 1 (by ring)
  refine ⟨T, ⟨!![1, b; 0, 1], ?_, by simp⟩,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [T,intSL,ent]
  intro p hp
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T,intSL,H13.upper,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem upper_distinct (hq : 0 < q) (hp : 0 < p) {i j : Fin p}
    {g : SL2R} (hg : InGamma0 q g) (h : H13.upper p hp i = g * H13.upper p hp j) : i = j := by
  apply Fin.ext
  apply star_distinct hq hp i.isLt j.isLt (conj_mem hq hg)
  rw [← fricke_branch hq,← fricke_branch hq,h]
  group

#print axioms upper_distinct
end InvPair
end R12
end GoldbachBelowTwo.Hydra051.Independent
