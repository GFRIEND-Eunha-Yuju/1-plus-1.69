import Page151
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

namespace B20
open Review200.PrintedRaw

def fiveSixths : Review200.PrintedRaw.Lift := ⟨5,4,6,5,by decide⟩

lemma same_transfer {q : ℕ} {u v : Review200.PrintedRaw.Lift} {i : IndexB q}
    (h : SameCusp q u.mat v.mat) (hv : Hit v.c v.d i) : Hit u.c u.d i := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨k,hk,hf⟩ := (hit_same v i).mp hv
  refine (hit_same u i).mpr ⟨g*k,inGamma0_mul hg hk,?_⟩
  rw [show u.mat⁻¹ * (g*k) * (frame i).mat =
    (u.mat⁻¹ * g * v.mat) * (v.mat⁻¹ * k * (frame i).mat) by group]
  exact Projective59.triangle he hf

/-- P26 p.12 (3.5), read literally. No admissible fraction in that list
at level 18 lies in the orbit of 5/6. The quantifier covers every completion
of the candidate primitive first column to an integral determinant-one matrix. -/
theorem p26_missing (u w : ℕ) (hu : 0 < u) (hc : Nat.Coprime u w) (hw : w ∣ 18)
    (hb : u ≤ Nat.gcd w (18 / w)) (v : Review200.PrintedRaw.Lift)
    (ha : v.a = u) (hv : v.c = w) : ¬ SameCusp 18 fiveSixths.mat v.mat := by
  intro he
  obtain ⟨i,hi,_⟩ := Projective59.unique (q := 18) v
  have hf := same_transfer he hi
  change Hit 6 5 i at hf
  have hp : (5:ℤ)*5-6*4=1 := by decide
  have hi6 : i.1.val = 6 := (divisor_eq hp i hf).trans (by decide)
  have det : v.a * v.d - v.c * v.b = 1 := by rw [mul_comm v.c]; exact v.det
  have hiw := divisor_eq det i hi
  rw [hv] at hiw
  change i.1.val = Nat.gcd w 18 at hiw
  rw [Nat.gcd_eq_left hw] at hiw
  have hw6 := hiw.symm.trans hi6
  rw [hw6] at hc hb hv
  have h3 : u ≤ 3 := hb
  have hu1 : u = 1 := by
    interval_cases u
    · rfl
    · exact False.elim ((by decide : ¬Nat.Coprime 2 6) hc)
    · exact False.elim ((by decide : ¬Nat.Coprime 3 6) hc)
  rw [hu1] at ha
  obtain ⟨r,hr,_,er⟩ := (hit_iff hp i).mp hf
  obtain ⟨s,hs,_,es⟩ := (hit_iff det i).mp hi
  rw [hi6] at hr
  rw [hi6,hv] at hs
  norm_num at hr hs
  have hr1 : r = 1 := by omega
  have hs1 : s = 1 := by omega
  have e := er.symm.trans es
  rw [hr1,hs1,ha] at e
  have hm : modB i.1 = 3 := by unfold modB; rw [hi6]; decide
  rw [hm] at e
  exact (by decide : ¬ (((1:ℤ)*5:ℤ) : ZMod 3) = (((1:ℤ)*(↑(1:ℕ):ℤ):ℤ) : ZMod 3)) e

#print axioms p26_missing
end B20
end GoldbachBelowTwo.Hydra051.Independent
