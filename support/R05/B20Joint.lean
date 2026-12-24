import Page151
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 340000
set_option maxRecDepth 8000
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
variable {q : ℕ}

/-- The actual two summation indices in the incoming Eisenstein family. -/
abbrev JointIndex (q : ℕ) := Σ i : IndexB q, Cosets (chart_ok i).1

def onLine (A : SL2R) (a c : ℤ) : Prop :=
  ent A 0 0 * (c : ℝ) = ent A 1 0 * (a : ℝ)

lemma move_line {A B : SL2R} {a c : ℤ}
    (h : ent (A⁻¹ * B) 1 0 = 0) (ha : onLine A a c) : onLine B a c := by
  let g := A⁻¹ * B
  have hg : ent g 1 0 = 0 := h
  unfold onLine at *
  rw [show B = A * g by unfold g; group]
  simp only [lsEnt_mul, hg, mul_zero, add_zero]
  linear_combination (ent g 0 0) * ha

lemma line_eq {A B : SL2R} {a c : ℤ} (hn : a ≠ 0 ∨ c ≠ 0)
    (ha : onLine A a c) (hb : onLine B a c) : ent (A⁻¹ * B) 1 0 = 0 := by
  unfold onLine at ha hb
  rw [lsEnt_mul,(lsEnt_inv A).2.2.1,(lsEnt_inv A).2.2.2]
  rcases hn with h | h
  · apply mul_right_cancel₀ (Int.cast_ne_zero.mpr h : (a:ℝ) ≠ 0)
    linear_combination (ent B 0 0) * ha - (ent A 0 0) * hb
  · apply mul_right_cancel₀ (Int.cast_ne_zero.mpr h : (c:ℝ) ≠ 0)
    linear_combination (ent B 1 0) * ha - (ent A 1 0) * hb

/-- Γ_a γ is sent to γ⁻¹ a. This descends to the quotient itself. -/
def incident (p : JointIndex q) (a c : ℤ) : Prop :=
  Quotient.lift (fun γ : GammaAt q => onLine (γ.val⁻¹ * chart p.1) a c)
    (by
      intro γ δ h
      have h' : ent ((γ.val⁻¹ * chart p.1)⁻¹ * (δ.val⁻¹ * chart p.1)) 1 0 = 0 := by
        rw [show (γ.val⁻¹ * chart p.1)⁻¹ * (δ.val⁻¹ * chart p.1) =
          (chart p.1)⁻¹ * (γ.val * δ.val⁻¹) * chart p.1 by group]
        exact h
      exact propext ⟨move_line h', move_line (by simpa using Projective59.reverse h')⟩) p.2

theorem every_index (p : JointIndex q) :
    ∃ a c : ℤ, (a ≠ 0 ∨ c ≠ 0) ∧ incident p a c := by
  rcases p with ⟨i,x⟩
  obtain ⟨γ,rfl⟩ := Quotient.exists_rep x
  have hn : Review205.Normal q γ.val := by
    intro g
    constructor
    · intro h
      have hh := inGamma0_mul (inGamma0_mul γ.property h) (inGamma0_inv γ.property)
      rwa [show γ.val * (γ.val⁻¹ * g * γ.val) * γ.val⁻¹ = g by group] at hh
    · intro h
      exact inGamma0_mul (inGamma0_mul (inGamma0_inv γ.property) h) γ.property
  exact rational_cusp (hn.scaling (chart_ok i).1)

variable [NeZero q]

theorem unique_index {a c : ℤ} (hn : a ≠ 0 ∨ c ≠ 0) :
    ∃! p : JointIndex q, incident p a c := by
  obtain ⟨σ,hs,ho,hc⟩ := Bridge38.cover q (NeZero.pos q)
  obtain ⟨s,g,hg,he⟩ := hc a c hn
  obtain ⟨i,hi⟩ := (seed_bijective q).2 s
  have eq : Review205.orbit q (σ s) = Review205.orbit q (chart i) :=
    (ho s).symm.trans (congrArg Subtype.val hi.symm)
  obtain ⟨u,hu,he'⟩ := (same_iff_orbit (hs s) (chart_ok i).1).mpr eq
  let γ : GammaAt q := ⟨(g * u)⁻¹, inGamma0_inv (inGamma0_mul hg hu)⟩
  have hγ : onLine (γ.val⁻¹ * chart i) a c := by
    refine move_line (A := g * σ s) ?_ he
    rw [show (g * σ s)⁻¹ * (γ.val⁻¹ * chart i) = (σ s)⁻¹ * u * chart i by
      change (g * σ s)⁻¹ * ((g * u)⁻¹⁻¹ * chart i) = _
      group]
    exact he'
  refine ⟨⟨i,Quotient.mk _ γ⟩, hγ, ?_⟩
  rintro ⟨j,x⟩ hx
  obtain ⟨δ,rfl⟩ := Quotient.exists_rep x
  change onLine (δ.val⁻¹ * chart j) a c at hx
  have hd := line_eq hn hx hγ
  rw [show (δ.val⁻¹ * chart j)⁻¹ * (γ.val⁻¹ * chart i) =
    (chart j)⁻¹ * (δ.val * γ.val⁻¹) * chart i by group] at hd
  have eji : j = i := (seed_bijective q).1 (Subtype.ext
    ((same_iff_orbit (chart_ok j).1 (chart_ok i).1).mp
      ⟨_,inGamma0_mul δ.property (inGamma0_inv γ.property),hd⟩))
  subst j
  have hq : (Quotient.mk (parabolicRel (chart_ok i).1) δ) = Quotient.mk _ γ := by
    apply Quotient.sound
    exact hd
  exact congrArg (fun y => (⟨i,y⟩ : JointIndex q)) hq

/-- Each normalized representative of a cusp has exactly one source index.
The incoming expansion is a HasSum over the cosets of that representative. -/
theorem incoming_at_chart {E : IndexB q → Review208.Series} (h : IncomingSeries E)
    {τ : SL2R} (ht : IsScalingMatrix q τ) :
    ∃! i : IndexB q, SameCusp q τ (chart i) ∧
      ∀ (z : ℍ) (s : HalfPlane), HasSum (cosetTerm ht z s) (E i z s.val) := by
  let S : Review205.Seeds q := ⟨Review205.orbit q τ, τ, ht, rfl⟩
  obtain ⟨i,hi⟩ := (seed_bijective q).2 S
  have e : Review205.orbit q τ = Review205.orbit q (chart i) := congrArg Subtype.val hi.symm
  refine ⟨i, ⟨(same_iff_orbit ht (chart_ok i).1).mpr e, ?_⟩, ?_⟩
  · intro z s
    rw [(h i z).2 s, coset_sum, ← e]
    exact coset_hasSum ht z s
  · rintro j ⟨hj,_⟩
    apply (seed_bijective q).1
    apply Subtype.ext
    exact ((same_iff_orbit ht (chart_ok j).1).mp hj).symm.trans e

#print axioms every_index
#print axioms unique_index
#print axioms incoming_at_chart
end B20
end GoldbachBelowTwo.Hydra051.Independent
