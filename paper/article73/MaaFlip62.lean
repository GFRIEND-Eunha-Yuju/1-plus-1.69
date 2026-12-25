import MaaAux57
import CoverS200

/-! Row signs preserve the actual Maaß basis at each eigenvalue.  Neither
Fourier expansions nor any condition on the other table's holomorphic rows
are used here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Classical
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal
open Review200.PrintedRaw (fricke)
namespace GoldbachBelowTwo.Hydra051.MaaFlip62

variable {q : ℕ} {F G : Maa} {K : HolData}

private lemma pair_left (R : Finset SL(2,ℤ)) (c : ℂ) {u v : ℍ → ℂ}
    (hu : Nice u) (hv : Nice v) : pairing R (c • u) v = c * pairing R u v := by
  have h := pairing_sum R (J := {0}) (F := fun _ => u) (c := fun _ => c)
    (u := c • u) (fun _ => hu) hv (fun w => by simp [Pi.smul_apply])
  simpa only [Finset.sum_singleton] using h

private lemma pair_rows (R : Finset SL(2,ℤ)) {u v u' v' : ℍ → ℂ} {a b : ℂ}
    (hu : Nice u) (hv : Nice v) (hv' : Nice v') (eu : u' = a • u) (ev : v' = b • v) :
    pairing R u' v' = a * conj (b * pairing R v u) := by
  rw [eu, pair_left R a hu hv', ← pairing_conj R v' u, ev, pair_left R b hv hu]

/-- The target Fourier data are arbitrary: only the eigenvalues and actual
functions enter `BasisAt`. Signs are independent, even inside a repeated fibre. -/
theorem basis_signed (base : (table F K).BasisAt q) (hev : G.ev = F.ev)
    (hs : ∀ i, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ G.form i = ε • F.form i)
    (L : HolData) : (table G L).BasisAt q := by
  choose ε he hr using hs
  have hc (i : ℕ) : IsMaassCuspForm q (spec (G.ev i)) (G.form i) := by
    rw [hev, hr i]
    apply MaaAux57.mem_cusp (a := F.ev i) base
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩
  refine ⟨?_, ?_, hc, ?_, ?_⟩
  · intro t
    change {i | G.ev i ≤ t}.Finite
    rw [hev]
    exact base.discrete t
  · intro i
    change 0 < G.ev i
    rw [hev]
    exact base.pos i
  · obtain ⟨R, hR, hg⟩ := base.gram
    change ∀ i j, pairing R (F.form i) (F.form j) = if i = j then 1 else 0 at hg
    refine ⟨R, hR, ?_⟩
    intro i j
    change pairing R (G.form i) (G.form j) = if i = j then 1 else 0
    rw [pair_rows R (u := F.form i) (v := F.form j) (nice (base.cusp i)) (nice (base.cusp j)) (nice (hc j)) (hr i) (hr j), hg]
    by_cases hij : i = j
    · subst j
      rcases he i with hi | hi <;> simp [hi]
    · simp [hij, Ne.symm hij]
  · intro a ha u hu
    have incl : (table F K).Space a ≤ (table G L).Space a := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      change F.form i ∈ (table G L).Space a
      have hi' : G.ev i = a := by rw [hev]; exact hi
      have h : G.form i ∈ (table G L).Space a := Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩
      rw [hr i] at h
      rcases he i with e | e <;> simpa [e] using h
    exact incl (base.span a ha u hu)

/-- The requested table, with inverse Fricke pullback on the forms. -/
def flip (q : ℕ) (hq : 0 < q) (F : Maa) : Maa where
  ev := F.ev
  form i := F.form i ∘ fun z : ℍ => (fricke q hq)⁻¹ • z
  rhoW i _ m := eAdd ((m : ℝ) * (1 / (q : ℝ))) * F.rhoW i 1 m

/-- A sign is chosen per row, not per point. -/
theorem basis (hq : 0 < q) (base : (table F K).BasisAt q)
    (hs : ∀ i, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ z : ℍ,
      F.form i ((fricke q hq)⁻¹ • z) = ε * F.form i z)
    (L : HolData) : (table (flip q hq F) L).BasisAt q := by
  refine basis_signed (G := flip q hq F) base rfl ?_ L
  intro i
  obtain ⟨ε, hε, e⟩ := hs i
  refine ⟨ε, hε, ?_⟩
  funext z
  exact e z

#check @basis_signed
#check @basis
#print axioms basis_signed
#print axioms basis
end GoldbachBelowTwo.Hydra051.MaaFlip62
