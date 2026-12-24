import Forum11
import H13
import H18
import I03
import HeckeClosure48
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

namespace I16
open scoped ModularForm
open Matrix.SpecialLinearGroup
variable {p q : ℕ} {k : ℤ} {f : ℍ → ℂ}

abbrev sheet (p : ℕ) (hp : 0 < p) (b : Fin p) : GL (Fin 2) ℝ :=
  mapGL ℝ (H13.upper p hp b.val)

/-- The normalized upper representative has constant denominator √p. -/
theorem upper_slash (hp : 0 < p) (b : Fin p) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[k] sheet p hp b) z = f (affineMap 1 b.val p z) * (Real.sqrt p : ℂ) ^ (-k) := by
  have act : sheet p hp b • z = affineMap 1 b.val p z := H13.upper_smul hp b.val z
  have den : UpperHalfPlane.denom (sheet p hp b) z = (Real.sqrt p : ℂ) := by
    have hs : Real.sqrt p ≠ 0 := by positivity
    have hv : (p : ℝ) / Real.sqrt p = Real.sqrt p := by
      rw [div_eq_iff hs, ← pow_two, Real.sq_sqrt (by positivity)]
    change ((0 : ℝ) : ℂ) * (z : ℂ) + (((p : ℝ) / Real.sqrt p : ℝ) : ℂ) = _
    simp [hv]
  rw [ModularForm.slash_apply, act, den]
  simp [UpperHalfPlane.σ, sheet]

theorem cast_GL (γ : SL(2, ℤ)) :
    mapGL ℝ (γ : SL2R) = (γ : GL (Fin 2) ℝ) := by
  ext i j
  simp

abbrev level (q : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ((CongruenceSubgroup.Gamma0 q : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

/-- The integral permutation from I03 lifted to the actual slash group. -/
theorem sheet_perm (hp : 0 < p) (hd : p ∣ q) {γ : GL (Fin 2) ℝ} (hγ : γ ∈ level q) :
    ∃ σ : Equiv.Perm (Fin p), ∀ b, ∃ δ ∈ level q,
      sheet p hp b * γ = δ * sheet p hp (σ b) := by
  obtain ⟨g, hg, rfl⟩ := hγ
  obtain ⟨σ, hσ⟩ := I03.upper_perm hp hd hg
  refine ⟨σ, fun b => ?_⟩
  obtain ⟨d, hd', he⟩ := hσ b
  refine ⟨(d : GL (Fin 2) ℝ), ⟨d, hd', rfl⟩, ?_⟩
  have h := congrArg (mapGL ℝ) he
  rw [map_mul, map_mul, cast_GL, cast_GL] at h
  exact h

/-- The bad prime has no diagonal term. The remaining SL-normalized
    slashes have the same outer factor for every integer weight. -/
theorem hecke_bad_raw (hp : p.Prime) (hd : p ∣ q) (k : ℤ) (f : ℍ → ℂ) :
    heckeOp k q p f = (((p : ℝ) ^ (-(1 : ℝ)/2) : ℝ) : ℂ) •
      ∑ b : Fin p, (f ∣[k] sheet p hp.pos b) := by
  have h : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hw : ((p : ℝ) ^ (((k : ℝ) - 1) / 2)) * ((p : ℝ) ^ (-(k : ℝ))) =
      ((p : ℝ) ^ (-(1 : ℝ)/2)) * (Real.sqrt p) ^ (-k) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul h.le, Int.cast_neg,
      ← Real.rpow_add h, ← Real.rpow_add h]
    congr 1
    ring
  funext z
  rw [heckeOp, H13.bad_divisors hp hd, Finset.sum_singleton, Nat.div_one,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [upper_slash, ← mul_assoc, ← Complex.ofReal_mul, hw, Complex.ofReal_mul,
    Complex.ofReal_zpow]
  ring

/-- Right slash permutes the summands, with the left factors absorbed by the cusp form. -/
theorem hecke_slash_bad (hp : p.Prime) (hd : p ∣ q) (hf : IsHoloCuspForm q k f)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ level q) :
    (heckeOp k q p f ∣[k] γ) = heckeOp k q p f := by
  have inv : ∀ δ ∈ level q, (f ∣[k] δ) = f := by
    obtain ⟨F, rfl⟩ := hf
    exact F.slash_action_eq'
  obtain ⟨σ, hσ⟩ := sheet_perm hp.pos hd hγ
  rw [hecke_bad_raw hp hd, ModularForm.smul_slash, UpperHalfPlane.σ_ofReal, SlashAction.sum_slash]
  apply congrArg (fun u : ℍ → ℂ => (((p : ℝ) ^ (-(1 : ℝ)/2) : ℝ) : ℂ) • u)
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun b => f ∣[k] sheet p hp.pos b))
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨δ, hδ, he⟩ := hσ b
  rw [← SlashAction.slash_mul, he, SlashAction.slash_mul, inv δ hδ]

/-- A power of a parabolic stabilizer returns to the chosen sheet.
    Its conjugate fixes the image cusp and belongs to the original level. -/
theorem sheet_cusp (hp : 0 < p) (hd : p ∣ q) (b : Fin p)
    {c : OnePoint ℝ} (hc : IsCusp c (level q)) :
    IsCusp (sheet p hp b • c) (level q) := by
  obtain ⟨γ, hγ, hpar, hfix⟩ := hc
  obtain ⟨σ, hσ⟩ := sheet_perm hp hd hγ
  have iter (n : ℕ) : ∃ δ ∈ level q,
      sheet p hp b * γ ^ n = δ * sheet p hp ((σ ^ n) b) := by
    induction n with
    | zero => exact ⟨1, (level q).one_mem, by simp⟩
    | succ n ih =>
      obtain ⟨δ, hδ, he⟩ := ih
      obtain ⟨ε, hε, he'⟩ := hσ ((σ ^ n) b)
      refine ⟨δ * ε, (level q).mul_mem hδ hε, ?_⟩
      rw [pow_succ γ, ← mul_assoc, he, mul_assoc, he', pow_succ' σ,
        Equiv.Perm.mul_apply, mul_assoc]
  have fixed (n : ℕ) : γ ^ n • c = c := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hfix, ih]
  obtain ⟨δ, hδ, he⟩ := iter (orderOf σ)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at he
  refine ⟨sheet p hp b * γ ^ orderOf σ * (sheet p hp b)⁻¹, ?_, ?_, ?_⟩
  · rwa [he, mul_inv_cancel_right]
  · simpa using hpar.pow (orderOf_pos σ).ne'
  · rw [mul_smul, inv_smul_smul, mul_smul, fixed]

/-- Every summand already vanishes at each level cusp, even for level zero. -/
theorem sheet_zero (hp : 0 < p) (hd : p ∣ q) (hf : IsHoloCuspForm q k f)
    (b : Fin p) {c : OnePoint ℝ} (hc : IsCusp c (level q)) :
    c.IsZeroAt (f ∣[k] sheet p hp b) k := by
  rw [← OnePoint.IsZeroAt.smul_iff]
  obtain ⟨F, rfl⟩ := hf
  exact F.zero_at_cusps' (sheet_cusp hp hd b hc)

theorem hecke_zero_bad (hp : p.Prime) (hd : p ∣ q) (hf : IsHoloCuspForm q k f)
    {c : OnePoint ℝ} (hc : IsCusp c (level q)) :
    c.IsZeroAt (heckeOp k q p f) k := by
  rw [hecke_bad_raw hp hd]
  apply HolCusp47.scale
  suffices h : ∀ s : Finset (Fin p), c.IsZeroAt (∑ b ∈ s, (f ∣[k] sheet p hp.pos b)) k from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g _
    simp [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter, ModularForm.slash_def]
    exact tendsto_const_nhds
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (sheet_zero hp.pos hd hf b hc).add ih

/-- Bad-prime Hecke closure for arbitrary integer weight and any level divisible by p. -/
theorem closed_bad (hp : p.Prime) (hd : p ∣ q) (hf : IsHoloCuspForm q k f) :
    IsHoloCuspForm q k (heckeOp k q p f) := by
  exact ⟨{ toFun := heckeOp k q p f
           slash_action_eq' := hecke_slash_bad hp hd hf
           holo' := HolAnalytic48.heckeOp_holo hf p
           zero_at_cusps' := fun hc => hecke_zero_bad hp hd hf hc }, rfl⟩

#check @closed_bad
#print axioms upper_slash
#print axioms cast_GL
#print axioms sheet_perm
#print axioms hecke_bad_raw
#print axioms hecke_slash_bad
#print axioms sheet_cusp
#print axioms sheet_zero
#print axioms hecke_zero_bad
#print axioms closed_bad
end I16
end R12
end GoldbachBelowTwo.Hydra051.Independent
