import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace H13

/-- Fricke conjugation changes the triangular direction and multiplies the offset by -q. -/
theorem fricke_upper {q : ℕ} (hq : 0 < q) (A : SL2R) (a b d : ℝ)
    (hA : A.val = !![a, b; 0, d]) :
    ((fricke q hq)⁻¹ * A * fricke q hq).val = !![d, 0; -(q : ℝ) * b, a] := by
  have hs : Real.sqrt q ≠ 0 := by positivity
  have hs2 : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
  change ((fricke q hq)⁻¹).val * A.val * (fricke q hq).val = _
  rw [hA, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fricke, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp; nlinarith [congrArg (fun x : ℝ ↦ x * b) hs2]


/-- The bad prime removes the a = p summand in the actual Hecke operator. -/
theorem bad_divisors {p q : ℕ} (hp : p.Prime) (hd : p ∣ q) :
    (p.divisors.filter fun a ↦ a.Coprime q) = {1} := by
  ext a
  rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨ha, _⟩, hc⟩
    exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl a) (ha.trans hd) :
      a ∣ 1)
  · rintro rfl
    exact ⟨⟨one_dvd _, hp.ne_zero⟩, Nat.coprime_one_left _⟩

/-- Real determinant-one normalization of [1,b;0,p]. -/
def upper (p : ℕ) (hp : 0 < p) (b : ℕ) : SL2R :=
  ⟨!![1 / Real.sqrt p, (b : ℝ) / Real.sqrt p; 0, (p : ℝ) / Real.sqrt p], by
    have hs : Real.sqrt p ≠ 0 := by positivity
    simp [Matrix.det_fin_two]
    field_simp
    ⟩

/-- The action agrees with the branch in Spectral.heckeOp. -/
theorem upper_smul {p : ℕ} (hp : 0 < p) (b : ℕ) (z : ℍ) :
    upper p hp b • z = affineMap 1 b p z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  have hs : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt p ≠ 0 by positivity)
  have hn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [affineMap, hp, upper]
  field_simp
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast, mul_comm]

/-- A lower unipotent in the level group, with the Fricke sign. -/
def shear (q b : ℕ) : SL2R :=
  intSL 1 0 (-((q : ℤ) * b)) 1 (by simp)

theorem shear_mem (q b : ℕ) : InGamma0 q (shear q b) := by
  refine ⟨!![1, 0; -((q : ℤ) * b), 1], ?_, by simp⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [shear, intSL, ent]

/-- Inverse diagonal double coset, with a level-group factor on the right. -/
def starBranch (q p : ℕ) (hp : 0 < p) (b : ℕ) : SL2R :=
  (upper p hp 0)⁻¹ * shear q b

theorem star_val {p : ℕ} (hp : 0 < p) (q b : ℕ) :
    (starBranch q p hp b).val =
    !![(p : ℝ) / Real.sqrt p, 0; -(q : ℝ) * ((b : ℝ) / Real.sqrt p), 1 / Real.sqrt p] := by
  unfold starBranch
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, shear, intSL, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem fricke_branch {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (b : ℕ) :
    (fricke q hq)⁻¹ * upper p hp b * fricke q hq = starBranch q p hp b := by
  apply Subtype.ext
  rw [star_val]
  exact fricke_upper hq _ _ _ _ rfl

theorem star_inv {p : ℕ} (hp : 0 < p) (q b : ℕ) :
    (starBranch q p hp b)⁻¹ = (shear q b)⁻¹ * upper p hp 0 := by
  rw [starBranch, mul_inv_rev, inv_inv]

/-- The inverse representative belongs to the original diagonal right coset. -/
theorem fricke_inv_coset {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (b : ℕ) :
    ∃ γ : SL2R, InGamma0 q γ ∧
      ((fricke q hq)⁻¹ * upper p hp b * fricke q hq)⁻¹ = γ * upper p hp 0 := by
  exact ⟨_, inGamma0_inv (shear_mem q b), by rw [fricke_branch, star_inv]⟩

/-- Weight-zero bad-prime Hecke action in the determinant-one group. -/
theorem hecke_bad {p q : ℕ} (hp : p.Prime) (hd : p ∣ q) (f : ℍ → ℂ) (z : ℍ) :
    heckeOp 0 q p f z = (Real.sqrt p : ℂ)⁻¹ *
      ∑ b ∈ Finset.range p, f (upper p hp.pos b • z) := by
  simp only [heckeOp, bad_divisors hp hd, Finset.sum_singleton, Nat.div_one,
    upper_smul]
  simp [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg (Nat.cast_nonneg p)]

/-- Conjugation acts on every summand with the same index b. -/
theorem hecke_fricke_bad {p q : ℕ} (hq : 0 < q) (hp : p.Prime) (hd : p ∣ q)
    (f : ℍ → ℂ) (z : ℍ) :
    heckeOp 0 q p (fun w ↦ f ((fricke q hq)⁻¹ • w)) (fricke q hq • z) =
    (Real.sqrt p : ℂ)⁻¹ * ∑ b ∈ Finset.range p, f (starBranch q p hp.pos b • z) := by
  rw [hecke_bad hp hd]
  simp only [← mul_smul, ← mul_assoc, fricke_branch]

/-- A concrete residue solving c + d b = 0 mod p. No primality is needed here. -/
theorem residue {p q : ℕ} (hp : 0 < p) (hd : p ∣ q) (a t c d : ℤ)
    (h : a*d - t*(q*c) = 1) :
    ∃ b : ℕ, b < p ∧ ∃ m : ℤ, c + d*b = p*m := by
  obtain ⟨r, hr⟩ := hd
  have hp' : 0 < (p : ℤ) := by exact_mod_cast hp
  let x := -(a*c)
  refine ⟨(x % p).toNat, ?_, -(x / p)*d - t*r*c^2, ?_⟩
  · have hlt := Int.emod_lt_of_pos x hp'
    omega
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg x hp'.ne'), Int.emod_def]
    rw [hr, Nat.cast_mul] at h
    unfold x
    linear_combination -c * h

/-- Every element D⁻¹ γ reduces to one of the displayed representatives on the left. -/
theorem star_cover {q p : ℕ} (hp : 0 < p) (hd : p ∣ q) {g : SL2R} (hg : InGamma0 q g) :
    ∃ b : ℕ, b < p ∧ ∃ δ : SL2R, InGamma0 q δ ∧
      (upper p hp 0)⁻¹ * g = δ * starBranch q p hp b := by
  obtain ⟨M, hM, c, hc⟩ := hg
  have hdet : M 0 0 * M 1 1 - M 0 1 * ((q : ℤ) * c) = 1 := by
    have h : ent g 0 0 * ent g 1 1 - ent g 0 1 * ent g 1 0 = 1 := by
      simpa only [ent, Matrix.det_fin_two] using g.property
    simp only [hM, hc] at h
    exact_mod_cast h
  obtain ⟨b, hb, m, hm⟩ := residue hp hd _ _ _ _ hdet
  have hδ : (M 0 0 + M 0 1 * q * b) * M 1 1 - (p * M 0 1) * (q * m) = 1 := by
    linear_combination hdet + (M 0 1 * q) * hm
  let δ := intSL _ _ _ _ hδ
  refine ⟨b, hb, δ, ?_, ?_⟩
  · refine ⟨!![M 0 0 + M 0 1 * q * b, p * M 0 1; q * m, M 1 1], ?_, by simp⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [δ, intSL, ent]
  · have hm' : (c : ℝ) + M 1 1 * (b : ℝ) = (p : ℝ) * m := by exact_mod_cast hm
    change ∀ i j, g.val i j = (M i j : ℝ) at hM
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, star_val,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, upper, δ, intSL, hM, hc] <;>
      field_simp <;> rw [Real.sq_sqrt (by positivity)]
    all_goals first | ring1 | linear_combination (q : ℝ) * hm'


/-- Distinct residues give distinct left Γ₀(q)-orbits of inverse representatives. -/
theorem star_distinct {q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    {b c : ℕ} (hb : b < p) (hc : c < p) {g : SL2R} (hg : InGamma0 q g)
    (h : starBranch q p hp b = g * starBranch q p hp c) : b = c := by
  obtain ⟨M, hM, m, hm⟩ := hg
  have hs : Real.sqrt p ≠ 0 := by positivity
  change ∀ i j, g.val i j = (M i j : ℝ) at hM
  have hv := congrArg (fun A : SL2R ↦ A.val) h
  change (starBranch q p hp b).val = (g * starBranch q p hp c).val at hv
  rw [Matrix.SpecialLinearGroup.coe_mul, star_val, star_val] at hv
  have h11 := congrArg (fun A ↦ A 1 1) hv
  have h10 := congrArg (fun A ↦ A 1 0) hv
  simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hm] at h11 h10
  have hd : (M 1 1 : ℝ) = 1 := by
    field_simp at h11
    linarith
  rw [hd] at h10
  have he : (c : ℝ) - b = (p : ℝ) * m := by
    field_simp at h10
    rw [Real.sq_sqrt (by positivity)] at h10
    linear_combination h10
  have hei : (c : ℤ) - b = (p : ℤ) * m := by exact_mod_cast he
  rcases lt_trichotomy m 0 with hn | hz | hn
  · have hu : m ≤ -1 := by omega
    have hl := mul_le_mul_of_nonneg_left hu (show 0 ≤ (p : ℤ) by positivity)
    omega
  · rw [hz, mul_zero] at hei
    omega
  · have hl := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega)
      (show 0 ≤ (p : ℤ) by positivity)
    omega

/-- The conjugates are exactly representatives for Γ₀(q) ∖ Γ₀(q) D⁻¹ Γ₀(q). -/
theorem fricke_reps {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (hd : p ∣ q) (A : SL2R) :
    (∃ g h : SL2R, InGamma0 q g ∧ InGamma0 q h ∧ A = g * (upper p hp 0)⁻¹ * h) ↔
    ∃! b : ℕ, b < p ∧ ∃ δ : SL2R, InGamma0 q δ ∧
      A = δ * ((fricke q hq)⁻¹ * upper p hp b * fricke q hq) := by
  simp only [fricke_branch]
  constructor
  · rintro ⟨g, h, hg, hh, rfl⟩
    obtain ⟨b, hb, δ, hδ, he⟩ := star_cover hp hd hh
    have hu : g * (upper p hp 0)⁻¹ * h = g * δ * starBranch q p hp b := by
      rw [mul_assoc, he, mul_assoc]
    refine ⟨b, ⟨hb, g * δ, inGamma0_mul hg hδ, hu⟩, ?_⟩
    rintro c ⟨hc, ε, hε, he'⟩
    apply star_distinct hq hp hc hb (inGamma0_mul (inGamma0_inv hε) (inGamma0_mul hg hδ))
    rw [mul_assoc, ← hu, he', inv_mul_cancel_left]
  · rintro ⟨b, ⟨_, δ, hδ, he⟩, _⟩
    exact ⟨δ, shear q b, hδ, shear_mem q b, by rw [he, starBranch, mul_assoc]⟩

/-- For arbitrary a d = p, both inverses and the Fricke conjugate share one normalization. -/
theorem triangular {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (a b d : ℕ) (had : a * d = p) :
    let s := Real.sqrt p
    ∃ A : SL2R,
      A.val = !![(a : ℝ) / s, (b : ℝ) / s; 0, (d : ℝ) / s] ∧
      (A⁻¹).val = !![(d : ℝ) / s, -((b : ℝ) / s); 0, (a : ℝ) / s] ∧
      ((fricke q hq)⁻¹ * A * fricke q hq).val =
        !![(d : ℝ) / s, 0; -(q : ℝ) * ((b : ℝ) / s), (a : ℝ) / s] ∧
      (((fricke q hq)⁻¹ * A * fricke q hq)⁻¹).val =
        !![(a : ℝ) / s, 0; (q : ℝ) * ((b : ℝ) / s), (d : ℝ) / s] := by
  dsimp only
  have hdet : (!![(a : ℝ) / Real.sqrt p, (b : ℝ) / Real.sqrt p;
      0, (d : ℝ) / Real.sqrt p]).det = 1 := by
    rw [Matrix.det_fin_two]
    change (a : ℝ) / Real.sqrt p * ((d : ℝ) / Real.sqrt p) - (b : ℝ) / Real.sqrt p * 0 = 1
    rw [mul_zero, sub_zero, div_mul_div_comm, ← pow_two, Real.sq_sqrt (by positivity),
      ← Nat.cast_mul, had, div_self (by positivity)]
  let A : SL2R := ⟨_, hdet⟩
  have h := fricke_upper hq A ((a : ℝ) / Real.sqrt p) ((b : ℝ) / Real.sqrt p)
    ((d : ℝ) / Real.sqrt p) rfl
  refine ⟨A, rfl, ?_, h, ?_⟩
  · rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [A]
  · rw [Matrix.SpecialLinearGroup.coe_inv, h, Matrix.adjugate_fin_two]
    simp

#print axioms triangular
#print axioms hecke_fricke_bad
#print axioms fricke_inv_coset
#print axioms star_cover
#print axioms star_distinct
#print axioms fricke_reps
end H13
end R11
end GoldbachBelowTwo.Hydra051.Independent
