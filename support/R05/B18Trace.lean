import Page151

/-! Geometry at the Fricke chart for both signs of T17, Theorem 2.3, p. 151. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000

noncomputable section
open scoped Classical ComplexConjugate ContDiff
open Filter Set
open GoldbachBelowTwo.Spectral.R1

namespace GoldbachBelowTwo.Hydra051.Independent.B18
open Geometry17 Article4

variable {f g : ℝ → ℂ}

theorem test_add (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    FoldPairs.test (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩

theorem test_smul (a : ℂ) (hf : FoldPairs.test f) : FoldPairs.test (a • f) := by
  change FoldPairs.test ((fun _ : ℝ ↦ a) * f)
  exact ⟨contDiff_const.mul hf.1, hf.2.1.mul_left,
    (tsupport_mul_subset_right (f := fun _ : ℝ ↦ a) (g := f)).trans hf.2.2⟩

variable (q : ℕ) (b : Bool) (h n : ℕ)

/-- No support hypotheses are required at a fixed cutoff. -/
theorem arithmetic_add (f g : ℝ → ℂ) (j : ℕ) :
    arithmetic q b h n (f + g) j = arithmetic q b h n f j + arithmetic q b h n g j := by
  simp only [arithmetic, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem arithmetic_smul (a : ℂ) (f : ℝ → ℂ) (j : ℕ) :
    arithmetic q b h n (a • f) j = a * arithmetic q b h n f j := by
  simp only [arithmetic, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

section
variable [NeZero q]

/-- The common cutoff can be chosen simultaneously for the two signs. -/
theorem eventually_delta (hf : FoldPairs.test f) :
    ∀ᶠ j in atTop, ∀ s : Bool, arithmetic q s h n f j = deltaSide q s h n hf := by
  filter_upwards [stabilizes q h n hf] with j hj
  intro s
  exact (hj s).trans (printed_side q s h n hf)

/-- Intersect three tails. The sum may lose any part of either support. -/
theorem deltaSide_add (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    deltaSide q b h n (test_add hf hg) = deltaSide q b h n hf + deltaSide q b h n hg := by
  obtain ⟨j, js, jf, jg⟩ := ((eventually_delta q h n (test_add hf hg)).and
    ((eventually_delta q h n hf).and (eventually_delta q h n hg))).exists
  rw [← js b, ← jf b, ← jg b, arithmetic_add]

/-- Includes the zero scalar, which can remove the whole support. -/
theorem deltaSide_smul (a : ℂ) (hf : FoldPairs.test f) :
    deltaSide q b h n (test_smul a hf) = a * deltaSide q b h n hf := by
  obtain ⟨j, js, jf⟩ := ((eventually_delta q h n (test_smul a hf)).and
    (eventually_delta q h n hf)).exists
  rw [← js b, ← jf b, arithmetic_smul]

/-- The original test predicate, bundled so that finite superpositions are available. -/
def tests : Submodule ℂ (ℝ → ℂ) where
  carrier := {u | FoldPairs.test u}
  add_mem' := fun ha hb ↦ test_add ha hb
  smul_mem' := fun a _ ha ↦ test_smul a ha
  zero_mem' := by
    change FoldPairs.test (fun _ : ℝ ↦ (0 : ℂ))
    have he : tsupport (fun _ : ℝ ↦ (0 : ℂ)) = ∅ := by
      simp [tsupport, Function.support]
    refine ⟨contDiff_const, ?_, by rw [he]; exact Set.empty_subset _⟩
    change IsCompact (tsupport (fun _ : ℝ ↦ (0 : ℂ)))
    rw [he]
    exact isCompact_empty

def deltaLinear : tests →ₗ[ℂ] ℂ where
  toFun u := deltaSide q b h n u.property
  map_add' u v := deltaSide_add q b h n u.property v.property
  map_smul' a u := deltaSide_smul q b h n a u.property

end

open GoldbachBelowTwo.Spectral

theorem phase_conj {c : ℕ} [NeZero c] (u : ZMod c) :
    conj (ePhase c u) = ePhase c (-u) := by
  have he : ∀ v : ZMod c, ePhase c v = ZMod.stdAddChar v := by
    intro v
    rw [ePhase, ZMod.stdAddChar_apply, ZMod.toCircle_apply, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast, mul_div_assoc]
  rw [he, he, AddChar.map_neg_eq_conj]

private theorem inv_neg_unit {c : ℕ} {u : ZMod c} (hu : IsUnit u) :
    (-u)⁻¹ = -(u⁻¹) := by
  exact left_inv_eq_right_inv (ZMod.inv_mul_of_unit _ hu.neg)
    (by rw [neg_mul_neg, ZMod.mul_inv_of_unit _ hu])

/-- Negation permutes the reduced residue representatives, including modulus one. -/
theorem poissonKl_conj {q c : ℕ} (hc : 0 < c) (hd : c.Coprime q) (m l : ℤ) :
    conj (poissonKl l q c m) = poissonKl l q c m := by
  let : NeZero c := ⟨hc.ne'⟩
  let S := (Finset.range c).filter (fun x ↦ x.Coprime c)
  let r : ℕ → ℕ := fun x ↦ (-(x : ZMod c)).val
  have hr (x : ℕ) : (r x : ZMod c) = -(x : ZMod c) := ZMod.natCast_zmod_val _
  have mem : ∀ x ∈ S, r x ∈ S := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [← ZMod.isUnit_iff_coprime, hr]
    exact ((ZMod.isUnit_iff_coprime x c).mpr (Finset.mem_filter.mp hx).2).neg
  have inv : ∀ x ∈ S, r (r x) = x := by
    intro x hx
    change (-(r x : ZMod c)).val = x
    rw [hr, neg_neg, ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)]
  unfold poissonKl
  rw [map_sum]
  refine Finset.sum_nbij' r r mem mem inv inv ?_
  intro x hx
  have hu : IsUnit ((q : ZMod c) * (x : ZMod c)) :=
    ((ZMod.isUnit_iff_coprime q c).mpr hd.symm).mul
      ((ZMod.isUnit_iff_coprime x c).mpr (Finset.mem_filter.mp hx).2)
  rw [phase_conj, Nat.cast_mul, Nat.cast_mul, hr, mul_neg, mul_neg, inv_neg_unit hu,
    mul_neg, neg_add]

/-- Complex conjugation of the entire truncated functional fixes the sign. -/
theorem arithmetic_conj (f : ℝ → ℂ) (j : ℕ) :
    conj (arithmetic q b h n f j) = arithmetic q b h n (fun x ↦ conj (f x)) j := by
  unfold arithmetic
  rw [map_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨hcj, hd⟩ := Finset.mem_filter.mp hc
  rw [map_mul, map_div₀, Complex.conj_ofReal, poissonKl_conj (Finset.mem_Icc.mp hcj).1 hd]

theorem arithmetic_real (f : ℝ → ℂ) (j : ℕ) (hr : ∀ x, (f x).im = 0) :
    (arithmetic q b h n f j).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [arithmetic_conj, show (fun x ↦ conj (f x)) = f from
    funext fun x ↦ Complex.conj_eq_iff_im.mpr (hr x)]

variable [NeZero q]

/-- Real values on the open ray suffice. Inactive points evaluate to zero. -/
theorem deltaSide_real (hf : FoldPairs.test f) (hr : ∀ x > 0, (f x).im = 0) :
    (deltaSide q b h n hf).im = 0 := by
  obtain ⟨j, hj⟩ := (eventually_delta q h n hf).exists
  rw [← hj b]
  apply arithmetic_real
  intro x
  by_cases hx : f x = 0
  · simp [hx]
  exact hr x (hf.2.2 (subset_tsupport f hx))

omit [NeZero q] in
/-- Continuous real-linear postcomposition cannot enlarge the test support. -/
theorem test_post (L : ℂ →L[ℝ] ℂ) (hf : FoldPairs.test f) :
    FoldPairs.test (fun x ↦ L (f x)) := by
  have hs : tsupport (fun x ↦ L (f x)) ⊆ tsupport f := by
    apply closure_mono
    intro x hx h
    exact hx (show L (f x) = 0 by rw [h, map_zero])
  exact ⟨L.contDiff.comp hf.1, hf.2.1.mono' ((subset_tsupport _).trans hs), hs.trans hf.2.2⟩

omit [NeZero q] in
theorem test_conj (hf : FoldPairs.test f) : FoldPairs.test (fun x ↦ conj (f x)) :=
  test_post Complex.conjCLE.toContinuousLinearMap hf

theorem deltaSide_conj (hf : FoldPairs.test f) :
    conj (deltaSide q b h n hf) = deltaSide q b h n (test_conj hf) := by
  obtain ⟨j, jf, jc⟩ := ((eventually_delta q h n hf).and
    (eventually_delta q h n (test_conj hf))).exists
  rw [← jf b, ← jc b, arithmetic_conj]

omit [NeZero q] in
theorem test_re (hf : FoldPairs.test f) : FoldPairs.test (fun x ↦ ((f x).re : ℂ)) :=
  test_post (Complex.ofRealCLM.comp Complex.reCLM) hf

omit [NeZero q] in
theorem test_im (hf : FoldPairs.test f) : FoldPairs.test (fun x ↦ ((f x).im : ℂ)) :=
  test_post (Complex.ofRealCLM.comp Complex.imCLM) hf

/-- Recover the complex geometric value from two real-valued tests. -/
theorem deltaSide_split (hf : FoldPairs.test f) :
    deltaSide q b h n hf =
      deltaSide q b h n (test_re hf) + Complex.I * deltaSide q b h n (test_im hf) := by
  let u : tests := ⟨fun x ↦ ((f x).re : ℂ), test_re hf⟩
  let v : tests := ⟨fun x ↦ ((f x).im : ℂ), test_im hf⟩
  have e : (⟨f, hf⟩ : tests) = u + Complex.I • v := by
    apply Subtype.ext
    funext x
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have H := congrArg (deltaLinear q b h n) e
  rw [map_add, map_smul] at H
  exact H

#print axioms deltaSide_conj
#print axioms deltaSide_split
#print axioms arithmetic_add
#print axioms arithmetic_smul
#print axioms deltaSide_add
#print axioms deltaSide_smul
#print axioms deltaLinear
#print axioms poissonKl_conj
#print axioms arithmetic_conj
#print axioms arithmetic_real
#print axioms deltaSide_real

end GoldbachBelowTwo.Hydra051.Independent.B18
