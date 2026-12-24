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

namespace I15
open H11 GoodOp
open scoped Manifold Pointwise
open Matrix ConjAct

local notation "Q₁" => Function.Periodic.qParam 1

variable {p q : ℕ} {f : ℍ → ℂ} {c : ℕ → ℂ}

/-- A convergent width-one expansion, including the constant term. -/
def expansion (f : ℍ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n ↦ c n * Q₁ z ^ n) (f z)

theorem chart {σ : SL2R} {k : ℕ} (hf : IsHoloCuspForm q k f)
    (hs : IsScalingMatrix q σ) :
    MDiff (slashH σ k f) ∧ expansion (slashH σ k f)
      (fun n ↦ PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH σ k f))) := by
  obtain ⟨F, rfl⟩ := hf
  let G := CuspForm.translate F (SpecialLinearGroup.toGL σ)
  have he : (G : ℍ → ℂ) = slashH σ k F :=
    (CuspForm.coe_translate _ _).trans (slash_as_translate _ _ _)
  have hp := chart_period hs
  have : Fact (IsCusp OnePoint.infty (toConjAct (SpecialLinearGroup.toGL σ)⁻¹ • gammaGL q)) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hp⟩
  rw [← he]
  exact ⟨CuspFormClass.holo G, ModularForm.hasSum_qExpansion G one_pos hp⟩

theorem expansion.coeff (hf : expansion f c) (hd : MDiff f) (n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 f) = c n := by
  have hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) ((1 : ℝ) : ℂ) := by
    apply UpperHalfPlane.periodic_comp_ofComplex
    intro z
    have he : Q₁ ((1 : ℝ) +ᵥ z : ℍ) = Q₁ z := by
      simp only [UpperHalfPlane.coe_vadd, Function.Periodic.qParam, Complex.ofReal_one, div_one]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 + (z : ℂ)) =
        2 * Real.pi * Complex.I * z + 2 * Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact (hf ((1 : ℝ) +ᵥ z)).unique (by rw [he]; exact hf z)
  have hb := UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion (f := f) (c := c) one_pos hf
  have ha := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hd hb
  exact (UpperHalfPlane.qExpansion_coeff_unique (⟨f, hd.continuous⟩ : C(ℍ, ℂ))
    (c := c) one_pos ha hf n).symm

theorem down (hp : 0 < p) (hf : expansion f c) :
    expansion (fun z ↦ f (affineMap p 0 1 z))
      (fun n ↦ if p ∣ n then c (n / p) else 0) := by
  intro z
  have inj : Function.Injective (fun n ↦ p * n) := fun _ _ h ↦ Nat.mul_left_cancel hp h
  rw [← inj.hasSum_iff (fun n hn ↦ by
    have h : ¬p ∣ n := fun ⟨i, e⟩ ↦ hn ⟨i, e.symm⟩
    simp [h])]
  have he : Q₁ (affineMap p 0 1 z) = Q₁ z ^ p := by
    simp only [Function.Periodic.qParam, affineMap, hp, one_pos, and_self, dite_true,
      Nat.cast_one, Nat.cast_zero, add_zero, div_one, Complex.ofReal_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  refine (hf (affineMap p 0 1 z)).congr_fun ?_
  intro n
  simp [Function.comp_apply, he, pow_mul, Nat.mul_div_cancel_left _ hp]

theorem roots (hp : 0 < p) (n : ℕ) :
    ∑ b ∈ Finset.range p, (Complex.exp (2 * Real.pi * Complex.I / p) ^ n) ^ b =
      if p ∣ n then (p : ℂ) else 0 := by
  have hr := Complex.isPrimitiveRoot_exp p hp.ne'
  split
  · rename_i h
    simp [(hr.pow_eq_one_iff_dvd n).mpr h]
  · rename_i h
    apply mul_right_cancel₀ (sub_ne_zero.mpr (mt (hr.pow_eq_one_iff_dvd n).mp h))
    rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, hr.pow_eq_one, one_pow, sub_self, zero_mul]

theorem up (hp : 0 < p) (hf : expansion f c) :
    expansion (fun z ↦ ∑ b ∈ Finset.range p, f (affineMap 1 b p z))
      (fun n ↦ (p : ℂ) * c (p*n)) := by
  intro z
  let E := Complex.exp (2 * Real.pi * Complex.I / p)
  let A := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / p)
  have ha : A ^ p = Q₁ z := by
    unfold A Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, Complex.ofReal_one, div_one,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne' : (p : ℂ) ≠ 0)]
  have he (b : ℕ) : Q₁ (affineMap 1 b p z) = A * E ^ b := by
    simp only [Function.Periodic.qParam, affineMap, hp, one_pos, and_self, dite_true,
      Nat.cast_one, one_mul, Complex.ofReal_one, div_one, A, E, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    ring
  have h := hasSum_sum (s := Finset.range p) (fun b _ ↦ hf (affineMap 1 b p z))
  have t : HasSum (fun n ↦ c n * A ^ n * (if p ∣ n then (p : ℂ) else 0))
      (∑ b ∈ Finset.range p, f (affineMap 1 b p z)) := by
    refine h.congr_fun ?_
    intro n
    rw [← roots hp n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [he, mul_pow, ← pow_mul, Nat.mul_comm n b, pow_mul, mul_assoc]
  have inj : Function.Injective (fun n ↦ p * n) := fun _ _ h ↦ Nat.mul_left_cancel hp h
  have u := (inj.hasSum_iff (f := fun n ↦ c n * A ^ n * (if p ∣ n then (p : ℂ) else 0))
    (fun n hn ↦ by
      have d : ¬p ∣ n := fun ⟨i, e⟩ ↦ hn ⟨i, e.symm⟩
      simp [d])).mpr t
  refine u.congr_fun ?_
  intro n
  simp only [Function.comp_apply, pow_mul, ha, dvd_mul_right, ite_true]
  ring

theorem expansion.smul (hf : expansion f c) (a : ℂ) :
    expansion (fun z ↦ a * f z) (fun n ↦ a * c n) := by
  intro z
  simpa only [mul_assoc] using (hf z).mul_left a

theorem expansion.add {g : ℍ → ℂ} {d : ℕ → ℂ} (hf : expansion f c) (hg : expansion g d) :
    expansion (fun z ↦ f z + g z) (fun n ↦ c n + d n) := by
  intro z
  simpa only [add_mul] using (hf z).add (hg z)

theorem hecke_coeff (k : ℤ) (q : ℕ) (hp : p.Prime) (hf : expansion f c)
    (hd : MDiff f) (n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (heckeOp k q p f)) =
    outer k p * (if p ∣ q then GoodOp.factor k p * ((p : ℂ) * c (p*n))
      else (if p ∣ n then c (n/p) else 0) + GoodOp.factor k p * ((p : ℂ) * c (p*n))) := by
  have u := (up hp.pos hf).smul (GoodOp.factor k p)
  have hD := HolAnalytic48.heckeOp_mdifferentiable k q p hd
  by_cases bad : p ∣ q
  · rw [ite_eq_left bad]
    have he : heckeOp k q p f = fun z ↦ outer k p *
        (GoodOp.factor k p * ∑ b ∈ Finset.range p, f (affineMap 1 b p z)) := by
      funext z
      simp only [heckeOp, H13.bad_divisors hp bad, Finset.sum_singleton, Nat.div_one,
        outer, GoodOp.factor, Finset.mul_sum]
    rw [he] at hD ⊢
    exact (u.smul (outer k p)).coeff hD n
  · rw [ite_eq_right bad]
    have he := funext (Forum40.two_terms hp (hp.coprime_iff_not_dvd.mpr bad) k f)
    rw [he] at hD ⊢
    exact (((down hp.pos hf).add u).smul (outer k p)).coeff hD n

theorem up_factor (k : W) (hp : 0 < p) :
    outer k.val p * GoodOp.factor k.val p * (p : ℂ) = H11.scale k p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  unfold outer GoodOp.factor H11.scale
  rw [Int.cast_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_natCast p,
    ← Complex.ofReal_mul, ← Real.rpow_add hp']
  rw [show -(((k.val : ℝ) - 1) / 2) = ((k.val : ℝ) - 1) / 2 + -(k.val : ℝ) + 1 by ring,
    Real.rpow_add hp' _ (1 : ℝ), Real.rpow_one]

theorem down_factor (k : W) {n : ℕ} (hp : 0 < p) (hn : p ∣ n) :
    H11.scale k n * outer k.val p = H11.scale k (n/p) := by
  have h : H11.scale k p * outer k.val p = 1 := by
    unfold H11.scale outer
    rw [Int.cast_natCast, ← Complex.ofReal_mul, ← Real.rpow_add (by exact_mod_cast hp : (0:ℝ) < p),
      neg_add_cancel, Real.rpow_zero, Complex.ofReal_one]
  have he : H11.scale k n = H11.scale k p * H11.scale k (n / p) := by
    rw [← H11.scale_mul, Nat.mul_div_cancel' hn]
  rw [he, mul_right_comm, h, one_mul]

variable {H : HolData} {σ : SL2R}

/-- The Hecke transform is applied to the function in the given chart.
The column is normalized at n, also for primes dividing the level. -/
theorem col_hecke (hp : p.Prime) (hs : IsScalingMatrix q σ)
    (k : W) (i : Ix H k) (hf : IsHoloCuspForm q k.val (H.form k.val i)) (n : ℕ) :
    H11.scale k n * PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
      (heckeOp k.val q p (slashH σ k.val (H.form k.val i)))) =
    H11.col H σ k (p*n) i + PrimeStep.lower q p n (fun m ↦ H11.col H σ k m i) := by
  obtain ⟨hd, he⟩ := chart hf hs
  rw [hecke_coeff _ _ hp he hd]
  change H11.scale k n * (outer k.val p *
    (if p ∣ q then GoodOp.factor k.val p * ((p : ℂ) * P39.slashCoeff H σ k i (p*n))
      else (if p ∣ n then P39.slashCoeff H σ k i (n/p) else 0) +
        GoodOp.factor k.val p * ((p : ℂ) * P39.slashCoeff H σ k i (p*n)))) = _
  have U (x : ℂ) : H11.scale k n * (outer k.val p *
      (GoodOp.factor k.val p * ((p : ℂ) * x))) = H11.scale k (p*n) * x := by
    rw [← mul_assoc (outer _ _) _ _, ← mul_assoc (outer _ _ * _) _ _, up_factor k hp.pos,
      H11.scale_mul k p n]
    ring
  unfold PrimeStep.lower H11.col
  by_cases hq : p ∣ q
  · rw [ite_eq_left hq, ite_eq_left hq, U, add_zero]
  rw [ite_eq_right hq, ite_eq_right hq, mul_add, mul_add, U, add_comm]
  split
  · rename_i h
    rw [← mul_assoc, down_factor k hp.pos h]
  · rw [mul_zero, mul_zero]

theorem coeff_row_iff (hp : p.Prime) (hs : IsScalingMatrix q σ)
    (k : W) (i : Ix H k) (hf : IsHoloCuspForm q k.val (H.form k.val i))
    {n : ℕ} (hn : 0 < n) (v : Ix H k → ℂ) :
    (PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
      (heckeOp k.val q p (slashH σ k.val (H.form k.val i)))) =
      ∑ j, v j * P39.slashCoeff H σ k j n) ↔
    (H11.col H σ k (p*n) i + PrimeStep.lower q p n (fun m ↦ H11.col H σ k m i) =
      ∑ j, v j * H11.col H σ k n j) := by
  have h : H11.scale k n ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn : 0 < (n : ℝ)) _).ne'
  rw [← mul_right_inj' h, col_hecke hp hs k i hf n, Finset.mul_sum]
  simp only [H11.col, mul_left_comm]

/-- Exact coefficient version of HolAction. The shared matrix keeps its
original dependence on p, h, n and k in both directions. -/
theorem holAction_iff [NeZero q] (a : B2.AreaHol q H) :
    Moves.HolAction q H ↔
    ∀ (p h n : ℕ), p.Prime → 0 < h → 0 < n → ∀ k : W,
      ∃ M : Matrix (Ix H k) (Ix H k) ℂ,
        (∀ i, PowerSeries.coeff h (UpperHalfPlane.qExpansion 1
          (heckeOp k.val q p (slashH 1 k.val (H.form k.val i)))) =
          ∑ j, M i j * P39.slashCoeff H 1 k j h) ∧
        (∀ j, PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
          (heckeOp k.val q p (slashH (fricke q (NeZero.pos q)) k.val (H.form k.val j)))) =
          ∑ i, conj (M i j) * P39.slashCoeff H (fricke q (NeZero.pos q)) k i n) := by
  unfold Moves.HolAction
  refine forall_congr' fun p ↦ forall_congr' fun h ↦ forall_congr' fun n ↦
    forall_congr' fun hp ↦ forall_congr' fun hh ↦ forall_congr' fun hn ↦ forall_congr' fun k ↦ ?_
  have L := fun i ↦ coeff_row_iff (H := H) hp (charts (NeZero.pos q)).1 k i ((a k).1 i) hh
  have R := fun j ↦ coeff_row_iff (H := H) hp (B7.scalingW (NeZero.pos q)) k j ((a k).1 j) hn
  by_cases bad : p ∣ q
  · rw [ite_eq_left bad, Moves.UpDual]
    refine exists_congr fun M ↦ and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
    · simpa only [PrimeStep.lower, bad, ite_true, add_zero] using (L i (fun j ↦ M i j)).symm
    · simpa only [PrimeStep.lower, bad, ite_true, add_zero] using (R j (fun i ↦ conj (M i j))).symm
  · rw [ite_eq_right bad, H11.Dual]
    refine exists_congr fun M ↦ and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
    · simpa only [PrimeStep.lower, bad, ite_false, H11.step] using (L i (fun j ↦ M i j)).symm
    · simpa only [PrimeStep.lower, bad, ite_false, H11.step] using (R j (fun i ↦ conj (M i j))).symm

/-- A functional identity in the chart implies the corresponding equality
of actual q-expansion coefficients. -/
theorem coeff_of_transform (a : B2.AreaHol q H) (hs : IsScalingMatrix q σ)
    (p : ℕ) (k : W) (i : Ix H k) (v : Ix H k → ℂ)
    (ht : ∀ z, heckeOp k.val q p (slashH σ k.val (H.form k.val i)) z =
      ∑ j, v j * slashH σ k.val (H.form k.val j) z) (n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
      (heckeOp k.val q p (slashH σ k.val (H.form k.val i)))) =
      ∑ j, v j * P39.slashCoeff H σ k j n := by
  have h := fun j ↦ chart ((a k).1 j) hs
  have e : expansion (heckeOp k.val q p (slashH σ k.val (H.form k.val i)))
      (fun m ↦ ∑ j, v j * P39.slashCoeff H σ k j m) := by
    intro z
    rw [ht z]
    simpa only [P39.slashCoeff, Finset.sum_mul] using
      hasSum_sum (s := Finset.univ) (fun j _ ↦ ((h j).2.smul (v j)) z)
  exact e.coeff (HolAnalytic48.heckeOp_mdifferentiable _ _ _ (h i).1) n

/-- Functional matrix action on the two charts suffices for the R11 recurrence. -/
theorem holAction_of_transform [NeZero q] (a : B2.AreaHol q H)
    (ht : ∀ p : ℕ, p.Prime → ∀ k : W, ∃ M : Matrix (Ix H k) (Ix H k) ℂ,
      (∀ i z, heckeOp k.val q p (slashH 1 k.val (H.form k.val i)) z =
        ∑ j, M i j * slashH 1 k.val (H.form k.val j) z) ∧
      (∀ j z, heckeOp k.val q p (slashH (fricke q (NeZero.pos q)) k.val (H.form k.val j)) z =
        ∑ i, conj (M i j) * slashH (fricke q (NeZero.pos q)) k.val (H.form k.val i) z)) :
    Moves.HolAction q H := by
  apply (holAction_iff a).mpr
  intro p h n hp _ _ k
  obtain ⟨M, L, R⟩ := ht p hp k
  exact ⟨M, fun i ↦ coeff_of_transform a (charts (NeZero.pos q)).1 p k i (fun j ↦ M i j) (L i) h,
    fun j ↦ coeff_of_transform a (B7.scalingW (NeZero.pos q)) p k j (fun i ↦ conj (M i j)) (R j) n⟩

#print axioms hecke_coeff
#print axioms col_hecke
#print axioms coeff_row_iff
#print axioms holAction_iff
#print axioms coeff_of_transform
#print axioms holAction_of_transform
end I15
end R12
end GoldbachBelowTwo.Hydra051.Independent
