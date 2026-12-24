import JournalPoints051
import Signed208
import Infinity208
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane
open MeasureTheory GoldbachBelowTwo.V7Port.Spectral Review208
open GoldbachBelowTwo.Hydra051.FoldPairs
namespace GoldbachBelowTwo.Hydra051.FoldPairs.ReadLine

theorem rad_flip (t y : ℝ) (d : ℤ) : radial (-t) y d = radial t y d := by
  simp only [radial, besselK, Complex.ofReal_neg, mul_neg, neg_mul, Complex.cosh_neg]

private theorem same_pick {p q : ℕ → Prop} (hp : ∃ k, p k) (hq : ∃ k, q k)
    (e : p = q) : Classical.choose hp = Classical.choose hq := by
  cases e
  rfl

theorem height_flip (t : ℝ) : testHeight (-t) = testHeight t := by
  unfold testHeight
  apply same_pick
  funext k
  simp only [rad_flip]

def pt (a : SL2R) (t x : ℝ) : ℍ := a • horizontal (testHeight t) x

def readAt (a : SL2R) (t : ℝ) (d : ℤ) (w : ℍ → ℂ) : ℂ :=
  moment d (fun x => w (pt a t x)) / (2 * measureFactor t) / radial t (testHeight t) d

def dual (a : SL2R) (t : ℝ) (d : ℤ) (W : Submodule ℂ (ℍ → ℂ))
    (hc : ∀ w : W, Continuous (fun x => w.val (pt a t x))) : Module.Dual ℂ W where
  toFun w := readAt a t d w.val
  map_add' w v := by
    have hi (u : W) : IntegrableOn (fun x => u.val (pt a t x) * eAdd (-(d:ℝ)*x))
        (Set.Ioc (0:ℝ) 1) volume := by
      apply (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mp
      refine Continuous.integrableOn_Icc ((hc u).mul ?_)
      unfold eAdd
      fun_prop
    simp only [readAt, moment, Submodule.coe_add, Pi.add_apply, add_mul,
      integral_add (hi w) (hi v), add_div]
  map_smul' c w := by
    simp only [readAt, moment, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_assoc, integral_const_mul, mul_div_assoc]

theorem read_col {q : ℕ} {t : ℝ} (ht : 0 < t) (a : SL2R) {d : ℤ} (hd : d ≠ 0)
    (i : Both q) : col q a d t i = readAt a t d
      (Review205.wave critical i.1 (if i.2 then -t else t)) := by
  let r := if i.2 then -t else t
  have hr : r ≠ 0 := by unfold r; split <;> simp [ht.ne']
  have ek : testHeight r = testHeight t := by unfold r; split <;> simp [height_flip]
  have em : measureFactor r = measureFactor t := by
    unfold r; split <;> simp [measureFactor, mul_neg]
  have er : radial r (testHeight r) d = radial t (testHeight t) d := by
    rw [ek]; unfold r; split <;> simp [rad_flip]
  have el : chartLine critical i.1 a r _ (Nat.cast_pos.mpr (testHeight_pos r)) =
      fun x => Review205.wave critical i.1 r (pt a t x) := by
    funext x
    rw [chartLine, line_nat (testHeight_pos r), ek]
    rfl
  change observe critical i.1 a d r = readAt a t d (Review205.wave critical i.1 r)
  rw [observe, ite_eq_right (not_or.mpr ⟨hd, hr⟩), normalized_moment, el, em, er]
  rfl

open GoldbachBelowTwo.Zhu

theorem right_phase {q : ℕ} (hq : 1 ≤ q) (d : ℤ) (t : ℝ) (i : Both q) :
    col q (sigmaOne q) d t i = eAdd ((d:ℝ)/q) *
      col q 1 d t (chartMap (right_chart hq) i.1, i.2) := by
  exact observe_right critical i.1 (if i.2 then -t else t) hq d

def sampled (a : SL2R) (t : ℝ) (d : ℤ) (w : ℍ → ℂ) (ρ : ℂ) : Prop :=
  moment d (fun x => w (pt a t x)) = ρ * Wzero t (testHeight t) d.natAbs

theorem read_T {a : SL2R} {t : ℝ} {d : ℤ} {w : ℍ → ℂ} {ρ : ℂ} (hd : d ≠ 0)
    (hw : sampled a t d w ρ) : readAt a t d w = fromW d t ρ := by
  have hr := testHeight_ne t hd
  have hc : measureFactor t ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (Real.cosh_pos (Real.pi * t))).ne'
  unfold sampled at hw
  rw [readAt, hw, (signed_W hd t).2, fromW]
  rw [div_right_comm, ← mul_assoc ρ (2 * (Real.sqrt d.natAbs:ℂ)) _, mul_div_cancel_right₀ _ hr]
  field_simp

theorem on_span {a : SL2R} {t : ℝ} {S : Set (ℍ → ℂ)}
    (hc : ∀ w ∈ S, Continuous (fun x => w (pt a t x))) (w : Submodule.span ℂ S) :
    Continuous (fun x => w.val (pt a t x)) := by
  have hs : ∀ f ∈ Submodule.span ℂ S, Continuous (fun x => f (pt a t x)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact hc f hf
    | zero => exact continuous_const
    | add f g hf hg h1 h2 => exact h1.add h2
    | smul c f hf h => exact (continuous_const (y := c)).smul h
  exact hs w.val w.property

def actual (q : ℕ) (t : ℝ) (i : Both q) : ℍ → ℂ :=
  Review205.wave critical i.1 (if i.2 then -t else t)

def gens {m : ℕ} (q : ℕ) (t : ℝ) (U : Fin m → ℍ → ℂ) : Set (ℍ → ℂ) :=
  Set.range U ∪ Set.range (actual q t)

theorem six {q h n m : ℕ} {t : ℝ} (b : Bool) (ht : 0 < t) (hh : 0 < h) (hn : 0 < n)
    (U : Fin m → ℍ → ℂ)
    (ci : ∀ w ∈ gens q t U, Continuous (fun x => w (pt 1 t x)))
    (ca : ∀ w ∈ gens q t U, Continuous (fun x => w (pt (sigmaOne q) t x)))
    (l r : Fin m → ℂ) (s : ℕ → Fin m → ℂ)
    (hl : ∀ i, sampled 1 t h (U i) (l i))
    (hr : ∀ i, sampled (sigmaOne q) t (Review101.idx b n) (U i) (r i))
    (hs : ∀ j i, sampled 1 t (Review101.idx true (j+1)) (U i) (s j i)) :
    let W := Submodule.span ℂ (gens q t U)
    ∃ (u : Fin m → W) (v : Both q → W) (P Q : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W),
      (∀ i, (u i).val = U i) ∧ (∀ i, (v i).val = actual q t i) ∧
      (∀ w : W, P w = readAt 1 t h w.val) ∧
      (∀ w : W, Q w = readAt (sigmaOne q) t (Review101.idx b n) w.val) ∧
      (∀ j (w : W), M j w = readAt 1 t (Review101.idx true (j+1)) w.val) ∧
      (∀ i, P (u i) = fromW h t (l i)) ∧
      (∀ i, Q (u i) = fromW (Review101.idx b n) t (r i)) ∧
      (∀ j i, M j (u i) = fromW (Review101.idx true (j+1)) t (s j i)) ∧
      (∀ i, P (v i) = col q 1 h t i) ∧
      (∀ i, Q (v i) = col q (sigmaOne q) (Review101.idx b n) t i) ∧
      (∀ j i, M j (v i) = col q 1 (Review101.idx true (j+1)) t i) := by
  let W := Submodule.span ℂ (gens q t U)
  let u : Fin m → W := fun i => ⟨U i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let v : Both q → W := fun i => ⟨actual q t i, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩
  have dh : (h:ℤ) ≠ 0 := by positivity
  have dn : Review101.idx b n ≠ 0 := by cases b <;> simp [Review101.idx, hn.ne']
  have ds (j : ℕ) : Review101.idx true (j+1) ≠ 0 := by
    change -(((j + 1 : ℕ) : ℤ)) ≠ 0
    exact neg_ne_zero.mpr (by positivity)
  have fv (a : SL2R) {d : ℤ} (hd : d ≠ 0) (i : Both q) :
      readAt a t d (v i).val = col q a d t i := (read_col ht a hd i).symm
  exact ⟨u, v, dual 1 t h W (on_span ci), dual (sigmaOne q) t (Review101.idx b n) W (on_span ca),
    fun j => dual 1 t (Review101.idx true (j+1)) W (on_span ci),
    fun i => rfl, fun i => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun i => read_T dh (hl i), fun i => read_T dn (hr i),
    fun j i => read_T (ds j) (hs j i), fv 1 dh, fv _ dn, fun j => fv 1 (ds j)⟩

#print axioms on_span
#print axioms read_T
#print axioms right_phase
#print axioms six
#print axioms height_flip
#print axioms dual
#print axioms read_col
end GoldbachBelowTwo.Hydra051.FoldPairs.ReadLine
