import PrincipalRoot051
import EKSeparation051
import FiniteS200

/-! # Same-sign continuous transfer at infinity, before holomorphic calibration

Only the opposite-sign windows are used. The two finite row types may be unrelated.
The optional `Both` specialization reads the second positive column at `1`, not at
`sigmaOne z`. No same-sign trace, area formula or choice of a measurable basis is used.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open scoped Classical ComplexConjugate UpperHalfPlane MatrixGroups
open Filter MeasureTheory GoldbachBelowTwo.V7Port.Spectral Audit236
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
open RaySum

variable {T F : Maa} {z h l : ℕ} {X Y : Type} {t : ℝ}

/-- A single conull set for all negative columns, with the EK tests already supplied. -/
theorem Windows.continuous_all {A B : ℕ → ℝ → ℂ} (cmp : Windows T F h A B) :
    ∀ᵐ t ∂plusMeasure, ∀ j, A j t = B j t :=
  ae_all_iff.mpr fun j ↦ (cmp j).continuous_eq EKLimit.compact_approx

/-- The kernel-vector data in `PrintedRoot051`. The two zero-mode coefficients are free. -/
def ContRay (z : ℕ) (t : ℝ) (w : ℍ → ℂ) : Prop :=
  (∀ y : ℍ, w (rayGamma z • y) = w y) ∧
  (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w) (y : ℂ)) ∧
  ∃ (c : ℕ → ℂ) (p r : ℂ) (M C : ℝ),
    Chart 1 c (besselK ((t : ℂ) * Complex.I)) (1/2 + (t : ℂ) * Complex.I)
      (1/2 - (t : ℂ) * Complex.I) p r w ∧
    ∀ i : ℕ, i ≠ 0 → ‖c i‖ ≤ C * (i : ℝ) ^ (M + 1/2)

/-- No separate separation, horizontal derivative, inversion or Mellin premise. -/
theorem ContRay.zero (hz : 0 < z) {w : ℍ → ℂ} (hw : ContRay z t w) : w = 0 := by
  obtain ⟨inv, diff, c, p, r, M, C, ch, growth⟩ := hw
  have hs := twists_of_raw (M := M) (c := c) (x := M+2) z 1 ⟨C, growth⟩ (by linarith)
  exact zero_of_chart_mobius (by norm_num [Complex.mul_re]) (by norm_num [Complex.mul_re])
    ch (by norm_num) (principal_horizontal hz 1 t ch diff growth)
    (principal_horizontal hz (-1) t ch diff growth) (radialTail_besselK _) hs.1 inv diff

/-- Common readings of only the right column and negative columns, on actual functions.
No common left functional is needed: the fixed left weights already occur in the windows. -/
def ContIIAt (z : ℕ) (t : ℝ) (R : X → ℂ) (S : Y → ℂ)
    (N : ℕ → X → ℂ) (O : ℕ → Y → ℂ) : Prop :=
  ∃ (W : Submodule ℂ (ℍ → ℂ)) (u : X → W) (v : Y → W)
      (Q : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W),
    (∀ w : W, (∀ j, M j w = 0) → ContRay z t w.val) ∧
    (∀ i, Q (u i) = R i) ∧ (∀ i, Q (v i) = S i) ∧
    (∀ j i, M j (u i) = N j i) ∧ (∀ j i, M j (v i) = O j i)

section Tables
variable [Fintype X] [Fintype Y] {L R : ℝ → X → ℂ} {K S : ℝ → Y → ℂ}
  {N : ℕ → ℝ → X → ℂ} {O : ℕ → ℝ → Y → ℂ}

/-- Weak algebraic form: the negative kernel need only be killed by this one reading. -/
theorem contII_kernel {W : Type*} [AddCommGroup W] [Module ℂ W]
    (u : X → W) (v : Y → W) (a : X → ℂ) (b : Y → ℂ)
    (Q : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W)
    (ker : ∀ w : W, (∀ j, M j w = 0) → Q w = 0)
    (neg : ∀ j, ∑ i, conj (a i) * M j (u i) = ∑ i, conj (b i) * M j (v i)) :
    ∑ i, conj (a i) * Q (u i) = ∑ i, conj (b i) * Q (v i) := by
  have hd := ker ((∑ i, conj (a i) • u i) - ∑ i, conj (b i) • v i) (by
    intro j
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, neg j, sub_self])
  simpa only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] using hd

/-- Any two actual folded tables, at one good spectral point. -/
theorem ContIIAt.transfer (hz : 0 < z)
    (rows : ContIIAt z t (R t) (S t) (fun j ↦ N j t) (fun j ↦ O j t))
    (neg : ∀ j, product L (N j) t = product K (O j) t) : product L R t = product K S t := by
  obtain ⟨W, u, v, Q, M, charts, qu, qv, mu, mv⟩ := rows
  have ker (w : W) (hw : ∀ j, M j w = 0) : Q w = 0 := by
    have e : w = 0 := Subtype.ext ((charts w hw).zero hz)
    rw [e, map_zero]
  have he := contII_kernel u v (L t) (K t) Q M ker (by
    intro j
    simpa only [mu, mv, product] using neg j)
  simpa only [qu, qv, product] using he

/-- The two-paper version: `L,K` are the two left `I,h` columns, `R,S` the two
`I,l` columns. Only the `I,-(j+1)` columns `N,O` occur in the comparison. -/
theorem Windows.contII
    (cmp : Windows T F h (fun j ↦ product L (N j)) (fun j ↦ product K (O j)))
    (hz : 0 < z) (rows : ∀ᵐ t : ℝ, 0 < t →
      ContIIAt z t (R t) (S t) (fun j ↦ N j t) (fun j ↦ O j t)) :
    product L R =ᵐ[plusMeasure] product K S := by
  filter_upwards [cmp.continuous_all, (ae_restrict_iff' measurableSet_Ioi).mpr rows] with t e r
  exact ContIIAt.transfer (N := N) (O := O) hz r e
end Tables

/-- Folded `I,I` density for the standard sources; in particular *not* `density z false`. -/
def sameII (z h l : ℕ) (t : ℝ) : ℂ :=
  ∑' i : Both z, conj (col z 1 h t i) * col z 1 l t i

/-- Exactly the comparison of `PrintedRoot051`. This requires the `I,l` readout instead
of the root's right-cusp readout. Finiteness follows from the level, without BM. -/
theorem Windows.contII_infinity [Fintype X] {L R : ℝ → X → ℂ} {N : ℕ → ℝ → X → ℂ}
    (cmp : Windows T F h (fun j ↦ product L (N j)) (infinityCol z h)) (hz : 0 < z)
    (rows : ∀ᵐ t : ℝ, 0 < t → ContIIAt z t (R t) (col z 1 l t) (fun j ↦ N j t)
      (fun j ↦ col z 1 (Review101.idx true (j+1)) t)) :
    product L R =ᵐ[plusMeasure] sameII z h l := by
  let : Finite (Review205.Seeds z) := Review200.PrintedRaw.finite_seeds hz
  let : Fintype (Review205.Seeds z) := Fintype.ofFinite _
  let O := fun j : ℕ ↦ col z 1 (Review101.idx true (j+1))
  have e : infinityCol z h = fun j ↦ product (col z 1 h) (O j) := by
    funext j t
    rw [infinityCol, tsum_fintype]; rfl
  rw [e] at cmp
  have he : sameII z h l = product (col z 1 h) (col z 1 l) := by
    funext t
    rw [sameII, tsum_fintype]; rfl
  rw [he]
  exact cmp.contII hz rows

/-- Cancel at every finite cap before passing to any limit. This asserts equality of
Lebesgue integrals, not finiteness of a trace; no integrability is inferred here. -/
theorem contII_cap {A B : ℝ → ℂ} (he : A =ᵐ[plusMeasure] B) (f : ℝ → ℂ) (J : ℝ) :
    (1 / (4 * Real.pi) : ℂ) * ∫ t in Set.Ioc (0 : ℝ) J, A t * Scalar208.kernel false f t =
    (1 / (4 * Real.pi) : ℂ) * ∫ t in Set.Ioc (0 : ℝ) J, B t * Scalar208.kernel false f t := by
  apply congrArg ((1 / (4 * Real.pi) : ℂ) * ·)
  apply integral_congr_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at he
  filter_upwards [he] with t ht htJ using congrArg (· * Scalar208.kernel false f t) (ht htJ.1)

/-! Direct variant for the original two tables. Keep a witness of an actual function
for each coefficient sequence, rather than assume common duals on a space of functions. -/
open Review207.Budget.Fold.Journal (spec)
open Review200.PrintedRaw (poly)

/-- The coefficients are *bare* W coefficients. DC is removed only in the Fourier
identity, not before imposing invariance. The two DC coefficients need not be unique. -/
def ContWRow (z : ℕ) (x : ℝ) (a : ℤ → ℂ) : Prop :=
  PosPower a ∧ ∃ (w : ℍ → ℂ) (p r : ℂ),
    (∀ y : ℍ, w (rayGamma z • y) = w y) ∧
    (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w) (y : ℂ)) ∧
    Sym150 x a (fun v ↦ w v - dc (rayAlpha x) (rayBeta x) p r v.im)

/-- No common exponent, common DC or choice of Fourier projection is needed. -/
private def contWRows (z : ℕ) (x : ℝ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {a | ContWRow z x a}
  zero_mem' := by
    refine ⟨⟨0, 0, by simp⟩, 0, 0, 0, fun _ ↦ rfl, ?_, ?_⟩
    · intro y
      change DifferentiableAt ℝ (fun _ : ℂ ↦ (0 : ℂ)) _
      exact differentiableAt_const _
    · intro y hy u
      simp [dc, poly, mode150]
  add_mem' := by
    rintro a b ⟨⟨M, ha⟩, w, p, r, iw, dw, sw⟩ ⟨⟨N, hb⟩, v, q, s, iv, dv, sv⟩
    obtain ⟨C, hC⟩ := ha.mono (le_max_left M N)
    obtain ⟨D, hD⟩ := hb.mono (le_max_right M N)
    refine ⟨⟨max M N, C+D, fun n hn ↦ ?_⟩, w+v, p+q, r+s, ?_,
      fun y ↦ (dw y).add (dv y), ?_⟩
    · rw [Pi.add_apply, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hC n hn) (hD n hn))
    · intro y; simp only [Pi.add_apply, iw, iv]
    · have h (y : ℍ) : (w+v) y - dc (rayAlpha x) (rayBeta x) (p+q) (r+s) y.im =
          (w y - dc (rayAlpha x) (rayBeta x) p r y.im) +
          (v y - dc (rayAlpha x) (rayBeta x) q s y.im) := by
        simp only [dc, Pi.add_apply]; ring
      intro y hy u
      have e (m : ℤ) : mode150 x (a+b) y m = mode150 x a y m + mode150 x b y m := by
        by_cases hm : m = 0 <;> simp [mode150, hm, add_mul]
      simpa only [h, poly, zero_add, e, add_mul, Finset.sum_add_distrib]
        using (sw y hy u).add (sv y hy u)
  smul_mem' := by
    rintro c a ⟨⟨M, C, hC⟩, w, p, r, iw, dw, sw⟩
    refine ⟨⟨M, ‖c‖*C, fun n hn ↦ ?_⟩, c • w, c*p, c*r, ?_,
      fun y ↦ (dw y).const_smul c, ?_⟩
    · rw [Pi.smul_apply, norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC n hn) (norm_nonneg c)
    · intro y; simp only [Pi.smul_apply, iw]
    · have h (y : ℍ) : (c • w) y - dc (rayAlpha x) (rayBeta x) (c*p) (c*r) y.im =
          c * (w y - dc (rayAlpha x) (rayBeta x) p r y.im) := by
        simp only [dc, Pi.smul_apply, smul_eq_mul]; ring
      intro y hy u
      have e (m : ℤ) : mode150 x (c • a) y m = c * mode150 x a y m := by
        by_cases hm : m = 0 <;> simp [mode150, hm, mul_assoc]
      simpa only [h, poly, zero_add, e, Finset.mul_sum, mul_assoc]
        using (sw y hy u).const_mul c

/-- Stop at the vanishing coefficients; in particular there is no DC extraction. -/
theorem ContWRow.pos_zero {x : ℝ} {a : ℤ → ℂ} (ha : ContWRow z x a)
    (hz : 0 < z) (hx : 0 < x) (neg : ∀ j, a (Review101.idx true (j+1)) = 0) :
    ∀ n : ℕ, 0 < n → a (n : ℤ) = 0 := by
  obtain ⟨⟨M, bound⟩, w, p, r, inv, diff, hs⟩ := ha
  have ch : Chart 1 (fun n ↦ 2 * (Real.sqrt (n : ℝ) : ℂ) * a (n : ℤ))
      (besselK (Complex.I * spec x)) (rayAlpha x) (rayBeta x) p r w := by
    intro v
    simpa only [dc, zero_mul, add_zero, sub_zero] using
      chart_of_sym_neg_zero hx hs neg (rayAlpha x) (rayBeta x) v
  have hor := fun ε : ℝ ↦ ch.horizontal_of_ray hz ε (fun _ _ ↦ diff _)
    (fun _ _ ↦ weighted_chart hx hs _)
  have hab := bound.twists z (show M+1 < M+2 by linarith)
  obtain ⟨hα,hβ,_⟩ := spec_shifts hx
  have hv := (ch.rayData_of_mobius inv diff (by norm_num) (hor 1) (hor (-1))
    (radialTail_besselK _) hab.1).zero hα hβ
  rintro (_|j) hn
  · exact (lt_irrefl _ hn).elim
  · have hn' : 0 < ((j+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    exact (mul_eq_zero.mp (hv j)).resolve_left (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn').ne'))

/-- The same scale on both branches, applied exactly once per slot. -/
def contScale (t : ℝ) (d : ℤ) : ℂ :=
  (Real.sqrt ((d.natAbs : ℝ) / Real.cosh (Real.pi*t)) : ℂ)

def wCol (r : ℝ → X → ℤ → ℂ) (d : ℤ) (t : ℝ) (i : X) : ℂ := contScale t d * r t i d

private theorem contScale_ne (d : ℤ) (hd : d ≠ 0) : contScale t d ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd)) (Real.cosh_pos _))).ne'

section RawTables
variable [Fintype X] [Fintype Y] {L : ℝ → X → ℂ} {K : ℝ → Y → ℂ}
  {r : ℝ → X → ℤ → ℂ} {s : ℝ → Y → ℤ → ℂ}

private theorem wCol_read (L : ℝ → X → ℂ) (r : ℝ → X → ℤ → ℂ) (d : ℤ) :
    product L (wCol r d) t = contScale t d * (∑ i, conj (L t i) • r t i : ℤ → ℂ) d := by
  simp only [product, wCol, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- All positive right columns, simultaneously. The left columns are fixed but arbitrary.
For the paper use `L = wCol r h` and `K = wCol s h`, with both signs of t among the rows. -/
theorem contII_of_neg_rows
    (op : ∀ᵐ t ∂plusMeasure, ∀ j : ℕ, product L (wCol r (Review101.idx true (j+1))) t =
      product K (wCol s (Review101.idx true (j+1))) t) (hz : 0 < z)
    (rows : ∀ᵐ t : ℝ, 0 < t → (∀ i, ContWRow z (1/4+t^2) (r t i)) ∧
      (∀ i, ContWRow z (1/4+t^2) (s t i))) :
    ∀ᵐ t ∂plusMeasure, ∀ l : ℕ, 0 < l →
      product L (wCol r l) t = product K (wCol s l) t := by
  filter_upwards [op, (ae_restrict_iff' measurableSet_Ioi).mpr rows] with t neg ht
  let U := contWRows z (1/4+t^2)
  let a := ∑ i, conj (L t i) • r t i
  let b := ∑ i, conj (K t i) • s t i
  have hD : ContWRow z (1/4+t^2) (a-b) := U.sub_mem
    (U.sum_mem fun i _ ↦ U.smul_mem _ (ht.1 i)) (U.sum_mem fun i _ ↦ U.smul_mem _ (ht.2 i))
  have hn (j : ℕ) : (a-b) (Review101.idx true (j+1)) = 0 := by
    rw [Pi.sub_apply, sub_eq_zero]
    apply mul_left_cancel₀ (contScale_ne (t := t) _ (Z216.Fold.Print.T17.idx_ne true (Nat.succ_pos j)))
    simpa only [wCol_read] using neg j
  intro l hl
  have e := hD.pos_zero hz (by positivity) hn l hl
  rw [Pi.sub_apply, sub_eq_zero] at e
  rw [wCol_read, wCol_read, show (∑ i, conj (L t i) • r t i : ℤ → ℂ) l = b l from e]

/-- Original opposite-sign windows on the two actual tables; no common duals required. -/
theorem Windows.contII_of_rows
    (cmp : Windows T F h (fun j ↦ product L (wCol r (Review101.idx true (j+1))))
      (fun j ↦ product K (wCol s (Review101.idx true (j+1))))) (hz : 0 < z)
    (rows : ∀ᵐ t : ℝ, 0 < t → (∀ i, ContWRow z (1/4+t^2) (r t i)) ∧
      (∀ i, ContWRow z (1/4+t^2) (s t i))) :
    ∀ᵐ t ∂plusMeasure, ∀ l : ℕ, 0 < l →
      product L (wCol r l) t = product K (wCol s l) t :=
  contII_of_neg_rows cmp.continuous_all hz rows
end RawTables

#print axioms Windows.contII_of_rows
#print axioms Windows.contII
#print axioms Windows.contII_infinity
#print axioms contII_cap
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
