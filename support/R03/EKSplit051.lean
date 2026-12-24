import EKActual051
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane
open GoldbachBelowTwo.V7Port.Spectral Review208
namespace GoldbachBelowTwo.Hydra051.FoldPairs.ReadLine.Split31
open RaySum

theorem pairs {a : ℤ → ℂ} {s : ℂ} (h : HasSum a s) :
    HasSum (fun i : ℕ => a ((i+1 : ℕ) : ℤ) + a (-((i+1 : ℕ) : ℤ))) (s - a 0) := by
  have H := (hasSum_nat_add_iff' 1).mpr h.nat_add_neg
  simpa only [Finset.sum_range_one, Nat.cast_zero, neg_zero,
    show s + a 0 - (a 0 + a 0) = s - a 0 by abel] using H

theorem chart_iff {F : ℍ → ℤ → ℂ} {w : ℍ → ℂ} {α β p r : ℂ}
    {c : ℕ → ℂ} {k : ℝ → ℂ}
    (h0 : ∀ v, F v 0 = dc α β p r v.im)
    (hp : ∀ v (j : ℕ), F v ((j+1 : ℕ) : ℤ) = c (j+1) * chartKernel 1 k v (j+1))
    (hn : ∀ v (j : ℕ), F v (-((j+1 : ℕ) : ℤ)) = 0) :
    (∀ v, HasSum (F v) (w v)) ↔ Chart 1 c k α β p r w := by
  unfold Chart
  refine forall_congr' fun v => ?_
  have hz (d : ℤ) (hd : d ∉ Set.range (Nat.cast : ℕ → ℤ)) : F v d = 0 := by
    cases d with
    | ofNat n => exact (hd ⟨n, rfl⟩).elim
    | negSucc j => exact hn v j
  rw [← (Nat.cast_injective (R := ℤ)).hasSum_iff hz, ← hasSum_nat_add_iff' 1]
  simp only [Function.comp_apply, Finset.sum_range_one, Nat.cast_zero, h0, hp]

variable {t : ℝ} {α β p r : ℂ} {w : ℍ → ℂ} {A : ℝ → ℤ → ℂ} {ρ : ℤ → ℂ}
variable (hs : ∀ v : ℍ, HasSum (fun d : ℤ => A v.im d * eAdd ((d:ℝ)*v.re)) (w v))
    (hW : ∀ y : ℝ, 0 < y → ∀ d : ℤ, d ≠ 0 → A y d = ρ d * Wzero t y d.natAbs)
    (h0 : ∀ y : ℝ, 0 < y → A y 0 = dc α β p r y)
include hs

theorem reads_at (t : ℝ) (m : ℤ) :
    Reads m (fun x => w (pt 1 t x)) (A (testHeight t) m) := by
  have hx (x : ℝ) : HasSum (fun d : ℤ => A (testHeight t) d * eAdd ((d:ℝ)*x))
      (w (pt 1 t x)) := by
    have e : (pt 1 t x : ℂ) = (x:ℂ) + (testHeight t:ℂ)*Complex.I := by
      rw [pt, one_smul, coe_horizontal (testHeight_pos t)]
    have hi : (pt 1 t x).im = (testHeight t : ℝ) := by
      change (pt 1 t x : ℂ).im = _
      simp [e]
    have hr : (pt 1 t x).re = x := by
      change (pt 1 t x : ℂ).re = _
      simp [e]
    simpa only [hi, hr] using hs (pt 1 t x)
  have hu : Summable (A (testHeight t)) := by simpa [eAdd] using (hx 0).summable
  have he : (fun x => w (pt 1 t x)) = series (A (testHeight t)) 1 0 := by
    funext x
    simpa [series] using (hx x).tsum_eq.symm
  rw [he]
  simpa [eAdd] using read_series hu (t := 1) (by decide) 0 m

include hW

theorem mode_eq (b : Bool) {n : ℕ} (hn : 0 < n) :
    ReadLine.mode t w b n = 2 * (Real.sqrt n : ℂ) * ρ (Review101.idx b n) := by
  have hd : Review101.idx b n ≠ 0 := by cases b <;> simp [Review101.idx, hn.ne']
  have ha : (Review101.idx b n).natAbs = n := by cases b <;> simp [Review101.idx]
  have hw : sampled 1 t (Review101.idx b n) w (ρ (Review101.idx b n)) :=
    (reads_at hs t _).2.trans (hW _ (Nat.cast_pos.mpr (testHeight_pos t)) _ hd)
  have hm : measureFactor t ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (Real.cosh_pos _)).ne'
  rw [ReadLine.mode, read_T hd hw, fromW, ha]
  field_simp

theorem signed_term (v : ℍ) (b : Bool) {n : ℕ} (hn : 0 < n) :
    A v.im (Review101.idx b n) * eAdd (((Review101.idx b n):ℝ)*v.re) =
      ReadLine.mode t w b n * chartKernel (if b then -1 else 1)
        (besselK ((t:ℂ)*Complex.I)) v n := by
  have hd : Review101.idx b n ≠ 0 := by cases b <;> simp [Review101.idx, hn.ne']
  have ha : (Review101.idx b n).natAbs = n := by cases b <;> simp [Review101.idx]
  have he : ((Review101.idx b n):ℝ) = (if b then (-1:ℝ) else 1) * n := by
    cases b <;> simp [Review101.idx]
  have phase (x : ℝ) : eAdd x = Complex.exp (↑(2 * Real.pi * x : ℝ) * Complex.I) := by
    unfold eAdd
    congr 1
    push_cast
    ring
  rw [hW _ v.im_pos _ hd, ha, he, phase, mode_eq hs hW b hn, Wzero,
    Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_comm Complex.I (t:ℂ), chartKernel]
  ring

include h0

theorem paired (v : ℍ) : HasSum (ReadLine.term t w v) (w v - dc α β p r v.im) := by
  have H := pairs (hs v)
  rw [Int.cast_zero, zero_mul, show eAdd 0 = 1 by simp [eAdd], mul_one, h0 _ v.im_pos] at H
  refine H.congr_fun fun i => ?_
  exact congrArg₂ (· + ·) (signed_term hs hW v false (Nat.succ_pos i)).symm
    (signed_term hs hW v true (Nat.succ_pos i)).symm

theorem chart_of_int (neg : ∀ j, readAt 1 t (Review101.idx true (j+1)) w = 0) :
    Chart 1 (ReadLine.mode t w false) (besselK ((t:ℂ)*Complex.I)) α β p r w := by
  intro v
  refine (paired hs hW h0 v).congr_fun fun j => ?_
  simp only [ReadLine.term, ReadLine.mode, neg j, mul_zero, zero_mul, add_zero]

omit hs hW h0 in
theorem tsum_of_M {W : Submodule ℂ (ℍ → ℂ)} {M : ℕ → Module.Dual ℂ W} (u : W)
    (hM : ∀ j (g : W), M j g = readAt 1 t (Review101.idx true (j+1)) g.val)
    (hneg : ∀ j, M j u = 0)
    (H : ∀ v : ℍ, HasSum (fun d : ℤ => A v.im d * eAdd ((d:ℝ)*v.re)) (u.val v))
    (hw : ∀ y : ℝ, 0 < y → ∀ d : ℤ, d ≠ 0 → A y d = ρ d * Wzero t y d.natAbs)
    (hz : ∀ y : ℝ, 0 < y → A y 0 = dc α β p r y) (v : ℍ) :
    (∑' j : ℕ, ReadLine.mode t u.val false (j+1) *
      chartKernel 1 (besselK ((t:ℂ)*Complex.I)) v (j+1)) = u.val v - dc α β p r v.im :=
  (chart_of_int H hw hz (fun j => (hM j u).symm.trans (hneg j)) v).tsum_eq

#print axioms pairs
#print axioms chart_iff
#print axioms reads_at
#print axioms mode_eq
#print axioms signed_term
#print axioms paired
#print axioms chart_of_int
#print axioms tsum_of_M
#print axioms ReadLine.Full.span
#print axioms ReadLine.Full.ray
end GoldbachBelowTwo.Hydra051.FoldPairs.ReadLine.Split31
