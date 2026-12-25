import EKDiscreteII051
import EKContII051
import EKHolRead051
import EKHolPeel051
/-! Compare the two like-sign formulas at infinity. Only the two *total*
limits have a common geometric value; no equality of holomorphic cutoffs,
individual weights or mixed densities is an input. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Audit236 Z216.Fold.Print.T17 Z216.Fold.Print
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

def geomII (z h l : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑' γ : modulusSet z 1 1, kloostermanSum z 1 1 h l γ / ((γ:ℝ):ℂ) *
    f (4*Real.pi*Real.sqrt ((h:ℝ)*l)/γ)

def massII (H : HolData) (h l : ℕ) (k : Weights false) : ℂ :=
  ((k.val-1).factorial:ℂ) * holMix H k.val h 1 l * (Real.sqrt ((h:ℝ)*l):ℂ)

def wII (h l : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  factor h l x * transform false f (realLine false f 0) (spec x)

def jointII (U : Maa) (H : HolData) (d : (table U H).Discrete)
    (C : ℝ → ℂ) (h l : ℕ) (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  (discII U (mc17 d (j:ℝ)) h l (wII h l f) +
    ∑ k ∈ below false j, massII H h l k * holo f k.val) +
    (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ), C t * Scalar208.kernel false f t

variable {T F : Maa} {H K : HolData} {z h l : ℕ} {m : ℕ}
    {L R : ℝ → Fin m → ℂ} {N : ℕ → ℝ → Fin m → ℂ}
    {u : ℝ → ℝ → ℂ} {B : Weights false → ℝ}

theorem peel_summable (hu : Leading u B) {a : Weights false → ℂ}
    (hb : Summable (fun k => ‖a k‖ * B k)) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, Summable (fun k => a k * holo (u x) k.val) := by
  filter_upwards [hu.2,self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx xp xl
  change 0 < x at xp
  change x < 1 at xl
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr xp.ne'
  refine Summable.of_norm_bounded hb (fun k => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ = ‖(holo (u x) k.val / (x:ℂ)^(k.val-1)) * (x:ℂ)^(k.val-1)‖ := by
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    _ ≤ B k := by
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ xp.le xl.le)).trans (hx k)

theorem jointII_zero (hz : 0 < z) (hh : 0 < h) (hl : 0 < l)
    (cmp : Windows T F h (fun j => product L (N j)) (infinityCol z h))
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) (base : (table F K).BasisAt z)
    (dt : (table T H).Discrete)
    (rows : ∀ᵐ t : ℝ, 0 < t → ContIIAt z t (R t) (col z 1 l t) (fun j => N j t)
      (fun j => col z 1 (Review101.idx true (j+1)) t))
    (f : ℝ → ℂ) (ht : Tendsto (jointII T H dt (product L R) h l f) atTop (𝓝 (geomII z h l f)))
    (hf : Tendsto (jointII F K base.discrete (sameII z h l) h l f) atTop (𝓝 (geomII z h l f)))
    (hs : Summable (fun k => (massII H h l k - massII K h l k) * holo f k.val)) :
    HasSum (fun k => (massII H h l k - massII K h l k) * holo f k.val) 0 := by
  have hc := cmp.contII_infinity hz rows
  have lim := ht.sub hf
  rw [sub_self] at lim
  have e : Tendsto (fun j => ∑ k ∈ below false j,
      (massII H h l k - massII K h l k) * holo f k.val) atTop (𝓝 0) := by
    apply lim.congr'
    filter_upwards with j
    simp only [jointII, discII_cap hz cmp hh hl et ef ct base dt,
      contII_cap hc, sub_mul, Finset.sum_sub_distrib]
    ring
  exact (tendsto_nhds_unique (hs.hasSum.comp (below_top false)) e) ▸ hs.hasSum

/-- The tables, their windows and all negative columns stay fixed while the positive
column varies. Both shrinking-test traces are *unsubstituted*. -/
theorem jointII_read (hz : 0 < z) (hh : 0 < h) (hl : 0 < l)
    (cmp : Windows T F h (fun j => product L (N j)) (infinityCol z h))
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) (base : (table F K).BasisAt z)
    (dt : (table T H).Discrete)
    (rows : ∀ᵐ t : ℝ, 0 < t → ContIIAt z t (R t) (col z 1 l t) (fun j => N j t)
      (fun j => col z 1 (Review101.idx true (j+1)) t))
    (hu : Leading u B)
    (hb : Summable (fun k => ‖massII H h l k - massII K h l k‖ * B k))
    (tr : ∀ᶠ x : ℝ in 𝓝[>] 0,
      Tendsto (jointII T H dt (product L R) h l (u x)) atTop (𝓝 (geomII z h l (u x))) ∧
      Tendsto (jointII F K base.discrete (sameII z h l) h l (u x)) atTop (𝓝 (geomII z h l (u x))))
    (k : Weights false) : holMix H k.val h 1 l = holMix K k.val h 1 l := by
  have e := peel_unique hu (fun i => massII H h l i - massII K h l i) hb (by
    filter_upwards [tr,peel_summable hu (a:=fun i => massII H h l i - massII K h l i) hb] with x hx hs
    exact jointII_zero hz hh hl cmp et ef ct base dt rows _ hx.1 hx.2 hs) k
  have hn : (Real.sqrt ((h:ℝ)*l):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hk : ((k.val-1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k.val-1)).ne'
  exact mul_left_cancel₀ hk (mul_right_cancel₀ hn (sub_eq_zero.mp e))

#print axioms jointII_zero
#print axioms jointII_read
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
