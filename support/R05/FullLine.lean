import Kernels151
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

variable {q : ℕ} [NeZero q]


namespace FullTest
open Z216.Fold.Print (realLine)
open Article4
variable {f g F : ℝ → ℂ} {b : Bool} {c : ℂ} {h n : ℕ}

/-- Transport a linear identity across the removable singularity. -/
theorem fill (hf : FoldPairs.test f) (hg : FoldPairs.test g) (hF : FoldPairs.test F)
    (e : ∀ t : ℂ, t ≠ 0 ∨ b = true →
      transform b F 0 t = c * transform b f 0 t + transform b g 0 t) :
    ∀ t : ℂ, kernel151 b F t = c * kernel151 b f t + kernel151 b g t := by
  have off (t : ℂ) (ht : t ≠ 0 ∨ b = true) :
      kernel151 b F t = c * kernel151 b f t + kernel151 b g t := by
    rw [kernel_eq hF,kernel_eq hf,kernel_eq hg]
    rcases ht with a | a
    · simpa only [transform,ite_eq_right a] using e t (Or.inl a)
    · subst b
      simpa only [transform,↓reduceIte] using e t (Or.inr rfl)
  intro t
  by_cases ht : t ≠ 0 ∨ b = true
  · exact off t ht
  push Not at ht
  obtain ⟨rfl,hb⟩ := ht
  have he : b = false := Bool.eq_false_iff.mpr hb
  subst b
  have hl := (continuousAt_iff_punctured_nhds.mp (cont_zero hF))
  have hr := ((continuousAt_iff_punctured_nhds.mp (cont_zero hf)).const_mul c).add
    (continuousAt_iff_punctured_nhds.mp (cont_zero hg))
  refine tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht using (off t (Or.inl ht)).symm

theorem trunc_linear (u : Topa24) (grh : Audit217.StandardGRH) (D : Pair q)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (hF : FoldPairs.test F)
    (e : ∀ t : ℂ, t ≠ 0 ∨ b = true →
      transform b F 0 t = c * transform b f 0 t + transform b g 0 t)
    (a : ∀ k, holo F k = c * holo f k + holo g k) (j : ℕ) :
    truncation4 D.F D.K D.base b h n F j =
    c * truncation4 D.F D.K D.base b h n f j + truncation4 D.F D.K D.base b h n g j := by
  have w := fill hf hg hF e
  let L := infinityW q
  let R := frickeRows (infinityW q)
  let A := Set.Icc (-(j:ℝ)) (j:ℝ)
  have mw (i : ℕ) : Fricke64.wm q D.F b h n F i =
      c * Fricke64.wm q D.F b h n f i + Fricke64.wm q D.F b h n g i := by
    unfold Fricke64.wm
    rw [← kernel_eq hF, ← kernel_eq hf, ← kernel_eq hg,w]
    ring
  have kw (k : ℕ) (i : Fin (D.K.dim k)) : Fricke64.wk q D.F D.K h n F k i =
      c * Fricke64.wk q D.F D.K h n f k i + Fricke64.wk q D.F D.K h n g k i := by
    unfold Fricke64.wk
    rw [a]
    ring
  have ip {v : ℝ → ℂ} (hv : FoldPairs.test v) :
      IntegrableOn (T17Bridge74.density b h n v L R) A := by
    exact (SeriesBridge.integrate _ _ _ _ _ _
      (mixed_integrable (q:=q) (estimate24 u) grh b hh hn hv)).1.integrableOn
  have ie : (∫ t in A, T17Bridge74.density b h n F L R t) =
      c * (∫ t in A, T17Bridge74.density b h n f L R t) +
        ∫ t in A, T17Bridge74.density b h n g L R t := by
    rw [← integral_const_mul, ← integral_add ((ip hf).const_mul c) (ip hg)]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [ae_value hf b,ae_value hg b,ae_value hF b] with t h₁ h₂ h₃
    change kernel151 b f t = _ at h₁
    change kernel151 b g t = _ at h₂
    change kernel151 b F t = _ at h₃
    unfold T17Bridge74.density
    rw [← h₃,← h₂,← h₁,w]
    ring
  unfold truncation4
  dsimp only [A,L,R] at ie
  rw [ie]
  split <;> simp only [mw,kw,Finset.sum_add_distrib,← Finset.mul_sum] <;> ring

theorem main_linear (u : Topa24) (s : P39.Selected39) (grh : Audit217.StandardGRH)
    (ks : Exceptional17) (D : Pair q)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (hF : FoldPairs.test F)
    (e : ∀ t : ℂ, t ≠ 0 ∨ b = true →
      transform b F 0 t = c * transform b f 0 t + transform b g 0 t)
    (a : ∀ k, holo F k = c * holo f k + holo g k) :
    mainValue D b h n F = c * mainValue D b h n f + mainValue D b h n g := by
  have i := converge u s grh ks D b hh hn hf
  have j := converge u s grh ks D b hh hn hg
  apply tendsto_nhds_unique (converge u s grh ks D b hh hn hF)
  refine ((i.const_mul c).add j).congr' (Eventually.of_forall ?_)
  intro m
  exact (trunc_linear u grh D hh hn hf hg hF e a m).symm

#print axioms fill
#print axioms trunc_linear
#print axioms main_linear
end FullTest
end GoldbachBelowTwo.Hydra051.Independent
