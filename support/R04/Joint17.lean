import Geometry17
import JointLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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

open Projective59 SeriesBridge
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.External.Zhu.A10.NZSpec
open GoldbachBelowTwo.Spectral.R1 GoldbachBelowTwo.Spectral.R1b.MidFreq GoldbachBelowTwo.Zhu.A10.SepG GoldbachBelowTwo.V7Port.Lichtman

namespace Geometry17
open Reverse64.Phase

/-- Ordinary integer cutoff, independent of the test support and the sign. -/
def cs (q j : ℕ) : Finset ℕ := (Finset.Icc 1 j).filter (fun c ↦ c.Coprime q)

def arithmetic (q : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  ∑ c ∈ cs q j, poissonKl (Review101.idx b n) q c h / ((c * Real.sqrt q : ℝ) : ℂ) *
    f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / (c * Real.sqrt q))

/-- Both arithmetic truncations stabilize at the exact joint-limit targets. -/
theorem stabilizes (q : ℕ) [NeZero q] (h n : ℕ) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    ∀ᶠ j in atTop, ∀ b : Bool, arithmetic q b h n f j =
      kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f := by
  let g : ℕ → ℝ := fun c ↦ c * Real.sqrt q
  have inj : Function.Injective g := by
    intro c d e
    exact Nat.cast_injective (mul_right_cancel₀ (sqrt_pos_of q (NeZero.pos q)).ne' e)
  have hs : ∀ᶠ j in atTop, ∀ γ ∈ moduli q h n hf, γ ∈ (cs q j).image g := by
    rw [eventually_all_finset]
    intro γ hγ
    simp only [moduli, Set.Finite.mem_toFinset] at hγ
    obtain ⟨c,hc,hd,rfl⟩ := fricke_modulus.mp hγ.1
    filter_upwards [eventually_ge_atTop c] with j hj
    exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc,hj⟩,hd⟩,rfl⟩
  filter_upwards [hs] with j hj
  intro b
  rw [finite_side q b h n hf]
  unfold finiteSide
  symm
  have hsub : moduli q h n hf ⊆ (cs q j).image g := fun γ hγ ↦ hj γ hγ
  refine (Finset.sum_subset hsub ?_).trans ?_
  · intro γ hγ ho
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hγ
    obtain ⟨hcc,hd⟩ := Finset.mem_filter.mp hc
    apply mul_eq_zero_of_right
    by_contra hnz
    apply ho
    simp only [moduli, Set.Finite.mem_toFinset]
    exact ⟨fricke_modulus.mpr ⟨c,(Finset.mem_Icc.mp hcc).1,hd,rfl⟩,hnz⟩
  · rw [Finset.sum_image inj.injOn]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨hcc,hd⟩ := Finset.mem_filter.mp hc
    rw [← fricke_kl (Finset.mem_Icc.mp hcc).1 hd]
    unfold kloostermanSum
    rw [finsum_mem_eq_finite_toFinset_sum _ (reps_finite q (g c)), Int.cast_natCast]

/-- For Joint23, it suffices to control the difference between two finite truncations. -/
theorem joint_limit_of_error {q : ℕ} [NeZero q] {F : Maa} {K : HolData}
    (base : (table F K).BasisAt q) (b : Bool) (h n : ℕ) {f : ℝ → ℂ}
    (hf : FoldPairs.test f)
    (he : Tendsto (fun j ↦ truncation4 F K base b h n f j - arithmetic q b h n f j)
      atTop (𝓝 0)) :
    Tendsto (truncation4 F K base b h n f) atTop
      (𝓝 (kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f)) := by
  have ha : Tendsto (arithmetic q b h n f) atTop
      (𝓝 (kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [stabilizes q h n hf] with j hj
    exact (hj b).symm
  simpa only [sub_add_cancel, zero_add] using he.add ha

#print axioms stabilizes
#print axioms joint_limit_of_error
end Geometry17
end GoldbachBelowTwo.Hydra051.Independent
