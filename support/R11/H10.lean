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

namespace H10

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase

variable {f g : ℝ → ℂ}

/-- Evaluation at the exact argument used on the Fricke geometric side. -/
def cutoff (q h n : ℕ) (f : ℝ → ℂ) (c : AdmC q) : ℂ :=
  f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (c.val * Real.sqrt q))

/-- Only compactness and separation from zero are needed. At level zero
the coprimality condition alone leaves at most the modulus one. -/
theorem cutoff_finite_of_support (q h n : ℕ) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) : (Function.support (cutoff q h n f)).Finite := by
  by_cases hq : q = 0
  · subst q
    refine (Set.finite_singleton (⟨1, Nat.one_pos, Nat.coprime_one_left 0⟩ : AdmC 0)).subset ?_
    intro c _
    exact Set.mem_singleton_iff.mpr (Subtype.ext ((Nat.coprime_zero_right _).mp c.property.2))
  let : NeZero q := ⟨hq⟩
  let scale : AdmC q → ℝ := fun c ↦ c.val * Real.sqrt q
  have hi : Function.Injective scale := by
    intro c d e
    exact Subtype.ext (Nat.cast_injective (mul_right_cancel₀ (sqrt_pos_of q (NeZero.pos q)).ne' e))
  have hp : (scale ⁻¹' Geometry17.active q h n f).Finite :=
    (Geometry17.active_finite q h n hc hs).preimage (Set.injOn_of_injective hi)
  refine hp.subset ?_
  intro c hmem
  exact ⟨Geometry17.fricke_modulus.mpr ⟨c.val, c.property.1, c.property.2, rfl⟩, hmem⟩

theorem cutoff_finite (q h n : ℕ) (hf : FoldPairs.test f) :
    (Function.support (cutoff q h n f)).Finite :=
  cutoff_finite_of_support q h n hf.2.1 hf.2.2

/-- The same finite truncation works for every base weight and either sign. -/
def moduli (q h n : ℕ) (hf : FoldPairs.test f) : Finset (AdmC q) :=
  (cutoff_finite q h n hf).toFinset

theorem mem_moduli (q h n : ℕ) (hf : FoldPairs.test f) (c : AdmC q) :
    c ∈ moduli q h n hf ↔ cutoff q h n f c ≠ 0 :=
  (cutoff_finite q h n hf).mem_toFinset.trans Function.mem_support

theorem weighted_finite (q h n : ℕ) (hf : FoldPairs.test f) (w : AdmC q → ℂ) :
    (Function.support fun c ↦ w c * cutoff q h n f c).Finite :=
  (cutoff_finite q h n hf).subset (Function.support_mul_subset_right w _)

theorem weighted_zero_off (q h n : ℕ) (hf : FoldPairs.test f) (w : AdmC q → ℂ)
    (c : AdmC q) (hc : c ∉ moduli q h n hf) : w c * cutoff q h n f c = 0 :=
  mul_eq_zero_of_right _ (Classical.byContradiction fun hnz ↦ hc ((mem_moduli q h n hf c).mpr hnz))

theorem weighted_summable (q h n : ℕ) (hf : FoldPairs.test f) (w : AdmC q → ℂ) :
    Summable (fun c ↦ w c * cutoff q h n f c) :=
  summable_of_ne_finset_zero (s := moduli q h n hf) (weighted_zero_off q h n hf w)

theorem weighted_eq_sum (q h n : ℕ) (hf : FoldPairs.test f) (w : AdmC q → ℂ) :
    (∑' c, w c * cutoff q h n f c) = ∑ c ∈ moduli q h n hf, w c * cutoff q h n f c :=
  tsum_eq_sum (weighted_zero_off q h n hf w)

/-- The exact coefficient, including the sign and inverse in the second frequency. -/
def geoWeight (q : ℕ) (b : Bool) (h n : ℕ) (c : AdmC q) : ℂ :=
  kloosterman h (Kuz.signed b n * (invMod q c.val : ℤ)) c.val /
    ((c.val * Real.sqrt q : ℝ) : ℂ)

def geoTerm (q : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (c : AdmC q) : ℂ :=
  geoWeight q b h n c * cutoff q h n f c

theorem geo_eq_tsum (q : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    Kuz.geo q b h n f = ∑' c, geoTerm q b h n f c := rfl

theorem geo_finite (q : ℕ) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    (Function.support (geoTerm q b h n f)).Finite :=
  weighted_finite q h n hf (geoWeight q b h n)

theorem geo_summable (q : ℕ) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    Summable (geoTerm q b h n f) :=
  weighted_summable q h n hf (geoWeight q b h n)

theorem geo_hasSum (q : ℕ) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (geoTerm q b h n f) (Kuz.geo q b h n f) :=
  (geo_summable q b h n hf).hasSum

theorem geo_eq_sum (q : ℕ) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    Kuz.geo q b h n f = ∑ c ∈ moduli q h n hf, geoTerm q b h n f c :=
  weighted_eq_sum q h n hf (geoWeight q b h n)

/-- An extra factor at each admissible modulus needs no estimate. -/
theorem mul_geo_finite (q : ℕ) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f)
    (w : AdmC q → ℂ) : (Function.support fun c ↦ w c * geoTerm q b h n f c).Finite :=
  (geo_finite q b h n hf).subset (Function.support_mul_subset_right w _)

theorem mul_geo_summable (q : ℕ) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f)
    (w : AdmC q → ℂ) : Summable (fun c ↦ w c * geoTerm q b h n f c) := by
  simp only [geoTerm, ← mul_assoc]
  exact weighted_summable q h n hf (fun c ↦ w c * geoWeight q b h n c)

theorem weighted_add (q h n : ℕ) (hf : FoldPairs.test f) (u v : AdmC q → ℂ) :
    (∑' c, (u c + v c) * cutoff q h n f c) =
      (∑' c, u c * cutoff q h n f c) + ∑' c, v c * cutoff q h n f c := by
  simp only [add_mul]
  exact (weighted_summable q h n hf u).tsum_add (weighted_summable q h n hf v)

theorem weighted_sub (q h n : ℕ) (hf : FoldPairs.test f) (u v : AdmC q → ℂ) :
    (∑' c, (u c - v c) * cutoff q h n f c) =
      (∑' c, u c * cutoff q h n f c) - ∑' c, v c * cutoff q h n f c := by
  simp only [sub_mul]
  exact (weighted_summable q h n hf u).tsum_sub (weighted_summable q h n hf v)

/-- For a fixed test the geometric summation is complex-linear in the base weight. -/
def sumWeight (q h n : ℕ) (hf : FoldPairs.test f) : (AdmC q → ℂ) →ₗ[ℂ] ℂ where
  toFun w := ∑' c, w c * cutoff q h n f c
  map_add' := weighted_add q h n hf
  map_smul' a w := by
    change (∑' c, (a * w c) * cutoff q h n f c) = a * ∑' c, w c * cutoff q h n f c
    simp only [mul_assoc, tsum_mul_left]

theorem sumWeight_geo (q : ℕ) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    sumWeight q h n hf (geoWeight q b h n) = Kuz.geo q b h n f := rfl

/-- The two traces may have different signs, frequencies and tests. -/
theorem geo_add_tsum (q : ℕ) (b b' : Bool) (h n h' n' : ℕ)
    (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    Kuz.geo q b h n f + Kuz.geo q b' h' n' g =
      ∑' c, (geoTerm q b h n f c + geoTerm q b' h' n' g c) :=
  ((geo_hasSum q b h n hf).add (geo_hasSum q b' h' n' hg)).tsum_eq.symm

theorem geo_sub_tsum (q : ℕ) (b b' : Bool) (h n h' n' : ℕ)
    (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    Kuz.geo q b h n f - Kuz.geo q b' h' n' g =
      ∑' c, (geoTerm q b h n f c - geoTerm q b' h' n' g c) :=
  ((geo_hasSum q b h n hf).sub (geo_hasSum q b' h' n' hg)).tsum_eq.symm

theorem geo_add (q : ℕ) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    Kuz.geo q b h n (f + g) = Kuz.geo q b h n f + Kuz.geo q b h n g := by
  rw [geo_add_tsum q b b h n h n hf hg, geo_eq_tsum]
  exact tsum_congr fun c ↦ mul_add _ _ _

theorem geo_sub (q : ℕ) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) (hg : FoldPairs.test g) :
    Kuz.geo q b h n (f - g) = Kuz.geo q b h n f - Kuz.geo q b h n g := by
  rw [geo_sub_tsum q b b h n h n hf hg, geo_eq_tsum]
  exact tsum_congr fun c ↦ mul_sub _ _ _

theorem geo_smul (q : ℕ) (b : Bool) (h n : ℕ) (a : ℂ) (f : ℝ → ℂ) :
    Kuz.geo q b h n (a • f) = a * Kuz.geo q b h n f := by
  rw [geo_eq_tsum, geo_eq_tsum, ← tsum_mul_left]
  exact tsum_congr fun c ↦ mul_left_comm (geoWeight q b h n c) a (cutoff q h n f c)

end H10
end R11
end GoldbachBelowTwo.Hydra051.Independent
