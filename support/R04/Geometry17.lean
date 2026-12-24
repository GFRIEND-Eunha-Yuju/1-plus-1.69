import ActualCosets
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
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

/-- The two signs have precisely the same active real moduli, including endpoints. -/
def active (q h n : ℕ) [NeZero q] (f : ℝ → ℂ) : Set ℝ :=
  {γ | γ ∈ modulusSet q 1 (fricke q (NeZero.pos q)) ∧
    f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / γ) ≠ 0}

theorem active_finite (q h n : ℕ) [NeZero q] (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) : (active q h n f).Finite := by
  obtain ⟨a, ha, hf⟩ : ∃ a : ℝ, 0 < a ∧ ∀ x, f x ≠ 0 → a ≤ x := by
    by_cases hu : (tsupport f).Nonempty
    · obtain ⟨a, hmin⟩ := hc.isCompact.exists_isLeast hu
      exact ⟨a, hs hmin.1, fun _ hx ↦ hmin.2 (subset_closure hx)⟩
    · exact ⟨1, one_pos, fun x hx ↦ (hu ⟨x, subset_closure hx⟩).elim⟩
  have hq := NeZero.pos q
  have hd : 0 < Real.sqrt (q:ℝ) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (4*Real.pi*Real.sqrt ((h:ℝ)*n)/(a*Real.sqrt q))
  apply ((Set.finite_Iio N).image (fun c : ℕ ↦ (c:ℝ)*Real.sqrt q)).subset
  rintro γ ⟨hγ, hnz⟩
  rw [moduli_eq (fricke_shifts hq)] at hγ
  obtain ⟨c, he⟩ := (modEquiv hq).surjective ⟨γ,hγ⟩
  have e : (c.val:ℝ)*Real.sqrt q = γ := congrArg Subtype.val he
  refine ⟨c.val, ?_, e⟩
  have hp := (le_div_iff₀ (show 0 < γ from hγ.1)).mp (hf _ hnz)
  rw [← e] at hp
  have he' : (c.val:ℝ) ≤ 4*Real.pi*Real.sqrt ((h:ℝ)*n)/(a*Real.sqrt q) := by
    rw [le_div_iff₀ (mul_pos ha hd)]
    linarith only [hp]
  exact Nat.cast_lt.mp (he'.trans_lt hN)

theorem fricke_modulus {γ : ℝ} :
    γ ∈ modulusSet q 1 (fricke q (NeZero.pos q)) ↔
      ∃ c : ℕ, 0 < c ∧ c.Coprime q ∧ γ = c * Real.sqrt q := by
  rw [moduli_eq (fricke_shifts (NeZero.pos q)), mem_modulusSet_sigmaOne (NeZero.pos q)]

/-- Reverse the right translation, with reduction modulo γ, on actual representatives. -/
theorem fricke_reps {c : ℕ} (hc : 0 < c) (hd : c.Coprime q) :
    doubleCosetReps q 1 (fricke q (NeZero.pos q)) (c * Real.sqrt q) =
      (↑(((Kl.U c).image (repOf q c hd)).image
        (roll (c * Real.sqrt q) (-(1 / (q:ℝ))))) : Set (ℝ × ℝ)) := by
  have hp := mul_pos (Nat.cast_pos.mpr hc) (sqrt_pos_of q (NeZero.pos q))
  have e := (reps_bij (fricke_shifts (NeZero.pos q)).reverse hp).image_eq
  rw [doubleCosetReps_sigmaOne (NeZero.pos q) hc hd] at e
  rw [Finset.coe_image]
  exact e.symm

/-- The printed nonemptiness condition refers to the indexing set, even for a zero sum. -/
theorem printed_modulus {γ : ℝ} :
    γ ∈ modulusSet q 1 (fricke q (NeZero.pos q)) ↔
      0 < γ ∧ (doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ).Nonempty := by
  constructor
  · intro hγ
    refine ⟨hγ.1, ?_⟩
    obtain ⟨c,hc,hd,rfl⟩ := fricke_modulus.mp hγ
    rw [fricke_reps hc hd]
    have hu : (Kl.U c).Nonempty := by
      by_cases h : c = 1
      · subst c
        exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr zero_lt_one, by simp⟩⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
    exact ((hu.image _).image _).to_set
  · rintro ⟨hp,p,_,_,_,_,g,hg,he,_⟩
    exact ⟨hp,g,hg,he⟩

theorem reps_finite (q : ℕ) [NeZero q] (γ : ℝ) :
    (doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ).Finite := by
  rcases (doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ).eq_empty_or_nonempty with he|hne
  · rw [he]
    exact Set.finite_empty
  have hp : 0 < γ := by
    obtain ⟨p,hp⟩ := hne
    exact hp.1.trans_lt hp.2.1
  obtain ⟨c,hc,hd,rfl⟩ := fricke_modulus.mp (printed_modulus.mpr ⟨hp,hne⟩)
  rw [fricke_reps hc hd]
  exact Finset.finite_toSet _

/-- No translation phase remains at the actual Fricke chart. -/
theorem fricke_kl {c : ℕ} (hc : 0 < c) (hd : c.Coprime q) (m l : ℤ) :
    kloostermanSum q 1 (fricke q (NeZero.pos q)) m l (c * Real.sqrt q) =
      poissonKl l q c m := by
  have hp := mul_pos (Nat.cast_pos.mpr hc) (sqrt_pos_of q (NeZero.pos q))
  have H := sum_phase (fricke_shifts (NeZero.pos q)) hp m l
  rw [kloostermanSum_sigmaOne (NeZero.pos q) hc hd, mul_one_div] at H
  exact mul_left_cancel₀ (show eAdd ((l:ℝ)/q) ≠ 0 from Complex.exp_ne_zero _) H.symm


/-- Active positive moduli in the printed formulation, prior to any cancellation. -/
def moduli (q h n : ℕ) [NeZero q] (hf : FoldPairs.test f) : Finset ℝ :=
  (active_finite q h n hf.2.1 hf.2.2).toFinset

theorem mem_moduli (hf : FoldPairs.test f) (γ : ℝ) :
    γ ∈ moduli q h n hf ↔ 0 < γ ∧
      (doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ).Nonempty ∧
      f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / γ) ≠ 0 := by
  simp only [moduli, Set.Finite.mem_toFinset, active, Set.mem_setOf_eq,
    printed_modulus, and_assoc]

/-- An ordinary finite double sum for the two geometric sides of Theorem 2.3. -/
def finiteSide (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) : ℂ :=
  ∑ γ ∈ moduli q h n hf,
    (∑ p ∈ (reps_finite q γ).toFinset,
      eAdd (((h:ℝ) * p.1 + (Review101.idx b n:ℝ) * p.2) / γ)) /
      (γ:ℂ) * f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / γ)

theorem finite_side (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
      finiteSide q b h n hf := by
  let M := modulusSet q 1 (fricke q (NeZero.pos q))
  let w : ℝ → ℂ := fun γ ↦ (↑(1/γ):ℂ) *
    kloostermanSum q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) γ *
    f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / γ)
  unfold kloostermanSide
  simp only [Z216.Fold.Print.T17.idx_abs]
  change (∑' γ : M, w γ) = _
  rw [tsum_subtype M w]
  have hout : ∀ γ ∉ moduli q h n hf, M.indicator w γ = 0 := by
    intro γ hg
    by_cases hm : γ ∈ M
    · have hz : f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / γ) = 0 := by
        by_contra hnz
        simp only [moduli, Set.Finite.mem_toFinset] at hg
        exact hg ⟨hm, hnz⟩
      rw [Set.indicator_of_mem hm]
      exact mul_eq_zero_of_right _ hz
    · exact Set.indicator_of_notMem hm _
  rw [tsum_eq_sum hout]
  refine Finset.sum_congr rfl fun γ hg ↦ ?_
  simp only [moduli, Set.Finite.mem_toFinset] at hg
  have hm : γ ∈ M := hg.1
  rw [Set.indicator_of_mem hm]
  dsimp only [w, kloostermanSum]
  rw [finsum_mem_eq_finite_toFinset_sum _ (reps_finite q γ), Int.cast_natCast,
    Complex.ofReal_div, Complex.ofReal_one]
  ring

#print axioms active_finite
#print axioms printed_modulus
#print axioms reps_finite
#print axioms fricke_kl
#print axioms finite_side
end Geometry17
end GoldbachBelowTwo.Hydra051.Independent
