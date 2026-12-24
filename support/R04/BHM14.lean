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
namespace BHM14

/-- BHM, Ann. Sci. ENS 40 (2007), p.704, §2.1.3, first display.
The index j starts at zero, so the frequency is j+1. -/
def Expansion704 (k : ℕ) (f : ℍ → ℂ) (ρ : ℕ → ℂ) : Prop :=
  ∀ w : ℍ, HasSum (fun j : ℕ => ρ (j+1) * ((j+1 : ℕ) : ℂ) ^ (k / 2) *
    Complex.exp (2 * Real.pi * Complex.I * ((j:ℂ)+1) * (w:ℂ))) (f w)

/-- Recover the actual project coefficient by uniqueness at infinity. -/
theorem read704 {z k m : ℕ} {f : ℍ → ℂ} {ρ : ℕ → ℂ}
    (hz : 0 < z) (hf : IsHoloCuspForm z k f) (he : Expansion704 k f ρ) (hm : 0 < m) :
    bhmRho72 k m f = ρ m := by
  let r : ℤ → ℂ := fun n =>
    ρ n.toNat * (n.toNat : ℂ) ^ (k / 2) / holoScale k n.toNat
  have hs : slashH 1 k f = f := by funext w; simp [slashH, ent]
  have hr : hsums k r (slashH 1 k f) := by
    rw [hs]
    intro w
    refine (he w).congr_fun ?_
    intro j
    have hn : holoScale k (j+1) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
    simp only [r, Int.toNat_natCast, div_mul_cancel₀ _ hn]
  have hu := q_unique hf (charts hz).1 hr hm
  have hn : holoScale k m ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  simp only [r, Int.toNat_natCast, psiQ, hs] at hu
  have ha := (div_left_inj₀ hn).mp hu
  unfold bhmRho72
  rw [← ha, mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast hm.ne'))]

/-- In particular the p.704 expansion exists for every cusp form, with
the canonical project coefficients, and only the unused value at 0 is free. -/
theorem coefficients704 {z k : ℕ} {f : ℍ → ℂ} {ρ : ℕ → ℂ}
    (hz : 0 < z) (hf : IsHoloCuspForm z k f) :
    Expansion704 k f ρ ↔ ∀ m : ℕ, 0 < m → bhmRho72 k m f = ρ m := by
  refine ⟨fun he _ hm => read704 hz hf he hm, ?_⟩
  intro h w
  have hs : slashH 1 k f = f := by funext w; simp [slashH, ent]
  have hq := q_series hf (charts hz).1
  rw [hs] at hq
  refine (hq w).congr_fun ?_
  intro j
  have hn : holoScale k (j+1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
  have hj : ((j+1 : ℕ) : ℂ) ^ (k / 2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  rw [← h (j+1) (Nat.succ_pos _), bhmRho72, psiQ, hs, Int.toNat_natCast,
    div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hj]

/-- The same BHM sum on any two complete frames over the same area. -/
theorem rotate {z m : ℕ} {H K : HolData} (hz : 0 < z)
    (hH : Petersson (areaAt z) z H) (hK : Petersson (areaAt z) z K)
    (Y : ℝ) (hm : 0 < m) :
    bhmSum72 (fun k => H.dim k.val) (fun k => H.form k.val) Y m =
      bhmSum72 (fun k => K.dim k.val) (fun k => K.form k.val) Y m := by
  let A : Maa := ⟨0, 0, 0⟩
  have s := (charts hz).1
  rw [bhmPoint72 A H, bhmPoint72 A K,
    (hH.frame s A).point (hK.frame s A) Y hm]

/-- Extend the dependent family along the weight inclusion. The fields
outside even k ≥ 2 never enter any of the sums. -/
theorem pack {z : ℕ} (D : Weights false → ℕ)
    (F : (k : Weights false) → Fin (D k) → ℍ → ℂ)
    (hF : ∀ k, Audit236.Frame (areaAt z) z k.val (F k)) :
    ∃ H : HolData, Petersson (areaAt z) z H ∧ ∀ Y m,
      bhmSum72 D F Y m = bhmSum72 (fun k => H.dim k.val) (fun k => H.form k.val) Y m := by
  let Row := Σ d : ℕ, Fin d → ℍ → ℂ
  let rows : Weights false → Row := fun k => ⟨D k, F k⟩
  let extRows : ℕ → Row := Function.extend Subtype.val rows (fun _ => ⟨0, Fin.elim0⟩)
  have hrow (k : Weights false) : extRows k.val = rows k :=
    Subtype.val_injective.extend_apply _ _ _
  let H : HolData := ⟨fun k => (extRows k).1, fun k => (extRows k).2⟩
  refine ⟨H, ?_, ?_⟩
  · intro k
    change Audit236.Frame _ _ _ (extRows k.val).2
    rw [hrow]
    exact hF k
  · intro Y m
    unfold bhmSum72
    refine Finset.sum_congr rfl fun k _ => ?_
    refine congrArg (fun x : ℝ => ((k.val - 1).factorial : ℝ) /
      (4 * Real.pi) ^ (k.val - 1) * x) ?_
    exact congrArg (fun r : Row =>
      ∑ i : Fin r.1, (m : ℝ) * ‖bhmRho72 k.val m (r.2 i)‖ ^ 2) (hrow k).symm

/-- The left hand side of BHM (2.15), first line, on the integer window. -/
def moment (H : HolData) (ρ : (k : ℕ) → Fin (H.dim k) → ℕ → ℂ) (T m : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 2 T).filter Even,
    ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
      ∑ i : Fin (H.dim k), (m : ℝ) * ‖ρ k i m‖ ^ 2

/-- Match both closed ends of the printed weight window, including when
the interval is empty. No coprimality hypothesis on m is used. -/
theorem identify {z m : ℕ} (hz : 0 < z) (hm : 0 < m) (Y : ℝ)
    {H : HolData} (hH : Petersson (areaAt z) z H)
    {ρ : (k : ℕ) → Fin (H.dim k) → ℕ → ℂ}
    (he : ∀ k : ℕ, 2 ≤ k → Even k → ∀ i, Expansion704 k (H.form k i) (ρ k i)) :
    bhmSum72 (fun k => H.dim k.val) (fun k => H.form k.val) Y m =
      moment H ρ ⌊Y⌋₊ m := by
  unfold bhmSum72 moment
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k hk
    rw [below, Finset.mem_preimage, Finset.mem_range, Nat.lt_succ_iff] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨k.property.2.1, hk⟩, k.property.1⟩
  · intro k _ l _ e
    exact Subtype.ext e
  · intro k hk
    obtain ⟨hr, hev⟩ := Finset.mem_filter.mp hk
    obtain ⟨h2, ht⟩ := Finset.mem_Icc.mp hr
    refine ⟨⟨k, hev, h2, rfl⟩, ?_, rfl⟩
    rw [below, Finset.mem_preimage, Finset.mem_range, Nat.lt_succ_iff]
    exact ht
  · intro k _
    apply congrArg (fun x : ℝ => ((k.val - 1).factorial : ℝ) /
      (4 * Real.pi) ^ (k.val - 1) * x)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(coefficients704 hz ((hH k).cusp i)).mp
      (he k.val k.property.2.1 k.property.1 i) m hm]

/-- BHM pp.702, 704, 706 (2.15), upper line, trivial character.
One chosen orthonormal family per level suffices, and only the integer
windows T ≥ 2 are used. The comparison costs no loss in the exponent. -/
theorem raw72_of_bhm
    (published : ∀ d : ℝ, 0 < d → ∃ C : ℝ, ∀ z : ℕ, 1 ≤ z →
      ∃ (H : HolData) (ρ : (k : ℕ) → Fin (H.dim k) → ℕ → ℂ),
        Petersson (areaAt z) z H ∧
        (∀ k : ℕ, 2 ≤ k → Even k → ∀ i, Expansion704 k (H.form k i) (ρ k i)) ∧
        ∀ T : ℕ, 2 ≤ T → ∀ m : ℕ, 1 ≤ m →
          moment H ρ T m ≤ C * ((z : ℝ) * T * m) ^ d * (T : ℝ) ^ 2) :
    BHMRaw72 := by
  intro d hd
  obtain ⟨C, hc⟩ := published d hd
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro z hz D F hF Y hY m hm
  obtain ⟨H, ρ, hH, he, hb⟩ := hc z hz
  obtain ⟨K, hK, hsum⟩ := pack D F hF
  rw [hsum, rotate hz hK hH Y hm, identify hz hm Y hH he]
  have hp : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  by_cases ht : 2 ≤ ⌊Y⌋₊
  · have hfloor := Nat.floor_le (show 0 ≤ Y by linarith)
    refine (hb _ ht m hm).trans ?_
    calc
      _ ≤ max C 1 * ((z : ℝ) * ⌊Y⌋₊ * m) ^ d * (⌊Y⌋₊ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
      _ ≤ _ := by gcongr
  · have hempty : Finset.Icc 2 ⌊Y⌋₊ = ∅ :=
      Finset.Icc_eq_empty_of_lt (lt_of_not_ge ht)
    simp only [moment, hempty, Finset.filter_empty, Finset.sum_empty]
    positivity

#print axioms read704
#print axioms coefficients704
#print axioms rotate
#print axioms pack
#print axioms identify
#print axioms raw72_of_bhm
end BHM14
end GoldbachBelowTwo.Hydra051.Independent

