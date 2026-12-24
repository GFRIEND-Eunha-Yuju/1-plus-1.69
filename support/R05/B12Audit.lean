import Page151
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
namespace B12
open GoldbachBelowTwo.Hydra051
variable {q : ℕ} {κ : ℂ} {f : ℍ → ℂ} {B : Book}

/-- The automorphic function lives on the upper half-plane, without compact support. -/
theorem invariant_compact_zero
    (h : ∀ γ ∈ CongruenceSubgroup.Gamma0 q, ∀ z : ℍ, f (γ • z) = f z)
    (hc : HasCompactSupport f) : f = 0 := by
  obtain ⟨M, hm⟩ := (hc.image UpperHalfPlane.continuous_re).bddAbove
  funext z
  change f z = 0
  by_contra hn
  obtain ⟨n, hN⟩ := exists_nat_gt (M - z.re)
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 q := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [ModularGroup.T]
  have he := h _ (Subgroup.pow_mem _ hT n) z
  have hz : ModularGroup.T ^ n • z ∈ tsupport f :=
    subset_tsupport f (show f (ModularGroup.T ^ n • z) ≠ 0 from he.symm ▸ hn)
  have le : (ModularGroup.T ^ n • z).re ≤ M := hm ⟨_, hz, rfl⟩
  rw [← zpow_natCast, UpperHalfPlane.modular_T_zpow_smul, Int.cast_natCast] at le
  change ((↑((n : ℝ) +ᵥ z) : ℂ)).re ≤ M at le
  rw [UpperHalfPlane.coe_vadd, Complex.add_re, Complex.ofReal_re] at le
  change (n : ℝ) + z.re ≤ M at le
  linarith

theorem row_not_compact (h : B.BasisAt q) (i : ℕ) : ¬HasCompactSupport (B.form i) :=
  fun hc => h.nz i (invariant_compact_zero (h.cusp i).invariant hc)

/-- Integrability is independent of any spectral model. -/
theorem square_integrable (hq : 1 ≤ q) (h : IsMaassCuspForm q κ f) :
    MemLp f 2 (areaAt q) := by
  apply (memLp_two_iff_integrable_sq_norm (nice h).cont.aestronglyMeasurable).mpr
  simpa only [norm_mul,Complex.norm_conj,sq] using (PairArea58.int hq (nice h) (nice h)).norm

theorem row_area (hq : 1 ≤ q) (h : B.BasisAt q) (i j : ℕ) :
    (∫ z, B.form i z * conj (B.form j z) ∂areaAt q) = if i = j then 1 else 0 := by
  rw [← PairArea58.pair hq (nice (h.cusp i)) (nice (h.cusp j))]
  exact (h.canonical.full_onb h.full).pair (repsAt_ok hq) i j

/-- No ordering of rows required. Multiplicities are counted. -/
theorem discrete_iff_escape : B.Discrete ↔ Tendsto B.ev atTop atTop := by
  constructor
  · intro h
    rw [tendsto_atTop]
    intro L
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    exact (h L).subset fun i hi => (lt_of_not_ge hi).le
  · intro h L
    obtain ⟨n,hn⟩ := eventually_atTop.mp (tendsto_atTop.mp h (L+1))
    refine (Set.finite_Iio n).subset ?_
    intro i hi
    change B.ev i ≤ L at hi
    exact lt_of_not_ge fun e => (not_le_of_gt (lt_add_one L)) ((hn i e).trans hi)

/-- A full period can be replaced by any positive integral multiple. -/
theorem period_zero_iff {U : ℝ → ℂ} {w : ℝ} (hc : Continuous U)
    (hp : Function.Periodic U w) {m : ℕ} (hm : 0 < m) (b : ℝ) :
    (∫ x in (0 : ℝ)..((m : ℝ) * w), U x) = 0 ↔
      (∫ x in b..(b+w), U x) = 0 := by
  have e := hp.intervalIntegral_add_zsmul_eq (m : ℤ) 0 (fun a d => hc.intervalIntegrable a d)
  rw [hp.intervalIntegral_add_eq 0 b] at e
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at e
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [e, mul_eq_zero, or_iff_right hn]

/-- Width normalization x = w*t+b, valid at any fixed positive height. -/
theorem scaled_mean_iff {U : ℝ → ℂ} {w : ℝ} (hc : Continuous U)
    (hp : Function.Periodic U w) (hw : 0 < w) {m : ℕ} (hm : 0 < m) (b : ℝ) :
    (∫ x in (0 : ℝ)..((m : ℝ) * w), U x) = 0 ↔
      (∫ t in (0 : ℝ)..1, U (w * t + b)) = 0 := by
  rw [period_zero_iff hc hp hm b, intervalIntegral.integral_comp_mul_add U hw.ne' b,
    mul_zero, zero_add, mul_one, add_comm w b, smul_eq_zero, or_iff_right (inv_ne_zero hw.ne')]

#print axioms invariant_compact_zero
#print axioms row_not_compact
#print axioms square_integrable
#print axioms row_area
#print axioms discrete_iff_escape
#print axioms scaled_mean_iff
end B12
end GoldbachBelowTwo.Hydra051.Independent
