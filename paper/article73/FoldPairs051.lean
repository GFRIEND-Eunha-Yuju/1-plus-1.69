import HydraLocal051
/- Positive-axis version of the continuous scalar, with no hypothesis on
   the individual summands of the other paper's spectral expansion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical ComplexConjugate ContDiff
open MeasureTheory Filter Topology GoldbachBelowTwo.V7Port.Spectral
open Z216.Fold.Print.T17 Review200.PrintedRaw Audit236 BesselPort214.Ord.T17Paper
open Review208 Scalar208 Review101 Review119 Review161 Review189
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals journal_iff_height)
namespace GoldbachBelowTwo.Hydra051.FoldPairs
variable {z h n : ℕ} {b : Bool} {f : ℝ → ℂ}

def entry (z : ℕ) (b : Bool) (h n : ℕ) (i : Review205.Seeds z) (t : ℝ) : ℂ :=
  conj (observe critical i 1 h t) * observe critical i (Zhu.sigmaOne z) (Review101.idx b n) t

def density (z : ℕ) (b : Bool) (h n : ℕ) (t : ℝ) : ℂ :=
  ∑' i : Review205.Seeds z, (entry z b h n i t + entry z b h n i (-t))

def halfValue (g : ℝ → ℂ) (b : Bool) (f : ℝ → ℂ) : ℂ :=
  (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioi (0:ℝ), g t * Scalar208.kernel b f t

theorem foldOne {F : ℝ → ℂ} (hi : Integrable F) :
    (∫ t, F t) = ∫ t in Set.Ioi (0:ℝ), (F t + F (-t)) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hi, Set.compl_Ioi,
    ← neg_zero, ← integral_comp_neg_Ioi, neg_zero,
    ← integral_add hi.integrableOn hi.comp_neg.integrableOn]

theorem fold (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ q : ℕ, 0 < q → HeightDiagonals C e q)
    (hz : 0 < z) (hh : 0 < h) (hn : 0 < n) (b : Bool)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0) :
    IntegrableOn (fun t => density z b h n t * Scalar208.kernel b f t) (Set.Ioi (0:ℝ)) ∧
    eisPair f z b h n = halfValue (density z b h n) b f := by
  have hb := journal_iff_height.mpr bm
  obtain ⟨_,_,u⟩ := hb.printed (show (0:ℝ) < 1/4 by norm_num)
  have := u.finite hz
  let := Fintype.ofFinite (Review205.Seeds z)
  have a := integrable_seed hp hb hz hh hn b hf hc hs
  let F := factor z b h n f
  let G := fun i t => F i t + F i (-t)
  have hg : ∀ i, Integrable (G i) := fun i => (a i).add (a i).comp_neg
  have he : (fun t => density z b h n t * Scalar208.kernel b f t) =
      (fun t => ∑ i, G i t) := by
    funext t
    rw [density,tsum_fintype,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [G,F,entry,factor,Scalar208.kernel_even,add_mul]
  constructor
  · rw [he]
    exact (integrable_finsetSum (f := G) Finset.univ (fun i _ => hg i)).integrableOn
  · unfold halfValue eisPair
    rw [he,tsum_fintype,integral_finsetSum (f := G) Finset.univ (fun i _ => (hg i).integrableOn)]
    exact congrArg (fun x : ℂ => (1/(4*Real.pi):ℂ) * x)
      (Finset.sum_congr rfl fun i _ => foldOne (a i))

/-- Equality of the pooled density suffices. In particular this does not infer
    any measurability or integrability for an individual, labelled alien row. -/
theorem readOther (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ q : ℕ, 0 < q → HeightDiagonals C e q)
    (hz : 0 < z) (hh : 0 < h) (hn : 0 < n) (b : Bool)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    {g : ℝ → ℂ} (he : ∀ᵐ t : ℝ, 0 < t → g t = density z b h n t) :
    IntegrableOn (fun t => g t * Scalar208.kernel b f t) (Set.Ioi (0:ℝ)) ∧
    eisPair f z b h n = halfValue g b f := by
  obtain ⟨hi,ha⟩ := fold hp bm hz hh hn b hf hc hs
  have eq : (fun t => density z b h n t * Scalar208.kernel b f t) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun t => g t * Scalar208.kernel b f t) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [he] with t ht ht' using congrArg (· * Scalar208.kernel b f t) (ht ht').symm
  exact ⟨hi.congr eq,ha.trans (congrArg (fun x : ℂ => (1/(4*Real.pi):ℂ) * x) (integral_congr_ae eq))⟩

/-- Recover the mixed right column from *only* negative-frequency separation.
    This is a finite-span argument on functions, not a right-chart isometry. -/
theorem fixedLeft {W X Y : Type*} [AddCommGroup W] [Module ℂ W] [Fintype X] [Fintype Y]
    (u : X → W) (v : Y → W) (P : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W)
    (sep : ∀ w : W, (∀ n, M n w = 0) → w = 0)
    (pm : ∀ n, ∑ i, conj (P (u i)) * M n (u i) = ∑ i, conj (P (v i)) * M n (v i))
    (R : Module.Dual ℂ W) :
    ∑ i, conj (P (u i)) * R (u i) = ∑ i, conj (P (v i)) * R (v i) := by
  have eq : ∑ i, conj (P (u i)) • u i = ∑ i, conj (P (v i)) • v i := by
    apply sub_eq_zero.mp
    apply sep
    intro n
    simp only [map_sub,map_sum,map_smul,smul_eq_mul,pm n,sub_self]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg R eq

end GoldbachBelowTwo.Hydra051.FoldPairs
