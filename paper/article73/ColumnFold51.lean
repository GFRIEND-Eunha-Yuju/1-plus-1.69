import FoldPairs051
import ColumnTrace51
/-! The fold of the genuine two-sign density needs only the diagonal at
one exponent. Use two positive scalar columns only. -/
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
namespace GoldbachBelowTwo.Hydra051.Column51
open Z216.Fold.Modes.Edge051 FoldPairs
variable {z h n : ℕ} {b : Bool} {f : ℝ → ℂ}

theorem integrable_columns (hp : Page152) (bm : Columns) (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (b : Bool) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0) :
    ∀ i, Integrable (factor z b h n f i) := by
  obtain ⟨C,hC,u⟩ := bm _ (show (0:ℝ) < 1/4 by norm_num)
  have hu := u z hz h hh
  have hv := u z hz n hn
  suffices regular b f ∧ ∀ i, Integrable (factor z b h n f i) from this.2
  refine pieces (P := fun g => regular b g ∧ ∀ i, Integrable (factor z b h n g i)) ?_ ?_ hf hc hs
  · intro X hx D g hg
    obtain ⟨G,L,H,_,_,p⟩ := hp.lemma24.uniform_printed D
    have hm := hg.1.continuous.measurable
    have ht : 0 < 2*X := by positivity
    have hk := Axis.moment (Xf:=X) (η:=1/4) ht (Or.inr (by ring)) (by norm_num)
      (by norm_num) hm (((p X hx g hg).sign b).axis hx)
    exact ⟨regular_bump hx hg b,(bm_absolute hz hh hn hC.le (billK_nn _ _ _ _) ht hm hu hv hk).1⟩
  · intro g k hg hk
    obtain ⟨reg,add⟩ := hg.1.add hk.1
    refine ⟨reg,fun i => ?_⟩
    have eq : factor z b h n (g+k) i = factor z b h n g i + factor z b h n k i := by
      funext t
      simp only [factor,Pi.add_apply,add t,mul_add]
    rw [eq]
    exact (hg.2 i).add (hk.2 i)

theorem fold_columns (hp : Page152)
    (bm : Columns)
    (hz : 0 < z) (hh : 0 < h) (hn : 0 < n) (b : Bool)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0) :
    IntegrableOn (fun t => density z b h n t * Scalar208.kernel b f t) (Set.Ioi (0:ℝ)) ∧
    eisPair f z b h n = halfValue (density z b h n) b f := by
  have := finite_seeds hz
  let := Fintype.ofFinite (Review205.Seeds z)
  have a := integrable_columns hp bm hz hh hn b hf hc hs
  let F := factor z b h n f
  let G := fun i t => F i t + F i (-t)
  have hg : ∀ i, Integrable (G i) := fun i => (a i).add (a i).comp_neg
  have he : (fun t => density z b h n t * Scalar208.kernel b f t) =
      (fun t => ∑ i, G i t) := by
    funext t
    rw [FoldPairs.density,tsum_fintype,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [G,F,entry,factor,Scalar208.kernel_even,add_mul]
  constructor
  · rw [he]
    exact (integrable_finsetSum (f := G) Finset.univ (fun i _ => hg i)).integrableOn
  · unfold halfValue eisPair
    rw [he,tsum_fintype,integral_finsetSum (f := G) Finset.univ (fun i _ => (hg i).integrableOn)]
    exact congrArg (fun x : ℂ => (1/(4*Real.pi):ℂ) * x)
      (Finset.sum_congr rfl fun i _ => foldOne (a i))

#print axioms fold_columns
end GoldbachBelowTwo.Hydra051.Column51
