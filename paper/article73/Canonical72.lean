import Article71

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups ContDiff
open Filter MeasureTheory Topology GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Audit236 Z216.Fold.Print.T17 Z216.Fold.Print Review208

namespace GoldbachBelowTwo.Hydra051.Cut59
open Audit217 FoldPairs FoldPairs.EKBlock RealCut68

/-- One table for the two expansions and the joint cutoff, with the actual
continuous rows. As in `Trace71`, the table may depend on the test and indices. -/
def Canonical72 : Prop :=
  ∀ (z : ℕ) [NeZero z] [Fintype (Review205.Seeds z)], ∀ b : Bool, ∀ f : ℝ → ℂ,
    ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
    ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
      Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
      Tendsto (joint F K base.discrete z h n b f
        (signal z h n b (rawI z) (ReadLine.actual z))) atTop (𝓝 (geom z b h n f))

/-- Every integration window excludes zero. Only the continuous integrand
changes; both discrete sums retain their original joint cutoff. -/
theorem source72 (s : Canonical72) : Source62 := by
  intro z hz b f hf hc hs h n hh hn
  letI : NeZero z := ⟨(show 0 < z from hz).ne'⟩
  letI : Finite (Review205.Seeds z) := Review200.PrintedRaw.finite_seeds hz
  letI : Fintype (Review205.Seeds z) := Fintype.ofFinite _
  obtain ⟨F,K,base,ei,ej,pe,tr⟩ := s z b f hf hc hs h n hh hn
  refine ⟨F,K,base,ei,ej,pe,?_⟩
  change Tendsto (joint F K base.discrete z h n b f (FoldPairs.density z b h n))
    atTop (𝓝 (geom z b h n f))
  apply tr.congr'
  filter_upwards with j
  have cint : (∫ t in Set.Ioc (0:ℝ) (j:ℝ),
      signal z h n b (rawI z) (ReadLine.actual z) t * Scalar208.kernel b f t) =
      ∫ t in Set.Ioc (0:ℝ) (j:ℝ), FoldPairs.density z b h n t * Scalar208.kernel b f t := by
    apply integral_congr_ae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    exact congrArg (· * Scalar208.kernel b f t) (RealCut68.standard (z := z) hh hn b ht.1)
  unfold joint
  rw [cint]

#print axioms source72
end GoldbachBelowTwo.Hydra051.Cut59
