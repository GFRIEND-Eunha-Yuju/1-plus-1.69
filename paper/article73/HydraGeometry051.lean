import T17Geo216
/- For every compact test supported away from 0, not just a single bump.
   In particular the geometric trace is an ordinary finite sum before any
   spectral identity is invoked. No convergence hypothesis on the test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
open Finset GoldbachBelowTwo.V7Port.Spectral Freq216
open scoped UpperHalfPlane Matrix Classical ComplexConjugate
open GoldbachBelowTwo.Zhu MeasureTheory Review208 Review200.PrintedRaw
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.External.Zhu.A10.NZSpec
open GoldbachBelowTwo.Spectral.R1 GoldbachBelowTwo.Spectral.R1b.MidFreq GoldbachBelowTwo.Zhu.A10.SepG GoldbachBelowTwo.V7Port.Lichtman
open Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051
variable {z h n : ℕ} {b : Bool} {f : ℝ → ℂ}

theorem cutoff_all (hz : 0 < z) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0) :
    ∃ S : Finset (modulusSet z 1 (sigmaOne z)),
      ∀ γ : modulusSet z 1 (sigmaOne z), γ ∉ S → atMod z b h n f γ = 0 := by
  have bound : ∃ X : ℝ, 0 < X ∧ ∀ x, f x ≠ 0 → X ≤ x := by
    by_cases hn : (tsupport f).Nonempty
    · obtain ⟨a,ha⟩ := hc.isCompact.exists_isLeast hn
      exact ⟨a,hs ha.1,fun _ hne => ha.2 (subset_closure hne)⟩
    · exact ⟨1,one_pos,fun x hne => (hn ⟨x,subset_closure hne⟩).elim⟩
  obtain ⟨X,hx,hf⟩ := bound
  obtain ⟨R,hR⟩ := exists_nat_gt (4*Real.pi*Real.sqrt ((h:ℝ)*n)/(X*Real.sqrt z))
  have ht : {c : AdmC z | c.val < R}.Finite := by
    exact (Set.finite_Iio R).preimage (Set.injOn_of_injective Subtype.val_injective)
  refine ⟨ht.toFinset.map (modEquiv hz).toEmbedding, ?_⟩
  intro γ hg
  obtain ⟨c,rfl⟩ := (modEquiv hz).surjective γ
  have hw : c ∉ ht.toFinset := fun hmem => hg (Finset.mem_map.mpr ⟨c,hmem,rfl⟩)
  simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,not_lt] at hw
  change atMod z b h n f (c.val*Real.sqrt z) = 0
  have hd := sqrt_pos_of z hz
  have hpos : 0 < (c.val:ℝ) := Nat.cast_pos.mpr c.property.1
  have he := (div_lt_iff₀ (mul_pos hx hd)).mp (hR.trans_le (Nat.cast_le.mpr hw))
  have hv : f (4*Real.pi*Real.sqrt ((h:ℝ)*n)/(c.val*Real.sqrt z)) = 0 := by
    by_contra hne
    have ha := (le_div_iff₀ (mul_pos hpos hd)).mp (hf _ hne)
    linarith only [he,ha]
  rw [atMod,hv,mul_zero]

theorem geom_finite (hz : 0 < z) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0) :
    Summable (fun γ : modulusSet z 1 (sigmaOne z) => atMod z b h n f γ) ∧
    ∃ S : Finset (modulusSet z 1 (sigmaOne z)),
      (∀ γ : modulusSet z 1 (sigmaOne z), γ ∉ S → atMod z b h n f γ = 0) ∧
      geom z b h n f = ∑ γ ∈ S, atMod z b h n f γ := by
  obtain ⟨S, hS⟩ := cutoff_all (b:=b) (h:=h) (n:=n) hz hc hs
  exact ⟨summable_of_ne_finset_zero hS, S, hS, tsum_eq_sum hS⟩

#print axioms cutoff_all
#print axioms geom_finite
end GoldbachBelowTwo.Hydra051
