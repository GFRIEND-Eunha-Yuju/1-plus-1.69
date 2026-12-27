import R64A17
import R64A18
import Pool64

/-! A finite-scale input suffices. No information on other residues,
endpoints larger than N-2 or moduli not coprime to N is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.Explicit64
open Finset Real Prefix54 Wider51
variable {N : ℕ} {B K : ℝ}

def Window (N : ℕ) (B K : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ N-2 →
    (∑ q ∈ (Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter (fun q => q.Coprime N),
      err N m q) ≤ K * (N : ℝ) / Real.log N ^ (136 : ℝ)

theorem uniform (hn : threshold ≤ N) (hb : B ≤ R64A17.endpoint threshold)
    (hk : K ≤ 2.302585 * (E 6 14000 : ℝ)) (h : Window N B K) : Uniform N := by
  intro m hm
  refine le_trans ?_ ((h m hm).trans (R64A18.absorb hk N hn))
  have hs : slice N ⊆ (Icc 1 ⌊Real.sqrt N / Real.log N ^ B⌋₊).filter
      (fun q => q.Coprime N) :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl (R64A17.level_bound hb N hn))
  exact sum_le_sum_of_subset_of_nonneg hs (fun q _ _ => abs_nonneg _)

def Cut (N : ℕ) := Window N (R64A17.endpoint threshold) (2.302585 * (E 6 14000 : ℝ))

theorem from_cut (hn : threshold ≤ N) (h : Cut N) : Uniform N :=
  uniform hn le_rfl le_rfl h

theorem pooled (hn : threshold ≤ N) (he : Even N) (h : Cut N) :
    Joint.Pooled N 1.788849708069 :=
  Pool64.pooled hn he (from_cut hn h)

#print axioms uniform
#print axioms pooled
end Article169.Explicit64
