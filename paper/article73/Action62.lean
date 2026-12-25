import FrickePoint43
import ChartPoint43
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
open scoped UpperHalfPlane MatrixGroups ModularForm Pointwise Classical
open Matrix GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal.Book (Weights)
open Review200.PrintedRaw (fricke)
namespace GoldbachBelowTwo.Hydra051.Action62
open FoldPairs.RaySum
variable {q k : ℕ} {F : Maa} {K : HolData} {f : ℍ → ℂ}

/-- A raw SL₂ cocycle, without imposing eigenvector conditions. -/
theorem compose (a b : SL2R) (k : ℕ) (f : ℍ → ℂ) :
    slashH b k (slashH a k f) = slashH (a*b) k f := by
  rw [← slash_as_translate, ← slash_as_translate, ← slash_as_translate,
      ← SlashAction.slash_mul, map_mul]

theorem hol_move (hq : 0 < q) (hf : IsHoloCuspForm q k f) (w : ℍ) :
    slashH (sigmaCusp q 1) k (slashH (fricke q hq)⁻¹ k f) w =
      f (Review205.shift (1/(q:ℝ)) • w) := by
  have hg : slashH (rayGamma q)⁻¹ k f = f := by
    rw [← slash_as_translate, map_inv]
    obtain ⟨A, rfl⟩ := hf
    exact A.slash_action_eq' _ ((gammaGL q).inv_mem (gamma_mem (rayGamma_mem q)))
  rw [compose, FrickePoint43.inv_mul_sigma, ← compose, hg]
  simp [slashH, Review205.shift, ent]

/-- Only the J column will be read. Its nonzero modes are *constructed*, not input. -/
def mate (hq : 0 < q) (D : Maa) : Maa where
  ev := D.ev
  form i w := D.form i ((fricke q hq)⁻¹ • w)
  rhoW i _ m := eAdd ((m:ℝ)*(1/(q:ℝ))) * D.rhoW i 1 m

def holMate (hq : 0 < q) (H : HolData) : HolData where
  dim := H.dim
  form k i := slashH (fricke q hq)⁻¹ k (H.form k i)

theorem expand_mate (hq : 0 < q) (base : (table F K).BasisAt q) (ei : Expansion F 1) :
    Expansion (mate hq F) (sigmaCusp q 1) := by
  intro i
  have mv := FrickePoint43.hs_of_basis (G := mate hq F) hq base (fun _ _ => rfl)
  have E := MaaShift42.sym150_shift (ei i) (1/(q:ℝ))
  simp only [one_smul] at E
  simp only [mv]
  exact E

/-- The two induced frames suffice; no witness for their coefficients or expansions. -/
theorem chart (hq : 0 < q) (base : (table F K).BasisAt q)
    (ei : Expansion F 1) (pe : Petersson (areaAt q) q K)
    (mb : (table (mate hq F) (holMate hq K)).BasisAt q)
    (hp : Petersson (areaAt q) q (holMate hq K)) : Joint41.Chart q F K := by
  refine ChartPoint43.chart hq ei pe mb (expand_mate hq base ei) hp rfl rfl ?_ ?_
  · intro k j w
    exact hol_move hq ((pe k).cusp j) w
  · exact FrickePoint43.hs_of_basis hq base (fun _ _ => rfl)

#print axioms hol_move
#print axioms expand_mate
#print axioms chart
end GoldbachBelowTwo.Hydra051.Action62
