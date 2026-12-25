import Gauge62
import FullAxis60
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
open Review189 Review161 PairRead60
namespace Gauge62

/-- The continuous contribution after absorbing the frequency sign and
applying the chart translation to the second column. The Mellin identity
and the actual spectral expansion are NOT asserted by this definition. -/
def term (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (f : ℝ → ℂ)
    (V : ℝ) (t : ℝ) (U : Change q) : ℂ :=
  (4 * (Real.pi:ℂ) / V) * (Scalar208.kernel b f t / (4 * (Real.pi:ℂ)^2)) *
    pairing (rho U (lo q h t)) (rho U (hi q b n t))

variable {q : ℕ} [NeZero q] {b : Bool} {h n : ℕ} {f W : ℝ → ℂ} {V : ℝ}

/-- No continuity or measurable choice of the diagonalising matrices is needed. -/
theorem integral_normalize (hw : Integrable W)
    (rep : ∀ᵐ t : ℝ, ∃ U : Change q, Frame V U ∧ W t = term q b h n f V t U) :
    Integrable (fun t => pairing (lo q h t) (hi q b n t) * Scalar208.kernel b f t) ∧
    (∫ t, W t) = (1/(4*Real.pi):ℂ) *
      ∫ t, pairing (lo q h t) (hi q b n t) * Scalar208.kernel b f t := by
  let c := (1/(4*Real.pi):ℂ)
  let A := fun t => pairing (lo q h t) (hi q b n t) * Scalar208.kernel b f t
  have hx : W =ᵐ[volume] fun t => c * A t := by
    filter_upwards [rep] with t ht
    obtain ⟨U,hu,r⟩ := ht
    exact r.trans (scalar hu _ _ _)
  have hc : c ≠ 0 := by
    unfold c
    exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  constructor
  · apply (hw.const_mul c⁻¹).congr
    filter_upwards [hx] with t ht
    exact (congrArg (c⁻¹ * ·) ht).trans (inv_mul_cancel_left₀ hc (A t))
  · exact (integral_congr_ae hx).trans (integral_const_mul c A)

end Gauge62
namespace Cut59
open Gauge62

/-- Full-axis scalar trace in formal probability normalization, after
converting the discrete coefficients and scalar Bessel transforms. This
boundary is a hypothesis; in particular we require genuine convergence. -/
def PY62 : Prop :=
  ∀ (z : ℕ) [NeZero z], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt z) (V : ℝ) (W : ℝ → ℂ),
      Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
      Summable (mBook (table F K) z b h n f (realLine false f 0)) ∧
      (b = false → Summable (fun k : Weights b => ∑ i, hBook (table F K) z h n f k.val i)) ∧
      0 < V ∧ Integrable W ∧
      (∀ᵐ t : ℝ, ∃ U : Change z, Frame V U ∧ W t = term z b h n f V t U) ∧
      ((∑' i, mBook (table F K) z b h n f (realLine false f 0) i) +
       (if b then 0 else ∑' k : Weights b, ∑ i, hBook (table F K) z h n f k.val i)) +
       (∫ t, W t) = geom z b h n f

theorem source_of_py62 (py : PY62) : Source62 := by
  intro z hz b f hf hc hs h n hh hn
  letI : NeZero z := ⟨Nat.ne_of_gt hz⟩
  obtain ⟨F,K,base,V,W,ei,ej,hk,hm,hhk,_,hw,rep,tr⟩ := py z b f hf hc hs h n hh hn
  obtain ⟨hi,eq⟩ := Gauge62.integral_normalize hw rep
  rw [eq] at tr
  refine ⟨F,K,base,ei,ej,hk,FullAxis60.sameWindow base hm hhk hi ?_ tr⟩
  exact Filter.Eventually.of_forall (fun _ ht => Gauge62.fold b hh hn ht)

#print axioms Gauge62.integral_normalize
#print axioms source_of_py62
end Cut59
end GoldbachBelowTwo.Hydra051
