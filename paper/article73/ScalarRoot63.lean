import MaaSum63
import HolSum63
import AxisInt63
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
namespace Cut59
open Shift56 Column51 Single49 Axis53
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
open Review207.Scalar216 (gap_iff_theta)
open Review189 Review161 PairRead60 Gauge62

/-- A scalar identity on the actual two charts. No summability, integrability,
window limit, formal inner product, or auxiliary change of basis is assumed. -/
def Scalar63 : Prop :=
  ∀ (z : ℕ) [NeZero z], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt z),
      Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
      ((∑' i, mBook (table F K) z b h n f (realLine false f 0) i) +
       (if b then 0 else ∑' k : Weights b, ∑ i, hBook (table F K) z h n f k.val i)) +
       (1/(4*Real.pi):ℂ) * (∫ t, pairing (lo z h t) (hi z b n t) * Scalar208.kernel b f t) =
      geom z b h n f

/-- The actual basis need not be supplied as part of the spectral gap statement. -/
theorem rows63 (sieve : TwoBand62) (ks : KSReal58.RealGap) :
    ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q ∧
      ∀ i : ℕ, B.ev i < 1/4 → Real.sqrt (1/4 - B.ev i) ≤ 7/64 := by
  intro q hq
  obtain ⟨_,_,_,_,bands⟩ := sieve 1 one_pos
  obtain ⟨F,K,base,_⟩ := bands q hq 1 (Or.inl rfl) 1 le_rfl 1 (by norm_num) 0
  refine ⟨table F K, base, ?_⟩
  intro i hi
  exact gap_iff_theta.mp (ks q hq _ _ (base.cusp i) (base.nz i) _
    (base.pos i) hi (spec_sq _).symm)

/-- Auxiliary coordinates in the *already normalized* scalar identity.
`4π` here is a gauge parameter, not an assertion about the area of a quotient. -/
theorem scalar_rep63 (z : ℕ) [NeZero z] (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    ∀ᵐ t : ℝ, ∃ U : Change z, Gauge62.Frame (4 * Real.pi) U ∧
      (1/(4*Real.pi):ℂ) * (pairing (lo z h t) (hi z b n t) * Scalar208.kernel b f t) =
      term z b h n f (4 * Real.pi) t U := by
  have fr : Gauge62.Frame (4 * Real.pi) (1 : Change z) := by
    have ne : 4 * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    simp [Gauge62.Frame, ne]
  exact Filter.Eventually.of_forall fun _ => ⟨1,fr,(Gauge62.scalar fr _ _ _).symm⟩

/-- Supply all three convergence proofs independently of the scalar equality. -/
theorem py_of_scalar63
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (bare : Scalar63) (sieve : TwoBand62)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) : PY62 := by
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨F,K,base,ei,ej,pe,tr⟩ := bare z b f hf hc hs h n hh hn
  have hm := MaaSum63.hm T24 sieve (rows63 sieve ks) base ei ej b f hf hc hs h n hh hn
  have hk := HolSum63.hk (b := b) sieve base pe hf.continuous hc hh hn
  let W := fun t => (1/(4*Real.pi):ℂ) *
    (pairing (lo z h t) (hi z b n t) * Scalar208.kernel b f t)
  have rep : ∀ᵐ t : ℝ, ∃ U : Change z, Gauge62.Frame (4*Real.pi) U ∧
      W t = term z b h n f (4*Real.pi) t U := scalar_rep63 z b h n f
  have hw : Integrable W := Gauge62.integrable_of_rep T24 grh hf hc hs hh hn rep
  refine ⟨F,K,base,4*Real.pi,W,ei,ej,pe,hm,hk,by positivity,hw,rep,?_⟩
  rw [(Gauge62.integral_normalize hw rep).2]
  exact tr

/-- The reverse direction checks constants and shows exactly what was discarded. -/
theorem scalar_of_py63 (py : PY62) : Scalar63 := by
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨F,K,base,V,W,ei,ej,pe,_,_,_,hw,rep,tr⟩ := py z b f hf hc hs h n hh hn
  rw [(Gauge62.integral_normalize hw rep).2] at tr
  exact ⟨F,K,base,ei,ej,pe,tr⟩

/-- Conditional endpoint. Neither the scalar identity nor the estimates below
are asserted without their respective hypotheses. -/
theorem exact_scalar63
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (bare : Scalar63) (sieve : TwoBand62) (pts : PtBook62)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_py62 T24 (py_of_scalar63 T24 bare sieve grh ks) sieve pts grh (rows63 sieve ks)

#print axioms rows63
#print axioms scalar_rep63
#print axioms py_of_scalar63
#print axioms scalar_of_py63
#print axioms exact_scalar63
end Cut59
end GoldbachBelowTwo.Hydra051
