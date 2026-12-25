import RaysRoot051
import EKOpposite051
import P12Supply051
/-! Exact endpoint with the two original infinity traces at compact tests,
not an assumed a.e. matching of their continuous spectra. The kernel cut
estimate and the primitive analytic hypotheses remain explicit. -/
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
open FoldPairs

section
-- Section variables, not a predicate alias: #check displays the complete input.
variable (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (ap : EKUnique.approx test negK)
    (paper : ∀ z : ℕ, 1 ≤ z → ∀ b : Bool, ∀ f : ℝ → ℂ,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
      ∀ h n : ℕ, 0 < h → 0 < n → ∃ (U : Maa) (K : HolData) (m : ℕ)
        (L R : ℝ → Fin m → ℂ) (N : ℕ → ℝ → Fin m → ℂ) (s : ℕ → Finset ℕ),
        (table U K).BasisAt z ∧ Audit236.Expansion U 1 ∧ Audit236.Expansion U (sigmaCusp z 1) ∧
        (b = false → Petersson (areaAt z) z K) ∧
        (∀ j, comparison (product L (N j)) (infinityCol z h j)) ∧
        (∀ᵐ t : ℝ, 0 < t →
          let α := (1/2:ℂ) + (t:ℂ)*Complex.I
          let β := (1/2:ℂ) - (t:ℂ)*Complex.I
          ∃ (W : Submodule ℂ (ℍ → ℂ)) (u : Fin m → W) (v : Both z → W)
              (P Q : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W),
            (∀ w : W, (∀ j, M j w = 0) →
              (∃ g : SL2R, ent g 1 0 ≠ 0 ∧ ∀ y : ℍ, w.val (g • y) = w.val y) ∧
              ∃ (a d : ℕ → ℂ) (I D : ℝ → ℂ) (p r p₀ r₀ : ℂ) (k : ℍ → ℕ → ℂ),
                (∃ s₀ : ℂ, LSeriesSummable a s₀) ∧
                -- I = I₊(x)+I₋(-x), D = J₊(x)-J₋(-x); only the combinations matter.
                AnalyticOnNhd ℝ I Set.univ ∧ AnalyticOnNhd ℝ D Set.univ ∧
                (∀ᶠ x : ℝ in atTop,
                  I x + remainder α β p r x = rayScale z x * G α β x * LSeries a x ∧
                  D x = rayScale z x * (2*G α β (x+1)) * LSeries a x ∧
                  I (-x) + remainder α β p r x = rayScale z x * G α β x * LSeries d x ∧
                  -D (-x) = rayScale z x * (2*G α β (x+1)) * LSeries d x) ∧
                ∀ y : ℍ, Tendsto (fun j : ℕ => ∑ i ∈ Finset.range j, a (i+1) * k y i)
                  atTop (𝓝 (w.val y - dc α β p₀ r₀ y.im))) ∧
            (∀ i, P (u i) = L t i) ∧ (∀ i, Q (u i) = R t i) ∧
            (∀ j i, M j (u i) = N j t i) ∧ (∀ i, P (v i) = col z 1 h t i) ∧
            (∀ i, Q (v i) = col z (GoldbachBelowTwo.Zhu.sigmaOne z) (Review101.idx b n) t i) ∧
            (∀ j i, M j (v i) = col z 1 (Review101.idx true (j+1)) t i)) ∧
        Tendsto s atTop atTop ∧
        Tendsto (fun j => ((∑ i ∈ s j, mBook (table U K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table U K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            product L R t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
include hp bm ap paper

theorem exact_compact051
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (me : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      (∀ i, ∃ a, GoodEigen 0 q (D.form i) a) ∧ (∀ i, 975/4096 ≤ D.ev i))
    (he : ∀ q : ℕ, 1 ≤ q → ∃ H : HolData, Petersson (areaAt q) q H ∧ EigenH q H)
    (p39 : Local39) (p12 : P26Theorem12) (t27 : Local27) (t28 : Local28) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  refine exact_rays_root051 hp bm ?_ grh me he p39 (local12_of_p_local39 p39 p12) t27 t28
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨U,K,m,L,R,N,s,base,left,right,hk,pairing,more⟩ := paper z hz b f hf hc hs h n hh hn
  exact ⟨U,K,m,L,R,N,s,base,left,right,hk,opposite_of_compact ap pairing,more⟩
end
end GoldbachBelowTwo.Hydra051
