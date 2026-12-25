import PrintedRoot051
import EKHolJoint051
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


open FoldPairs.EKBlock
section
-- Section variables, not a predicate alias: #check displays the complete input.
variable (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (paper : ∀ (z : ℕ) (_hz : 1 ≤ z), ∀ b : Bool, ∀ f : ℝ → ℂ,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
      ∀ h n : ℕ, 0 < h → 0 < n → ∃ (T F : Maa) (H K : HolData) (m : ℕ)
        (L R : ℝ → Fin m → ℂ) (N : ℕ → ℝ → Fin m → ℂ) (dt : (table T H).Discrete)
        (base : (table F K).BasisAt z),
        (∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) ∧
        Audit236.Expansion T 1 ∧ Audit236.Expansion F 1 ∧
        Audit236.Expansion T (sigmaCusp z 1) ∧ Audit236.Expansion F (sigmaCusp z 1) ∧
        (b = false → Petersson (areaAt z) z K) ∧
        EKBlock.Windows T F h (fun j => product L (N j)) (infinityCol z h) ∧
        (b = false →
          (∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (H.form k.val i)) ∧
          ∃ (u : ℝ → ℝ → ℂ) (B : Weights false → ℝ), Leading u B ∧
          ∀ l : ℕ, 0 < l → ∃ S : ℝ → Fin m → ℂ,
            (∀ᵐ t : ℝ, 0 < t → ContIIAt z t (S t) (col z 1 l t) (fun j => N j t)
              (fun j => col z 1 (Review101.idx true (j+1)) t)) ∧
            Summable (fun k => ‖massII H h l k - massII K h l k‖ * B k) ∧
            ∀ᶠ x : ℝ in 𝓝[>] 0,
              Tendsto (jointII T H dt (product L S) h l (u x)) atTop (𝓝 (geomII z h l (u x))) ∧
              Tendsto (jointII F K base.discrete (sameII z h l) h l (u x)) atTop (𝓝 (geomII z h l (u x)))) ∧
        (∀ᵐ t : ℝ, 0 < t →
          let α := (1/2:ℂ) + (t:ℂ)*Complex.I
          let β := (1/2:ℂ) - (t:ℂ)*Complex.I
          ∃ (W : Submodule ℂ (ℍ → ℂ)) (u : Fin m → W) (v : Both z → W)
              (P Q : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W),
            (∀ w : W, (∀ j, M j w = 0) →
              (∀ y : ℍ, w.val (RaySum.rayGamma z • y) = w.val y) ∧
              (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w.val) (y : ℂ)) ∧
              ∃ (c : ℕ → ℂ) (p₀ r₀ : ℂ) (M₀ C : ℝ),
                RaySum.Chart 1 c (besselK ((t:ℂ)*Complex.I)) α β p₀ r₀ w.val ∧
                (∀ i : ℕ, i ≠ 0 → ‖c i‖ ≤ C * (i : ℝ) ^ (M₀ + 1/2))) ∧
            (∀ i, P (u i) = L t i) ∧ (∀ i, Q (u i) = R t i) ∧
            (∀ j i, M j (u i) = N j t i) ∧ (∀ i, P (v i) = col z 1 h t i) ∧
            (∀ i, Q (v i) = col z (GoldbachBelowTwo.Zhu.sigmaOne z) (Review101.idx b n) t i) ∧
            (∀ j i, M j (v i) = col z 1 (Review101.idx true (j+1)) t i)) ∧
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 dt (j:ℝ), mBook (table T H) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table T H) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            product L R t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
include hp bm paper

/-- Independent Maaß and holomorphic tables in each of the two papers.
Both total traces at infinity use the native tables, even on a central eigenspace.
Only F supplies the unaveraged area frame; T need only supply cusp rows. -/
theorem exact_four_tables051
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
  refine exact_two_tables051 hp bm ?_ grh me he p39 p12 t27 t28
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨T,F,H,K,m,L,R,N,dt,base,ct,et,ef,ut,uf,hk,cmp,aux,raw,lim⟩ :=
    paper z hz b f hf hc hs h n hh hn
  have mix : b = false → ∀ k : Weights false,
      crossH (table T H) z h n k.val = crossH (table T K) z h n k.val := by
    intro e
    obtain ⟨ch,u,B,hu,cols⟩ := aux e
    apply crossH_of_II T T hz hn ch (fun k => (hk e k).cusp)
    intro k l hl
    obtain ⟨S,rows,hb,tr⟩ := cols l hl
    exact jointII_read hz hh hl cmp et ef ct base dt rows hu hb tr k
  have dt' : (table T K).Discrete := dt
  refine ⟨T,F,K,m,L,R,N,dt',base,ct,et,ef,ut,uf,hk,cmp,raw,?_⟩
  apply lim.congr'
  filter_upwards with j
  rw [hol_cap_if T T b mix f j]
  rfl

#print axioms exact_four_tables051
end
end GoldbachBelowTwo.Hydra051
