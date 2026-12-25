import EKNativePoint051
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
    (paper : ∀ d : ℝ, 0 < d → ∃ A B C D : ℝ, ∀ (z : ℕ) (_hz : 1 ≤ z), ∀ b : Bool, ∀ f : ℝ → ℂ,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
      ∀ h n : ℕ, 0 < h → 0 < n → ∃ (T F : Maa) (H K : HolData) (m : ℕ)
        (L R : ℝ → Fin m → ℂ) (N : ℕ → ℝ → Fin m → ℂ) (dt : (table T H).Discrete)
        (base : (table F K).BasisAt z),
        -- T17 Lemmas 2.7 and 2.8 only on the T and H rows of Theorem 2.3.
        (b = false → ∀ Y : ℝ, 1 ≤ Y →
           let x := Audit236.point (mc17 dt Y) (mW (table T H)) (rm17 (table T H) 1 false) h
           let y := Audit236.point (hc17 (table T H) Y) (wh17 (table T H)) (rh17 (table T H) 1) h
           x ≤ rhs27 A d Y z 1 z h ∧ y ≤ rhs27 B d Y z 1 z h ∧
           x ≤ C * ((z:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*(7/64):ℝ) ∧
           y ≤ D * ((z:ℝ)*h*Y)^d * Y^2) ∧
        (∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) ∧
        Audit236.Expansion T 1 ∧ Audit236.Expansion F 1 ∧
        Audit236.Expansion T (sigmaCusp z 1) ∧ Audit236.Expansion F (sigmaCusp z 1) ∧
        (b = false → Petersson (areaAt z) z K) ∧
        EKBlock.Windows T F h (fun j => product L (N j)) (infinityCol z h) ∧
        (b = false →
          (∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (H.form k.val i)) ∧
          ∀ l : ℕ, 0 < l → ∃ S : ℝ → Fin m → ℂ,
            (∀ᵐ t : ℝ, 0 < t → ContIIAt z t (S t) (col z 1 l t) (fun j => N j t)
              (fun j => col z 1 (Review101.idx true (j+1)) t)) ∧
            ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
              Tendsto (jointII T H dt (product L S) h l g) atTop (𝓝 (geomII z h l g)) ∧
              Tendsto (jointII F K base.discrete (sameII z h l) h l g) atTop (𝓝 (geomII z h l g))) ∧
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

/-- Point bounds on T need not hold by decree on the area-normalised F rows.
They are transported by native_point. The source inequalities are still explicit. -/
theorem exact_journal_points051
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (me : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      (∀ i, ∃ a, GoodEigen 0 q (D.form i) a) ∧ (∀ i, 975/4096 ≤ D.ev i))
    (he : ∀ q : ℕ, 1 ≤ q → ∃ H : HolData, Petersson (areaAt q) q H ∧ EigenH q H)
    (p39 : Local39) (p12 : P26Theorem12) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have points : ∀ d : ℝ, 0 < d → ∃ A B C D : ℝ, ∀ z : ℕ, 1 ≤ z →
      ∀ Y : ℝ, 1 ≤ Y → ∀ n : ℕ, 0 < n →
        OnePoint z Y n (rhs27 A d Y z 1 z n) (rhs27 B d Y z 1 z n) ∧
        OnePoint z Y n (C * ((z:ℝ)*n*Y)^d * Y^2 * (n:ℝ)^(2*(7/64):ℝ))
          (D * ((z:ℝ)*n*Y)^d * Y^2) := by
    intro d hd
    obtain ⟨A,B,C,D,all⟩ := paper d hd
    refine ⟨A,B,C,D,?_⟩
    intro z hz Y hy n hn
    obtain ⟨_,_,g,_,_,good,_⟩ := test_supply
    obtain ⟨T,F,H,K,m,L,R,N,dt,base,bd,ct,et,ef,_,_,hk,cmp,aux,_,_⟩ :=
      all z hz false g good.1 good.2.1 good.2.2 n n hn hn
    obtain ⟨S,rows,tr⟩ := (aux rfl).2 n hn
    obtain ⟨ma,ha,mb,hb⟩ := bd rfl Y hy
    exact ⟨native_point hz hn cmp et ef ct base dt (hk rfl) rows tr ma ha,
      native_point hz hn cmp et ef ct base dt (hk rfl) rows tr mb hb⟩
  have h27 : Local27 := by
    intro d hd
    obtain ⟨A,B,_,_,h⟩ := points d hd
    exact ⟨A,B,fun z hz Y hy n hn => (h z hz Y hy n hn).1⟩
  have h28 : Local28 := by
    intro d hd
    obtain ⟨_,_,C,D,h⟩ := points d hd
    exact ⟨C,D,fun z hz Y hy n hn => (h z hz Y hy n hn).2⟩
  refine exact_native_tables051 hp bm ?_ grh me he p39 p12 h27 h28
  obtain ⟨_,_,_,_,all⟩ := paper 1 one_pos
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨T,F,H,K,m,L,R,N,dt,base,_,rest⟩ := all z hz b f hf hc hs h n hh hn
  exact ⟨T,F,H,K,m,L,R,N,dt,base,rest⟩

#print axioms exact_journal_points051
end
end GoldbachBelowTwo.Hydra051
