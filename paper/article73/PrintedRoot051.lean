import PrincipalRoot051
import EKBare051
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


/-- The closed, complete spectral caps are cofinal among row finsets, without
requiring the enumeration to be monotone or the spectrum to be simple. -/
theorem mc17_nat_top {D : Book} (hd : D.Discrete) :
    Tendsto (fun j : ℕ => mc17 hd (j : ℝ)) atTop atTop := by
  have hm : Monotone (fun j : ℕ => mc17 hd (j : ℝ)) := by
    intro j k hj i hi
    simp only [mc17, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
    exact hi.trans (add_le_add_right (pow_le_pow_left₀ (Nat.cast_nonneg j)
      (Nat.cast_le.mpr hj) 2) _)
  apply hm.tendsto_atTop_finset
  intro i
  obtain ⟨j,hj⟩ := exists_nat_ge (D.ev i)
  refine ⟨j, ?_⟩
  simp only [mc17, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  nlinarith [sq_nonneg ((j:ℝ)-1/2)]

section
-- Section variables, not a predicate alias: #check displays the complete input.
variable (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (paper : ∀ (z : ℕ) (_hz : 1 ≤ z), ∀ b : Bool, ∀ f : ℝ → ℂ,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
      ∀ h n : ℕ, 0 < h → 0 < n → ∃ (T F : Maa) (K : HolData) (m : ℕ)
        (L R : ℝ → Fin m → ℂ) (N : ℕ → ℝ → Fin m → ℂ) (dt : (table T K).Discrete),
        (table F K).BasisAt z ∧ (∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) ∧
        Audit236.Expansion T 1 ∧ Audit236.Expansion F 1 ∧
        Audit236.Expansion T (sigmaCusp z 1) ∧ Audit236.Expansion F (sigmaCusp z 1) ∧
        (b = false → Petersson (areaAt z) z K) ∧
        EKBlock.Windows T F h (fun j => product L (N j)) (infinityCol z h) ∧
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
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 dt (j:ℝ), mBook (table T K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table T K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            product L R t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
include hp bm paper

/-- Use the printed T-cap limit and the actual T/F opposite-sign comparisons,
not a limit with the F Maaß table already substituted. The holomorphic table K
has its own area obligation, only for like signs. -/
theorem exact_two_tables051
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
  refine exact_principal051 hp bm ?_ grh me he p39 p12 t27 t28
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨T,F,K,m,L,R,N,dt,base,ct,et,ef,ut,uf,hk,cmp,raw,lim⟩ :=
    paper z hz b f hf hc hs h n hh hn
  have bt := EKBlock.row_posPower et cmp.table_pos ct
  have bf := EKBlock.row_posPower (z:=z) ef base.pos (fun i => ⟨_,base.cusp i⟩)
  refine ⟨F,K,m,L,R,N,fun j => mc17 base.discrete (j:ℝ),base,ef,uf,hk,cmp.agree,
    raw,mc17_nat_top base.discrete,?_⟩
  apply lim.congr'
  filter_upwards with j
  rw [EKBlock.mBook_rows hz cmp hh K K dt base.discrete (j:ℝ) et ef ct base bt bf b hn ut uf
    f (realLine false f 0)]
  rfl

#print axioms mc17_nat_top
#print axioms exact_two_tables051
end
end GoldbachBelowTwo.Hydra051
