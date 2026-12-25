import BMPaper38
import BMAssemble38
import BMScalar38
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
open GoldbachBelowTwo.Audit209.Budget (SmallDiagonals)
section
variable (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (cont : ∀ q : ℕ, 0 < q → ∀ S : Review205.Seeds q, ∀ p : ℍ,
       ∃ g, ExtendsHalf (Review205.heightSeries S.val p) g)
    (diag : SmallDiagonals)
    (paper : ∀ d : ℝ, 0 < d → ∃ A B C D : ℝ, ∀ (z : ℕ) (_hz : 1 ≤ z), ∀ b : Bool, ∀ f : ℝ → ℂ,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
      ∀ h n : ℕ, 0 < h → 0 < n → ∃ (T F : Maa) (H K : HolData) (m : ℕ)
        (U : ℝ → Fin m → ℍ → ℂ) (dt : (table T H).Discrete)
        (base : (table F K).BasisAt z),
        let L := column U 1 h
        let R := column U (GoldbachBelowTwo.Zhu.sigmaOne z) (Review101.idx b n)
        let N := fun j : ℕ => column U 1 (Review101.idx true (j+1))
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
          ∀ l : ℕ, 0 < l →
            let S := column U 1 l
            ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
              Tendsto (jointII T H dt (product L S) h l g) atTop (𝓝 (geomII z h l g)) ∧
              Tendsto (jointII F K base.discrete (sameII z h l) h l g) atTop (𝓝 (geomII z h l g))) ∧
        (∃ V : ℕ → ℝ → ℝ, (∀ i x, 0 ≤ V i x) ∧
            (∀ B : ℕ, 1 ≤ B → ∃ C : ℝ, ∀ k : ℕ,
            IntegrableOn (V k) (Set.Ioc (0:ℝ) B) ∧
            (∫ x in Set.Ioc (0:ℝ) B, V k x) ≤ C * (k:ℝ)^(1/2:ℝ)) ∧
            (∀ᵐ t : ℝ, 0 < t → ∀ w ∈ gens z t (U t),
            (∀ y : ℍ, w (rayGamma z • y) = w y) ∧
            (∀ y : ℍ, DifferentiableAt ℝ (↑ₕ w) (y : ℂ)) ∧
            ∃ (A : ℝ → ℤ → ℂ) (ρ : ℤ → ℂ) (p r : ℂ),
            (∀ v : ℍ, HasSum (fun d : ℤ => A v.im d * eAdd ((d:ℝ)*v.re)) (w v)) ∧
            (∀ y : ℝ, 0 < y → ∀ d : ℤ, d ≠ 0 → A y d = ρ d * Wzero t y d.natAbs) ∧
            (∀ y : ℝ, 0 < y → A y 0 = dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r y) ∧
            (∀ i : ℕ, i ≠ 0 → ‖2 * (Real.sqrt i : ℂ) * ρ (Review101.idx false i)‖^2 ≤ V i t))) ∧
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 dt (j:ℝ), mBook (table T H) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table T H) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            product L R t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
include cont diag paper in
/-- Recover all of the previous all-heights input. This uses only the actual
rows already present in `paper`, continuation, and a positive diagonal bound. -/
theorem bm_from_rows38 : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z := by
  intro e he
  obtain ⟨C,hC⟩ := pos_diag diag e he
  refine ⟨C,fun z hz => ?_⟩
  exact assemble hz (cont z hz) (rows_of_paper paper z hz) (fun {_} => hC z hz)

include T24 cont diag paper
/-- Conditional. In particular continuation and the scalar inequality have not
been inferred merely from an invocation of a journal reference. -/
theorem exact_journal38
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (primeM : ∀ q : ℕ, 1 ≤ q → PrimeMaa q)
    (primeH : ∀ q : ℕ, 1 ≤ q → PrimeHol (areaAt q) q)
    (gap : P26 firstValue)
    (P39 : ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
      ∀ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ → Petersson (areaAt q) q K →
      ∀ T : ℝ, 1/2 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      let D := table F K
      let R := C * (T^2 + (q:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (holColumn F K σ) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => D.rho i σ n) a ≤ R)
    (P14 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, 0 < X → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      ∀ q : ℕ, 1 ≤ q → CuspOne q → ∀ D : Family, PeterssonONB q D →
      ∀ r : ℕ → ℤ → ℂ, SeriesDI q D r →
      lhs D r X a ≤ C * ((q:ℝ)*N)^ε * (1+X/endpoint q N)^(2*topTheta D) *
                      (1+N/q) * ‖a‖^2) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_journal37 T24 (bm_from_rows38 cont diag paper) paper grh primeM primeH gap P39 P14

#print axioms bm_from_rows38
#print axioms exact_journal38
end
end GoldbachBelowTwo.Hydra051
