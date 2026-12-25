import SeedLink59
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

theorem exact_seed59
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (chartAnalysis : ∀ (q : ℕ) [NeZero q] (i : Review189.IndexB q), ∃ E : Review208.Series,
      ContinuesCosets (Projective59.seed i) E ∧
      (∀ (k : ℕ) (t : ℝ), Continuous fun x : ℝ => E ((1:SL2R) • horizontal k x) (spectral t)) ∧
      ∀ m : ℕ, 0 < m → ∀ k : ℕ, 0 < k → MeromorphicOn (Axis53.A E m k) Set.univ ∧
        ∀ s : ℂ, 1 < s.re → Axis53.A E m k s = OrbitRead59.coefficient i m s * Axis53.W m k s)
    (fixed : ∀ d : ℝ, 0 < d → ∃ A B M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ z : ℕ, 1 ≤ z → ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
        Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d ∧
        Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d ∧
        Joint41.Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           PointNeed A d Y z h (7/64) (Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false)) ∧
           PointNeed B d Y z h 0 (Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1))) ∧
        Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            FoldPairs.density z b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_point59 T24 (Projective59.orbit_of_chart chartAnalysis) fixed grh ks

#print axioms exact_seed59
end Cut59
end GoldbachBelowTwo.Hydra051
