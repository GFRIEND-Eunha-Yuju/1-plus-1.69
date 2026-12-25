import PhaseEndpoint43
/-! The numerical external input is a single, unphased, positive-frequency
specialization at the infinity cusp. It knows neither our right chart nor any
exceptional excess, nor any Goldbach parameter. This module does not prove the
published large sieve. -/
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
namespace Published43

/-- Pascadi, Forum Math. Pi 14 (2026), e8, Thm 1.2, (1.4)-(1.5), at
infinity with the identity scaling matrix and X equal to the endpoint.
The numerical statement, not the bibliographic identification, is formal. -/
def AtInfinity : Prop := ∀ ε : ℝ, 0 < ε → ∃ J : ℝ, 0 < J ∧
  ∀ q : ℕ, 1 ≤ q → ∀ (D : Family), PeterssonONB q D → ∀ r : ℕ → ℤ → ℂ,
    (∀ i, ∀ w : ℍ, HasSum (fun n : ℤ => r i n * maassWhittaker (spec (D.ev i)) n w)
      (D.form i w)) → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
    lhs D r (endpoint q N) a ≤ rate14 J ε q N * ‖a‖^2

/-- Use the actual Fourier expansion, not a coefficient array stipulated to be
numerically equal to a desired row.  The entire exceptional eigenspace is kept. -/
theorem price (h : AtInfinity) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℝ, 0 < J ∧ ∀ q : ℕ, 1 ≤ q → ∀ (F : Maa) (K : HolData)
      (base : (table F K).BasisAt q), Expansion F 1 →
      ∀ N : ℝ, 1/2 ≤ N → ∀ b : Vector12 N,
        PhaseEndpoint43.energy base b ≤ rate14 J ε q N * ‖b‖^2 := by
  obtain ⟨J, hj, H⟩ := h ε he
  refine ⟨J, hj, ?_⟩
  intro q hq F K base ef
  refine H q hq _ (base.canonical.full_onb base.full) (fun i => (table F K).rho i 1) ?_
  intro i w
  have r := ef.read (base.pos i) K w
  rw [one_smul] at r
  exact r

section
variable
    (fixed : ∀ d : ℝ, 0 < d → ∃ A B C D M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ z : ℕ, 1 ≤ z → ∃ (T F : Maa) (H K : HolData) (m : ℕ)
        (U : ℝ → Fin m → ℍ → ℂ) (dt : (table T H).Discrete)
        (base : (table F K).BasisAt z),
        Band26 (mc17 dt) (mW (table T H)) (rm17 (table T H) 1 false) z z M d ∧
        Band26 (hc17 (table T H)) (wh17 (table T H)) (rh17 (table T H) 1) z z P d ∧
        Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           let x := Audit236.point (mc17 dt Y) (mW (table T H)) (rm17 (table T H) 1 false) h
           let y := Audit236.point (hc17 (table T H) Y) (wh17 (table T H)) (rh17 (table T H) 1) h
           x ≤ rhs27 A d Y z 1 z h ∧ y ≤ rhs27 B d Y z 1 z h ∧
           x ≤ C * ((z:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*(7/64):ℝ) ∧
           y ≤ D * ((z:ℝ)*h*Y)^d * Y^2) ∧
        (∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) ∧
        Audit236.Expansion T 1 ∧ Audit236.Expansion F 1 ∧
        Audit236.Expansion T (sigmaCusp z 1) ∧ Audit236.Expansion F (sigmaCusp z 1) ∧
        Petersson (areaAt z) z K ∧
        (∀ h : ℕ, 0 < h → EKBlock.Windows T F h (fun j => product (column U 1 h)
          (column U 1 (Review101.idx true (j+1)))) (infinityCol z h)) ∧
          (∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (H.form k.val i)) ∧
        (∀ h l : ℕ, 0 < h → 0 < l →
            let L := column U 1 h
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
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        let L := column U 1 h
        let R := column U (GoldbachBelowTwo.Zhu.sigmaOne z) (Review101.idx b n)
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 dt (j:ℝ), mBook (table T H) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table T H) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            product L R t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
include fixed

theorem charts (p : AtInfinity) : PhaseEndpoint43.InfinityEndpoint := by
  intro ε he
  obtain ⟨J, hj, all⟩ := price p he
  obtain ⟨_,_,_,_,_,_,_,_,levels⟩ := fixed 1 one_pos
  refine ⟨J, hj, ?_⟩
  intro q hq
  obtain ⟨T,F,H,K,m,U,dt,base,_,_,chart,_,_,_,ef,_⟩ := levels q hq
  exact ⟨F,K,base,ef,chart,all q hq F K base ef⟩

theorem grid (p : AtInfinity) : Bridge40.GridExcess :=
  Bridge40.grid_of_one (PhaseEndpoint43.oneCut_of_infinity (charts fixed p))
end
end Published43
section
variable (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (BM : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
    ∀ q : ℕ, 0 < q → ∀ n : ℕ, 0 < n →
    ∃ (ι : Type) (_ : Fintype ι) (J : ι ≃ Review205.Seeds q) (u : ι → ℝ → ℂ),
      Column J 1 n u ∧ ∀ᵐ t : ℝ, t ≠ 0 →
        (∑ i, (n:ℝ) / Real.cosh (Real.pi*t) * ‖u i t‖^2) ≤
          C * ((q:ℝ)*(n:ℝ)^2*(1+|t|))^e * Nat.gcd n (Scalar208.root q) / Scalar208.root q)
    (fixed : ∀ d : ℝ, 0 < d → ∃ A B C D M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ z : ℕ, 1 ≤ z → ∃ (T F : Maa) (H K : HolData) (m : ℕ)
        (U : ℝ → Fin m → ℍ → ℂ) (dt : (table T H).Discrete)
        (base : (table F K).BasisAt z),
        Band26 (mc17 dt) (mW (table T H)) (rm17 (table T H) 1 false) z z M d ∧
        Band26 (hc17 (table T H)) (wh17 (table T H)) (rh17 (table T H) 1) z z P d ∧
        Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           let x := Audit236.point (mc17 dt Y) (mW (table T H)) (rm17 (table T H) 1 false) h
           let y := Audit236.point (hc17 (table T H) Y) (wh17 (table T H)) (rh17 (table T H) 1) h
           x ≤ rhs27 A d Y z 1 z h ∧ y ≤ rhs27 B d Y z 1 z h ∧
           x ≤ C * ((z:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*(7/64):ℝ) ∧
           y ≤ D * ((z:ℝ)*h*Y)^d * Y^2) ∧
        (∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) ∧
        Audit236.Expansion T 1 ∧ Audit236.Expansion F 1 ∧
        Audit236.Expansion T (sigmaCusp z 1) ∧ Audit236.Expansion F (sigmaCusp z 1) ∧
        Petersson (areaAt z) z K ∧
        (∀ h : ℕ, 0 < h → EKBlock.Windows T F h (fun j => product (column U 1 h)
          (column U 1 (Review101.idx true (j+1)))) (infinityCol z h)) ∧
          (∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (H.form k.val i)) ∧
        (∀ h l : ℕ, 0 < h → 0 < l →
            let L := column U 1 h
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
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        let L := column U 1 h
        let R := column U (GoldbachBelowTwo.Zhu.sigmaOne z) (Review101.idx b n)
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 dt (j:ℝ), mBook (table T H) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table T H) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            product L R t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
include T24 BM fixed
/-- A conditional theorem: the exceptional tail is no longer a separate input.
The standard GRH and the seven displayed mathematical inputs are still binders. -/
theorem exact_published43
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (Fma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset 0 p (D.form i) = c • D.form i)
    (Fhol : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset k.val p (K.form k.val i) = c • K.form k.val i)
    (ks : ∀ q : ℕ, 1 ≤ q → ∀ x ∈ Review207.Scalar216.CuspValues q, 975/4096 ≤ x)
    (p12 : Published43.AtInfinity) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_forum41 T24 BM fixed grh Fma Fhol ks (Published43.grid fixed p12)

#print axioms Published43.price
#print axioms Published43.charts
#print axioms Published43.grid
#print axioms exact_published43
end
end GoldbachBelowTwo.Hydra051
