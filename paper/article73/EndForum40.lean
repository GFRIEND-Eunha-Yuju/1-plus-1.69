import ForumPrime40
import PhaseNorm40
import GridBudget40
import Integral208
/-! A conditional reduction at the unchanged strict endpoint. The two prime lines
are stated for literal slash sums. Only positive half-grid indices strictly below
2q and positive row excesses in the strict residual window require an estimate. -/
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
namespace Forum40

def untwist (q : ℕ) (σ : SL2R) (n : ℕ) : ℂ :=
  if σ = 1 then 1 else eAdd (-((n:ℝ)/q))

theorem untwist_norm (q : ℕ) (σ : SL2R) (n : ℕ) : ‖untwist q σ n‖ = 1 := by
  unfold untwist
  split
  · exact norm_one
  · exact Review208.phase_norm _

theorem maLine
    (Fma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset 0 p (D.form i) = c • D.form i) :
    ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        heckeOp 0 q p (D.form i) = c • D.form i := by
  intro q hq
  obtain ⟨D,hd,he⟩ := Fma q hq
  exact ⟨D,hd,fun i p hp hc => (line_iff hp hc).mpr (he i p hp hc)⟩

theorem holLine
    (Fhol : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset k.val p (K.form k.val i) = c • K.form k.val i) :
    ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        heckeOp k.val q p (K.form k.val i) = c • K.form k.val i := by
  intro q hq
  obtain ⟨K,hk,he⟩ := Fhol q hq
  exact ⟨K,hk,fun k i p hp hc => (line_iff hp hc).mpr (he k i p hp hc)⟩

theorem gap_from_values
    (ks : ∀ q : ℕ, 1 ≤ q → ∀ x ∈ Review207.Scalar216.CuspValues q, 975/4096 ≤ x)
    (basis : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q) : P26 firstValue := by
  have hf : Review207.Scalar216.CuspFirst firstValue := by
    intro q hq
    obtain ⟨B,hb⟩ := basis q hq
    exact firstValue_least hb
  exact (Review207.Scalar216.p26_iff hf.pos).mpr (fun q hq => ks q hq _ (hf q hq).1)

theorem phase_to_regular
    (P9 : ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
      ∀ T : ℝ, 1 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      ∃ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ ∧ Petersson (areaAt q) q K ∧
      let D := table F K
      let R := C * (T^2 + (q:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (fun i n => untwist q σ n * holColumn F K σ i n) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => untwist q σ n * D.rho i σ n) a ≤ R) :
    ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
      ∀ T : ℝ, 1 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      ∃ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ ∧ Petersson (areaAt q) q K ∧
      let D := table F K
      let R := C * (T^2 + (q:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (holColumn F K σ) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => D.rho i σ n) a ≤ R := by
  intro d hd
  obtain ⟨C,hc,H⟩ := P9 d hd
  refine ⟨C,hc,?_⟩
  intro q hq σ hs T ht N hn
  exact (p9_phase_iff (N := N) (u := untwist q σ) q σ T (C * (T^2 + (q:ℝ)⁻¹*N^(1+d)))
    (fun n _ => untwist_norm q σ n)).mp (H q hq σ hs T ht N hn)

end Forum40
open Forum40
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
include T24 BM paper
/-- The eight non-GRH inputs are explicit; this is not a GRH-only theorem. -/
theorem exact_forum40
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (Fma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset 0 p (D.form i) = c • D.form i)
    (Fhol : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset k.val p (K.form k.val i) = c • K.form k.val i)
    (ks : ∀ q : ℕ, 1 ≤ q → ∀ x ∈ Review207.Scalar216.CuspValues q, 975/4096 ≤ x)
    (P9 : ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
      ∀ T : ℝ, 1 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      ∃ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ ∧ Petersson (areaAt q) q K ∧
      let D := table F K
      let R := C * (T^2 + (q:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (fun i n => untwist q σ n * holColumn F K σ i n) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => untwist q σ n * D.rho i σ n) a ≤ R)
    (grid : Bridge40.GridExcess) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have frames := frames37 paper
  have basis : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q := by
    intro q hq
    obtain ⟨F,K,hb,_⟩ := frames q hq
    exact ⟨table F K,hb⟩
  have hm := maLine Fma
  have gap := gap_from_values ks basis
  have floor : Excess36.Floors := by
    intro q hq
    obtain ⟨D,hd,_,hl⟩ := Forum39.maaF hm gap basis q hq
    exact ⟨D,hd,hl⟩
  have h9 := phase_to_regular P9
  exact exact_forum39 T24 BM paper grh hm (holLine Fhol) gap h9
    (fill_grid (regular_local h9) floor grid)

#print axioms Forum40.maLine
#print axioms Forum40.holLine
#print axioms Forum40.gap_from_values
#print axioms Forum40.phase_to_regular
#print axioms exact_forum40
end
end GoldbachBelowTwo.Hydra051
