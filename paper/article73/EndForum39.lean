import EndJournal39
import GapDirect051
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
namespace Forum39

/-- No data at bad primes, no real eigenvalue hypothesis or adjointness. -/
theorem line {k : ℤ} {q : ℕ} {f : ℍ → ℂ} (per : PeriodOne f)
    (h : ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ, heckeOp k q p f = c • f) :
    ∃ a, GoodEigen k q f a := by
  let a := fun p : ℕ => if t : p.Prime ∧ p.Coprime q then (h p t.1 t.2).choose else (0:ℂ)
  apply GoodOp.extend (a:=a) per
  intro p hp hc
  dsimp only [a]
  rw [dif_pos (show p.Prime ∧ p.Coprime q from ⟨hp,hc⟩)]
  exact (h p hp hc).choose_spec

/-- F, page 68: use any one Hecke ONB, not a simultaneous choice for T or P. -/
theorem maaF
    (Fma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        heckeOp 0 q p (D.form i) = c • D.form i)
    (gap : P26 firstValue)
    (basis : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q) :
    ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      (∀ i, ∃ a, GoodEigen 0 q (D.form i) a) ∧ (∀ i, 975/4096 ≤ D.ev i) := by
  have positive : ∀ q : ℕ, 1 ≤ q → 0 < firstValue q := by
    intro q hq
    obtain ⟨B,hb⟩ := basis q hq
    exact (firstValue_least hb).1.1
  intro q hq
  obtain ⟨D,hd,he⟩ := Fma q hq
  obtain ⟨B,hb⟩ := basis q hq
  obtain ⟨hl,ho⟩ := gap_support_of_basis hb
  have hm := gapBook_basis hd hl ho
  refine ⟨D,hd,fun i => line (period_maass (hd.cusp i)) (he i),?_⟩
  exact bound150_floor.mp ((first_floor hm).mpr
    ((Review207.Scalar216.p26_iff positive).mp gap q hq))

theorem holF
    (Fhol : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        heckeOp k.val q p (K.form k.val i) = c • K.form k.val i) :
    ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧ EigenH q K := by
  intro q hq
  obtain ⟨K,hk,he⟩ := Fhol q hq
  exact ⟨K,hk,fun k i => line (period_holo ((hk k).cusp i)) (he k i)⟩

end Forum39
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
/-- The two Hecke inputs are only the printed choice of bases, not laws
    on all analytic functions. This is still a conditional implication. -/
theorem exact_forum39
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (Fma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        heckeOp 0 q p (D.form i) = c • D.form i)
    (Fhol : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        heckeOp k.val q p (K.form k.val i) = c • K.form k.val i)
    (gap : P26 firstValue)
    (P9 : ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
      ∀ T : ℝ, 1 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      ∃ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ ∧ Petersson (areaAt q) q K ∧
      let D := table F K
      let R := C * (T^2 + (q:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (holColumn F K σ) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => D.rho i σ n) a ≤ R)
    (P12 : ∀ ε : ℝ, 0 < ε → ∃ C R : ℝ, 0 < C ∧ 1 ≤ R ∧
      ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
        ∃ (X : ℝ) (D : Family) (r : ℕ → ℤ → ℂ), endpoint q N ≤ R * X ∧
          PeterssonONB q D ∧ SeriesDI q D r ∧
          lhs D r X a ≤ C * ((q:ℝ)*N)^ε * (1+N/q) * ‖a‖^2) :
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
  have heights := bm_from_rows38 (off_cont BM) (off_diag BM) paper
  exact exact_endcut051 (page_of_whole T24) heights paper grh
    (Forum39.maaF Fma gap basis) (Forum39.holF Fhol)
    (regular_local P9) (exceptional_local P12 basis)

#print axioms Forum39.line
#print axioms Forum39.maaF
#print axioms Forum39.holF
#print axioms exact_forum39
end
end GoldbachBelowTwo.Hydra051
