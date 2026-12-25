import BandSource41
import RightBand41
/-! The right-chart bounds are consequences, not input.  The stronger joint
source below fixes the two trace systems before the frequencies and supplies
T 2.6 at infinity and a raw change of basis, not a bound at the other cusp.
This does not assert that the fixed data follow from the old per-test source. -/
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
namespace Joint41

/-- Raw chart information. No cutoff, no test vector, no sieve estimate. -/
def Chart (q : ℕ) (F : Maa) (K : HolData) : Prop :=
  ∃ (G : Maa) (L : HolData), (table G L).BasisAt q ∧ Expansion G (sigmaCusp q 1) ∧
    Petersson (areaAt q) q L ∧ F.ev = G.ev ∧ ∃ hd : K.dim = L.dim,
    (∀ (k : Weights false) (j : Fin (K.dim k.val)) (n : ℕ), 0 < n →
      untwist q (sigmaCusp q 1) n * PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
        (slashH (sigmaCusp q 1) k.val (L.form k.val (Fin.cast (congrFun hd k.val) j)))) =
      PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH 1 k.val (K.form k.val j)))) ∧
    (∀ i (n : ℕ), 0 < n → untwist q (sigmaCusp q 1) n * G.rhoW i (sigmaCusp q 1) n = F.rhoW i 1 n)

theorem partner {z : ℕ} {F : Maa} {K : HolData} {N : ℝ}
    (h : Chart z F K) (d : (table F K).Discrete) (R : ℝ) (hn : 1/2 ≤ N) :
    RightPartner z F K d R N := by
  obtain ⟨G,L,hb,eg,pl,he,hd,hh,hm⟩ := h
  exact ⟨G,L,hb,eg,pl,UntwistOn.of_coefficients d hn he hd hh hm⟩

section
variable (fixed : ∀ d : ℝ, 0 < d → ∃ A B C D M P : ℝ, 0 < M ∧ 0 < P ∧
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

theorem traces : ∀ d : ℝ, 0 < d → ∃ A B C D : ℝ, ∀ (z : ℕ) (_hz : 1 ≤ z), ∀ b : Bool, ∀ f : ℝ → ℂ,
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
            product L R t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)) := by
  intro d hd
  obtain ⟨A,B,C,D,M,P,_,_,all⟩ := fixed d hd
  refine ⟨A,B,C,D,?_⟩
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨T,F,H,K,m,U,dt,hb,_,_,_,bd,ct,et,ef,ut,uf,hk,cmp,ch,tr,rows,main⟩ := all z hz
  exact ⟨T,F,H,K,m,U,dt,hb,fun _ => bd h hh,ct,et,ef,ut,uf,fun _ => hk,cmp h hh,
    fun _ => ⟨ch,fun l hl => tr h l hh hl⟩,rows,main b f hf hc hs h n hh hn⟩

theorem both_bands : ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
      ∀ T : ℝ, 1 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      ∃ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ ∧ Petersson (areaAt q) q K ∧
      let D := table F K
      let R := C * (T^2 + (q:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (fun i n => untwist q σ n * holColumn F K σ i n) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => untwist q σ n * D.rho i σ n) a ≤ R := by
  apply p9_of_infinity
  intro d hd
  obtain ⟨A,B,C,D,M,P,hM,_,all⟩ := fixed d hd
  refine ⟨Band41.budget M P,Band41.budget_pos hM P,?_⟩
  intro z hz R hr N hn a
  obtain ⟨T,F,H,K,m,U,dt,hb,m26,h26,chart,_,ct,et,ef,_,_,hk,cmp,_,tr,rows,_⟩ := all z hz
  exact ⟨F,K,hb,ef,hk,partner chart hb.discrete R hn,
    Band41.infinity (base:=hb) (dt:=dt) hz et ef ct cmp rows tr m26 h26 hr hn a⟩
end
end Joint41
open Joint41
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
/-- Conditional. The stronger fixed-table data must be constructed; the reduction
in the number of explicit binders is not itself an elimination of a premise. -/
theorem exact_forum41
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (Fma : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset 0 p (D.form i) = c • D.form i)
    (Fhol : ∀ q : ℕ, 1 ≤ q → ∃ K : HolData, Petersson (areaAt q) q K ∧
      ∀ k : Weights false, ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset k.val p (K.form k.val i) = c • K.form k.val i)
    (ks : ∀ q : ℕ, 1 ≤ q → ∀ x ∈ Review207.Scalar216.CuspValues q, 975/4096 ≤ x)
    (grid : Bridge40.GridExcess) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_forum40 T24 BM (traces fixed) grh Fma Fhol ks (both_bands fixed) grid

#print axioms Joint41.partner
#print axioms Joint41.traces
#print axioms Joint41.both_bands
#print axioms exact_forum41
end
end GoldbachBelowTwo.Hydra051
