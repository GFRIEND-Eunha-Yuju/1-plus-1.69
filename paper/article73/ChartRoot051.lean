import CompactRoot051
import RaySum051
/-! Chart-level producer for the compact-test endpoint. Only the common negative kernel
uses the Fourier data. The moving-matrix, EK, comparison and trace hypotheses stay local. -/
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

namespace FoldPairs
namespace RaySum
open Calibration.GammaRay

/-- `Chart.oneSided` asks for full invariance. A single moving matrix suffices:
the actual chart is horizontal after coefficient vanishing, hence zero. -/
theorem Chart.oneSided_of_moving {q : ℕ} {σ : ℝ} {c : ℕ → ℂ} {k : ℝ → ℂ} {w X : ℍ → ℂ}
    {α β p r s : ℂ} {hq : 0 < q} (ch : Chart σ c k α β p r w)
    (hσ : σ ^ 2 = 1) (hp : Horizontal hq 1 σ c k X) (hm : Horizontal hq (-1) σ c k X)
    (hr : Inversion hq w X) (hk : RadialTail k α β) (hs : LSeriesSummable (a q 1 σ c) s)
    (ha : 0 < α.re) (hb : 0 < β.re)
    (inv : ∃ g : SL2R, ent g 1 0 ≠ 0 ∧ ∀ v : ℍ, w (g • v) = w v) : FoldPairs.oneSided q w := by
  refine ch.oneSided hσ hp hm hr hk hs ha hb ?_
  obtain ⟨g, hg, hinv⟩ := inv
  have van := (ch.rayData hσ hp hm hr hk hs).zero ha hb
  have hor (v : ℍ) : w v = dc α β p r v.im := by
    have h0 : HasSum (fun _ : ℕ ↦ (0 : ℂ)) (w v - dc α β p r v.im) :=
      (ch v).congr_fun fun i ↦ by rw [van i, zero_mul]
    exact sub_eq_zero.mp (h0.unique hasSum_zero)
  have hw := horizontal_zero g hg hinv hor (small_dc ha hb p r)
  intro γ _ v
  rw [hw]
  rfl

/-- Alternate splice for clients keeping the literal `CompactRoot051` ray slot.
This does not use a moving matrix, an EK approximation, or any trace hypotheses. -/
theorem Chart.compact_input {q : ℕ} {σ : ℝ} {c : ℕ → ℂ} {k : ℝ → ℂ} {w X : ℍ → ℂ}
    {α β p₀ r₀ s : ℂ} {hq : 0 < q} (ch : Chart σ c k α β p₀ r₀ w)
    (hσ : σ ^ 2 = 1) (hp : Horizontal hq 1 σ c k X) (hm : Horizontal hq (-1) σ c k X)
    (hr : Inversion hq w X) (hk : RadialTail k α β) (hs : LSeriesSummable (a q 1 σ c) s) :
    ∃ (a d : ℕ → ℂ) (I D : ℝ → ℂ) (p r p₀ r₀ : ℂ) (k : ℍ → ℕ → ℂ),
      (∃ s₀ : ℂ, LSeriesSummable a s₀) ∧
      AnalyticOnNhd ℝ I Set.univ ∧ AnalyticOnNhd ℝ D Set.univ ∧
      (∀ᶠ x : ℝ in atTop,
        I x + remainder α β p r x = rayScale q x * G α β x * LSeries a x ∧
        D x = rayScale q x * (2*G α β (x+1)) * LSeries a x ∧
        I (-x) + remainder α β p r x = rayScale q x * G α β x * LSeries d x ∧
        -D (-x) = rayScale q x * (2*G α β (x+1)) * LSeries d x) ∧
      ∀ y : ℍ, Tendsto (fun j : ℕ ↦ ∑ i ∈ Finset.range j, a (i+1) * k y i)
        atTop (𝓝 (w y - dc α β p₀ r₀ y.im)) := by
  obtain ⟨I, D, hi, hd, form⟩ := compressed hq (ch.fourier hσ hp) (ch.fourier hσ hm)
    (hr.reflection σ α β p₀ r₀) hk hs
  obtain ⟨K, hpart⟩ := ch.partial q
  refine ⟨a q 1 σ c, a q (-1) σ c, I, D, rayCoeff q α p₀, rayCoeff q β r₀,
    p₀, r₀, K, ⟨s, hs⟩, hi, hd, ?_, hpart⟩
  have scale (x : ℝ) : base q x = rayScale q x := by
    unfold base prefactor rayScale
    rw [Complex.ofReal_mul]
  simpa only [scale] using form

end RaySum

/-- One good spectral point, for arbitrary row indices. No window bounds, `comparison`,
or EK input. The line sign is ±1; the surviving frequency sign is always +1. -/
theorem rows_of_chart {z h n : ℕ} {b : Bool} {t : ℝ} {ι : Type}
    {L R : ℝ → ι → ℂ} {N : ℕ → ℝ → ι → ℂ} (hz : 0 < z)
    (raw :
      let α := (1/2:ℂ) + (t:ℂ)*Complex.I
      let β := (1/2:ℂ) - (t:ℂ)*Complex.I
      ∃ (W : Submodule ℂ (ℍ → ℂ)) (u : ι → W) (v : Both z → W)
          (P Q : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W),
        (∀ w : W, (∀ j, M j w = 0) →
          (∃ g : SL2R, ent g 1 0 ≠ 0 ∧ ∀ y : ℍ, w.val (g • y) = w.val y) ∧
          ∃ (c : ℕ → ℂ) (k : ℝ → ℂ) (p₀ r₀ : ℂ) (X : ℍ → ℂ) (s₀ : ℂ),
            RaySum.Chart 1 c k α β p₀ r₀ w.val ∧
            RaySum.Horizontal hz 1 1 c k X ∧ RaySum.Horizontal hz (-1) 1 c k X ∧
            RaySum.Inversion hz w.val X ∧ RaySum.RadialTail k α β ∧
            LSeriesSummable (GammaRay.a z 1 1 c) s₀) ∧
        (∀ i, P (u i) = L t i) ∧ (∀ i, Q (u i) = R t i) ∧
        (∀ j i, M j (u i) = N j t i) ∧ (∀ i, P (v i) = col z 1 h t i) ∧
        (∀ i, Q (v i) = col z (GoldbachBelowTwo.Zhu.sigmaOne z) (Review101.idx b n) t i) ∧
        (∀ j i, M j (v i) = col z 1 (Review101.idx true (j+1)) t i)) :
    rowsAt z h n b L R N t := by
  obtain ⟨W, u, v, P, Q, M, charts, xp, xq, xm, yp, yq, ym⟩ := raw
  refine rows_of_rays hz W u v P Q M ?_ xp xq xm yp yq ym
  intro w hw
  obtain ⟨inv, c, k, p₀, r₀, X, s₀, ch, plus, minus, rev, tail, summ⟩ := charts w hw
  exact RaySum.Chart.oneSided_of_moving ch (by norm_num) plus minus rev tail summ
    (by norm_num [Complex.mul_re]) (by norm_num [Complex.mul_re]) inv

/-- After a separate producer supplies `opposite` and the rows, any joint finite-window
limit can be read with the full positive-axis integral. No per-source integrability. -/
theorem window_of_rows {z h n : ℕ} {b : Bool} {f : ℝ → ℂ} {ι : Type} [Fintype ι]
    {L R : ℝ → ι → ℂ} {N : ℕ → ℝ → ι → ℂ} {A : ℕ → ℂ} {y : ℂ}
    (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ q : ℕ, 0 < q → HeightDiagonals C e q)
    (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (op : opposite z h L N) (rows : ∀ᵐ t : ℝ, 0 < t → rowsAt z h n b L R N t)
    (lim : Tendsto (fun j : ℕ ↦ A j + (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
      product L R t * Scalar208.kernel b f t) atTop (𝓝 y)) :
    Tendsto (fun j ↦ A j + halfValue (product L R) b f) atTop (𝓝 y) := by
  have cut := window_limit (readColumns hp bm hz hh hn hf hc hs op rows).1
  simpa only [add_sub_cancel_right, sub_add_cancel] using
    (lim.sub cut).add_const (halfValue (product L R) b f)

end FoldPairs

section
-- Section variables, not a predicate alias: #check displays the complete input.
variable (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (ap : EKUnique.approx test negK)
    (paper : ∀ (z : ℕ) (hz : 1 ≤ z), ∀ b : Bool, ∀ f : ℝ → ℂ,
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
              ∃ (c : ℕ → ℂ) (k : ℝ → ℂ) (p₀ r₀ : ℂ) (X : ℍ → ℂ) (s₀ : ℂ),
                RaySum.Chart 1 c k α β p₀ r₀ w.val ∧
                RaySum.Horizontal hz 1 1 c k X ∧ RaySum.Horizontal hz (-1) 1 c k X ∧
                RaySum.Inversion hz w.val X ∧ RaySum.RadialTail k α β ∧
                LSeriesSummable (GammaRay.a z 1 1 c) s₀) ∧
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

/-- The compact comparisons supply only the infinity pairings. Row separation is
produced from the original chart, not from a separately assumed scalar identity. -/
theorem paired_of_chart : Paired151 := by
  apply FoldPairs.paired hp bm
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨U,K,m,L,R,N,s,base,left,right,hk,cmp,raw,ht,lim⟩ := paper z hz b f hf hc hs h n hh hn
  have two : TwoM (table U K) z :=
    ⟨⟨base, fun i ↦ left.read (base.pos i) K⟩, ⟨base, fun i ↦ right.read (base.pos i) K⟩⟩
  have op := opposite_of_compact ap cmp
  have rows : ∀ᵐ t : ℝ, 0 < t → rowsAt z h n b L R N t := by
    filter_upwards [raw] with t ht0 hpos
    exact rows_of_chart hz (ht0 hpos)
  refine ⟨U,K,m,L,R,N,s,two,hk,op,rows,ht,?_⟩
  exact window_of_rows hp bm hz hh hn hf hc hs op rows lim

/-- The same quantifiers, comparisons and strict exponent as `exact_compact051`;
only the Fourier/transform slot inside `paper` changed. -/
theorem exact_chart051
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
  exact exact_local051 grh hp bm me he (paired_of_chart hp bm ap paper) p39
    (local12_of_p_local39 p39 p12) t27 t28
end
end GoldbachBelowTwo.Hydra051
