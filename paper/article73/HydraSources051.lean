import HydraSparse051
import GapDirect051
import MNorm051
import HNorm051
/-! Conditional reduction with the actual K and q-expansion bounds. No requirement
    on the first coefficient. The rowwise spectral floor is an explicit premise;
    the separate existence of a second spectrally gapped book is derived. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Budget.Fold.Print (raw)
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (endpoint)
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)

/-- No uniformity in the seed, good prime, level or row. -/
def CoeffRays (q : ℕ) (s : ℝ) (c : ℕ → ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ p : ℕ, p.Prime → p.Coprime q →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ j : ℕ,
      ‖c (m*p^j)‖ ≤ C * ((m*p^j : ℕ) : ℝ) ^ (s + ε)

theorem coeffRays_of_positive {q : ℕ} {s : ℝ} {c : ℕ → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 0 < n → ‖c n‖ ≤ C * (n:ℝ) ^ (s + ε)) :
    CoeffRays q s c := by
  intro m hm p hp _ ε he
  obtain ⟨C,hC⟩ := h ε he
  exact ⟨C,fun j ↦ hC _ (Nat.mul_pos hm (pow_pos hp.pos j))⟩

/-- Use the actual expansion of the row at infinity, not the exceptional-only
    series at the other cusp. Even a vanishing sampled line costs nothing. -/
theorem msparse_of_K {q : ℕ} (D : Family) (r : ℕ → ℤ → ℂ)
    (hs : ∀ i, MaassTotal (spec (D.ev i)) (D.form i) (r i))
    (h : ∀ i, CoeffRays q (7/64) (fun n ↦ r i n)) : MSparse q (projected D.ev D.form) := by
  intro i m hm _ _ p hp hc ε he
  obtain ⟨C,hC⟩ := h i m hm p hp hc ε he
  refine ⟨(2:ℝ)⁻¹ * C,fun j ↦ ?_⟩
  have hn := Nat.mul_pos hm (pow_pos hp.pos j)
  rw [raw_projected_eq_half_sampleDI D i hn, norm_mul, norm_inv, Complex.norm_two, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (2:ℝ)⁻¹ by norm_num)
  refine le_trans ?_ (hC j)
  rcases sampleDI_eq_or_zero_of_maassTotal (hs i) (m*p^j : ℕ) with hh|hh
  · exact le_of_eq (congrArg norm hh)
  · rw [hh, norm_zero]
    exact norm_nonneg _

theorem hsparse_of_qExp {q : ℕ} (H : HolData)
    (h : ∀ k : Weights false, ∀ i : Fin (H.dim k.val), CoeffRays q (((k.val:ℝ)-1)/2)
      (fun n ↦ PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form k.val i)))) : HSparse q H := by
  intro k i m hm _ _ p hp hc ε he
  obtain ⟨C,hC⟩ := h k i m hm p hp hc ε he
  refine ⟨C,fun j ↦ ?_⟩
  rw [zero_add]
  exact (norm_raw_psiQ_le_iff _ k.property.1 (Nat.mul_pos hm (pow_pos hp.pos j)) C ε).mpr (hC j)

/-- Separate the genuine mathematical inputs from their Lean interface glue. -/
def MaaSources : Prop := ∀ q : ℕ, 1 ≤ q → ∃ (D : Family) (r : ℕ → ℤ → ℂ),
    PeterssonONB q D ∧ (∀ i, ∃ a, GoodEigen 0 q (D.form i) a) ∧
    (∀ i, 975/4096 ≤ D.ev i) ∧ (∀ i, MaassTotal (spec (D.ev i)) (D.form i) (r i)) ∧
    (∀ i, CoeffRays q (7/64) (fun n ↦ r i n))

def HolSources : Prop := ∀ q : ℕ, 1 ≤ q → ∃ H : HolData,
    Petersson (areaAt q) q H ∧ EigenH q H ∧
    (∀ k : Weights false, ∀ i : Fin (H.dim k.val), CoeffRays q (((k.val:ℝ)-1)/2)
      (fun n ↦ PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (H.form k.val i))))

theorem source_basis (ma : MaaSources) (tr : Kuznetsov151) :
    MaassRays ∧ (∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q ∧ Bound150 B) := by
  have h : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      (∀ i, ∃ a, GoodEigen 0 q (D.form i) a) ∧ MSparse q (projected D.ev D.form) ∧
      (∀ i, 975/4096 ≤ D.ev i) := by
    intro q hq
    obtain ⟨D,r,hD,he,hg,hs,hb⟩ := ma q hq
    exact ⟨D,hD,he,msparse_of_K D r hs hb,hg⟩
  constructor
  · intro q hq
    obtain ⟨D,hD,he,hs,_⟩ := h q hq
    exact ⟨D,hD,he,hs⟩
  · intro q hq
    obtain ⟨D,hD,_,_,hg⟩ := h q hq
    exact tr.gap_of_onb hq hD hg

theorem source_holo (ho : HolSources) : HoloRays := by
  intro q hq
  obtain ⟨H,hH,he,hg⟩ := ho q hq
  exact ⟨H,hH,he,hsparse_of_qExp H hg⟩

theorem exact_sources051
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (ma : MaaSources) (ho : HolSources) (tr : Kuznetsov151)
    (di : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
        ∃ (D : Family) (r : ℕ → ℤ → ℂ) (u : ℝ),
          PeterssonONB q D ∧ SeriesDI q D r ∧ 2*u ≤ 1 ∧
          lhs D r (endpoint q N) a ≤
            C * ((q:ℝ)*N)^ε * (2:ℝ)^(2*u) * (1+N/q) * ‖a‖^2)
    (frames : ∀ δ : ℝ, 0 < δ → ∃ c : Costs, ∀ z : ℕ, 1 ≤ z →
      ∃ (U : Maa) (K : HolData) (w : TwoM (table U K) z),
        Petersson (areaAt z) z K ∧
        (let A := table U K
         Band26 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z z |c.ml| δ ∧
         Band26 (mc17 w.right.basis.discrete) (mW A) (rm17 A (sigmaCusp z 1) false) z 1 |c.mr| δ ∧
         Point27 (mc17 w.left.basis.discrete) (mW A) (rm17 A 1 false) z c.mp δ ∧
         Band26 (hc17 A) (wh17 A) (rh17 A 1) z z |c.hl| δ ∧
         Band26 (hc17 A) (wh17 A) (rh17 A (sigmaCusp z 1)) z 1 |c.hr| δ ∧
         Point27 (hc17 A) (wh17 A) (rh17 A 1) z c.hp δ)) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  obtain ⟨em,gap⟩ := source_basis ma tr
  exact exact_rays051 grh hp bm em (source_holo ho) tr gap di frames

#print axioms exact_sources051
end GoldbachBelowTwo.Hydra051
