import B3Window
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74
namespace B3
open Paper39 WitnessMove
open Review207.Budget.Fold.Print (root)

/-- T17 pp.149–150, 153. Symmetric W series at infinity, one positive
    frequency in rows 1 and 3 of Lemma 2.7, only on integer windows.
    A single admissible basis per test suffices. -/
def T17Rows : Prop :=
  ∀ d : ℝ, 0 < d → ∃ M H : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ N : ℕ, 1 ≤ N →
    ∀ n : ℕ, 0 < n → ∃ (F : Maa) (K : HolData) (b : (table F K).BasisAt q),
    Petersson (areaAt q) q K ∧ Expansion F 1 ∧
    (∑ i ∈ mc17 b.discrete N, (n:ℝ) * ‖F.rhoW i 1 n‖^2 /
      (Complex.cosh (Real.pi * spec (F.ev i))).re) ≤ M * majorant q n N d ∧
    (∑ i ∈ hc17 (table F K) N, ((i.1.val-1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2)) /
          holoScale i.1.val n‖^2 * n) ≤ H * majorant q n N d

theorem nat_of_rows (h : T17Rows) : T17Nat := by
  intro d hd
  obtain ⟨M,H,e⟩ := h d hd
  refine ⟨M,H,0,?_⟩
  intro q hq N hN n hn
  obtain ⟨F,K,b,p,ex,hm,hh⟩ := e q hq N hN n hn
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  refine ⟨F,K,mc17 b.discrete N,b,p,fun i hi ↦
    (mc17_iff b.discrete (b.pos i) hN').mpr hi.le,?_,hm,hh⟩
  intro i _ w
  have proj := (ex.read (i:=i) (b.pos i) K).project w (n:ℤ)
  simpa only [table,one_smul,Int.natAbs_natCast] using proj

theorem printed27_of_rows (h : T17Rows) : Transfer38.Printed27 :=
  printed27_of_nat (nat_of_rows h)

/-- P26 Lemma 3.8, first two sums, at infinity. We only need the
    natural tail K > A(d). The c_i are the actual positive Fourier column
    in the sqrt(y) K convention. No W series, other modes or basis
    uniformity are requested. -/
def P26Nat : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (C : ℝ) (A : ℕ), ∀ q : ℕ, 1 ≤ q →
    ∀ N : ℕ, A < N → ∀ n : ℕ, 0 < n →
    ∃ (F : Maa) (K : HolData) (b : (table F K).BasisAt q) (c : ℕ → ℂ),
    Petersson (areaAt q) q K ∧
    (∀ i ∈ mc17 b.discrete N, ∀ w : ℍ,
      Z216.Fold.Print.T17.mode (lineAt (F.form i) w) n =
        c i * Z216.Fold.Print.T17.radial (spec (F.ev i)) n w) ∧
    (∑ i ∈ mc17 b.discrete N, ‖c i‖^2 / (Complex.cosh (Real.pi * spec (F.ev i))).re) ≤
      C * majorant q n N d ∧
    (∑ i ∈ hc17 (table F K) N, ((i.1.val-1).factorial : ℝ) /
        (4*Real.pi*n)^(i.1.val-1) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2))‖^2) ≤
      C * majorant q n N d

theorem maass_ratio {n : ℕ} (hn : 0 < n) (c : ℂ) (D : ℝ) :
    4 * ((n:ℝ) * ‖c / (2 * (Real.sqrt n : ℂ))‖^2 / D) = ‖c‖^2 / D := by
  rw [norm_div, div_pow, norm_mul, mul_pow, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc]
  congr 1
  field_simp
  ring

theorem hol_ratio (F : Maa) (K : HolData) (i : (table F K).Hol false)
    {n : ℕ} (hn : 0 < n) :
    (4*Real.pi) * (((i.1.val-1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2)) /
          holoScale i.1.val n‖^2 * n) =
      ((i.1.val-1).factorial : ℝ) / (4*Real.pi*n)^(i.1.val-1) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2))‖^2 := by
  have hs : slashH 1 i.1.val (K.form i.1.val i.2) = K.form i.1.val i.2 := by
    funext w
    simp [slashH, ent]
  rw [← p38_hol_term72 F K i n, holColumn_eq i n hn, norm_mul, norm_mul, mul_pow, mul_pow,
    ← mul_assoc (holWeight (table F K) i), holWeight_eq, root, root_norm, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [rh17, wh17, table, psiQ, Int.toNat_natCast, hs]
  ring

theorem nat_of_p26 (h : P26Nat) : T17Nat := by
  intro d hd
  obtain ⟨C,A,e⟩ := h d hd
  refine ⟨C/4,C/(4*Real.pi),A,?_⟩
  intro q hq N hN n hn
  obtain ⟨F,K,b,c,p,r,hm,hh⟩ := e q hq N hN n hn
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let G : Maa := {F with rhoW := fun i σ m ↦
    if σ = 1 ∧ m = (n:ℤ) then c i / (2 * (Real.sqrt n : ℂ)) else F.rhoW i σ m}
  have bg : (table G K).BasisAt q := ⟨b.discrete,b.pos,b.cusp,b.gram,b.span⟩
  have co (i : ℕ) : G.rhoW i 1 n = c i / (2 * (Real.sqrt n : ℂ)) := by simp [G]
  have cover (i : ℕ) (hi : ‖spec (G.ev i)‖ < (N:ℝ)) : i ∈ mc17 b.discrete N :=
    (mc17_iff b.discrete (b.pos i) hN').mpr hi.le
  refine ⟨G,K,mc17 b.discrete N,bg,p,cover,?_,?_,?_⟩
  · intro i hi w
    rw [co, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt n ≠ 0)))]
    exact r i (cover i hi) w
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 4), mul_comm _ (4:ℝ),
      Finset.mul_sum]
    refine le_trans (le_of_eq ?_) hm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [co]
    exact maass_ratio hn (c i) _
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < 4*Real.pi),
      mul_comm _ (4*Real.pi), Finset.mul_sum]
    refine le_trans (le_of_eq ?_) hh
    exact Finset.sum_congr rfl fun i _ ↦ hol_ratio F K i hn

theorem printed27_of_p26 (h : P26Nat) : Transfer38.Printed27 :=
  printed27_of_nat (nat_of_p26 h)

theorem lemma38_of_p26 (mix : Concrete23) (h : P26Nat) : Projection.Lemma38 :=
  lemma38_of_nat mix (nat_of_p26 h)

end B3
end GoldbachBelowTwo.Hydra051.Independent
