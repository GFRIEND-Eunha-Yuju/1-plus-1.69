import Direct7
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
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

open GoldbachBelowTwo.Hydra051
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E10

open Z216.Fold Geo208.BookSieve.Grid212 Transfer37 Bridge40

variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ}

/-- 逐行共轭，保持特征值、重数和原有的行次序。 -/
private def conjugated (B : Book) : Book :=
  { B with
    form := fun i ↦ bar (B.form i)
    rho := fun i σ m ↦ conj (B.rho i σ (-m)) }

omit [NeZero q] in
private theorem conjugated_at {B : Book} (u : AtM B q 1) :
    AtM (conjugated B) q 1 := by
  refine ⟨(full_iff_basis (B := conjugated B) u.basis.discrete).mp
    (u.basis.full.turn true), ?_⟩
  intro i w
  have e (m : ℤ) :
      conj (maassWhittaker (spec (B.ev i)) (-m) w) =
        maassWhittaker (spec (B.ev i)) m w := by
    by_cases hm : m = 0
    · simp [hm, maassWhittaker]
    simp only [maassWhittaker, neg_eq_zero, ite_eq_right hm, map_mul, Complex.conj_ofReal,
      K_real, bar_e, Int.cast_neg, abs_neg, neg_mul, neg_neg]
  have t := (Equiv.hasSum_iff (Equiv.neg ℤ)).mpr
    ((u.read i w).map (starRingEnd ℂ) Complex.continuous_conj)
  simpa only [Function.comp_def, Equiv.neg_apply, map_mul, e, conjugated, bar] using t

/-- 共轭基上正频列的模等于原基上负频列的模。 -/
private theorem column_norm (B : Book) (n i : ℕ) :
    ‖Audit236.column (conjugated B) 1 false n i‖ = ‖Audit236.column B 1 true n i‖ := by
  simp only [Audit236.column, mW, rm17, Review101.idx, Bool.false_eq_true, ite_false,
    ite_true, Book.wh, conjugated, Int.natAbs_neg, norm_mul, norm_div, Complex.norm_conj]

/-- 无穷尖点的正频大筛界。只用同一尖点的闭谱窗。 -/
private theorem infinity_band {B : Book} (s : TwoBand62) (u : AtM B q 1) :
    ∃ M : ℝ, Band26 (mc17 u.basis.discrete) (mW B) (rm17 B 1 false) q q M 1 := by
  obtain ⟨M, _, _, _, levels⟩ := s 1 one_pos
  refine ⟨M, ?_⟩
  intro Y hy N hn a
  obtain ⟨G, L, gb, eg, _, em, _⟩ := levels q (NeZero.pos q) 1 (Or.inl rfl) Y hy N hn a
  have g : AtM (table G L) q 1 := ⟨gb, fun i ↦ eg.read (gb.pos i) L⟩
  rw [rate_eq (NeZero.pos q) (Or.inl (rfl : q = q))]
  exact (u.cap g Y N a).trans_le em

/-- 在原基的全部谱行上求和。尾估计仅用于首个有限谱窗以外的行。 -/
private theorem columns_summable {B : Book} (u : AtM B q 1) (s : TwoBand62)
    (a : RealTail true f) (hh : 0 < h) (hn : 0 < n) :
    Summable (fun i ↦ conj (Audit236.column B 1 false h i) * Audit236.column B 1 true n i *
      negK f (spec (B.ev i))) := by
  obtain ⟨X, T, H, hx, ht, hH, ha⟩ := a
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨M, bd⟩ := infinity_band s u
  obtain ⟨L, hL, hl⟩ := u.growth u ht hh bd
  obtain ⟨R, _, hr⟩ := (conjugated_at u).growth u ht hn bd
  have he : Cut.Single (caps u.basis.discrete T) (Audit236.column B 1 false h)
      (Audit236.column B 1 true n) (fun i ↦ negK f (spec (B.ev i))) X T := by
    refine ⟨max L R, H, hL.trans (le_max_left _ _), hH, fun j ↦ ?_⟩
    have hj : 0 ≤ Cut.size j := sq_nonneg _
    have hr' := hr j
    simp only [column_norm] at hr'
    exact ⟨(hl j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hj),
      hr'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hj),
      real_shell u.basis.discrete 0 hx ht hH ha j⟩
  exact (Cut.absolute (caps_mono u.basis.discrete ht') (caps_top _ ht')
    (he.shells ht' hx)).of_norm

/-- 两个同尖点的归一化列恰好还原原式的左共轭、右负频及谱权。 -/
private theorem column_pair (A : R7.Level q) (hh : 0 < h) (hn : 0 < n) (i : ℕ) :
    conj (Audit236.column (table A.S.F A.H) 1 false h i) *
      Audit236.column (table A.S.F A.H) 1 true n i =
    EKBlock.pair A.S.F h 1 (Review101.idx true n) i * EKBlock.factor h n (A.S.F.ev i) := by
  have hs := congrArg Complex.ofReal (Real.sq_sqrt (weight_pos_of_pos ((A.S.base A.H).pos i)).le)
  rw [Complex.ofReal_pow, spectral_weight] at hs
  unfold Audit236.column rm17
  rw [table_wh _ _ _ _ (idx_ne false hh), table_wh _ _ _ _ (idx_ne true hn)]
  simp only [table] at hs
  simp only [EKBlock.pair, EKBlock.factor, mW, table, Review101.idx, Bool.false_eq_true,
    ite_false, map_mul, Complex.conj_ofReal, Real.sqrt_mul (Nat.cast_nonneg h),
    Complex.ofReal_mul, div_eq_mul_inv]
  rw [← hs]
  ring

/-- AxisMinus 的离散级数在原 test 范围内可和，无须例外谱隙估计。 -/
theorem summable_of_sieve (s : Sieve) (u : Topa24) (A : R7.Level q)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Summable (fun i ↦ negK f (spec (A.S.F.ev i)) *
      (EKBlock.pair A.S.F h 1 (Review101.idx true n) i * EKBlock.factor h n (A.S.F.ev i))) := by
  have sel := selected (classical_large (unpack s))
  have bands := P39.bands_of_pascadi39 (P39.frames_of_selected sel) (P39.all_bases sel)
  have tail := ((annulus_of_lemma24 (page_of_whole (estimate24 u)).lemma24).cover
    true hf.1 hf.2.1 hf.2.2).2
  have a : AtM (table A.S.F A.H) q 1 := atI A.toPair
  refine (columns_summable a bands tail hh hn).congr fun i ↦ ?_
  rw [column_pair A hh hn i, mul_comm]
  rfl

/-- 与 R7 的三个输入兼容。 -/
theorem summable (u : Topa24) (s : Sieve) (_k : P26) (A : R7.Level q)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Summable (fun i ↦ negK f (spec (A.S.F.ev i)) *
      (EKBlock.pair A.S.F h 1 (Review101.idx true n) i * EKBlock.factor h n (A.S.F.ev i))) :=
  summable_of_sieve s u A hh hn hf

#check @summable_of_sieve
#check @summable
#print axioms summable_of_sieve
#print axioms summable

end E10
end R8
end GoldbachBelowTwo.Hydra051.Independent
