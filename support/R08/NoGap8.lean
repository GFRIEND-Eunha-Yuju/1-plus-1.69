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


open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper Z216.Fold Transfer37 Bridge40
open Z216.Fold.Print (realLine)
namespace NoGap
private def conjugated (B : Book) : Book :=
  { B with
    form := fun i ↦ bar (B.form i)
    rho := fun i σ m ↦ conj (B.rho i σ (-m)) }


private theorem conjugated_at {q : ℕ} {σ : SL2R} {B : Book} (u : AtM B q σ) :
    AtM (conjugated B) q σ := by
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
private theorem column_norm (σ : SL2R) (B : Book) (n i : ℕ) :
    ‖Audit236.column (conjugated B) σ false n i‖ = ‖Audit236.column B σ true n i‖ := by
  simp only [Audit236.column, mW, rm17, Review101.idx, Bool.false_eq_true, ite_false,
    ite_true, Book.wh, conjugated, Int.natAbs_neg, norm_mul, norm_div, Complex.norm_conj]

theorem hm
    (T24 : ∃ C G L H : ℝ,
      ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
      ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (sieve : TwoBand62)
    {z : ℕ} [NeZero z] {F : Maa} {K : HolData} (base : (table F K).BasisAt z)
    (ei : Expansion F 1) (ej : Expansion F (sigmaCusp z 1))
    (b : Bool) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (h n : ℕ) (hh : 0 < h) (hn : 0 < n) :
    Summable (mBook (table F K) z b h n f (realLine false f 0)) := by
  have u : TwoM (table F K) z :=
    ⟨⟨base, fun i ↦ ei.read (base.pos i) K⟩, ⟨base, fun i ↦ ej.read (base.pos i) K⟩⟩
  obtain ⟨M, left, pos⟩ := MaaSum63.positive_bands sieve u

  have tail := ((annulus_of_lemma24 (page_of_whole T24).lemma24).cover b hf hc hs).2
  cases b
  · exact u.absolute u left pos tail hh hn (realLine false f 0)
  let v := realLine false f 0
  obtain ⟨X,T,H,hx,ht,hH,ha⟩ := tail
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨L,hL,hl⟩ := u.left.growth u.left ht hh left
  obtain ⟨R,_,hr⟩ := (conjugated_at u.right).growth u.right ht hn pos
  let B := table F K
  have he : Cut.Single (caps u.left.basis.discrete T) (Audit236.column B 1 false h)
      (Audit236.column B (sigmaCusp z 1) true n) (fun i => transform true f v (spec (B.ev i))) X T := by
    refine ⟨max L R,H,hL.trans (le_max_left _ _),hH,fun j => ?_⟩
    have hj : 0 ≤ Cut.size j := sq_nonneg _
    have hr' := hr j
    simp only [column_norm] at hr'
    exact ⟨(hl j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hj),
      hr'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hj),real_shell _ v hx ht hH ha j⟩
  have ha' := Cut.absolute (caps_mono u.left.basis.discrete ht') (caps_top _ ht') (he.shells ht' hx)
  exact ha'.of_norm.congr (fun i => (mBook_column u true h n f v i).symm)

theorem sums (a : LockTrace60.expectedT) (s : TwoBand62)
    {q h n : ℕ} [NeZero q] {F : Maa} {K : HolData} (base : (table F K).BasisAt q)
    (ei : Expansion F 1) (ew : Expansion F (fricke q (NeZero.pos q))) (p : Petersson (areaAt q) q K)
    (b : Bool) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Set.Ioi 0) (hh : 0 < h) (hn : 0 < n) :
    Summable (Fricke64.wm q F b h n f) ∧
    (b = false → Summable (fun k : Weights b => ∑ i, Fricke64.wk q F K h n f k.val i)) := by
  obtain ⟨G,bg,il,jr,ev,left,right⟩ := Fricke64.complete (NeZero.pos q) base ei ew
  have nz (u : Bool) : Fricke64.phase q u n ≠ 0 := Complex.exp_ne_zero _
  constructor
  · apply (summable_mul_left_iff (nz b)).mp
    refine (hm a s bg il jr b f hf hc hs h n hh hn).congr fun i => ?_
    have hz : (h:ℤ) ≠ 0 := by omega
    rw [mBook, table_wh _ _ _ _ hz, table_wh _ _ _ _ (idx_ne b hn), left,
      right _ _ (idx_ne b hn), Fricke64.wm, Fricke64.phase]
    simp only [table, ev]
    ring
  · intro eb
    subst b
    apply (summable_mul_left_iff (nz false)).mp
    refine (HolSum63.hk (b:=false) s base p hf.continuous hc hh hn rfl).congr fun k => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := Fricke64.hshift (NeZero.pos q) hn p F k i
    unfold hBook Fricke64.wk Fricke64.phase
    simp only [table] at e ⊢
    rw [e]
    simp only [Review101.idx, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
    ring

open R7.D19
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ}
theorem summable_wm (u : Topa24) (s : P39.Selected39)
    (D : Article4.Pair q) (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Summable (Fricke64.wm q D.F b h n f) := by
  have frames := P39.frames_of_selected s
  have bands := P39.bands_of_pascadi39 frames (P39.all_bases s)
  exact (sums (estimate24 u) bands D.base D.ei D.ew D.hol b
    hf.1 hf.2.1 hf.2.2 hh hn).1

theorem mt (u : Topa24) (s : P39.Selected39)
    (S : Bare q) {H : HolData} (p : B2.AreaHol q H) (E : Article4.Pair q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Tendsto (Ordered23.maassPrefix (Sources.wt S b h n f)) atTop
      (𝓝 (∑' i, Fricke64.wm q E.F b h n f i)) := by
  let D := pair S H p
  have hd := (summable_wm u s D b hh hn hf).hasSum.comp (mc17_nat_top D.base.discrete)
  have he := (summable_wm u s E b hh hn hf).hasSum.comp (mc17_nat_top E.base.discrete)
  have eq : (∑' i, Fricke64.wm q D.F b h n f i) = ∑' i, Fricke64.wm q E.F b h n f i := by
    apply tendsto_nhds_unique hd
    exact he.congr (fun j : ℕ => maass_cut E D b hh hn f (j : ℝ))
  rw [← eq, show Sources.wt S b h n f = Fricke64.wm q D.F b h n f by
    funext i
    obtain ⟨e₁,e₂⟩ := parameter_eq hf b (S.eig i)
    rw [Sources.wt,e₁,e₂]
    rfl]
  exact Ordered23.maassPrefix_limit (summable_wm u s D b hh hn hf)


#print axioms hm
#print axioms sums
#print axioms mt
end NoGap

end R8
end GoldbachBelowTwo.Hydra051.Independent
