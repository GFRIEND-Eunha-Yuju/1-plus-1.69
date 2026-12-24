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

namespace E09

open Z216.Fold
open Z216.Fold.Print (realLine)
open Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Transfer37 Bridge40

variable {q : ℕ} [NeZero q] {h l : ℕ} {f : ℝ → ℂ}

private theorem bandsII (s : Sieve) : TwoBand62 := by
  have t := selected (classical_large (unpack s))
  exact P39.bands_of_pascadi39 (P39.frames_of_selected t) (P39.all_bases t)

/-- Both columns use the positive band at infinity, including the right endpoint. -/
private theorem columns {B : Book} (a : AtM B q 1) (s : TwoBand62)
    (tail : RealTail false f) (hh : 0 < h) (hl : 0 < l) (v : ℂ) :
    Summable (fun i ↦ conj (Audit236.column B 1 false h i) * Audit236.column B 1 false l i *
      transform false f v (spec (B.ev i))) := by
  obtain ⟨M, _, _, _, levels⟩ := s 1 one_pos
  have band : Band26 (mc17 a.basis.discrete) (mW B) (rm17 B 1 false) q q M 1 := by
    intro Y hy N hn c
    obtain ⟨G, K, gb, eg, _, em, _⟩ := levels q (NeZero.pos q) 1 (.inl rfl) Y hy N hn c
    have g : AtM (table G K) q 1 := ⟨gb, fun i ↦ eg.read (gb.pos i) K⟩
    rw [rate_eq (NeZero.pos q) (Or.inl rfl)]
    exact (a.cap g Y N c).trans_le em
  obtain ⟨X, T, H, hx, ht, hH, ha⟩ := tail
  have ht' := zero_lt_one.trans_le ht
  obtain ⟨L, hL, left⟩ := a.growth a ht hh band
  obtain ⟨R, _, right⟩ := a.growth a ht hl band
  have he : Cut.Single (caps a.basis.discrete T) (Audit236.column B 1 false h)
      (Audit236.column B 1 false l) (fun i ↦ transform false f v (spec (B.ev i))) X T := by
    refine ⟨max L R, H, hL.trans (le_max_left _ _), hH, fun j ↦ ?_⟩
    have hj : 0 ≤ Cut.size j := sq_nonneg _
    exact ⟨(left j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hj),
      (right j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hj),
      real_shell _ v hx ht hH ha j⟩
  exact (Cut.absolute (caps_mono a.basis.discrete ht') (caps_top _ ht') (he.shells ht' hx)).of_norm

/-- The discrete summand of AxisPlus in the original EK normalization. -/
theorem summableM (u : Topa24) (s : Sieve) (A : R7.Level q)
    (hh : 0 < h) (hl : 0 < l) (hf : FoldPairs.test f) :
    Summable (fun i ↦ EKBlock.pair A.S.F h 1 l i * wII h l f (A.S.F.ev i)) := by
  have a : AtM (table A.S.F A.H) q 1 :=
    ⟨A.S.base A.H, fun i ↦ A.S.exp.read ((A.S.base A.H).pos i) A.H⟩
  have tail := ((annulus_of_lemma24 (page_of_whole (estimate24 u)).lemma24).cover
    false hf.1 hf.2.1 hf.2.2).2
  refine (columns a (bandsII s) tail hh hl (realLine false f 0)).congr fun i ↦ ?_
  have hs := congrArg Complex.ofReal (Real.sq_sqrt (weight_pos_of_pos (a.basis.pos i)).le)
  rw [Complex.ofReal_pow, spectral_weight] at hs
  simp only [Audit236.column, mW, rm17, Review101.idx, Bool.false_eq_true, ite_false,
    map_mul, Complex.conj_ofReal, EKBlock.pair, wII, EKBlock.factor,
    Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul, div_eq_mul_inv]
  rw [table_wh _ _ _ _ (Int.natCast_ne_zero.mpr hh.ne'),
    table_wh _ _ _ _ (Int.natCast_ne_zero.mpr hl.ne')]
  simp only [table] at hs ⊢
  rw [← hs]
  ring

-- The elementary product inequality used in HolSum62, with both coefficients at I.
private lemma product_bound (W x y : ℝ) (hw : 0 ≤ W) (a b : ℕ) :
    W * (x * y) * Real.sqrt ((a:ℝ)*b) ≤ W * x^2 * a + W * y^2 * b := by
  have aux (u v : ℝ) : u*v ≤ u^2 + v^2 := by nlinarith [sq_nonneg (u-v)]
  have hxy := aux (x * Real.sqrt a) (y * Real.sqrt b)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hxy
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  calc
    _ = W * (x * Real.sqrt a * (y * Real.sqrt b)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hxy hw).trans_eq (by ring)

/-- The finite block estimate is algebraic. Evaluate both slots at the identity. -/
private theorem blockII (F : Maa) (K : HolData) (h l : ℕ) (f : ℝ → ℂ) (k : Weights false) :
    ‖massII K h l k * holo f k.val‖ ≤
      (HolSum62.mass (table F K) 1 h k + HolSum62.mass (table F K) 1 l k) * ‖holo f k.val‖ := by
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [massII, holMix, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  simp only [HolSum62.mass, table, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact product_bound _ _ _ (Nat.cast_nonneg _) h l

/-- A quadratic majorant from the two spikes of the same infinity band. -/
private theorem quadraticII (s : TwoBand62) (A : R7.Level q) (hh : 0 < h) (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Weights false,
      HolSum62.mass (table A.S.F A.H) 1 h k + HolSum62.mass (table A.S.F A.H) 1 l k ≤
        C * (k.val : ℝ)^2 := by
  obtain ⟨P, hp, levels⟩ := HolSum63.bands s 1 one_pos
  have left := (levels q (NeZero.pos q) A.S.F A.H (B2.hol_of_area A.area)).1
  have hw : ∀ i, 0 ≤ wh17 (table A.S.F A.H) i := fun _ ↦ Nat.cast_nonneg _
  let D (m : ℕ) : ℝ := ((m:ℝ)/2)^(1+(1:ℝ)) / q
  have hD (m : ℕ) : 0 ≤ D m := by unfold D; positivity
  refine ⟨P * (1 + D h) + P * (1 + D l), by have := hD h; have := hD l; positivity, ?_⟩
  intro k
  have hk : 1 ≤ (k.val : ℝ) := by
    exact_mod_cast (show 1 ≤ k.val from le_trans (by decide) k.property.2.1)
  have bound (m : ℕ) (hm : 0 < m) :
      HolSum62.mass (table A.S.F A.H) 1 m k ≤ P * (1 + D m) * (k.val : ℝ)^2 := by
    have sp := left.spike hw hk hm
    rw [rate_eq (NeZero.pos q) (Or.inl rfl)] at sp
    refine (HolSum62.mass_le_point _ _ _ _).trans (sp.trans ?_)
    change P * ((k.val:ℝ)^2 + D m) ≤ _
    rw [mul_assoc P, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_mul_of_one_le_right (hD m) (one_le_pow₀ hk))) hp.le
  rw [add_mul]
  exact add_le_add (bound h hh) (bound l hl)

/-- The entire even weight series, including weight two. -/
theorem summableH (s : Sieve) (A : R7.Level q)
    (hh : 0 < h) (hl : 0 < l) (hf : FoldPairs.test f) :
    Summable (fun k : Weights false ↦ massII A.H h l k * holo f k.val) := by
  obtain ⟨C, hC, cm⟩ := quadraticII (bandsII s) A hh hl
  obtain ⟨B, D, hB, hD, cb⟩ := HolSum62.holo_bound hf.1.continuous hf.2.1
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hinj : Function.Injective (fun k : Weights false ↦ k.val - 1) := by
    intro k r e
    have hk := k.property.2.1
    have hr := r.property.2.1
    apply Subtype.ext
    change k.val - 1 = r.val - 1 at e
    omega
  have maj : Summable (fun k : Weights false ↦
      C * D * ((4 * B)^(k.val-1) / ((k.val-1).factorial:ℝ))) :=
    ((Real.summable_pow_div_factorial (4 * B)).comp_injective hinj).mul_left (C * D)
  refine Summable.of_norm_bounded maj fun k ↦ ?_
  have hk : (k.val:ℝ) ≤ (2:ℝ)^(k.val-1) := by
    have ht : k.val-1 < 2^(k.val-1) := Nat.lt_two_pow_self
    exact_mod_cast (show k.val ≤ 2^(k.val-1) by omega)
  have hs : (k.val:ℝ)^2 ≤ (4:ℝ)^(k.val-1) := by
    refine (pow_le_pow_left₀ (by positivity) hk 2).trans_eq ?_
    rw [sq, ← mul_pow]
    norm_num
  refine (blockII A.S.F A.H h l f k).trans ?_
  calc
    _ ≤ C * 4^(k.val-1) * (D * (B^(k.val-1) / ((k.val-1).factorial:ℝ))) :=
      mul_le_mul ((cm k).trans (mul_le_mul_of_nonneg_left hs hC)) (cb k)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Exactly the two series in AxisPlus. No gap bound is needed for positive frequencies. -/
theorem axisPlus_summable (u : Topa24) (s : Sieve) (A : R7.Level q) (hh : 0 < h) :
    ∀ l : ℕ, 0 < l → ∀ f : ℝ → ℂ, FoldPairs.test f →
      Summable (fun i ↦ EKBlock.pair A.S.F h 1 l i * wII h l f (A.S.F.ev i)) ∧
      Summable (fun k : Weights false ↦ massII A.H h l k * holo f k.val) := by
  intro l hl f hf
  exact ⟨summableM u s A hh hl hf, summableH s A hh hl hf⟩

#print axioms summableM
#print axioms summableH
#print axioms axisPlus_summable
#check @axisPlus_summable

end E09
end R8
end GoldbachBelowTwo.Hydra051.Independent
