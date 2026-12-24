import K13
import Printed13
import I14
import H13
import H18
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K16
open H11
variable {q p h n : ℕ} [NeZero q] {H : HolData} {f : ℝ → ℂ}

/-- In the infinity chart, the same Hermitian matrix acts at all positive indices. -/
theorem matrix_I (a : B2.AreaHol q H) (k : W) (hp : p.Prime) (d : ¬ p ∣ q) :
    ∃ M : Matrix (Ix H k) (Ix H k) ℂ,
      (∀ i j, conj (M i j) = M j i) ∧
      ∀ m : ℕ, 0 < m → ∀ i, step p m (col H 1 k) i =
        ∑ j, M i j * col H 1 k m j := by
  let F := H.form k.val
  let M : Matrix (Ix H k) (Ix H k) ℂ := Matrix.of fun i j =>
    holInner (areaAt q) k.val (F j) (heckeOp k.val q p (F i))
  refine ⟨M, ?_, ?_⟩
  · intro i j
    have hc := hp.coprime_iff_not_dvd.mpr d
    obtain ⟨s⟩ := Hecke58.sheets (NeZero.pos q) hp hc
    exact (R12.Hol.symm q k.val _ _).trans
      (s.adjoint hp hc k.val ((a k).1 i) ((a k).1 j)
        (I23.gram_integrable a k i i) (I23.gram_integrable a k j j))
  intro m hm i
  have act : ∀ z, heckeOp k.val q p (slashH 1 k.val (F i)) z =
      ∑ j, M i j * slashH 1 k.val (F j) z := by
    intro z
    simp only [R12.Hol.atI]
    have e := I23.expansion a k (R12.Hol.closed hp ((a k).1 i))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, holInner, M, Matrix.of_apply, F]
      using congrFun e z
  have hs := (charts (NeZero.pos q)).1
  have r := (I15.coeff_row_iff (H := H) hp hs k i ((a k).1 i) hm (M i)).mp
    (I15.coeff_of_transform a hs p k i (M i) act m)
  simpa only [H11.step, PrimeStep.lower, ite_eq_right d] using r

theorem pairing_good (a : B2.AreaHol q H) (k : W) :
    K13.Good q (fun h n => H11.pairing (col H 1 k h) (col H 1 k n)) := by
  intro p h n hp hh hn d
  obtain ⟨M, hm, e⟩ := matrix_I a k hp d
  simp only [PrimeStep.lower, ite_eq_right d]
  apply finite_four p h n (col H 1 k) (col H 1 k) M (e h hh)
  intro j
  simp only [hm]
  exact e n hn j

def block (H : HolData) (k : W) (f : ℝ → ℂ) (h n : ℕ) : ℂ :=
  ∑ i : Ix H k, B7.term151 k.val h n f (psiQ k.val (H.form k.val i) 1 h)
    (psiQ k.val (H.form k.val i) 1 n)

theorem block_eq_I (H : HolData) (k : W) (f : ℝ → ℂ) (hh : 0 < h) (hn : 0 < n) :
    block H k f h n = H11.weight k f * H11.pairing (col H 1 k h) (col H 1 k n) := by
  unfold block H11.pairing H11.col
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← H11.term_eq]
  have hc : conj (holoScale k.val h) = holoScale k.val h := by
    rw [holoScale, map_pow, Complex.conj_ofReal]
  have hr : (Real.sqrt ((h:ℝ)*n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [B7.term151, psiQ, Int.toNat_natCast, P39.slashCoeff]
  rw [map_div₀, hc, B7.qTerm, ← mul_div_assoc _ _ (holoScale k.val h), div_mul_div_comm,
    B7.scale_pair k hh hn, div_mul_eq_mul_div _ _ (Real.sqrt _ : ℂ),
    mul_comm (Real.sqrt _ : ℂ) (B7.denominator _ _ _), mul_div_mul_right _ _ hr]

theorem block_good (a : B2.AreaHol q H) (k : W) (f : ℝ → ℂ) :
    K13.Good q (block H k f) := by
  intro p h n hp hh hn d
  have g := (pairing_good a k).smul (H11.weight k f) p h n hp hh hn d
  simp only [PrimeStep.lower, ite_eq_right d] at g ⊢
  rw [block_eq_I H k f (Nat.mul_pos hp.pos hh) hn,
    block_eq_I H k f hh (Nat.mul_pos hp.pos hn)]
  refine Eq.trans ?_ (g.trans ?_)
  · refine congrArg₂ (· + ·) rfl ?_
    split
    · next dh => exact block_eq_I H k f (Nat.div_pos (Nat.le_of_dvd hh dh) hp.pos) hn
    · rfl
  · refine congrArg₂ (· + ·) rfl ?_
    split
    · next dn => exact (block_eq_I H k f hh (Nat.div_pos (Nat.le_of_dvd hn dn) hp.pos)).symm
    · rfl

private theorem mass_I (s : Sieve) (a : B2.AreaHol q H) (F : Maa) (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : W, HolSum62.mass (table F H) 1 h k ≤ C * (k.val : ℝ)^2 := by
  have sel := selected (classical_large (unpack s))
  have bands := P39.bands_of_pascadi39 (P39.frames_of_selected sel) (P39.all_bases sel)
  obtain ⟨_, _, lev⟩ := HolSum63.bands bands 1 zero_lt_one
  obtain ⟨L,R⟩ := lev q (NeZero.pos q) F H (B2.hol_of_area a)
  obtain ⟨C, hC, e⟩ := HolSum63.quadratic (NeZero.pos q) L R hh hh
  refine ⟨C, hC, fun k => le_trans (le_add_of_nonneg_right ?_) (e k)⟩
  unfold HolSum62.mass
  exact Finset.sum_nonneg fun _ _ => by positivity

-- The scalar inequality from HolSum62.mixed, applied with chart I on both sides.
private lemma mixed (W x y : ℝ) (hw : 0 ≤ W) (a b : ℕ) :
    W * x * y * Real.sqrt ((a:ℝ)*b) ≤ W * x^2 * a + W * y^2 * b := by
  have aux (u v : ℝ) : u*v ≤ u^2 + v^2 := by nlinarith [sq_nonneg (u-v)]
  have hxy := aux (x * Real.sqrt a) (y * Real.sqrt b)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hxy
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  calc
    _ = W * (x * Real.sqrt a * (y * Real.sqrt b)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hxy hw).trans_eq (by ring)

private theorem block_bound (F : Maa) (H : HolData) (k : W) (h n : ℕ) (f : ℝ → ℂ) :
    ‖block H k f h n‖ ≤ (HolSum62.mass (table F H) 1 h k + HolSum62.mass (table F H) 1 n k) *
      ‖Z216.Fold.Print.holo f k.val‖ := by
  unfold block
  refine le_trans (norm_sum_le _ _) ?_
  rw [HolSum62.mass, HolSum62.mass, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [B7.term151, table, norm_mul, Complex.norm_natCast, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mixed _ _ _ (Nat.cast_nonneg _) h n) (norm_nonneg _)

/-- Factorial majorant of HolSum63.absolute, using two infinity masses. -/
theorem summable_I (s : Sieve) (a : B2.AreaHol q H) (hf : FoldPairs.test f)
    (hh : 0 < h) (hn : 0 < n) : Summable (fun k : W => block H k f h n) := by
  let F : Maa := ⟨0,0,0⟩
  obtain ⟨X,hX,u⟩ := mass_I s a F hh
  obtain ⟨Y,hY,v⟩ := mass_I s a F hn
  let C := X + Y
  have hC : 0 ≤ C := add_nonneg hX hY
  have cm (k : W) : HolSum62.mass (table F H) 1 h k + HolSum62.mass (table F H) 1 n k ≤
      C * (k.val : ℝ)^2 := by
    rw [show C = X + Y from rfl, add_mul]
    exact add_le_add (u k) (v k)
  obtain ⟨B,D,hB,hD,cb⟩ := HolSum62.holo_bound hf.1.continuous hf.2.1
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hinj : Function.Injective (fun k : Weights false => k.val - 1) := by
    intro k r e
    have hk := k.property.2.1
    have hr := r.property.2.1
    apply Subtype.ext
    change k.val - 1 = r.val - 1 at e
    omega
  have maj : Summable (fun k : Weights false =>
      C * D * ((4 * B)^(k.val-1) / ((k.val-1).factorial:ℝ))) :=
    ((Real.summable_pow_div_factorial (4 * B)).comp_injective hinj).mul_left (C * D)
  refine Summable.of_norm_bounded maj ?_
  intro k
  have hk : (k.val:ℝ) ≤ (2:ℝ)^(k.val-1) := by
    have ht : k.val-1 < 2^(k.val-1) := Nat.lt_two_pow_self
    exact_mod_cast (show k.val ≤ 2^(k.val-1) by omega)
  have hs : (k.val:ℝ)^2 ≤ (4:ℝ)^(k.val-1) := by
    refine (pow_le_pow_left₀ (by positivity) hk 2).trans_eq ?_
    rw [sq, ← mul_pow]
    norm_num
  refine (block_bound F H k h n f).trans ?_
  calc
    _ ≤ C * 4^(k.val-1) * (D * (B^(k.val-1) / ((k.val-1).factorial:ℝ))) :=
      mul_le_mul ((cm k).trans (mul_le_mul_of_nonneg_left hs hC)) (cb k)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

omit [NeZero q] in
/-- Sum a good-prime identity, requiring summability only at positive frequencies. -/
private theorem sum_good (A : W → ℕ → ℕ → ℂ) (g : ∀ k, K13.Good q (A k))
    (m : ∀ x y : ℕ, 0 < x → 0 < y → Summable (fun k => A k x y)) :
    K13.Good q (fun x y => ∑' k, A k x y) := by
  intro p h n hp hh hn d
  let T (x y : ℕ) := ∑' k, A k x y
  have sum (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
      HasSum (fun k => A k x y) (T x y) := (m x y hx hy).hasSum
  have L : HasSum (fun k => if p ∣ h then A k (h/p) n else 0)
      (if p ∣ h then T (h/p) n else 0) := by
    by_cases dh : p ∣ h
    · simp only [ite_eq_left dh]
      exact sum _ _ (Nat.div_pos (Nat.le_of_dvd hh dh) hp.pos) hn
    · simp only [ite_eq_right dh]
      exact hasSum_zero
  have R : HasSum (fun k => if p ∣ n then A k h (n/p) else 0)
      (if p ∣ n then T h (n/p) else 0) := by
    by_cases dn : p ∣ n
    · simp only [ite_eq_left dn]
      exact sum _ _ hh (Nat.div_pos (Nat.le_of_dvd hn dn) hp.pos)
    · simp only [ite_eq_right dn]
      exact hasSum_zero
  simp only [PrimeStep.lower, ite_eq_right d]
  have lhs := (sum _ _ (Nat.mul_pos hp.pos hh) hn).add L
  have rhs := (sum _ _ hh (Nat.mul_pos hp.pos hn)).add R
  refine lhs.unique (rhs.congr_fun fun k => ?_)
  have e := g k p h n hp hh hn d
  simp only [PrimeStep.lower, ite_eq_right d] at e
  exact e

/-- The good-prime relation at I only needs the sieve for summability. -/
theorem regular_good_of_sieve (a : B2.AreaHol q H) (b : Bool) (hf : FoldPairs.test f)
    (s : R7.Published.Sieve) :
    K13.Good q (fun h n => R13.TwoCusps.regular q H false b h n f) := by
  cases b
  · simp only [TwoCusps.regular, TwoCusps.chart, Bool.false_eq_true, ↓reduceIte]
    exact sum_good (q := q) (fun k => block H k f) (fun k => block_good a k f)
      (fun _ _ hh hn => summable_I s a hf hh hn)
  · simp only [TwoCusps.regular, ↓reduceIte]
    exact K13.Good.zero

/-- Same-cusp holomorphic Hecke identity with the R14 inputs. -/
theorem regular_good (a : B2.AreaHol q H) (b : Bool) (hf : FoldPairs.test f)
    (_u : Topa24) (s : R7.Published.Sieve) :
    K13.Good q (fun h n => R13.TwoCusps.regular q H false b h n f) := by
  exact regular_good_of_sieve a b hf s

#print axioms matrix_I
#print axioms pairing_good
#print axioms block_eq_I
#print axioms block_good
#print axioms summable_I
#print axioms regular_good_of_sieve
#print axioms regular_good
end K16
end R14
end GoldbachBelowTwo.Hydra051.Independent
