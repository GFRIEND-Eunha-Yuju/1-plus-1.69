import FoldTrace75
import EKShared051
import EKBound051
/-! Test the **infinity** negative frequencies against compact K transforms.
The output compares the actual mixed Fricke pair. Neither equality of mixed
rows nor identification of the two incoming normalizations is assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical UpperHalfPlane Matrix MatrixGroups ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Negative75
open FoldPairs FoldPairs.ReadLine Projective59
variable {q h n m : ℕ} [NeZero q] {b : Bool} {t : ℝ} {U : ℝ → Fin m → ℍ → ℂ}

/-- One space of actual automorphic functions. The right chart need not be a translate. -/
def Rows (q : ℕ) (a : SL2R) (U : ℝ → Fin m → ℍ → ℂ) (t : ℝ) : Prop :=
  ∀ w ∈ gens q t (U t), ReadLine.Full q t w ∧ Continuous (fun x => w (pt 1 t x)) ∧
    Continuous (fun x => w (pt a t x))

theorem transfer (a : SL2R) (ht : 0 < t) (hh : 0 < h) {d : ℤ} (hd : d ≠ 0)
    (rows : Rows q a U t)
    (neg : ∀ j : ℕ, product (column U 1 h) (column U 1 (Review101.idx true (j+1))) t =
      infinityCol q h j t) :
    product (column U 1 h) (column U a d) t =
      ∑' i : Both q, conj (col q 1 h t i) * col q a d t i := by
  let : Fintype (Review205.Seeds q) := Fintype.ofEquiv _ (seedEquiv q)
  let W := Submodule.span ℂ (gens q t (U t))
  let u : Fin m → W := fun i => ⟨U t i,Submodule.subset_span (Or.inl ⟨i,rfl⟩)⟩
  let v : Both q → W := fun i => ⟨actual q t i,Submodule.subset_span (Or.inr ⟨i,rfl⟩)⟩
  have ci := fun w hw => (rows w hw).2.1
  have ca := fun w hw => (rows w hw).2.2
  let P := dual 1 t h W (on_span ci)
  let M := fun j : ℕ => dual 1 t (Review101.idx true (j+1)) W (on_span ci)
  let R := dual a t d W (on_span ca)
  have sep : ∀ w : W, (∀ j, M j w = 0) → w = 0 := by
    intro w ker
    exact Subtype.ext (((ReadLine.Full.span ci (fun f hf => (rows f hf).1) w).ray ker).zero (NeZero.pos q))
  have pv (i : Both q) : P (v i) = col q 1 h t i := (read_col ht 1 (by positivity) i).symm
  have mv (j : ℕ) (i : Both q) : M j (v i) = col q 1 (Review101.idx true (j+1)) t i :=
    (read_col ht 1 (idx_ne true (Nat.succ_pos j)) i).symm
  have rv (i : Both q) : R (v i) = col q a d t i := (read_col ht a hd i).symm
  have pm : ∀ j, ∑ i, conj (P (u i)) * M j (u i) = ∑ i, conj (P (v i)) * M j (v i) := by
    intro j
    simp only [pv,mv]
    have e := neg j
    rw [infinityCol,tsum_fintype] at e
    exact e
  have z := fixedLeft u v P M sep pm R
  simp only [pv,rv] at z
  rw [tsum_fintype]
  exact z

/-- Reindex the standard rows only. Both factors have the same sign of t. -/
theorem standard (b : Bool) (hh : 0 < h) (hn : 0 < n) (ht : t ≠ 0) :
    (∑' i : Both q, conj (col q 1 h t i) *
      col q (fricke q (NeZero.pos q)) (Review101.idx b n) t i) =
      FoldTrace75.block q b h n t + FoldTrace75.block q b h n (-t) := by
  let : Fintype (Review205.Seeds q) := Fintype.ofEquiv _ (seedEquiv q)
  rw [tsum_fintype,Fintype.sum_prod_type,← (seedEquiv q).sum_comp]
  unfold FoldTrace75.block
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let A := fricke q (NeZero.pos q)
  let d := Review101.idx b n
  have one (x : ℝ) (hx : x ≠ 0) :
      conj (observe critical (seed i) 1 h x) * observe critical (seed i) A d x =
      conj (measuredW (Regular60.E i) 1 h x) * measuredW (Regular60.E i) A d x *
        ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*x):ℂ)) := by
    rw [Regular60.read i _ hx (Int.natCast_ne_zero.mpr hh.ne'), Regular60.read i _ hx (idx_ne b hn)]
    exact T17Bridge74.factor b h n x _ _
  rw [Fintype.sum_bool]
  exact (add_comm _ _).trans (congrArg₂ (· + ·) (one t ht) (one (-t) (neg_ne_zero.mpr ht)))

def Tests (q h : ℕ) (U : ℝ → Fin m → ℍ → ℂ) : Prop :=
  ∀ j : ℕ, comparison (product (column U 1 h) (column U 1 (Review101.idx true (j+1))))
    (infinityCol q h j)

theorem recover (b : Bool) (hh : 0 < h) (hn : 0 < n) (tests : Tests q h U)
    (rows : ∀ᵐ t : ℝ, 0 < t → Rows q (fricke q (NeZero.pos q)) U t) :
    ∀ᵐ t : ℝ, 0 < t → product (column U 1 h)
      (column U (fricke q (NeZero.pos q)) (Review101.idx b n)) t =
      FoldTrace75.block q b h n t + FoldTrace75.block q b h n (-t) := by
  have neg := opposite_of_compact EKLimit.compact_approx tests
  filter_upwards [rows,ae_all_iff.mpr neg] with t hr e ht
  exact (transfer _ ht hh (idx_ne b hn) (hr ht) (fun j => e j ht)).trans (standard b hh hn ht.ne')

/-- Still requires the mixed trace with actual continuous rows, plus the
opposite-sign double-infinity tests. These are not axioms. -/
def Trace : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q) (m : ℕ) (U : ℝ → Fin m → ℍ → ℂ),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      Tests q h U ∧ (∀ᵐ t : ℝ, 0 < t → Rows q (fricke q (NeZero.pos q)) U t) ∧
      kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
        (∑' i, Fricke64.wm q F b h n f i) + halfValue (product (column U 1 h)
          (column U (fricke q (NeZero.pos q)) (Review101.idx b n))) b f +
        (if b then 0 else ∑' k : Weights b, ∑ i, Fricke64.wk q F K h n f k.val i)

theorem toFold (tr : Trace) : FoldTrace75.Trace := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,K,base,m,U,i,w,p,tests,rows,e⟩ := tr q b f hf hc hs h n hh hn
  exact ⟨F,K,base,_,i,w,p,recover b hh hn tests rows,e⟩

theorem exact_negative75 (a : LockTrace60.expectedT) (trace : Trace)
    (sieve : Lock72.expect39) (r : Lock72.expect27) (m : Lock72.expectM)
    (h : Lock72.expectH) (g : Audit217.StandardGRH) (k : Lock64.gapExpected) :
    LockTrace60.requested :=
  FoldTrace75.exact_fold75 a (toFold trace) sieve r m h g k
#print axioms transfer
#print axioms standard
#print axioms recover
#print axioms toFold
#print axioms exact_negative75
#print exact_negative75
end GoldbachBelowTwo.Hydra051.Negative75
