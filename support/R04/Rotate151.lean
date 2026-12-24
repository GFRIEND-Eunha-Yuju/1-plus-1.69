import Scalar151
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

variable {q : ℕ} [NeZero q]


namespace Article4
open Z216.Fold.Print (realLine)
variable {h n : ℕ}

theorem maass_cut (D E : Pair q) (b : Bool) (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) (T : ℝ) :
    (∑ i ∈ mc17 D.base.discrete T, Fricke64.wm q D.F b h n f i) =
    ∑ i ∈ mc17 E.base.discrete T, Fricke64.wm q E.F b h n f i := by
  let L (A : Pair q) : AtM (table A.F A.K) q 1 :=
    ⟨A.base, fun i => A.ei.read (A.base.pos i) A.K⟩
  let R (A : Pair q) : AtM (table A.F A.K) q (fricke q (NeZero.pos q)) :=
    ⟨A.base, fun i => A.ew.read (A.base.pos i) A.K⟩
  have hz : (h:ℤ) ≠ 0 := by omega
  let phaseF := fun a : ℝ =>
    ((Real.sqrt ((h:ℝ)*n):ℂ) / Complex.cosh (Real.pi * spec a)) *
      transform b f (realLine false f 0) (spec a)
  have u := mixed_cap (L D) (R D) (L E) (R E) hz (idx_ne b hn) T phaseF
  have read (A : Pair q) (i : ℕ) :
      pairM (table A.F A.K) 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) i *
        phaseF ((table A.F A.K).ev i) = Fricke64.wm q A.F b h n f i := by
    rw [pairM,table_wh _ _ _ _ hz,table_wh _ _ _ _ (idx_ne b hn), Fricke64.wm]
    simp only [phaseF,table,mul_assoc]
  simpa only [read] using u

theorem hol_block (D E : Pair q) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ)
    (k : Weights false) :
    (∑ i, Fricke64.wk q D.F D.K h n f k.val i) =
      ∑ i, Fricke64.wk q E.F E.K h n f k.val i := by
  have per (A : Pair q) :
      eAdd ((n:ℝ)/q) * (∑ i, Fricke64.wk q A.F A.K h n f k.val i) =
      ∑ i, hBook (table A.F A.K) q h n f k.val i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold hBook Fricke64.wk
    rw [Fricke64.hshift (NeZero.pos q) hn A.hol A.F k i]
    ring
  apply mul_left_cancel₀ (show eAdd ((n:ℝ)/q) ≠ 0 from Complex.exp_ne_zero _)
  rw [per D,per E]
  exact D.hol.block E.hol (NeZero.pos q) D.F k hh hn f

/-- Finite-level mixed trace invariance. All eigenvalue fibres are kept
intact. There is no requirement that the bases respect multiplicity order. -/
theorem cutoff_eq (D E : Pair q) (b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    truncation4 D.F D.K D.base b h n f = truncation4 E.F E.K E.base b h n f := by
  funext j
  unfold truncation4
  rw [maass_cut D E b hh hn f]
  congr 1
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_congr rfl (fun k _ => hol_block D E hh hn f k)
  · rfl

theorem main_eq (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) (D E : Pair q) (b : Bool) (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    mainValue D b h n f = mainValue E b h n f := by
  have a := converge u s g k D b hh hn hf
  rw [cutoff_eq D E b hh hn f] at a
  exact tendsto_nhds_unique a (converge u s g k E b hh hn hf)

theorem scalar_of_joint (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) (j : Joint23) : Scalar151 s := by
  intro q hq b h n hh hn f hf
  obtain ⟨F,K,base,ei,ew,pe,lim⟩ := j q
  let E : Pair q := ⟨F,K,base,ei,ew,pe⟩
  rw [← Geometry17.finite_side q b h n hf]
  have a := converge u s g k (pick s q) b hh hn hf
  rw [cutoff_eq (pick s q) E b hh hn f] at a
  exact tendsto_nhds_unique (lim b h n hh hn f hf) a

theorem scalar_iff_concrete (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) : Scalar151 s ↔ Concrete23 := by
  refine ⟨fun p => ?_, fun a => scalar_of_joint u s g k (joint_of_concrete a)⟩
  exact (formula_iff u (P39.all_bases s) g k).mp (article_of_scalar u s p g k)

/-- Each use of the printed formula may have its own frame, even depending on
the signs, frequencies and test. The equality contains no summability clauses. -/
def Local151 : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ f : ℝ → ℂ, ∀ hf : FoldPairs.test f, ∃ D : Pair q,
      Geometry17.finiteSide q b h n hf = mainValue D b h n f

theorem local_iff (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) : Local151 ↔ Scalar151 s := by
  constructor
  · intro p q hq b h n hh hn f hf
    obtain ⟨D,v⟩ := p q b h n hh hn f hf
    exact v.trans (main_eq u s g k D (pick s q) b hh hn hf)
  · intro p q hq b h n hh hn f hf
    exact ⟨pick s q,p q b h n hh hn f hf⟩

#print axioms cutoff_eq
#print axioms main_eq
#print axioms scalar_iff_concrete
#print axioms local_iff
end Article4
end GoldbachBelowTwo.Hydra051.Independent
