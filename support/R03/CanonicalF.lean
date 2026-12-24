import TopaAxis
import PhaseF
import BoundF
import FrickeBasis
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

variable {q m : ℕ}

/-- The nonconstant Fourier expansion in the Bessel K convention. -/
def Canonical (e : Fin m ≃ Review205.Seeds q) (E : Fin m → Review208.Series)
    (D : ℝ → Fin m → ℤ → ℂ) : Prop :=
  (∀ i, ContinuesCosets (e i) (E i)) ∧
  ∀ᵐ t : ℝ, ∀ i,
    (∀ z : ℍ, AnalyticAt ℂ (E i z) (spectral t)) ∧
    ContDiffOn ℝ 1 (↑ₕ (fun z ↦ E i z (spectral t))) UpperHalfPlane.upperHalfPlaneSet ∧
    ∃ p r : ℂ, ∀ v : ℍ, HasSum (fun n : {n : ℤ // n ≠ 0} ↦
      D t i n.val * Review208.radial t v.im n.val * eAdd ((n.val : ℝ) * v.re))
        (E i v (spectral t) - dc (1/2 + (t:ℂ)*Complex.I) (1/2 - (t:ℂ)*Complex.I) p r v.im)

def whK (D : ℝ → Fin m → ℤ → ℂ) : Coeff m := fun t i => rhoOfK (D t i)

def Realized (e : Fin m ≃ Review205.Seeds q) (c : Coeff m) : Prop :=
  ∀ᵐ t : ℝ, ∀ i, SmoothRow q (Review205.wave critical (e i) t) ∧
    Fourier t (Review205.wave critical (e i) t) (c t i)

theorem realize {e : Fin m ≃ Review205.Seeds q} {E : Fin m → Review208.Series}
    {D : ℝ → Fin m → ℤ → ℂ} (h : Canonical e E D) : Realized e (whK D) := by
  filter_upwards [h.2] with t ht i
  obtain ⟨ha,hd,p,r,hs⟩ := ht i
  refine ⟨smoothRow_of_cosets (h.1 i) ha hd,?_⟩
  have eq : Review205.wave critical (e i) t = fun z => E i z (spectral t) :=
    funext fun z => (h.1 i).at_regular z (ha z)
  rw [eq]
  exact fourierOfK (d := D t i) (p := p) (r := r) hs

variable {e : Fin m ≃ Review205.Seeds q} {c : Coeff m}

theorem observe_realized (h : Realized e c) {d : ℤ} (hd : d ≠ 0) :
    ∀ᵐ t : ℝ, ∀ i, rawF q d t (e i) = printed c d t i := by
  filter_upwards [h, Measure.ae_ne (volume : Measure ℝ) 0] with t ht ht0 i
  have el : chartLine critical (e i) 1 t _ (Nat.cast_pos.mpr (testHeight_pos t)) =
      fun x => Review205.wave critical (e i) t (pt 1 t x) := by
    funext x
    rw [chartLine, line_nat (testHeight_pos t)]
    rfl
  unfold rawF
  rw [observe, ite_eq_right (not_or.mpr ⟨hd, ht0⟩), normalized_moment, el]
  exact readChart (w := Review205.wave critical (e i) t) (t := t) (ρ := c t i)
    1 (by simpa only [one_smul] using (ht i).2) hd

theorem classic_realized (h : Realized e c) (s : SignedMoment c) : ClassicalRows q := by
  obtain ⟨D,nn,hd,bound⟩ := square_mask (c' := c) EventuallyEq.rfl s
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [h,neg.ae h,bound,Row32.positive_axis D nn hd] with t ht hn hb hp hpos a
  obtain ⟨B,hB⟩ := hp hpos
  rcases a with ⟨a,b⟩
  obtain ⟨i,rfl⟩ := e.surjective a
  let j := Fintype.equivFin (Fin m × Bool) (i,b)
  refine ⟨?_,foldCoeff c t j,B,?_,fun k hk => (hb hpos j k hk).trans (hB k hk)⟩
  · cases b
    · exact (ht i).1
    · exact (hn i).1
  · simp only [foldCoeff, j, Equiv.symm_apply_apply, actual]
    cases b
    · exact (ht i).2
    · have hh : Fourier (-t) (Review205.wave critical (e i) (-t)) (c (-t) i) := (hn i).2
      simpa only [neg_neg, ↓reduceIte] using Fourier.neg hh

theorem real_pair [NeZero q] (h : Realized e c) {d l : ℤ} (hd : d ≠ 0) (hl : l ≠ 0) :
    ∀ᵐ t : ℝ, (∑' i, conj (col q 1 d t i) * col q 1 l t i) =
      FoldPairs.product (printed c d) (printed c l) t +
      FoldPairs.product (printed c d) (printed c l) (-t) := by
  let : Fintype (Review205.Seeds q) := Fintype.ofEquiv _ e
  have he : ∀ᵐ t : ℝ, FoldPairs.product (rawF q d) (rawF q l) t =
      FoldPairs.product (printed c d) (printed c l) t := by
    filter_upwards [observe_realized h hd,observe_realized h hl] with t he1 he2
    unfold FoldPairs.product
    rw [← Equiv.sum_comp e]
    simp only [he1,he2]
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [he,neg.ae he] with t ep em
  exact (product_rawF q d l t).trans (congrArg₂ (· + ·) ep em)

theorem real_cont [Fintype (Review205.Seeds q)] (h : Realized e c)
    (s : SignedMoment c) (b : Bool) {n : ℕ} (hn : 0 < n) :
    ContEstimate (col q 1 (Review101.idx b n)) := by
  let d := Review101.idx b n
  have he : ∀ᵐ t : ℝ, squareCol (rawF q d) t = squareCol (printed c d) t := by
    filter_upwards [observe_realized h (Z216.Fold.Print.T17.idx_ne b hn)] with t ht
    unfold squareCol
    rw [← Equiv.sum_comp e]
    simp only [d,ht]
  apply cont_ae (bound_signed s b n hn)
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [he,neg.ae he] with t ep em
  exact (squareCol_rawF q d t).trans (congrArg₂ (· + ·) ep em)

#print axioms realize
#print axioms observe_realized
#print axioms classic_realized
#print axioms real_pair
#print axioms real_cont
end GoldbachBelowTwo.Hydra051.Independent
