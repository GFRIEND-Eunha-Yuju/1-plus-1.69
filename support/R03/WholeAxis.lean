import JournalFinal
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

/-- Unfolded scalar densities on all of the real spectral axis. -/
def axisVal (g : ℝ → ℂ) (b : Bool) (f : ℝ → ℂ) : ℂ :=
  (1/(4*Real.pi):ℂ) * ∫ t : ℝ, g t * Scalar208.kernel b f t

def turns (g : ℝ → ℂ) (t : ℝ) : ℂ := g t + g (-t)

theorem half_axis {g G : ℝ → ℂ} {b : Bool} {f : ℝ → ℂ}
    (eq : ∀ᵐ t : ℝ, G t = g t + g (-t))
    (i : Integrable (fun t => g t * Scalar208.kernel b f t)) :
    IntegrableOn (fun t => G t * Scalar208.kernel b f t) (Set.Ioi (0:ℝ)) ∧
    axisVal g b f = halfValue G b f := by
  have all := i.add i.comp_neg
  have e : (fun t => G t * Scalar208.kernel b f t) =ᵐ[volume]
      (fun t => g t * Scalar208.kernel b f t) +
        (fun t => g (-t) * Scalar208.kernel b f (-t)) := by
    filter_upwards [eq] with t et
    simp only [Pi.add_apply,et,add_mul,Scalar208.kernel_even]
  refine ⟨?_,?_⟩
  · exact (all.congr e.symm).integrableOn
  · rw [axisVal,halfValue,foldOne i]
    exact congrArg ((1/(4*Real.pi):ℂ) * ·) (integral_congr_ae (ae_restrict_of_ae e.symm))

/-- Both signs here concern one single cusp, the positive sign including
the weight-two summand.  Neither statement couples two families. -/
def AxisPlus (T : Maa) (H : HolData) (q h : ℕ) (C : ℕ → ℝ → ℂ) : Prop :=
  ∀ l : ℕ, 0 < l → ∀ f : ℝ → ℂ, test f →
    ∃ d k : ℂ, HasSum (fun i => pair T h 1 l i * wII h l f (T.ev i)) d ∧
      HasSum (fun j : Weights false => massII H h l j * holo f j.val) k ∧
      Integrable (fun t => C l t * Scalar208.kernel false f t) ∧
      geomII q h l f = (d + k) + axisVal (C l) false f

def AxisMinus (T : Maa) (q h : ℕ) (A : ℕ → ℝ → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → Measurable (A n) ∧
    ∀ u, test u → ∃ d : ℂ,
      HasSum (fun i => negK u (spec (T.ev i)) *
        (pair T h 1 (Review101.idx true n) i * factor h n (T.ev i))) d ∧
      Integrable (fun t : ℝ => A n t * Scalar208.kernel true u t) ∧
      d + axisVal (A n) true u = kloostermanSide q 1 1 h (Review101.idx true n) u

def AxisAcross (q : ℕ) [NeZero q] (T : Maa) (H : HolData) (b : Bool)
    (h n : ℕ) (f D : ℝ → ℂ) : Prop :=
  ∃ d k : ℂ, HasSum (Fricke64.wm q T b h n f) d ∧
    (if b then k = 0 else HasSum (fun j : Weights b => ∑ i, Fricke64.wk q T H h n f j.val i) k) ∧
    Integrable (fun t => D t * Scalar208.kernel b f t) ∧
    kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
      (d + axisVal D b f) + k

theorem pos_axis {T : Maa} {H : HolData} {q h : ℕ} {C B : ℕ → ℝ → ℂ}
    (r : AxisPlus T H q h C)
    (e : ∀ l, 0 < l → ∀ᵐ t : ℝ, B l t = C l t + C l (-t)) : Plus T H q h B := by
  intro l hl f hf
  obtain ⟨d,k,hd,hk,i,v⟩ := r l hl f hf
  obtain ⟨hi,hv⟩ := half_axis (e l hl) i
  exact ⟨d,k,hd,hk,hi,v.trans (congrArg ((d+k) + ·) hv)⟩

theorem neg_axis {T : Maa} {q h : ℕ} {A B : ℕ → ℝ → ℂ}
    (r : AxisMinus T q h A)
    (e : ∀ j, ∀ᵐ t : ℝ, B j t = A (j+1) t + A (j+1) (-t)) : NegativeSeries T q h B := by
  intro j
  obtain ⟨m,rj⟩ := r (j+1) (Nat.succ_pos j)
  have mb : AEStronglyMeasurable (B j) volume :=
    (m.add (m.comp measurable_neg)).aestronglyMeasurable.congr (Filter.EventuallyEq.symm (e j))
  refine ⟨mb.mono_measure Measure.restrict_le_self,?_⟩
  intro u hu
  obtain ⟨d,hd,i,ee⟩ := rj u hu
  obtain ⟨hi,hv⟩ := half_axis (e j) i
  refine ⟨d,hd,?_,?_⟩
  · simpa only [negK_real, mul_comm] using hi
  · rw [hv] at ee
    simpa only [negK_real, halfValue, mul_comm] using ee

theorem cross_axis {q : ℕ} [NeZero q] {T : Maa} {H : HolData} {b : Bool}
    {h n : ℕ} {f D E : ℝ → ℂ} (r : AxisAcross q T H b h n f D)
    (e : ∀ᵐ t : ℝ, E t = D t + D (-t)) : Across q T H b h n f E := by
  obtain ⟨d,k,hd,hk,i,v⟩ := r
  obtain ⟨hi,hv⟩ := half_axis e i
  rw [hv] at v
  exact ⟨d,k,hd,hk,hi,v⟩

#print axioms half_axis
#print axioms pos_axis
#print axioms neg_axis
#print axioms cross_axis
end GoldbachBelowTwo.Hydra051.Independent
