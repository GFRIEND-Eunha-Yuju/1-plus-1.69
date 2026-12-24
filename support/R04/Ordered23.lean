import JointLimit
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
namespace Ordered23

/-- The first printed row is stored in row zero. -/
def maassPrefix (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 N, a (j - 1)

/-- The inner finite basis sum is already in a k. The upper endpoint is inclusive. -/
def holPrefix (a : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ (Finset.Icc 2 N).filter (fun k => Even k), a k

theorem maassPrefix_eq (a : ℕ → ℂ) (N : ℕ) :
    maassPrefix a N = ∑ i ∈ Finset.range N, a i := by
  unfold maassPrefix
  refine Finset.sum_bij' (fun j _ => j - 1) (fun i _ => i + 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    omega
  · intro i _
    exact Nat.add_sub_cancel i 1
  · intro j _
    rfl

theorem holPrefix_eq (a : ℕ → ℂ) (N : ℕ) :
    holPrefix a N = ∑ k ∈ below false (N + 1), a k.val := by
  unfold holPrefix
  symm
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [below, Finset.mem_preimage, Finset.mem_range] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨k.property.2.1, Nat.lt_succ_iff.mp hk⟩, k.property.1⟩
  · intro k _ l _ hkl
    exact Subtype.ext hkl
  · intro k hk
    obtain ⟨hk, he⟩ := Finset.mem_filter.mp hk
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hk
    refine ⟨⟨k, he, lo, rfl⟩, ?_, rfl⟩
    simp only [below, Finset.mem_preimage, Finset.mem_range]
    exact Nat.lt_succ_iff.mpr hi
  · intro k _
    rfl

/-- The two ordered limits follow from the independently established summability.
No comparison between the spectral order and the row order is needed. -/
theorem maassPrefix_limit {a : ℕ → ℂ} (ha : Summable a) :
    Tendsto (maassPrefix a) atTop (𝓝 (∑' i, a i)) := by
  simpa only [funext (maassPrefix_eq a)] using ha.hasSum.tendsto_sum_nat

theorem holPrefix_limit {a : ℕ → ℂ} (ha : Summable (fun k : Weights false => a k.val)) :
    Tendsto (holPrefix a) atTop (𝓝 (∑' k : Weights false, a k.val)) := by
  have hN : Tendsto (fun N : ℕ => N + 1) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_succ N) tendsto_id
  rw [funext (holPrefix_eq a)]
  exact ha.hasSum.comp ((below_top false).comp hN)

/-- Pass from the two ordinary partial sums in Theorem 2.3 to a common
spectral, real-axis and weight cutoff. The integral hypotheses are separate. -/
theorem transport
    (a : LockTrace60.expectedT) (bands : TwoBand62) (gap : Lock64.gapExpected)
    {F : Maa} {K : HolData} (base : (table F K).BasisAt q)
    (ei : Expansion F 1) (ew : Expansion F (fricke q (NeZero.pos q)))
    (pe : Petersson (areaAt q) q K) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    {f : ℝ → ℂ} (hf : test f) {u v : ℂ}
    (hm : Tendsto (maassPrefix (Fricke64.wm q F b h n f)) atTop (𝓝 u))
    (hk : if b then v = 0 else
      Tendsto (holPrefix (fun k => ∑ i, Fricke64.wk q F K h n f k i)) atTop (𝓝 v))
    (hi : ∀ i, Integrable (sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i)) :
    Tendsto (truncation4 F K base b h n f) atTop
      (𝓝 (u + SeriesBridge.full b h n f (infinityW q) (frickeRows (infinityW q)) + v)) := by
  obtain ⟨sm, sk⟩ := TwoRoot75.sums a bands gap base ei ew pe b hf.1 hf.2.1 hf.2.2 hh hn
  have eu := tendsto_nhds_unique hm (maassPrefix_limit sm)
  subst u
  refine truncation4_limit base sm.hasSum hi ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hk ⊢
    have ev := tendsto_nhds_unique hk
      (holPrefix_limit (a := fun k => ∑ i, Fricke64.wk q F K h n f k i) (sk rfl))
    subst v
    exact (sk rfl).hasSum
  · exact hk

/-- Ordered reading of the two printed spectral series, for the fixed
I,W specialization. The same bases work for both signs and every test.
The continuous term is a finite sum of whole-line integrals. -/
def Statement : Prop := ∀ (q : ℕ) [NeZero q],
    ∃ (F : Maa) (K : HolData), (table F K).BasisAt q ∧
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f : ℝ → ℂ, test f →
        ∃ u v : ℂ,
          Tendsto (maassPrefix (Fricke64.wm q F b h n f)) atTop (𝓝 u) ∧
          (if b then v = 0 else
            Tendsto (holPrefix (fun k => ∑ i, Fricke64.wk q F K h n f k i)) atTop (𝓝 v)) ∧
          kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
            u + (∑ i, (1/(4*Real.pi):ℂ) * ∫ t,
              sourceTerm b h n f (infinityW q) (frickeRows (infinityW q)) i t) + v

theorem frames (p : Statement) : Frames4 := by
  intro q hq
  obtain ⟨F, K, base, ei, ew, pe, _⟩ := p q
  exact ⟨F, K, base, ei, ew, pe⟩

/-- Obtain the auxiliary estimates from the basis data alone before using
either ordered limit. The target Joint23 is never used as a premise. -/
theorem joint_of_ordered
    (a : LockTrace60.expectedT) (s : Projection.Lemma39) (g : Audit217.StandardGRH)
    (ks : ParameterBound) (p : Statement) : Joint23 := by
  have bands := bands4 (frames p) s
  have gap := gap_frames (frames p) ks
  intro q hq
  obtain ⟨F, K, base, ei, ew, pe, lim⟩ := p q
  refine ⟨F, K, base, ei, ew, pe, ?_⟩
  intro b h n hh hn f hf
  obtain ⟨u, v, hm, hk, eqn⟩ := lim b h n hh hn f hf
  rw [eqn, ← Finset.mul_sum]
  exact transport a bands gap base ei ew pe b hh hn hf hm hk
    (mixed_integrable (q := q) a g b hh hn hf)

#print axioms maassPrefix_limit
#print axioms holPrefix_limit
#print axioms transport
#print axioms joint_of_ordered
end Ordered23
end GoldbachBelowTwo.Hydra051.Independent
