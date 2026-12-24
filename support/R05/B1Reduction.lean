import Page151
import B1Dense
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
namespace B1
open BesselPort214.Ord.T17Paper Audit235 T24Projection
variable {b : Bool} {C S G L H R A : ℝ}

/-- T17 p.152, line two, restricted to dyadic ratios and positive rational
frequencies. On the tail, only the part exceeding A times the target weight
is required. The K square-mass region does not occur at any frequency. -/
def MiddleQ (b : Bool) (C G L R A : ℝ) : Prop :=
  ∀ X : ℝ, 0 < X → ∀ n : ℕ, C < (2:ℝ)^n →
    ∀ g, RealTest X (X/2^n) g → ∀ r : ℚ, 0 < (r:ℝ) →
      (b = true → R * Real.sqrt X * (1+|Real.log (X/2^n)|) < 1+X/2^n) →
      ((r:ℝ) ≤ G * max X 1 ∨
        A * T24Projection.W (X/2^n) < (X/(X/2^n))^2 * T24Projection.D X r) →
      T24Projection.scalar b g r ≤ L * T24Projection.W (X/2^n)

def Samples : Prop :=
  ∀ b : Bool, ∃ S G H C L R A : ℝ, 0 < S ∧ 0 < R ∧ 0 < A ∧
    TailQ b S G H ∧ MiddleQ b C G L R A

/-- Uniform signed estimate on the whole ordinary row. -/
theorem fill (hs : 0 < S) (hr : 0 < R) (p : TailQ b S G H)
    (m : MiddleQ b C G L R A) :
    ∃ c l, 0 ≤ l ∧ Ordinary b c l := by
  let B := R * (4 * (Real.pi^2/4+7))
  let U := max H 0
  let l := max 0 (max L (max B (U*A)))
  have hu : 0 ≤ U := le_max_right _ _
  have hl : L ≤ l := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha : U*A ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨max C S,l,le_max_left _ _,?_⟩
  intro X hx n hn g hg t ht
  let Y := X/2^n
  have hy : 0 < Y := by unfold Y; positivity
  have hw : 0 ≤ T24Projection.W Y := by unfold T24Projection.W; positivity
  have hf := (lift_test hg).extend24 hx
  apply rat_le (cont_scalar hx hg b ht) continuousAt_const ht
  intro r hrq
  have hbound := signed_le b g r
  rw [ext_eq] at hbound
  by_cases hk : b = true → R * Real.sqrt X * (1+|Real.log Y|) < 1+Y
  · by_cases hc : (r:ℝ) ≤ G * max X 1 ∨
        A * T24Projection.W Y < (X/Y)^2 * T24Projection.D X r
    · exact (m X hx n ((le_max_left _ _).trans_lt hn) g hg r hrq hk hc).trans
        (mul_le_mul_of_nonneg_right hl hw)
    push Not at hc
    have hsy : S*Y < X :=
      (mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt hn) hy).trans_eq
        (by unfold Y; field_simp)
    have hd : 0 ≤ T24Projection.D X r := by unfold T24Projection.D; positivity
    refine hbound.trans ((far_bound (far_rat p) hs hx hy hsy hf hrq hc.1).trans ?_)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show H ≤ U from le_max_left _ _)
      (mul_nonneg (sq_nonneg _) hd)).trans ((mul_le_mul_of_nonneg_left hc.2 hu).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha hw))
  · push Not at hk
    obtain ⟨rfl,hk⟩ := hk
    exact hbound.trans ((k_paid_factor hx hy hf hr hk r).trans
      (mul_le_mul_of_nonneg_right hb hw))

theorem topa_of_samples (p : Samples) : Topa24 := by
  apply recover
  apply expected_of_signed
  · intro b
    obtain ⟨S,G,H,C,L,R,A,hs,hr,_,q,m⟩ := p b
    exact fill hs hr q m
  · intro b
    obtain ⟨S,G,H,C,L,R,A,hs,_,_,q,_⟩ := p b
    exact ⟨S,G,H,hs,far_rat q⟩

/-- Independent verification that exactly the printed rows supply the new input. -/
theorem samples_of_topa (p : Topa24) : Samples := by
  intro b
  have h2 : Printed2 b := by cases b; exact p.1; exact p.2.1
  have h3 : Printed3 b := by cases b; exact p.2.2.1; exact p.2.2.2
  obtain ⟨C,L,_,m⟩ := ordinary_printed h2
  obtain ⟨S,G,H,hs,q⟩ := far_printed h3
  refine ⟨S,G,H,C,L,2,1,hs,by norm_num,zero_lt_one,?_,?_⟩
  · exact fun X hx g hg r ht hgt => q X hx g hg r ht hgt
  · exact fun X hx n hn g hg r ht _ _ => m X hx n hn g hg r ht

theorem strict (u : Samples) (p : Article4.T17p151) (s : P39.Selected39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) : StrictPair.pairs :=
  Article4.t17_strict (topa_of_samples u) p s r m h g k
end B1
end GoldbachBelowTwo.Hydra051.Independent
