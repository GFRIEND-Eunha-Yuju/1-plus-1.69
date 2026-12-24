import ActualSpatial
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Independent
open Cut59 TwoTables75
open Shift56 Column51 Single49 Axis53
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
open Review207.Scalar216 (gap_iff_theta)
open Review189 Review161 PairRead60 Gauge62
open RealCut68



/-- Existence of a complete pair of discrete bases with the two expansions.
No test, spectral identity, or convergence clause is used. -/
def Frames4 : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ (F : Maa) (K : HolData), (table F K).BasisAt q ∧
    Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K

theorem frame4 (tr : Frames4) (q : ℕ) (hq : 0 < q) :
    ∃ (F : Maa) (K : HolData), (table F K).BasisAt q ∧ Expansion F 1 ∧
      Expansion F (sigmaCusp q 1) ∧ Petersson (areaAt q) q K := by
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨F,K,b,i,w,p⟩ := tr q
  obtain ⟨G,base,ei,ej,_⟩ := Fricke64.complete hq b i w
  exact ⟨G,K,base,ei,ej,p⟩

theorem gap_frames (tr : Frames4) (k : ParameterBound) : KSReal58.RealGap := by
  apply real_gap_of_books
  intro q hq
  obtain ⟨F,K,b,_⟩ := frame4 tr q hq
  exact ⟨_,b,k q hq _ b⟩

private def cutoff (X : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ dyadic X then a n else 0

private theorem cutoff_support {X : ℝ} (hX : 1/2 ≤ X) (a : ℕ → ℂ) (n : ℕ)
    (hn : cutoff X a n ≠ 0) : X < (n:ℝ) ∧ (n:ℝ) ≤ 2*X := by
  apply (dyadic_ends n hX).mp
  by_contra h
  exact hn (if_neg h)

private theorem cutoff_norm (X : ℝ) (a : ℕ → ℂ) :
    (∑' n : ℕ, ‖cutoff X a n‖^2) = ∑ n ∈ dyadic X, ‖a n‖^2 := by
  rw [tsum_eq_sum (s := dyadic X)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [cutoff, if_pos hn]
  · intro n hn
    simp [cutoff, hn]

private theorem cutoff_form {ι : Type} (S : Finset ι) (W : ι → ℝ)
    (x : ι → ℕ → ℂ) (X : ℝ) (a : ℕ → ℂ) :
    form22 S W x X (cutoff X a) = form22 S W x X a := by
  unfold form22
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (∑ n ∈ dyadic X, cutoff X a n * x i n) =
      ∑ n ∈ dyadic X, a n * x i n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [cutoff, if_pos hn]
  rw [e]

/-- The same zero-test table suffices for both existential witnesses of
`Local39`. Truncation costs no constant and keeps the endpoint X = 1/2. -/
theorem from_raw39 (tr : Frames4) (r : Raw39) : WitnessMove.Local39 := by
  intro δ hδ
  obtain ⟨C,bands⟩ := r δ hδ
  refine ⟨C,?_⟩
  intro q hq σ hσ Y hY X hX a
  obtain ⟨F,K,b0,ei,ew,p⟩ := frame4 tr q hq
  have bi : AtM (table F K) q 1 := ⟨b0,fun i => ei.read (b0.pos i) K⟩
  have bw : AtM (table F K) q (sigmaCusp q 1) := ⟨b0,fun i => ew.read (b0.pos i) K⟩
  have b : AtM (table F K) q σ := by
    rcases hσ with rfl | rfl
    · exact bi
    · exact bw
  obtain ⟨hm,hh⟩ := bands q hq σ hσ Y (by linarith) X hX
    (cutoff X a) (cutoff_support hX a)
  refine ⟨⟨table F K,b,?_⟩,⟨F,K,p,?_⟩⟩
  · simpa only [cutoff_form, cutoff_norm] using hm (table F K) b
  · simpa only [cutoff_form, cutoff_norm] using hh F K p


theorem bands_of_frames (tr : Frames4) (s : Local39) : TwoBand62 := by
  intro d hd
  obtain ⟨c, bands⟩ := s d hd
  refine ⟨(|c|+1)/4,(|c|+1)/(4*Real.pi),by positivity,by positivity,?_⟩
  intro q hq σ hs Y hy N hn a
  obtain ⟨F,K,b,i,j,p⟩ := frame4 tr q hq
  have e : Expansion F σ := by rcases hs with rfl | rfl; exact i; exact j
  have m : IsScalingMatrix q σ := by
    rcases hs with rfl | rfl; exact (charts hq).1; exact (charts hq).2.1
  have u : AtM (table F K) q σ := ⟨b, fun l ↦ e.read (b.pos l) K⟩
  obtain ⟨⟨D,g,em⟩,⟨U,L,v,eh⟩⟩ := bands q hq σ hs Y hy N hn a
  have pay {r x : ℝ} (hr : 0 < r)
      (h : r*x ≤ |c| *(Y^2+N^(1+d)/q)*l2sq N a) :
      x ≤ (|c|+1)/r * (Y^2+N^(1+d)/q) * l2sq N a := by
    have hN : 0 < N := by linarith
    have hL : 0 ≤ l2sq N a := by unfold l2sq; positivity
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm x]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) hL)
  refine ⟨F,K,b,e,p,?_,?_⟩
  · apply pay (by norm_num : (0:ℝ) < 4)
    exact (congrArg (fun x : ℝ => 4*x) (u.cap g Y N a)).trans_le
      ((scaleM22 g Y N hn a).symm.trans_le em)
  · apply pay (by positivity : (0:ℝ) < 4*Real.pi)
    exact (congrArg (fun x : ℝ => 4*Real.pi*x) ((p.frame m F).cap (v.frame m U) Y N a)).trans_le
      ((scaleH22 U L σ Y N hn a).symm.trans_le eh)


theorem bands4 (tr : Frames4) (s : Projection.Lemma39) : TwoBand62 :=
  bands_of_frames tr (from_raw39 tr (Projection.sieve s))

#print axioms gap_frames
#print axioms bands4
end Independent
end GoldbachBelowTwo.Hydra051
