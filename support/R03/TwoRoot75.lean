import TwoTables75
import Axis68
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
namespace TwoRoot75
open Cut59 TwoTables75
open Shift56 Column51 Single49 Axis53
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
open Review207.Scalar216 (gap_iff_theta)
open Review189 Review161 PairRead60 Gauge62
open RealCut68


/-! Two-table transfer, using only a joint mixed cutoff on the first table.
    The two infinity tests are separate. No equality of rows, no identity for
    the mixed trace of the reference basis and no convergence of the first
    table's separate infinite sums are supplied. -/

def jointW {q : ℕ} [NeZero q] (T : Maa) (H : HolData) (dt : (table T H).Discrete)
    (D : ℝ → ℂ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  (∑ i ∈ mc17 dt (j:ℝ), Fricke64.wm q T b h n f i) +
    (1/(4*Real.pi):ℂ) * (∫ t in Set.Ioc (0:ℝ) (j:ℝ), D t * Scalar208.kernel b f t) +
    (if b then 0 else ∑ k ∈ below b j, ∑ i, Fricke64.wk q T H h n f k.val i)

def Trace : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      ∃ (T : Maa) (H : HolData) (dt : (table T H).Discrete) (m : ℕ) (U : ℝ → Fin m → ℍ → ℂ),
      Expansion T 1 ∧ Expansion T (fricke q (NeZero.pos q)) ∧
      (∀ i, ∃ κ : ℂ, IsMaassCuspForm q κ (T.form i)) ∧
      TwoTables75.Compare T F q h U ∧ TwoTables75.Actual q U ∧
      (b = false → (∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (H.form k.val i)) ∧
        Same T H dt q h (fun l => product (ReadLine.column U 1 h) (ReadLine.column U 1 l)) ∧
        Same F K base.discrete q h (sameII q h)) ∧
      Tendsto (jointW (q:=q) T H dt (product (ReadLine.column U 1 h)
        (ReadLine.column U (fricke q (NeZero.pos q)) (Review101.idx b n))) b h n f) atTop
        (𝓝 (kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f))

/-- The zero test is used only to extract a basis. -/
theorem frame (tr : Trace) (q : ℕ) (hq : 0 < q) :
    ∃ (F : Maa) (K : HolData), (table F K).BasisAt q ∧ Expansion F 1 ∧
      Expansion F (sigmaCusp q 1) ∧ Petersson (areaAt q) q K := by
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨F,K,b,i,w,p,_⟩ := tr q false 0 (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (0:ℂ)) from contDiff_const)
    (by simp [HasCompactSupport, tsupport]) (by simp [tsupport]) 1 1 one_pos one_pos
  obtain ⟨G,base,ei,ej,_⟩ := Fricke64.complete hq b i w
  exact ⟨G,K,base,ei,ej,p⟩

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
theorem local39 (tr : Trace) (r : Raw39) : WitnessMove.Local39 := by
  intro δ hδ
  obtain ⟨C,bands⟩ := r δ hδ
  refine ⟨C,?_⟩
  intro q hq σ hσ Y hY X hX a
  obtain ⟨F,K,b0,ei,ew,p⟩ := frame tr q hq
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


theorem bands (tr : Trace) (s : Local39) : TwoBand62 := by
  intro d hd
  obtain ⟨c, bands⟩ := s d hd
  refine ⟨(|c|+1)/4,(|c|+1)/(4*Real.pi),by positivity,by positivity,?_⟩
  intro q hq σ hs Y hy N hn a
  obtain ⟨F,K,b,i,j,p⟩ := frame tr q hq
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

/-- Summability on the unshifted chart. The phase is removed pointwise,
not by dividing a totalized tsum. -/
theorem sums (a : LockTrace60.expectedT) (s : TwoBand62) (ks : Lock64.gapExpected)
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
    refine (MaaSum63.hm a s (rows63 s ks) bg il jr b f hf hc hs h n hh hn).congr fun i => ?_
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

/-- Transport finite complete eigenvalue and weight windows, and only then
    identify the joint limit on the reference side. -/
theorem toFold (a : LockTrace60.expectedT) (tr : Trace) (sieve : Lock72.expect39)
    (g : Audit217.StandardGRH) (ks : Lock64.gapExpected) : FoldTrace75.Trace := by
  have s := bands tr (local39 tr sieve)
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,K,base,ei,ew,p,T,H,dt,m,U,et,ut,ct,cmp,rows,pos,lim⟩ := tr q b f hf hc hs h n hh hn
  let D := product (ReadLine.column U 1 h) (ReadLine.column U (fricke q (NeZero.pos q)) (Review101.idx b n))
  have e := TwoTables75.folded b hh hn cmp rows
  refine ⟨F,K,base,D,ei,ew,p,e,?_⟩
  have tc := FoldPairs.window_limit (FoldTrace75.replace a g hf hc hs hh hn e).1
  obtain ⟨hm,hk⟩ := sums a s ks base ei ew p b hf hc hs hh hn
  have tm := hm.hasSum.comp (mc17_nat_top base.discrete)
  have th : Tendsto (fun j : ℕ => if b then (0:ℂ) else
      ∑ k ∈ below b j, ∑ i, Fricke64.wk q F K h n f k.val i) atTop
      (𝓝 (if b then (0:ℂ) else ∑' k : Weights b, ∑ i, Fricke64.wk q F K h n f k.val i)) := by
    cases b
    · exact (hk rfl).hasSum.comp (below_top false)
    · exact tendsto_const_nhds
  apply tendsto_nhds_unique lim
  apply ((tm.add tc).add th).congr'
  filter_upwards with j
  unfold jointW
  rw [TwoTables75.discrete_cap b hh hn cmp et ei ut ew ct base dt f (j:ℝ)]
  cases b
  · obtain ⟨ch,tt,tf⟩ := pos rfl
    have w := TwoTables75.weight hh cmp rows et ei ct base dt tt tf
    simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
      TwoTables75.hol_term hn p ch w T F f]
  · rfl

theorem exact_two75 (a : LockTrace60.expectedT) (trace : Trace)
    (sieve : Lock72.expect39) (r : Lock72.expect27) (m : Lock72.expectM)
    (h : Lock72.expectH) (g : Audit217.StandardGRH) (k : Lock64.gapExpected) :
    LockTrace60.requested :=
  FoldTrace75.exact_fold75 a (toFold a trace sieve g k) sieve r m h g k

#print axioms sums
#print axioms toFold
#print axioms exact_two75
#print exact_two75
end TwoRoot75
end GoldbachBelowTwo.Hydra051
