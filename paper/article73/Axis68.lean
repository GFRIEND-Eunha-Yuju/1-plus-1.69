import Stock68
import LocalPoint65
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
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
namespace Cut59
open Shift56 Column51 Single49 Axis53
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
open Review207.Scalar216 (gap_iff_theta)
open Review189 Review161 PairRead60 Gauge62
open RealCut68

/-- Original signed joint trace and two actual infinity traces. All witnesses
    are chosen once for the fixed level, sign, test and frequency pair. The
    infinity information, including the comparison windows, uses these same
    witnesses for *every* auxiliary frequency and test. -/
def Trace68 : Prop :=
  ∀ (z : ℕ) [NeZero z] [Fintype (Review205.Seeds z)], ∀ b : Bool, ∀ f : ℝ → ℂ,
    ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
    ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
      Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
      ∃ (T : Maa) (H : HolData) (dt : (table T H).Discrete) (a : ℕ)
        (r : ℝ → Fin a → ℤ → ℂ) (U : ℝ → Fin a → ℍ → ℂ),
      Expansion T 1 ∧ Expansion T (sigmaCusp z 1) ∧
      (∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) ∧
      Windows T F h (fun j => densityII h r (Review101.idx true (j+1)))
        (fun j => densityII h (rawI z) (Review101.idx true (j+1))) ∧
      (∀ᵐ t : ℝ, 0 < t → (∀ i, Live z (1/4+t^2) (r t i) (U t i)) ∧
        (∀ i, Live z (1/4+t^2) (rawI z t i) (ReadLine.actual z t i))) ∧
      (b = false → (∀ k : Weights false, ∀ i, IsHoloCuspForm z k.val (H.form k.val i)) ∧
        totalII T H dt z h r ∧ totalII F K base.discrete z h (rawI z)) ∧
      Tendsto (joint T H dt z h n b f (signal z h n b r U)) atTop (𝓝 (geom z b h n f))

/-- Extract only a frame before any invocation of absolute convergence. -/
theorem frame68 (s : Trace68) (q : ℕ) (hq : 0 < q) :
    ∃ (F : Maa) (K : HolData), (table F K).BasisAt q ∧ Expansion F 1 ∧
      Expansion F (sigmaCusp q 1) ∧ Petersson (areaAt q) q K := by
  let : NeZero q := ⟨hq.ne'⟩
  let : Finite (Review205.Seeds q) := Review200.PrintedRaw.finite_seeds hq
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  obtain ⟨F,K,b,i,j,p,_⟩ := s q false 0 (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (0:ℂ)) from contDiff_const)
    (by simp [HasCompactSupport, tsupport]) (by simp [tsupport]) 1 1 one_pos one_pos
  exact ⟨F,K,b,i,j,p⟩

theorem bands68 (tr : Trace68) (s : Local39) : TwoBand62 := by
  intro d hd
  obtain ⟨c, bands⟩ := s d hd
  refine ⟨(|c|+1)/4,(|c|+1)/(4*Real.pi),by positivity,by positivity,?_⟩
  intro q hq σ hs Y hy N hn a
  obtain ⟨F,K,b,i,j,p⟩ := frame68 tr q hq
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

/-- Convert the actual joint cutoff to a scalar equality by uniqueness of
    limits. No equality of mixed continuous terms, absolute convergence,
    integral normalization or holomorphic-block equality is an input. -/
theorem scalar68
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (tr : Trace68) (sieve : TwoBand62)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) : Scalar63 := by
  intro z hz b f hf hc hs h n hh hn
  let : Finite (Review205.Seeds z) := Review200.PrintedRaw.finite_seeds (NeZero.pos z)
  let : Fintype (Review205.Seeds z) := Fintype.ofFinite _
  obtain ⟨F,K,base,ei,ej,pe,T,H,dt,a,r,U,et,ut,ct,cmp,rows,pos,source⟩ :=
    tr z b f hf hc hs h n hh hn
  have lim := RealCut68.transport (NeZero.pos z) hh hn et ei ut ej ct base pe dt cmp rows pos source
  refine ⟨F,K,base,ei,ej,pe,?_⟩
  have hm := MaaSum63.hm T24 sieve (rows63 sieve ks) base ei ej b f hf hc hs h n hh hn
  have hk := HolSum63.hk (b := b) sieve base pe hf.continuous hc hh hn
  let W := fun t => (1/(4*Real.pi):ℂ) *
    (pairing (lo z h t) (hi z b n t) * Scalar208.kernel b f t)
  have rep : ∀ᵐ t : ℝ, ∃ U : Change z, Gauge62.Frame (4*Real.pi) U ∧
      W t = term z b h n f (4*Real.pi) t U := scalar_rep63 z b h n f
  have hw : Integrable W := Gauge62.integrable_of_rep T24 grh hf hc hs hh hn rep
  have hi' := (Gauge62.integral_normalize hw rep).1
  obtain ⟨hit,hval⟩ := FullAxis60.foldTotal (G := fun t => pairing (lo z h t) (hi z b n t))
    (q := z) (h := h) (n := n) (b := b) (f := f) hi'
    (Eventually.of_forall fun _ ht => Gauge62.fold b hh hn ht)
  have tM := hm.hasSum.comp (mc17_nat_top base.discrete)
  have tH : Tendsto (fun j : ℕ => if b then (0:ℂ) else
      ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i) atTop
      (𝓝 (if b then (0:ℂ) else ∑' k : Weights b, ∑ i, hBook (table F K) z h n f k.val i)) := by
    cases b
    · exact (hk rfl).hasSum.comp (below_top false)
    · exact tendsto_const_nhds
  rw [hval]
  exact tendsto_nhds_unique ((tM.add tH).add (FoldPairs.window_limit hit)) lim

#print axioms frame68
#print axioms bands68
#print axioms scalar68
end Cut59
end GoldbachBelowTwo.Hydra051
