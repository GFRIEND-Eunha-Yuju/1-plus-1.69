import ExactHecke58
import KSReal58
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

/-- Unit-constant costs for a single frequency. These depend on parameters
    only and not on the spectrum, the basis, or the implicit constants. -/
def R (d Y : ℝ) (q h : ℕ) := rhs27 1 d Y q 1 q h
def H (d Y : ℝ) (q h : ℕ) (θ : ℝ) := ((q:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*θ)
def B (d Y : ℝ) (q h : ℕ) := rhs26 1 d Y ((h:ℝ)/2) q 1 q

/-- No point or oldform hypothesis on the band-paid region. Elsewhere at
    most one is requested; equality belongs to the ordinary point estimate. -/
def Need (A d Y : ℝ) (q h : ℕ) (θ : ℝ) (V : ℕ → ℝ) : Prop :=
  2 * min (R d Y q h) (H d Y q h θ) < B d Y q h →
    (R d Y q h ≤ H d Y q h θ → V h ≤ rhs27 A d Y q 1 q h) ∧
    (H d Y q h θ < R d Y q h → OldBlock q h θ V)

def price (M A U : ℝ) := max (2*M) (max A (2*M*U^4))

section
variable {ι : Type} {J : ℝ → Finset ι} {W : ι → ℝ} {x : ι → ℕ → ℂ}
  {q h : ℕ} {d Y θ A M U : ℝ}

theorem split_cost (hq : 1 ≤ q) (hd : 0 < d) (hM : 0 < M) (hy : 1 ≤ Y) (hh : 0 < h)
    (hU : 0 < U) (tau : ∀ b : ℕ, 0 < b → (b.divisors.card:ℝ) ≤ U * (b:ℝ)^(d/4))
    (band : Band26 J W x q q M d) (hw : ∀ i, 0 ≤ W i)
    (localCost : Need A d Y q h θ (Audit236.point (J Y) W x)) :
    Audit236.point (J Y) W x h ≤ rhs27 (price M A U) d Y q 1 q h ∧
    Audit236.point (J Y) W x h ≤ price M A U * ((q:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*θ) := by
  have hr : 0 ≤ R d Y q h := by unfold R rhs27; positivity
  have hl : 0 ≤ H d Y q h θ := by unfold H; positivity
  have hp : 2*M ≤ price M A U := le_max_left _ _
  have ha : A ≤ price M A U := (le_max_left _ _).trans (le_max_right _ _)
  have hu : 2*M*U^4 ≤ price M A U := (le_max_right _ _).trans (le_max_right _ _)
  have hn := (show 0 ≤ 2*M by positivity).trans hp
  have hr' (c : ℝ) : rhs27 c d Y q 1 q h = c * R d Y q h := by
    simp only [R, rhs27, one_mul]
  have hl' (c : ℝ) : c * ((q:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*θ) = c * H d Y q h θ := by
    simp only [H, mul_assoc]
  rw [hr',hl']
  suffices p : Audit236.point (J Y) W x h ≤ price M A U * min (R d Y q h) (H d Y q h θ) from
    ⟨p.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hn),
     p.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hn)⟩
  by_cases unpaid : 2 * min (R d Y q h) (H d Y q h θ) < B d Y q h
  · obtain ⟨left,right⟩ := localCost unpaid
    rcases le_or_gt (R d Y q h) (H d Y q h θ) with h₁ | h₂
    · have h₀ := left h₁
      rw [hr'] at h₀
      rw [min_eq_left h₁]
      exact h₀.trans (mul_le_mul_of_nonneg_right ha hr)
    · have h₀ := Shift56.lift hq hd hM hy hh hU tau band hw (right h₂)
      rw [hl'] at h₀
      rw [min_eq_right h₂.le]
      exact h₀.trans (mul_le_mul_of_nonneg_right hu hl)
  · have h₀ : Audit236.point (J Y) W x h ≤ M * B d Y q h := by
      simpa only [B,rhs26,one_mul,Audit236.point] using band.spike hw hy hh
    refine (h₀.trans (mul_le_mul_of_nonneg_left (le_of_not_gt unpaid) hM.le)).trans ?_
    rw [← mul_assoc, mul_comm M (2:ℝ)]
    exact mul_le_mul_of_nonneg_right hp (le_min hr hl)
end

/-- The Hecke argument uses just a basis, not any pointwise bound. -/
theorem ma_of_basis (frames : ∀ q : ℕ, 1 ≤ q → ∃ (F : Maa) (K : HolData), (table F K).BasisAt q) :
    MaaAux57.GoalM := by
  intro q hq
  obtain ⟨F,K,base⟩ := frames q hq
  have law : PrimeMaa q := by
    refine ⟨repsAt q, repsAt_ok hq, fun _ _ _ => ⟨?_, ?_⟩⟩
    · intro p hp hc u hu
      obtain ⟨s⟩ := MaaAux57.branches hp hc
      exact s.closed hp hc hu
    · intro p hp hc u hu
      rw [mInner, pairing_conj]
      exact MaaLaw58.adjoint hq hp hc (Hecke57.center_smul hp) (Hecke57.pack_zero hp)
        (Hecke57.actual hq hp hc) hu hu
  obtain ⟨D,_,hD,hl⟩ := MaaAux57.select base law
  exact ⟨D,hD,hl⟩

theorem exact_cut59
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (raw : RawInput)
    (fixed : ∀ d : ℝ, 0 < d → ∃ A B M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ z : ℕ, 1 ≤ z → ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
        Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d ∧
        Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d ∧
        Joint41.Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           Need A d Y z h (7/64) (Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false)) ∧
           Need B d Y z h 0 (Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1))) ∧
        Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            FoldPairs.density z b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  have levels := fixed 1 one_pos
  obtain ⟨_,_,_,_,_,_,lev⟩ := levels
  have frames : ∀ q : ℕ, 1 ≤ q → ∃ (F : Maa) (K : HolData), (table F K).BasisAt q := by
    intro q hq
    obtain ⟨F,K,hb,_⟩ := lev q hq
    exact ⟨F,K,hb⟩
  have ma := ma_of_basis frames
  have hol : HolLaw58.GoalH := by
    refine HolLaw58.fhol_of_sheets ?_ (fun _ hq _ hp hc => Hecke58.sheets hq hp hc)
    intro q hq
    obtain ⟨_,K,_,_,_,_,_,_,_,hk,_⟩ := lev q hq
    exact ⟨K,hk⟩
  have gap : P26 firstValue := by
    obtain ⟨_,_,hb⟩ := frames 1 le_rfl
    exact KSReal58.p26_iff_real.mpr ⟨⟨firstValue 1,(firstValue_least hb).1⟩,ks⟩
  have rows : Printed44.Rows := by
    intro q hq
    obtain ⟨D, hd, _⟩ := ma q hq
    refine ⟨D, hd, ?_⟩
    intro i _
    exact gap_iff_theta.mp (ks_all53 gap q hq D hd i)
  have strip : Direct57.Narrow := by
    apply Direct57.narrow_of_rows
    intro q hq
    obtain ⟨F,K,hb,_,_,_,_,_,right,_⟩ := lev q hq
    exact ⟨table F K,hb,fun i => right.read (hb.pos i) K⟩
  refine Direct57.direct_columns T24 (Axis53.recover raw) ?_ grh ma hol rows strip
  intro d hd
  obtain ⟨A,C,M,P,hM,hP,allq⟩ := fixed d hd
  obtain ⟨U,hU,tau⟩ := card_divisors_le_rpow (show 0 < d/4 by positivity)
  refine ⟨price M A U, price P C U, price M A U, price P C U,M,P,hM,hP,?_⟩
  intro q hq
  obtain ⟨F,K,base,bm,bh,chart,points,rest⟩ := allq q hq
  refine ⟨F,K,base,bm,bh,chart,?_,rest⟩
  intro h hh Y hY
  obtain ⟨pm,ph⟩ := points h hh Y hY
  obtain ⟨x0,x1⟩ := split_cost hq hd hM hY hh hU tau bm (fun i => (weight_pos_of_pos (base.pos i)).le) pm
  obtain ⟨y0,y1⟩ := split_cost hq hd hP hY hh hU tau bh (fun i => Nat.cast_nonneg _) ph
  refine ⟨x0,y0,x1,?_⟩
  simpa only [mul_zero,Real.rpow_zero,mul_one] using y1

#print axioms split_cost
#print axioms ma_of_basis
#print axioms exact_cut59
end Cut59
end GoldbachBelowTwo.Hydra051
