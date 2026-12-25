import HydraWindow051
/-! P, Lemma 3.9: real windows, original (not averaged) area. This module
transports the two discrete inequalities; it does not assume a choice of
area convention in BHM. It does not prove the large sieve itself. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 120000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Budget.Fold.Print (root)
namespace GoldbachBelowTwo.Hydra051.Paper39
variable {δ C : ℝ} {q : ℕ} {ι : Type} {J : ℝ → Finset ι} {W V : ι → ℝ}
  {x y : ι → ℕ → ℂ}

/-- At a half-integer the printed open-closed band is *exactly* the integer
    block. This includes M=1 and does not cost a second dilation constant. -/
theorem halfBand (M : ℕ) (hm : 1 ≤ M) :
    dyadic ((M:ℝ)-1/2) = Ico M (2*M) := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  ext n
  rw [dyadic_ends n (by linarith : (1:ℝ)/2 ≤ (M:ℝ)-1/2),mem_Ico]
  constructor
  · rintro ⟨ha,hb⟩
    have hu : (n:ℝ) < 2*M := by linarith
    have hl : (M:ℝ) < n+1 := by linarith
    have hl' : M < n+1 := by exact_mod_cast hl
    exact ⟨by omega, by exact_mod_cast hu⟩
  · rintro ⟨ha,hb⟩
    have hl : (M:ℝ) ≤ n := by exact_mod_cast ha
    have hu : (n:ℝ)+1 ≤ 2*M := by exact_mod_cast Nat.succ_le_of_lt hb
    constructor <;> linarith

/-- y denotes the DI column, or the bare holomorphic coefficient divided
    by n^((k-1)/2). The norm on the right is restricted to support. -/
def Band (J : ℝ → Finset ι) (V : ι → ℝ) (y : ι → ℕ → ℂ) (q : ℕ) (C δ : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ b : ℕ → ℂ,
    (∑ i ∈ J T, V i * ‖∑ n ∈ dyadic N, b n * y i n‖^2) ≤
      C * (T^2 + N^(1+δ)/q) * (∑ n ∈ dyadic N, ‖b n‖^2)

theorem toBlock (h : Band J V y q |C| δ) (hd : 0 < δ)
    (a : ι → ℂ) (u : ℝ) (hu : 1 ≤ u) (hw : ∀ i, 0 ≤ W i)
    (hwv : ∀ i, V i * ‖a i‖^2 = u * W i)
    (hxy : ∀ i n, 0 < n → y i n = a i * (x i n * root n)) :
    Window.Block J W x q |C| δ := by
  intro T ht M hm b
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hn : (1:ℝ)/2 ≤ (M:ℝ)-1/2 := by linarith
  have hs := h T ht _ hn b
  rw [halfBand M hm] at hs
  refine le_trans (b := ∑ i ∈ J T, V i * ‖∑ n ∈ Ico M (2*M), b n * y i n‖^2) ?_ (hs.trans ?_)
  · apply sum_le_sum
    intro i _
    have he : (∑ n ∈ Ico M (2*M), b n * y i n) =
        a i * (∑ n ∈ Ico M (2*M), b n * x i n * root n) := by
      rw [mul_sum]
      refine sum_congr rfl fun n hnm => ?_
      rw [hxy i n (lt_of_lt_of_le (by decide : 0 < 1) (hm.trans (mem_Ico.mp hnm).1))]
      ring
    rw [he,norm_mul,norm_mul,mul_pow,mul_pow,root_norm,Real.sq_sqrt (hw i),
        ← mul_assoc,hwv]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hw i) hu) (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply add_le_add_right
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) (Nat.cast_nonneg q)

variable {A : Maa} {K : HolData} {σ : SL2R}

theorem maass {B : Book} (hd : 0 < δ) (hb : B.BasisAt q)
    (h : Band (mc17 hb.discrete) (mW B) (fun i n => B.rho i σ n) q |C| δ) :
    Window.Block (mc17 hb.discrete) (mW B) (rm17 B σ false) q |C| δ := by
  apply toBlock h hd (fun _ => 2) 4 (by norm_num) (fun i => (weight_pos_of_pos (hb.pos i)).le)
  · intro i; rw [Complex.norm_two,mW]; ring
  · intro i n hn
    have hp : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [rm17,Review101.idx, Bool.false_eq_true,ite_false,wh,Int.natAbs_natCast,root]
    field_simp

/-- Column and weight in P (3.14) and Lemma 3.9, using the actual slash. -/
def holColumn (A : Maa) (K : HolData) (σ : SL2R) (i : (table A K).Hol false) (n : ℕ) :=
  PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
    (slashH σ i.1.val (K.form i.1.val i.2))) / power17 i.1.val n

def holWeight (B : Book) (i : B.Hol false) := wh17 B i / (4*Real.pi)^(i.1.val-1)

theorem holColumn_eq (i : (table A K).Hol false) (n : ℕ) (hn : 0 < n) :
    holColumn A K σ i n = ((4*Real.pi:ℝ):ℂ)^(i.1.val/2) * (rh17 (table A K) σ i n * root n) := by
  have hk := i.1.property.1
  have hh : holoScale i.1.val n = ((4*Real.pi:ℝ):ℂ)^(i.1.val/2) *
      (root n * power17 i.1.val n) := by
    rw [holoScale,Complex.ofReal_mul,Complex.ofReal_natCast,mul_pow,root_power hk hn]
  have hr : root n ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc : ((4*Real.pi:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hv := power17_ne i.1.val hn
  simp only [holColumn,rh17,table,psiQ,Int.toNat_natCast,hh]
  field_simp

theorem holWeight_eq (B : Book) (i : B.Hol false) :
    holWeight B i * ‖((4*Real.pi:ℝ):ℂ)^(i.1.val/2)‖^2 = 4*Real.pi * wh17 B i := by
  have he := i.1.property.1
  have hj := i.1.property.2.1
  obtain ⟨r,hr⟩ := he
  have hd : i.1.val/2*2 = i.1.val-1+1 := by omega
  rw [holWeight,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← pow_mul,hd,pow_succ]
  field_simp

theorem holo (hd : 0 < δ)
    (h : Band (hc17 (table A K)) (holWeight (table A K)) (holColumn A K σ) q |C| δ) :
    Window.Block (hc17 (table A K)) (wh17 (table A K)) (rh17 (table A K) σ) q |C| δ := by
  refine toBlock h hd (fun i => ((4*Real.pi:ℝ):ℂ)^(i.1.val/2)) (4*Real.pi)
    (by linarith [Real.pi_gt_three]) (fun i => Nat.cast_nonneg _) (holWeight_eq _) ?_
  exact fun i n hn => holColumn_eq i n hn

#print axioms halfBand
#print axioms toBlock
#print axioms maass
#print axioms holo
end GoldbachBelowTwo.Hydra051.Paper39
