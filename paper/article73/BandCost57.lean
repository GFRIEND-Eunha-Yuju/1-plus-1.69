import ExactShift56
/-! Positive DI at dyadic widths only: the ordinary band pays every width
    with q ≤ 16 N. For the others, the base can be divided by 16. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (theta below_half rate14)
namespace GoldbachBelowTwo.Hydra051.Direct57
open Paper39
variable {q : ℕ} {B : Book} {N L D d X : ℝ}

theorem rescale (hb : B.BasisAt q) (hx : 1 ≤ X) (hw : max 1 ((q:ℝ)/N) ≤ 16*X) (a : ℕ → ℂ) :
    B.mass hb.discrete q false (max 1 ((q:ℝ)/N)) N a ≤ 16 * B.mass hb.discrete q false X N a := by
  unfold Book.mass Weight216.weighted
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h0 : 0 ≤ 2*theta (B.ev i) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have h1 : 2*theta (B.ev i) ≤ 1 := by linarith [below_half (hb.pos i)]
  have hp : 0 < X := by linarith
  refine (Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) hw h0).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) hp.le]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16) h1).trans_eq
    (Real.rpow_one 16)) (by positivity)

theorem ordinary_mass (hb : B.BasisAt q)
    (band : Band (mc17 hb.discrete) (mW B) (fun i n => B.rho i (sigmaCusp q 1) n) q |L| d)
    (hn : 1/2 ≤ N) (a : ℕ → ℂ) :
    B.mass hb.discrete q false 1 N a ≤ |L| * (1+N^(1+d)/q) * l2sq N a := by
  let v := fun i => ‖B.signedLine q false N a i‖^2
  have hsub : (B.fullList hb.discrete).E ⊆ mc17 hb.discrete 1 := by
    intro i hi
    rw [mc17,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    have he : B.ev i < 1/4 := (hb.full.exceptional i).mp hi
    linarith only [he]
  have hs : ∑ i ∈ mc17 hb.discrete 1, mW B i * v i ≤ |L| * (1+N^(1+d)/q) * l2sq N a := by
    have h := band 1 le_rfl N hn a
    rw [one_pow] at h
    exact h
  have h : ∑ i ∈ (B.fullList hb.discrete).E, mW B i * v i ≤ _ :=
    (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg (weight_pos_of_pos (hb.pos i)).le
      (sq_nonneg _)).trans hs
  refine le_trans ?_ h
  unfold Book.mass Weight216.weighted
  refine sum_le_sum fun i hi => ?_
  have he : B.ev i < 1/4 := (hb.full.exceptional i).mp hi
  have hp := weight_pos_of_pos (hb.pos i)
  rw [mWeight, ite_eq_left he] at hp
  rw [Real.one_rpow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mW,mWeight,ite_eq_left he,← one_div]
  exact (one_le_div (inv_pos.mp hp)).mpr (Real.cos_le_one _)

theorem ordinary_cost (hq : 1 ≤ q) (hn : 1/2 ≤ N) (hd : 0 < d) :
    1 + N^(1+d)/q ≤ (2:ℝ)^d * ((q:ℝ)*N)^d * (1+N/q) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < N := by linarith
  have h : N ≤ (q:ℝ)*N := le_mul_of_one_le_left hp.le hq'
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ (q:ℝ)*N),
    Real.rpow_add hp,Real.rpow_one,mul_add,mul_one,← mul_div_assoc,mul_comm (N:ℝ) (N^d)]
  exact add_le_add (Real.one_le_rpow (by linarith) hd.le) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le (by linarith) hd.le) hp.le) (Nat.cast_nonneg _))

/-- The unresolved range. No assertion about an infinity chart, arbitrary
    widths or the stronger q²/N³ base is present here. -/
def Narrow : Prop := ∀ d : ℝ, 0 < d → ∃ D : ℝ, 0 < D ∧
  ∀ q : ℕ, 1 ≤ q → ∀ j : ℕ, let N := Z216.width j
    16*N < (q:ℝ) → ∃ (B : Book) (hb : B.BasisAt q), WhExp B q ∧
      ∀ a : ℕ → ℂ, B.mass hb.discrete q false (q/(16*N)) N a ≤ D * ((q:ℝ)*N)^d * l2sq N a

theorem one (h : Narrow) (mr : ∀ d : ℝ, 0 < d → ∃ L : ℝ, ∀ q : ℕ, 1 ≤ q →
      ∃ (B : Book) (w : AtM B q (sigmaCusp q 1)),
        Band (mc17 w.basis.discrete) (mW B) (fun i n => B.rho i (sigmaCusp q 1) n) q |L| d) :
    P26One := by
  intro d hd
  obtain ⟨L,F⟩ := mr d hd
  obtain ⟨D,hD,H⟩ := h d hd
  let C := max D (|L| * (2:ℝ)^d)
  have hc : 0 < C := hD.trans_le (le_max_left _ _)
  refine ⟨16*C,by positivity,?_⟩
  intro q hq j
  let N := Z216.width j
  have hn : 1/2 ≤ N := (width_admissible q j).1
  have hp : 0 < N := by linarith
  have ha (a : ℕ → ℂ) : 0 ≤ l2sq N a := sum_nonneg fun _ _ => sq_nonneg _
  rcases lt_or_ge (16*N) (q:ℝ) with hqN|hqN
  · obtain ⟨B,hb,wh,u⟩ := H q hq j hqN
    have hx : 1 ≤ (q:ℝ)/(16*N) := (one_le_div (by positivity)).mpr hqN.le
    have hw : max 1 ((q:ℝ)/N) ≤ 16*((q:ℝ)/(16*N)) :=
      max_le (by linarith) (by field_simp; exact le_rfl)
    refine ⟨B,hb,wh,fun a => (rescale hb hx hw a).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (u a) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    change 16 * (D * ((q:ℝ)*N)^d * l2sq N a) ≤ 16*C * ((q:ℝ)*N)^d * (1+N/q) * l2sq N a
    rw [← mul_assoc,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (ha a)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show D ≤ C from le_max_left _ _)
      (by norm_num : (0:ℝ) ≤ 16)) (by positivity : 0 ≤ ((q:ℝ)*N)^d)).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · obtain ⟨B,w,band⟩ := F q hq
    have hw : max 1 ((q:ℝ)/N) ≤ 16*1 := max_le (by norm_num) ((div_le_iff₀ hp).mpr (by linarith))
    refine ⟨B,w.basis,whExp_iff.mpr (fun i _ => (w.read i).faithful),fun a => ?_⟩
    refine (rescale w.basis le_rfl hw a).trans ?_
    refine (mul_le_mul_of_nonneg_left (ordinary_mass w.basis band hn a) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
    have hc' : |L| * 2^d ≤ C := le_max_right _ _
    have h₁ := mul_le_mul_of_nonneg_left (ordinary_cost hq hn hd) (abs_nonneg L)
    rw [← mul_assoc,← mul_assoc] at h₁
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc'
      (by positivity : 0 ≤ ((q:ℝ)*N)^d)) (by positivity : 0 ≤ 1+N/q))
    unfold rate14
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (ha a))
      (by norm_num : (0:ℝ) ≤ 16) using 1 <;> unfold N <;> ring
end GoldbachBelowTwo.Hydra051.Direct57
