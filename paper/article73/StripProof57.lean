import StripScale57
import StripEnergy57
import GramSum57
import ProjectK57
import FreqDual57
import BandCost57

/-! The right-chart Gram bound and positive-frequency Bessel inequality
supply the remaining short range on the same basis. No spectral gap bound,
trace identity, asymptotic constant or exceptional large sieve is used here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 120000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (theta)
namespace GoldbachBelowTwo.Hydra051.Direct57
variable {q : ℕ} {B : Book} {N X : ℝ}

def lower : ℝ := Real.log 2 ^ 2 * Real.exp (-5 / 2) / 2

theorem lower_pos : 0 < lower := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold lower
  positivity

/-- Norm of the transpose, before taking the row-wise K lower bound. -/
theorem contract (hq : 1 ≤ q) (hb : B.BasisAt q)
    (hr : ∀ i, MSeries B i (sigmaCusp q 1)) (hn : 1/2 ≤ N)
    (hX : 1 ≤ X) (hXN : X = q/(16*N)) (s : Finset ℕ)
    (he : ∀ i ∈ s, B.ev i < 1/4) (b : ℕ → ℂ) :
    ∑ n ∈ dyadic N, ‖∑ i ∈ s, b i * (ProjectK57.H (theta (B.ev i)) X : ℂ) *
      B.rho i (sigmaCusp q 1) (n : ℤ)‖ ^ 2 ≤ ∑ i ∈ s, ‖b i‖ ^ 2 := by
  let u : ℍ → ℂ := fun w => ∑ i ∈ s, b i * B.form i w
  let L : ℝ := 1 / (q : ℝ)
  let U : ℝ := 16 / (q : ℝ)
  let t : ℕ → ℝ := fun n => 2 * Real.pi * n * X
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hL : 0 < L := one_div_pos.mpr hq0
  have hLU : L ≤ U := div_le_div_of_nonneg_right (by norm_num) hq0.le
  have hp : 0 < N := by linarith
  obtain ⟨hu,hinv,R,hR,huR⟩ := GramSum57.gram_sum B hb s b
  have hcont : Continuous (fun w : ℍ => u (sigmaCusp q 1 • w)) :=
    hu.cont.comp (continuous_const_smul (sigmaCusp q 1))
  obtain ⟨hc,hy⟩ := continuous_slice (U := U) hL hcont
  have ht (n : ℕ) (hm : n ∈ dyadic N) : 0 < t n ∧ L ≤ 1 / t n ∧ 2 / t n ≤ U := by
    obtain ⟨hl,hh⟩ := (GoldbachBelowTwo.V7Port.Lichtman.mem_dyadic hp.le).mp hm
    unfold t
    rw [hXN]
    exact moving hp hq0 hl hh
  refine le_trans ?_ ((SliceSum57.slice_sum (StripEnergy57.slice q u) (dyadic N) t hL hLU hc hy ht).trans
    ((StripEnergy57.strip_energy hq hR hu hinv (le_refl L) hLU).trans_eq huR))
  apply le_of_eq
  refine sum_congr rfl fun n hm => ?_
  have hnp : 0 < n := Nat.cast_pos.mp (hp.trans ((GoldbachBelowTwo.V7Port.Lichtman.mem_dyadic hp.le).mp hm).1)
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (ProjectK57.project_k hb s b (fun i _ => hr i) he hnp hX).symm

/-- A uniform, epsilon-free short-band bound under just the book and its
right-chart expansions. The input set of exceptional rows can be empty. -/
theorem short_mass (hq : 1 ≤ q) (hb : B.BasisAt q)
    (hr : ∀ i, MSeries B i (sigmaCusp q 1)) (hn : 1/2 ≤ N) (h : 16*N ≤ (q:ℝ)) :
    ∀ a : ℕ → ℂ, B.mass hb.discrete q false (q/(16*N)) N a ≤ (1 / lower^2) * l2sq N a := by
  have hp : 0 < N := by linarith
  have hX : 1 ≤ (q:ℝ)/(16*N) := (one_le_div (by positivity)).mpr h
  refine FreqDual57.mass_le (H := fun i => ProjectK57.H (theta (B.ev i)) (q/(16*N)))
    hb lower_pos hX ?_ (contract hq hb hr hn hX rfl _ (fun i hi => (hb.full.exceptional i).mp hi))
  intro i _
  unfold lower ProjectK57.H
  rw [div_mul_eq_mul_div]
  exact KLower57.H_lower hX (Real.sqrt_nonneg _)

theorem narrow_of_rows (rows : ∀ q : ℕ, 1 ≤ q → ∃ (B : Book) (_ : B.BasisAt q),
    ∀ i, MSeries B i (sigmaCusp q 1)) : Narrow := by
  intro d hd
  have hc := lower_pos
  refine ⟨1 / lower ^ 2, by positivity, ?_⟩
  intro q hq j N hqN
  obtain ⟨B,hb,hr⟩ := rows q hq
  have hn : 1/2 ≤ N := (width_admissible q j).1
  have hq' : (2:ℝ) ≤ q := by linarith
  have hqN' : 1 ≤ (q:ℝ)*N := by nlinarith
  refine ⟨B,hb,whExp_iff.mpr (fun i _ => (hr i).faithful),fun a =>
    (short_mass hq hb hr hn hqN.le a).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hqN' hd.le))
    (sum_nonneg fun _ _ => sq_nonneg _)

#print axioms contract
#print axioms short_mass
#print axioms narrow_of_rows
end GoldbachBelowTwo.Hydra051.Direct57
