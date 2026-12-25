import HydraFixedP051
/-! Qualitative, fixed-level use of the two single-frequency estimates.
No Hecke diagonalization, phase matching or uniform comparison with a different
Petersson convention is required for the reference list. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Budget.Fold.Print (raw root)
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
namespace GoldbachBelowTwo.Hydra051.WindowGrowth
open Audit217 Satake
variable {q : ℕ} {D : Family} {H : HolData} {s : ℝ}

/-- Only the exponent is retained. The constant may depend on the whole
    window including its level and cutoff. -/
def Column (E : ℕ → ℝ) (s : ℝ) : Prop := ∀ d : ℝ, 0 < d → ∃ C : ℝ,
  ∀ n : ℕ, 0 < n → E n ≤ C * (n:ℝ) ^ (2*s+d)

def FixedWindows (tr : Kuznetsov151) : Prop := ∀ q : ℕ, ∀ hq : 1 ≤ q, ∀ T : ℝ, 1 ≤ T →
  let B := tr.refBook hq
  Column (Audit236.point (mc17 (tr.basis hq).discrete T) (mW B) (rm17 B 1 false)) (7/64) ∧
  Column (Audit236.point (hc17 B T) (wh17 B) (rh17 B 1)) 0

/-- No full-height, Hecke or bound hypothesis is needed for the transfer. -/
theorem readOn (tr : Kuznetsov151) (hq : 1 ≤ q) (h : PeterssonONB q D) (K : HolData) :
    AtM (table (projected D.ev D.form) K) q 1 := by
  let R := (tr.basis hq).canonical
  let B := table (projected D.ev D.form) K
  have hd : B.Discrete := R.onb_discrete h
  have ho : CrossOrthogonal q := fun U hu a b ha hb ne u v pu pv =>
    R.orthogonal_pair hu ha hb pu pv ne
  have g : B.BasisAt q := by
    apply basis_of_onb B hd _ ho
    refine ⟨h.pos,?_,h.cusp,h.realization⟩
    intro i
    simp only [fullList,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  exact (tr.refFrames hq).1.left.on_target g K

theorem takeRow {ι : Type} {S : Finset ι} {W : ι → ℝ} {x : ι → ℕ → ℂ}
    (h : Column (Audit236.point S W x) s) (hw : ∀ i, 0 < W i) {i : ι} (hi : i ∈ S)
    (a : ℂ) (ε : ℝ) (he : 0 < ε) : ∃ A : ℝ, ∀ n : ℕ, 0 < n →
    ‖a * (x i n * root n)‖ ≤ A * (n:ℝ)^(s + ε) := by
  obtain ⟨C,hC⟩ := h (2*ε) (by positivity)
  refine ⟨‖a‖ * Real.sqrt (|C| / W i),fun n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw' := hw i
  rw [norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg a)
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_mul,mul_pow,root,root_norm,Real.sq_sqrt hn'.le,mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ |C| / W i),← Real.rpow_mul_natCast hn'.le]
  rw [show (s + ε) * (↑(2:ℕ):ℝ) = 2*s+2*ε by push_cast; ring,
      div_mul_eq_mul_div,le_div_iff₀ hw',mul_comm _ (W i),← mul_assoc]
  have g : W i * ‖x i n‖ ^ 2 * n ≤ Audit236.point S W x n := by
    exact single_le_sum (f:=fun j => W j * ‖x j n‖^2 * n)
      (fun j _ => mul_nonneg (mul_nonneg (hw j).le (sq_nonneg _)) hn'.le) hi
  exact (g.trans (hC n hn)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

theorem maass (tr : Kuznetsov151) (c : FixedWindows tr)
    (e : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      (∀ i, ∃ a, GoodEigen 0 q (D.form i) a) ∧ (∀ i, 975/4096 ≤ D.ev i)) : MaaSources := by
  intro q hq
  obtain ⟨D,h,he,hg⟩ := e q hq
  let B := table (projected D.ev D.form) (tr.refH hq)
  have b : AtM B q 1 := readOn tr hq h _
  refine ⟨D,fun i => B.rho i 1,h,he,hg,?_,?_⟩
  · intro i v
    have h0 := (b.read i).faithful v
    rw [one_smul] at h0
    exact h0
  intro i
  let T := max 1 (B.ev i)
  have ht : 1 ≤ T := le_max_left _ _
  have hi : i ∈ mc17 b.basis.discrete T := by
    rw [mc17,Set.Finite.mem_toFinset]
    change B.ev i ≤ 1/4 + T^2
    have h1 : B.ev i ≤ T := le_max_right _ _
    nlinarith
  have u : Column (Audit236.point (mc17 b.basis.discrete T) (mW B) (rm17 B 1 false)) (7/64) := by
    intro d hd
    obtain ⟨C,g⟩ := (c q hq T ht).1 d hd
    refine ⟨C,fun n hn => ?_⟩
    rw [b.point (tr.refFrames hq).1.left T hn]
    exact g n hn
  apply coeffRays_of_positive
  intro ε hε
  obtain ⟨A,hA⟩ := takeRow u (fun i => weight_pos_of_pos (b.basis.pos i)) hi 2 ε hε
  refine ⟨A,fun n hn => ?_⟩
  have hcol : B.rho i 1 n = 2 * (rm17 B 1 false i n * root n) := by
    rw [mul_comm (rm17 B 1 false i n)]
    change B.rho i 1 n = 2 * raw (fun t : ℕ => wh (B.rho i 1) t) n
    rw [wh_pos _ hn]; ring
  change ‖B.rho i 1 n‖ ≤ _
  rw [hcol]
  exact hA _ hn

theorem holo (tr : Kuznetsov151) (c : FixedWindows tr)
    (e : ∀ q : ℕ, 1 ≤ q → ∃ H : HolData, Petersson (areaAt q) q H ∧ EigenH q H) : HolSources := by
  intro q hq
  obtain ⟨H,h,he⟩ := e q hq
  let B := table (tr.refM hq) H
  have a := (charts hq).1
  have b : Framed (areaAt q) B q 1 := h.frame a _
  have r : Framed (areaAt q) (tr.refBook hq) q 1 := (tr.refFrames hq).2.frame a _
  refine ⟨H,h,he,fun k j => ?_⟩
  let i : B.Hol false := ⟨k,j⟩
  let T := max 1 (k.val:ℝ)
  have ht : 1 ≤ T := le_max_left _ _
  have hi : i ∈ hc17 B T := by
    rw [hc17,Set.Finite.mem_toFinset]
    exact le_max_right (1:ℝ) (k.val:ℝ)
  have u : Column (Audit236.point (hc17 B T) (wh17 B) (rh17 B 1)) 0 := by
    intro d hd
    obtain ⟨C,g⟩ := (c q hq T ht).2 d hd
    refine ⟨C,fun n hn => ?_⟩
    rw [b.point r T hn]
    exact g n hn
  apply coeffRays_of_positive
  intro ε hε
  have hw (j : B.Hol false) : 0 < wh17 B j := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨A,hA⟩ := takeRow u hw hi (((4*Real.pi:ℝ):ℂ)^(k.val/2)) ε hε
  refine ⟨A,fun n hn => ?_⟩
  apply (norm_raw_psiQ_le_iff _ k.property.1 hn A ε).mp
  have hC := hA n hn
  rw [zero_add,← mul_assoc,mul_comm _ (root n)] at hC
  exact hC

#print axioms readOn
#print axioms takeRow
#print axioms maass
#print axioms holo
end GoldbachBelowTwo.Hydra051.WindowGrowth
