import R4Selected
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


namespace P39
omit [NeZero q] in
/-- Extract discrete data from one harmless instance. No spectral equality is used. -/
theorem chart_basis (s : Selected39) (hq : 0 < q) {w : ℕ} {σ : SL2R} (c : Chart q w σ) :
    ∃ (P : Book) (K : HolData), AtM P q σ ∧ Petersson (areaAt q) q K := by
  obtain ⟨_,_,j⟩ := s 1 one_pos
  obtain ⟨⟨K,k,_⟩,⟨P,b,r,e,_⟩⟩ :=
    j q hq w σ c (chart_data hq c).1 1 (by norm_num) 1 (by norm_num) (fun _ => 0)
  let B : Book := { P with rho := fun i _ => r i }
  exact ⟨B,K,⟨⟨b.discrete,b.pos,b.cusp,b.gram,b.span⟩,e⟩,k⟩

theorem di_of_selected (s : Selected39) : DI15 := by
  intro q hq w σ c _ x hx f hf
  obtain ⟨B,_,b,_⟩ := chart_basis s hq c
  exact expansion_of_mem_space b.read (b.basis.span x hx f hf)

theorem sym_of_mseries {B : Book} {i : ℕ} {σ : SL2R} (h : MSeries B i σ) :
    Sym150 (B.ev i) (Book.wh (B.rho i σ)) (fun z => B.form i (σ • z)) := by
  intro y hy x
  let z := Review200.PrintedRaw.line y hy x
  have hi : z.im = y := by simp [z, Review200.PrintedRaw.line]
  have hr : z.re = x := by simp [z, Review200.PrintedRaw.line]
  have e := (wseries_iff (B:=B) (i:=i) σ).mpr h z
  have u : HasSum (fun m : ℤ => mode150 (B.ev i) (Book.wh (B.rho i σ)) y m *
      eAdd ((m : ℝ) * x)) (B.form i (σ • z)) := by
    refine e.congr_fun ?_
    intro m
    by_cases hm : m = 0
    · simp [hm, mode150, Book.wh]
    simp [mode150, hm, hi, hr]
  simp only [Review200.PrintedRaw.poly,zero_add]
  exact u.comp Review200.PrintedRaw.window_top

/-- Undo the right translation in J = T(1) W T(1/q) without changing the
eigenfunctions or assuming that they are Fricke eigenvectors. -/
theorem undo_shift {B : Book} (base : B.BasisAt q) (i : ℕ) (w : ℍ) :
    B.form i (sigmaCusp q 1 • (Review205.shift (-(1 / (q:ℝ))) • w)) =
      B.form i (fricke q (NeZero.pos q) • w) := by
  have unit (z : ℍ) : Review205.shift 1 • z = ModularGroup.T • z := by
    rw [UpperHalfPlane.modular_T_smul]
    apply UpperHalfPlane.ext
    rw [Review205.shift_action, UpperHalfPlane.coe_vadd]
    ring
  have zero : Review205.shift 0 = 1 := by
    ext k j
    fin_cases k <;> fin_cases j <;> simp [Review205.shift]
  rw [FrickePoint43.sigma_decomp (NeZero.pos q), mul_smul, mul_smul, unit,
    ← mul_smul (Review205.shift (1 / (q:ℝ))) (Review205.shift (-(1 / (q:ℝ)))), ← Review205.shift_sum, neg_add_cancel, zero, one_smul]
  exact (base.cusp i).invariant ModularGroup.T
    (by rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T]) _

theorem frames_of_selected (s : Selected39) : Frames4 := by
  intro q hq
  obtain ⟨B,K,b,pe⟩ := chart_basis s (NeZero.pos q) (w:=q) (σ:=1) (Or.inl ⟨rfl,rfl⟩)
  have c : Chart q 1 (sigmaCusp q 1) := Or.inr ⟨rfl,rfl⟩
  choose r hr using fun i => di_of_selected s q (NeZero.pos q) 1 _ c
    (chart_data (NeZero.pos q) c).1 _ (b.basis.pos i) _ (b.basis.cusp i)
  let D : Book := { B with rho := fun i _ => r i }
  let W := fricke q (NeZero.pos q)
  let t : ℝ := -(1 / (q:ℝ))
  let v := fun i (m : ℤ) => eAdd ((m:ℝ)*t) * Book.wh (r i) m
  let F : Maa := ⟨B.ev,B.form,fun i σ => if σ = W then v i else Book.wh (B.rho i 1)⟩
  have ne : (1:SL2R) ≠ W := (fricke_ne_identity q (NeZero.pos q)).symm
  refine ⟨F,K,⟨b.basis.discrete,b.basis.pos,b.basis.cusp,b.basis.gram,b.basis.span⟩,?_,?_,pe⟩
  · intro i
    simpa only [F, ite_eq_right ne] using sym_of_mseries (b.read i)
  · intro i
    have m : MSeries D i (sigmaCusp q 1) := hr i
    have e := MaaShift42.sym150_shift (sym_of_mseries m) t
    have move := undo_shift b.basis i
    change Sym150 (B.ev i) (if W = W then v i else Book.wh (B.rho i 1))
      (fun w => B.form i (W • w))
    rw [ite_eq_left rfl]
    change Sym150 (B.ev i) (v i) (fun w => B.form i (sigmaCusp q 1 • (Review205.shift t • w))) at e
    simpa only [t,move,W] using e

#print axioms di_of_selected
#print axioms frames_of_selected
end P39
end GoldbachBelowTwo.Hydra051.Independent
