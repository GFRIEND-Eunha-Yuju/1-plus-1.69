import Journal14
import Printed13
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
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

open GoldbachBelowTwo.Hydra051
namespace R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace L05

variable {q : ℕ}

/-- Both charts read the same Maaß family. The left translation acts trivially
by Γ₀(q)-invariance, while the right translation contributes the signed phase. -/
theorem rhoW_signed_of_basis (hq : 0 < q) {F : Maa} {K : HolData}
    (base : (table F K).BasisAt q) (ew : Expansion F (fricke q hq))
    (ej : Expansion F (sigmaCusp q 1)) (i : ℕ) (m : ℤ) (hm : m ≠ 0) :
    F.rhoW i (sigmaCusp q 1) m =
      eAdd ((m : ℝ) / q) * F.rhoW i (fricke q hq) m := by
  have unit (z : ℍ) : Review205.shift 1 • z = ModularGroup.T • z := by
    rw [UpperHalfPlane.modular_T_smul]
    apply UpperHalfPlane.ext
    rw [Review205.shift_action, UpperHalfPlane.coe_vadd]
    ring
  have move (j : ℕ) (w : ℍ) : F.form j (sigmaCusp q 1 • w) =
      F.form j (fricke q hq • (Review205.shift (1 / (q : ℝ)) • w)) := by
    rw [FrickePoint43.sigma_decomp hq, mul_smul, mul_smul, unit]
    exact (base.cusp j).invariant ModularGroup.T
      (by rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T]) _
  simpa only [mul_one_div] using
    MaaShift42.rhoW_shift (t := 1 / (q : ℝ)) ew ej rfl base.pos move i m hm

/-- The forward phase at a natural frequency. -/
def phase (q n : ℕ) : ℂ := eAdd ((n : ℝ) / q)

theorem phase_norm (q n : ℕ) : ‖phase q n‖ = 1 :=
  Review208.phase_norm _

theorem untwist_mul_phase (q n : ℕ) :
    GoldbachBelowTwo.Hydra051.Forum40.untwist q (sigmaCusp q 1) n * phase q n = 1 := by
  rw [MaaShift42.untwist_right, phase, ← Kl.eAdd_add, neg_add_cancel]
  simp [eAdd]

variable [NeZero q]

/-- The two required expansions are already part of the fixed level. -/
theorem rhoW_signed (A : R7.Level q) (i : ℕ) (m : ℤ) (hm : m ≠ 0) :
    A.S.F.rhoW i (sigmaCusp q 1) m =
      eAdd ((m : ℝ) / q) * A.S.F.rhoW i (fricke q (NeZero.pos q)) m := by
  have ew : Expansion A.S.F (fricke q (NeZero.pos q)) :=
    B9.expansion_of_fourier (fun j => ⟨A.S.t j, A.S.eig j, A.S.right j⟩)
  have ej : Expansion A.S.F (sigmaCusp q 1) :=
    B9.expansion_of_fourier (fun j =>
      ⟨A.S.t j, A.S.eig j, A.spatial _ (Z216.Fold.Print.T17.charts (NeZero.pos q)).2.1 j⟩)
  exact rhoW_signed_of_basis (NeZero.pos q) (A.S.base A.H) ew ej i m hm

theorem rhoW_phase (A : R7.Level q) (i n : ℕ) (hn : 0 < n) :
    A.S.F.rhoW i (sigmaCusp q 1) n =
      phase q n * A.S.F.rhoW i (fricke q (NeZero.pos q)) n := by
  simpa only [phase, Int.cast_natCast] using
    rhoW_signed A i (n : ℤ) (by exact_mod_cast hn.ne')

theorem untwist_rhoW (A : R7.Level q) (i n : ℕ) (hn : 0 < n) :
    GoldbachBelowTwo.Hydra051.Forum40.untwist q (sigmaCusp q 1) n * A.S.F.rhoW i (sigmaCusp q 1) n =
      A.S.F.rhoW i (fricke q (NeZero.pos q)) n := by
  rw [rhoW_phase A i n hn, ← mul_assoc, untwist_mul_phase, one_mul]

#print axioms rhoW_signed_of_basis
#print axioms phase_norm
#print axioms untwist_mul_phase
#print axioms rhoW_signed
#print axioms rhoW_phase
#print axioms untwist_rhoW
end L05
end R15
end GoldbachBelowTwo.Hydra051.Independent
