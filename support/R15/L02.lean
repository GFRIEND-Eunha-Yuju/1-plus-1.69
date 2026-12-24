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

namespace L02

variable {q : ℕ} (C : Spatial.CuspBasis q) (hq : 0 < q)

/-- The Fricke involution preserves the spectral parameter, including multiplicities. -/
theorem fricke_eigen (i : ℕ) :
    Spatial.Eigen q (C.ev i) (fun z => C.form i (fricke q hq • z)) := by
  let : NeZero q := ⟨hq.ne'⟩
  exact I11.eigen_of_maass (I08.fricke_maass hq (I05.maass (C.eig i)))

/-- Orthogonality holds across all rows, even when eigenvalues coincide. -/
theorem fricke_gram (i j : ℕ) :
    (∫ z, C.form i (fricke q hq • z) * conj (C.form j (fricke q hq • z)) ∂areaAt q) =
      if i = j then 1 else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  exact (I06.pairing_fricke hq (C.eig i).inv (C.eig j).inv
    (G04.basis_memLp C i) (G04.basis_memLp C j)).trans (C.gram i j)

variable {a : ℝ}

/-- Rows are indexed by the input form. The area pairing is linear in its first slot. -/
def frickeEntry (i j : H17.Block C a) : ℂ :=
  ∫ z, C.form i (fricke q hq • z) * conj (C.form j z) ∂areaAt q

theorem fricke_expansion (i : H17.Block C a) (z : ℍ) :
    C.form i (fricke q hq • z) =
      ∑' j : H17.Block C a, frickeEntry C hq i j * C.form j z := by
  let : NeZero q := ⟨hq.ne'⟩
  have h := fricke_eigen C hq i
  rw [show C.ev i = a from i.property] at h
  exact I05.expansion C h z

theorem fricke_hermitian (i j : H17.Block C a) :
    frickeEntry C hq i j = conj (frickeEntry C hq j i) := by
  let : NeZero q := ⟨hq.ne'⟩
  unfold frickeEntry
  rw [I06.pairing_fricke_left hq (C.eig i).inv (C.eig j).inv
    (G04.basis_memLp C i) (G04.basis_memLp C j), ← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  simp [mul_comm]

theorem fricke_inverse_expansion (i : H17.Block C a) (z : ℍ) :
    C.form i z =
      ∑' j : H17.Block C a, conj (frickeEntry C hq j i) * C.form j (fricke q hq • z) := by
  have e := fricke_expansion C hq i (fricke q hq • z)
  rw [I06.fricke_smul_twice] at e
  exact e.trans (tsum_congr fun j => congrArg (· * C.form j (fricke q hq • z))
    (fricke_hermitian C hq i j))

/-- A single finite matrix gives both pointwise changes of basis on the block. -/
theorem fricke_matrix (a : ℝ) :
    ∃ A : H17.Block C a → H17.Block C a → ℂ,
      (∀ (i : H17.Block C a) z, C.form i.val (fricke q hq • z) =
        ∑' j : H17.Block C a, A i j * C.form j z) ∧
      (∀ (i : H17.Block C a) z, C.form i.val z =
        ∑' j : H17.Block C a, conj (A j i) * C.form j (fricke q hq • z)) :=
  ⟨frickeEntry C hq, fricke_expansion C hq, fricke_inverse_expansion C hq⟩

/-- The finite change of basis squares to the identity, in input-row convention. -/
theorem fricke_square (i j : H17.Block C a) :
    (∑' k : H17.Block C a, frickeEntry C hq i k * frickeEntry C hq k j) =
      if i = j then 1 else 0 := by
  let : Fintype (H17.Block C a) := (H17.finite_block C a).fintype
  let F (k : H17.Block C a) (z : ℍ) :=
    C.form k (fricke q hq • z) * conj (C.form j z)
  have hF (k : H17.Block C a) : Integrable (F k) (areaAt q) :=
    (I06.memLp_fricke hq (C.eig k).inv (G04.basis_memLp C k)).integrable_mul
      (G04.basis_memLp C j).star
  have e (z : ℍ) : C.form i z * conj (C.form j z) =
      ∑ k : H17.Block C a, frickeEntry C hq i k * F k z := by
    have h := fricke_expansion C hq i (fricke q hq • z)
    rw [I06.fricke_smul_twice, tsum_fintype] at h
    rw [h, Finset.sum_mul]
    simp only [F, mul_assoc]
  have g := C.gram i j
  simp_rw [e] at g
  rw [integral_finsetSum _ (fun k _ => (hF k).const_mul (frickeEntry C hq i k))] at g
  simp only [integral_const_mul, Subtype.val_inj] at g
  rw [tsum_fintype]
  exact g

/-- The rows are orthonormal on the finite block with counting measure. -/
theorem fricke_unitary (i j : H17.Block C a) :
    (∑' k : H17.Block C a, frickeEntry C hq i k * conj (frickeEntry C hq j k)) =
      if i = j then 1 else 0 := by
  simp_rw [← fricke_hermitian C hq]
  exact fricke_square C hq i j

/-- A literal finite matrix, with the block enumeration supplied by the Weyl bound. -/
theorem fricke_finite_matrix (a : ℝ) :
    let _ : Fintype (H17.Block C a) := (H17.finite_block C a).fintype
    ∃ A : Matrix (H17.Block C a) (H17.Block C a) ℂ,
      (∀ (i : H17.Block C a) z, C.form i (fricke q hq • z) =
        ∑ j : H17.Block C a, A i j * C.form j z) ∧
      A.conjTranspose = A ∧ A * A = 1 := by
  intro inst
  refine ⟨Matrix.of (frickeEntry C hq), ?_, ?_, ?_⟩
  · intro i z
    simpa only [tsum_fintype, Matrix.of_apply] using fricke_expansion C hq i z
  · ext i j
    exact (fricke_hermitian C hq i j).symm
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [tsum_fintype, Matrix.of_apply] using fricke_square C hq i j

/-- The same matrix in the two chart coordinates used by R11.Pull. -/
theorem fricke_wave_matrix [NeZero q] (a : ℝ) :
    ∃ A : H17.Block C a → H17.Block C a → ℂ,
      (∀ (i : H17.Block C a) z, Pull.wave C (fricke q hq) i z =
        ∑' j : H17.Block C a, A i j * Pull.wave C 1 j z) ∧
      (∀ (i : H17.Block C a) z, Pull.wave C 1 i z =
        ∑' j : H17.Block C a, conj (A j i) * Pull.wave C (fricke q hq) j z) ∧
      (∀ i j, A i j = conj (A j i)) ∧
      (∀ i j, (∑' k, A i k * conj (A j k)) = if i = j then 1 else 0) := by
  have E : C.rows.level.S.F.form = C.form :=
    (at_level C.rows.catalogue.data).choose_spec.2
  refine ⟨frickeEntry C hq, ?_, ?_, fricke_hermitian C hq, fricke_unitary C hq⟩
  · intro i z
    simp only [Pull.wave, E, one_smul]
    exact fricke_expansion C hq i z
  · intro i z
    simp only [Pull.wave, E, one_smul]
    exact fricke_inverse_expansion C hq i z

#print axioms fricke_eigen
#print axioms fricke_gram
#print axioms fricke_expansion
#print axioms fricke_hermitian
#print axioms fricke_inverse_expansion
#print axioms fricke_matrix
#print axioms fricke_square
#print axioms fricke_unitary
#print axioms fricke_finite_matrix
#print axioms fricke_wave_matrix
end L02
end R15
end GoldbachBelowTwo.Hydra051.Independent
