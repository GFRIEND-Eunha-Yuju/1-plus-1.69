import Disjoint15
import Article15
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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace M06
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase H17

variable {q : ℕ} [NeZero q] (C C' : Spatial.CuspBasis q) (a : ℝ)

private theorem series (i : Block C a) :
    B9.Fourier (spec a) (C.rows.level.S.F.rhoW i 1) (C.form i) := by
  have ev : C.rows.level.S.F.ev = C.ev := (at_level C.rows.catalogue.data).choose_spec.1
  have form : C.rows.level.S.F.form = C.form := (at_level C.rows.catalogue.data).choose_spec.2
  have ts : C.rows.level.S.t i = spec a :=
    (congrFun C.rows.level.branch i).trans (congrArg spec ((congrFun ev i).trans i.property))
  have h := C.rows.level.spatial 1 (charts (NeZero.pos q)).1 i.val
  rw [ts, form] at h
  simpa only [one_smul] using h

/-- Extract a signed Fourier mode after expanding a vector in the other basis. -/
theorem change_coeff (i : Block C a) {m : ℤ} (hm : m ≠ 0) :
    H17.coeff C 1 i m =
      ∑' j : Block C' a, I05.coeff C' (C.form i) j * H17.coeff C' 1 j m := by
  let : Fintype (Block C' a) := (finite_block C' a).fintype
  have ei : C.ev i = a := i.property
  have ha : 0 < a := ei ▸ C.positive i
  have eig := C.eig i.val
  rw [ei] at eig
  let w : Block C' a → ℂ := fun j ↦ I05.coeff C' (C.form i) j
  have eq (z : ℍ) : C.form i z = ∑ j, w j * C'.form j z := by
    simpa only [tsum_fintype, w] using I05.expansion C' eig z
  obtain ⟨y, hy, hw⟩ := R9.F11.nonzero ha hm
  let r := C.rows.level.S.F.rhoW i 1
  let R : Block C' a → ℤ → ℂ := fun j ↦ C'.rows.level.S.F.rhoW j 1
  let A := mode150 a r y
  let B := fun k ↦ ∑ j, w j * mode150 a (R j) y k
  let v := fun x ↦ C.form i (hpt x y hy)
  have bnd (x : ℝ) : HasSum (fun k : ℤ ↦ B k * eAdd ((k:ℝ)*x)) (v x) := by
    have h := hasSum_sum (s := Finset.univ) (f := fun j k ↦
        w j * (mode150 a (R j) y k * eAdd ((k:ℝ)*x)))
        (a := fun j ↦ w j * C'.form j (hpt x y hy))
        (fun j _ ↦ (Pull.ordinary ha (spec_sq a) (series C' a j) hy x).mul_left (w j))
    simp only [v, eq]
    simpa only [B, Finset.sum_mul, mul_assoc] using h
  have h₁ := extract (a := A) (v := v)
    (fun x _ ↦ Pull.ordinary ha (spec_sq a) (series C a i) hy x) m
  have h₂ := extract (a := B) (v := v) (fun x _ ↦ bnd x) m
  have raw : r m = ∑ j, w j * R j m := by
    apply mul_right_cancel₀ hw
    simpa only [A, B, mode150, ite_eq_right hm, Finset.sum_mul, mul_assoc, R9.radial]
      using h₁.symm.trans h₂
  rw [tsum_fintype, ← Pull.convert_coeff C 1 (charts (NeZero.pos q)).1]
  change Pull.weighted r m = ∑ j, w j * H17.coeff C' 1 j m
  simp only [Pull.weighted, raw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Pull.convert_coeff C' 1 (charts (NeZero.pos q)).1]
  exact mul_left_comm _ _ _

omit [NeZero q] in
private theorem dual (i : ℕ) (j : ℕ) :
    conj (I05.coeff C' (C.form i) j) = I05.coeff C (C'.form j) i := by
  unfold I05.coeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  simp [mul_comm]

/-- The full eigenspace contributes the same coefficient product in either basis. -/
theorem block_eq {m d : ℤ} (hm : m ≠ 0) (hd : d ≠ 0) :
    (∑' i : Block C a, conj (H17.coeff C 1 i m) * H17.coeff C 1 i d) =
      ∑' j : Block C' a, conj (H17.coeff C' 1 j m) * H17.coeff C' 1 j d := by
  let : Fintype (Block C a) := (finite_block C a).fintype
  let : Fintype (Block C' a) := (finite_block C' a).fintype
  simp only [change_coeff C C' a _ hm, change_coeff C' C a _ hd, tsum_fintype,
    map_sum, map_mul, dual C C', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem grouped (s : R7.Published.Sieve) (b : Bool) (h n : ℕ)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    HasSum (fun x : ℝ ↦
      (∑' i : Block C x, conj (H17.coeff C 1 i h) * H17.coeff C 1 i (Kuz.signed b n)) *
      (Kuz.transform b f (spec x) / Complex.cosh (Real.pi * spec x)))
      (TwoCusps.discrete C false b h n f) := by
  have hs := SameM.hasSum C (fun b h n {_} hg ↦ K18.summable C Proven.topa s b h n hg)
    b h n hf
  refine (hs.tsum_fiberwise C.ev).congr_fun fun x ↦ ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun i ↦ ?_
  have e : C.ev i.val = x := i.property
  simp only [SameM.packet, H17.X, H17.weight, e]

theorem maa (s : R7.Published.Sieve) (q : ℕ) [NeZero q] (C C' : Spatial.CuspBasis q)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) {f} (hf : FoldPairs.test f) :
    R13.TwoCusps.discrete C false b h n f = R13.TwoCusps.discrete C' false b h n f := by
  have hm : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hd : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed, hn.ne']
  apply (grouped C s b h n hf).unique
  refine (grouped C' s b h n hf).congr_fun fun x ↦ ?_
  rw [block_eq C C' x hm hd]

#print axioms change_coeff
#print axioms block_eq
#print axioms maa
end M06
end R16
end GoldbachBelowTwo.Hydra051.Independent
