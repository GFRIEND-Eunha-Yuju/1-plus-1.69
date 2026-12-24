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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K18
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase

variable {q : ℕ} [NeZero q]

/-- Both Fourier coefficients are taken at infinity. -/
def term (C : Spatial.CuspBasis q) (b : Bool) (h n : ℕ) (K : ℂ → ℂ) (i : ℕ) : ℂ :=
  conj (H17.X C i h) * H17.coeff C 1 i (Kuz.signed b n) * H17.weight C K i

/-- Match the same-cusp row, including its spectral normalization, for either sign. -/
theorem term_eq_pair (C : Spatial.CuspBasis q) (b : Bool) {h n : ℕ}
    (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) (i : ℕ) :
    term C b h n (Kuz.transform b f) i =
      EKBlock.pair C.rows.level.S.F h 1 (Kuz.signed b n) i *
        (EKBlock.factor h n (C.rows.level.S.F.ev i) *
          kernel151 b f (spec (C.rows.level.S.F.ev i))) := by
  have ev : C.rows.level.S.F.ev = C.ev :=
    (at_level C.rows.catalogue.data).choose_spec.1
  have nz : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed, hn.ne']
  have x := Kuz.Fiber.read C 1 (charts (NeZero.pos q)).1 i
    (by exact_mod_cast hh.ne' : (h : ℤ) ≠ 0)
  have y := Kuz.Fiber.read C 1 (charts (NeZero.pos q)).1 i nz
  rw [Kuz.normalized, EKBlock.pair, EKBlock.factor, ev, x, y]
  simp only [term, H17.X, H17.coeff, H17.weight, H17.abs_signed, Int.natAbs_natCast,
    map_mul, Complex.conj_ofReal, Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul,
    div_eq_mul_inv]
  ring

/-- Same-cusp summability, including the zero modes used by recurrences. -/
theorem summable (C : Spatial.CuspBasis q) (u : Topa24) (s : R7.Published.Sieve)
    (b : Bool) (h n : ℕ) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Summable (term C b h n (Kuz.transform b f)) := by
  by_cases hh : h = 0
  · subst h
    exact summable_zero.congr fun i ↦ by simp [term, H17.X, H17.coeff]
  by_cases hn : n = 0
  · subst n
    exact summable_zero.congr fun i ↦ by simp [term, H17.coeff, H17.abs_signed]
  have hp := Nat.pos_of_ne_zero hh
  have np := Nat.pos_of_ne_zero hn
  cases b
  · refine (R8.E09.axisPlus_summable u s C.rows.level hp n np f hf).1.congr fun i ↦ ?_
    rw [term_eq_pair C false hp np f i, FullTest.kernel_eq hf]
    rfl
  · refine (R8.E10.summable_of_sieve s u C.rows.level hp np hf).congr fun i ↦ ?_
    rw [term_eq_pair C true hp np f i, mul_comm, mul_assoc]
    rfl

#check @summable
#print axioms term_eq_pair
#print axioms summable

end K18
end R14
end GoldbachBelowTwo.Hydra051.Independent
