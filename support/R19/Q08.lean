import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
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
namespace R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers

namespace Q08

variable {q h n j : ℕ} {f : ℝ → ℂ}

/-- Positive indices enumerate the same-cusp moduli by multiplication on the right. -/
def moduliEquiv (hq : 0 < q) : {i : ℕ // 0 < i} ≃ E11.Moduli q where
  toFun i := ⟨i.val * q, Nat.mul_pos i.property hq, dvd_mul_left q i.val⟩
  invFun m := ⟨m.val / q, Nat.div_pos (Nat.le_of_dvd m.property.1 m.property.2) hq⟩
  left_inv i := Subtype.ext (Nat.mul_div_cancel i.val hq)
  right_inv m := Subtype.ext (Nat.div_mul_cancel m.property.2)

theorem modulus_val (hq : 0 < q) (i : {i : ℕ // 0 < i}) :
    (moduliEquiv hq i).val = i.val * q := rfl

theorem modulus_iff (hq : 0 < q) (m : ℕ) :
    (0 < m ∧ q ∣ m) ↔ ∃! j : ℕ, 0 < j ∧ m = j * q := by
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := (moduliEquiv hq).surjective ⟨m, hm⟩
    have he : i.val * q = m := congrArg Subtype.val hi
    refine ⟨i.val, ⟨i.property, he.symm⟩, ?_⟩
    intro j hj
    exact Nat.eq_of_mul_eq_mul_right hq (hj.2.symm.trans he.symm)
  · rintro ⟨j, ⟨hj, rfl⟩, _⟩
    exact (moduliEquiv hq ⟨j, hj⟩).property

/-- The largest node of the same-cusp sampling sequence at positive frequencies. -/
def A (q h n : ℕ) : ℝ := 4 * Real.pi * Real.sqrt ((h : ℝ) * n) / q

theorem A_pos (hq : 0 < q) (hh : 0 < h) (hn : 0 < n) : 0 < A q h n := by
  unfold A
  positivity

theorem pt_mul (hq : 0 < q) (h n : ℕ) (i : {i : ℕ // 0 < i}) :
    R16.Samples.pt q h n (moduliEquiv hq i) = A q h n / i.val := by
  unfold R16.Samples.pt A
  rw [modulus_val, Nat.cast_mul, mul_comm (i.val : ℝ), div_div]

theorem pt_eq (h n : ℕ) (m : E11.Moduli q) (hm : m.val = j * q) :
    R16.Samples.pt q h n m = A q h n / j := by
  unfold R16.Samples.pt A
  rw [hm, Nat.cast_mul, mul_comm (j : ℝ), div_div]

/-- Transfer a unit sample in either direction, retaining the exact selected index. -/
theorem unit_iff (hq : 0 < q) (hj : 0 < j) :
    (∀ m : E11.Moduli q, f (R16.Samples.pt q h n m) =
      if m = moduliEquiv hq ⟨j, hj⟩ then 1 else 0) ↔
    (∀ i : ℕ, 0 < i → f (A q h n / i) = if i = j then 1 else 0) := by
  have eq (i : {i : ℕ // 0 < i}) :
      moduliEquiv hq i = moduliEquiv hq ⟨j, hj⟩ ↔ i.val = j :=
    (moduliEquiv hq).injective.eq_iff.trans Subtype.ext_iff
  constructor
  · intro hm i hi
    simpa only [pt_mul, eq] using hm (moduliEquiv hq ⟨i, hi⟩)
  · intro hi m
    obtain ⟨i, rfl⟩ := (moduliEquiv hq).surjective m
    simpa only [pt_mul, eq] using hi i.val i.property

theorem geometric_unit (hq : 0 < q) (b : Bool) (hj : 0 < j)
    (hf : ∀ i : ℕ, 0 < i → f (A q h n / i) = if i = j then 1 else 0) :
    TwoCusps.geometric q false b h n f =
      kloosterman h (Kuz.signed b n) (j * q) / ((j * q : ℕ) : ℂ) :=
  let : NeZero q := ⟨hq.ne'⟩
  R16.M10.geo_unit q b (moduliEquiv hq ⟨j, hj⟩) ((unit_iff hq hj).mpr hf)

theorem geometric_zero (hq : 0 < q) (b : Bool)
    (hf : ∀ i : ℕ, 0 < i → f (A q h n / i) = 0) :
    TwoCusps.geometric q false b h n f = 0 := by
  have hz (m : E11.Moduli q) : f (R16.Samples.pt q h n m) = 0 := by
    obtain ⟨i, rfl⟩ := (moduliEquiv hq).surjective m
    rw [pt_mul, hf i.val i.property]
  change (∑' m : E11.Moduli q, kloosterman h (Kuz.signed b n) m.val / (m.val : ℂ) *
    f (R16.Samples.pt q h n m)) = 0
  simp only [hz, mul_zero, tsum_zero]

/-- Reindex the original same-cusp obligation without assuming any spectral identity. -/
theorem same_iff (D : Original.Bases) :
    R16.Samples.Same D ↔
    ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n →
      Rows14.supported q h → ∀ (j : ℕ), 0 < j → ∀ f : ℝ → ℂ, FoldPairs.test f → White f →
      (∀ i : ℕ, 0 < i → f (A q h n / i) = if i = j then 1 else 0) →
      kloosterman h (Kuz.signed b n) (j * q) / ((j * q : ℕ) : ℂ) =
        Rows14.rhs (D q) (D.atQ q).H (D.atQ q).J b f h n := by
  constructor
  · intro hs q inst hq b h n hh hn supp j hj f hf hw hu
    exact hs q hq b h n hh hn supp (moduliEquiv (NeZero.pos q) ⟨j, hj⟩) f hf hw
      ((unit_iff (NeZero.pos q) hj).mpr hu)
  · intro hs q inst hq b h n hh hn supp m f hf hw hu
    obtain ⟨i, rfl⟩ := (moduliEquiv (NeZero.pos q)).surjective m
    exact hs q hq b h n hh hn supp i.val i.property f hf hw
      ((unit_iff (NeZero.pos q) i.property).mp hu)

#print axioms moduliEquiv
#print axioms modulus_val
#print axioms modulus_iff
#print axioms A
#print axioms A_pos
#print axioms pt_mul
#print axioms pt_eq
#print axioms unit_iff
#print axioms geometric_unit
#print axioms geometric_zero
#print axioms same_iff

end Q08
end R19
end GoldbachBelowTwo.Hydra051.Independent
