import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G07
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase

variable {f : ℝ → ℂ}

/-- In T17's order the inverse of q multiplies the second frequency.
The equality holds term by term, including the zero residue for c = 1. -/
theorem poissonKl_eq_kloosterman {q c : ℕ} (hc : 0 < c) (hd : c.Coprime q) (m l : ℤ) :
    poissonKl l q c m = kloosterman m (l * (invMod q c : ℤ)) c := by
  let : NeZero c := ⟨hc.ne'⟩
  unfold poissonKl kloosterman
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hi : ((↑(q * x : ℕ) : ZMod c)⁻¹) =
      (invMod q c : ZMod c) * (invMod x c : ZMod c) := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [Nat.cast_mul, mul_mul_mul_comm, Kl.inv_mul c q hc hd.symm,
      Kl.inv_mul c x hc (Finset.mem_filter.mp hx).2, one_mul]
  have he : ((m * x + (l * invMod q c) * invMod x c : ℤ) : ZMod c) =
      (m : ZMod c) * x + (l : ZMod c) * ((↑(q * x : ℕ) : ZMod c)⁻¹) := by
    rw [hi]
    push_cast
    ring
  rw [← he, GoldbachBelowTwo.Spectral.R1b.ePhase_intCast]
  unfold eAdd
  congr 1
  push_cast
  ring

/-- The Fricke chart has no residual translation phase. -/
theorem fricke_term {q c : ℕ} [NeZero q] (hc : 0 < c) (hd : c.Coprime q) (m l : ℤ) :
    kloostermanSum q 1 (fricke q (NeZero.pos q)) m l (c * Real.sqrt q) =
      kloosterman m (l * (invMod q c : ℤ)) c :=
  (Geometry17.fricke_kl hc hd m l).trans (poissonKl_eq_kloosterman hc hd m l)

/-- T17 (2.2), r = q, s = 1, trivial character, in Fricke coordinates.
AdmC q consists exactly of the positive integers coprime to q. -/
theorem finiteSide_eq_t17 (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    Geometry17.finiteSide q b h n hf =
      ∑' c : AdmC q, kloosterman h (Review101.idx b n * (invMod q c.val : ℤ)) c.val /
        ((c.val * Real.sqrt q : ℝ) : ℂ) *
        f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (c.val * Real.sqrt q)) := by
  rw [← Geometry17.finite_side]
  unfold kloostermanSide
  rw [moduli_eq (fricke_shifts (NeZero.pos q)), ← (modEquiv (NeZero.pos q)).tsum_eq]
  refine tsum_congr fun c ↦ ?_
  change (↑(1 / (c.val * Real.sqrt q) : ℝ) : ℂ) *
      kloostermanSum q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) (c.val * Real.sqrt q) *
      f (4 * Real.pi * Real.sqrt |((h : ℤ) : ℝ) * (Review101.idx b n : ℝ)| /
        (c.val * Real.sqrt q)) = _
  rw [fricke_term c.property.1 c.property.2, Z216.Fold.Print.T17.idx_abs,
    Complex.ofReal_div, Complex.ofReal_one]
  ring

/-- The arithmetic series actually has this sum. Its support pulls back
from the finite set of active geometric moduli under c ↦ c√q. -/
theorem hasSum_t17 (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (fun c : AdmC q ↦ kloosterman h (Review101.idx b n * (invMod q c.val : ℤ)) c.val /
        ((c.val * Real.sqrt q : ℝ) : ℂ) *
        f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (c.val * Real.sqrt q)))
      (Geometry17.finiteSide q b h n hf) := by
  rw [finiteSide_eq_t17]
  apply Summable.hasSum
  let g : AdmC q → ℝ := fun c ↦ c.val * Real.sqrt q
  have hi : Function.Injective g := by
    intro c d e
    exact Subtype.ext (Nat.cast_injective (mul_right_cancel₀ (sqrt_pos_of q (NeZero.pos q)).ne' e))
  have hs : (g ⁻¹' Geometry17.active q h n f).Finite :=
    (Geometry17.active_finite q h n hf.2.1 hf.2.2).preimage (Set.injOn_of_injective hi)
  apply summable_of_ne_finset_zero (s := hs.toFinset)
  intro c hc
  apply mul_eq_zero_of_right
  by_contra hnz
  exact hc (hs.mem_toFinset.mpr
    ⟨Geometry17.fricke_modulus.mpr ⟨c.val, c.property.1, c.property.2, rfl⟩, hnz⟩)

/-- In the translated chart used for the printed side the signed phase is present. -/
theorem geom_eq_t17 (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    Z216.Fold.Print.T17.geom q b h n f = eAdd ((Review101.idx b n : ℝ) / q) *
      ∑' c : AdmC q, kloosterman h (Review101.idx b n * (invMod q c.val : ℤ)) c.val /
        ((c.val * Real.sqrt q : ℝ) : ℂ) *
        f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (c.val * Real.sqrt q)) := by
  rw [Z216.Fold.Print.T17.geom_eq]
  change kloostermanSide q 1 (sigmaCusp q 1) h (Review101.idx b n) f = _
  rw [side_phase (fricke_shifts (NeZero.pos q)), mul_one_div,
    Geometry17.finite_side q b h n hf, finiteSide_eq_t17]

/-- The unique residue modulo one contributes one, also when q = 1. -/
theorem modulus_one (q : ℕ) (m l : ℤ) :
    kloosterman m (l * (invMod q 1 : ℤ)) 1 = 1 := by
  rw [← poissonKl_eq_kloosterman zero_lt_one (Nat.coprime_one_left q), Geo208.Grid.kl_mod_one]

/-- At level one the second frequency is untwisted even for c = 1. -/
theorem level_one {c : ℕ} (hc : 0 < c) (m l : ℤ) :
    kloosterman m (l * (invMod 1 c : ℤ)) c = kloosterman m l c := by
  rw [← fricke_term hc (Nat.coprime_one_right c), Nat.cast_one, Real.sqrt_one, mul_one,
    ← kloostermanSum_one_eq hc (one_dvd c) m l]
  simp only [kloostermanSum, Geometry07.levelOne_reps]

#print axioms poissonKl_eq_kloosterman
#print axioms fricke_term
#print axioms finiteSide_eq_t17
#print axioms hasSum_t17
#print axioms geom_eq_t17
#print axioms modulus_one
#print axioms level_one
end G07
end R10
end GoldbachBelowTwo.Hydra051.Independent
