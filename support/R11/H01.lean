import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace H01
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase

/-- Rewrite the project's sum over reduced representatives as a sum over units.
The representative of the unique unit modulo one is zero. -/
theorem kloosterman_eq_sum_units {c : ℕ} [NeZero c] (a b : ℤ) :
    kloosterman a b c =
      ∑ u : (ZMod c)ˣ, GoldbachBelowTwo.Spectral.ePhase c
        ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * (↑(u⁻¹) : ZMod c)) := by
  unfold kloosterman
  symm
  refine Finset.sum_bij (fun u _ ↦ (u : ZMod c).val) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ huv
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun k : ℕ ↦ (k : ZMod c)) huv
  · intro x hx
    obtain ⟨hxc, hcop⟩ := Finset.mem_filter.mp hx
    refine ⟨ZMod.unitOfCoprime x hcop, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Finset.mem_range.mp hxc)]
  · intro u _
    have hi : (invMod (u : ZMod c).val c : ZMod c) = ↑(u⁻¹) := by
      rw [invMod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact ZMod.inv_eq_of_mul_eq_one _ _ _ u.val_inv
    have he : ((a * (u : ZMod c).val + b * invMod (u : ZMod c).val c : ℤ) : ZMod c) =
        (a : ZMod c) * (u : ZMod c) + (b : ZMod c) * (↑(u⁻¹) : ZMod c) := by
      push_cast
      rw [hi, ZMod.natCast_zmod_val]
    rw [← he, GoldbachBelowTwo.Spectral.R1b.ePhase_intCast]
    unfold eAdd
    push_cast
    rfl

/-- Multiplication by any unit permutes the reduced residues. -/
theorem kloosterman_mul_of_isUnit {c : ℕ} (hc : 0 < c) {p : ℤ}
    (hp : IsUnit (p : ZMod c)) (a b : ℤ) :
    kloosterman (p * a) b c = kloosterman a (p * b) c := by
  let : NeZero c := ⟨hc.ne'⟩
  obtain ⟨u, hu⟩ := hp
  rw [kloosterman_eq_sum_units, kloosterman_eq_sum_units]
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun x ↦ ?_
  change GoldbachBelowTwo.Spectral.ePhase c _ = GoldbachBelowTwo.Spectral.ePhase c
    ((a : ZMod c) * (↑(u * x) : ZMod c) + ((p * b : ℤ) : ZMod c) * (↑((u * x)⁻¹) : ZMod c))
  congr 1
  rw [Int.cast_mul, Int.cast_mul, ← hu, Units.val_mul, mul_inv_rev, Units.val_mul]
  have hcancel : (u : ZMod c) * (b : ZMod c) * (↑(x⁻¹) * (↑(u⁻¹) : ZMod c)) =
      (b : ZMod c) * (↑(x⁻¹) : ZMod c) := by
    calc
      _ = ((u : ZMod c) * (↑(u⁻¹) : ZMod c)) * ((b : ZMod c) * ↑(x⁻¹)) := by ring
      _ = _ := by rw [show (u : ZMod c) * ↑(u⁻¹) = 1 from u.val_inv, one_mul]
  rw [hcancel]
  ring

/-- Transfer a factor coprime to the modulus from the first frequency to the second. -/
theorem kloosterman_mul_left {p c : ℕ} (hc : 0 < c) (hp : p.Coprime c) (a b : ℤ) :
    kloosterman ((p : ℤ) * a) b c = kloosterman a ((p : ℤ) * b) c := by
  apply kloosterman_mul_of_isUnit hc
  rw [Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime p c).mpr hp

#print axioms kloosterman_eq_sum_units
#print axioms kloosterman_mul_of_isUnit
#print axioms kloosterman_mul_left

end H01
end R11
end GoldbachBelowTwo.Hydra051.Independent
