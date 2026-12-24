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

namespace H03

open GoldbachBelowTwo.Spectral (ePhase)
open GoldbachBelowTwo.Spectral.R1b (ePhase_intCast)

variable {c : ℕ} [NeZero c]

/-- The graph of inversion, in the representatives used by the project.
The formula also covers the sole residue modulo one. -/
theorem sum_mul_eq_one {A : Type*} [AddCommMonoid A] (F : ZMod c → ZMod c → A) :
    (∑ x : ZMod c, ∑ y : ZMod c, if x * y = 1 then F x y else 0) =
      ∑ n ∈ Finset.range c with n.Coprime c, F n (invMod n c) := by
  classical
  calc
    _ = ∑ x : ZMod c with IsUnit x, F x x⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : IsUnit x
      · rw [ite_eq_left hx, Finset.sum_eq_single x⁻¹]
        · exact ite_eq_left (ZMod.mul_inv_of_unit x hx)
        · exact fun y _ hy ↦ ite_eq_right fun h ↦ hy (ZMod.inv_eq_of_mul_eq_one c x y h).symm
        · exact fun h ↦ (h (Finset.mem_univ _)).elim
      · rw [ite_eq_right hx]
        exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦
          hx (isUnit_iff_exists_inv.mpr ⟨y, h⟩)
    _ = _ := by
      symm
      refine Finset.sum_bij (fun n _ ↦ (n : ZMod c)) ?_ ?_ ?_ ?_
      · exact fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ZMod.isUnit_iff_coprime n c).mpr (Finset.mem_filter.mp hn).2⟩
      · intro n hn m hm h
        have he := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hn).1),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)] at he
      · intro x hx
        refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩,
          ZMod.natCast_zmod_val x⟩
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        exact (Finset.mem_filter.mp hx).2
      · intro n hn
        rw [ZMod.inv_eq_of_mul_eq_one c _ _ (Kl.inv_mul c n (NeZero.pos c)
          (Finset.mem_filter.mp hn).2)]

/-- The two character normalizations agree on every residue. -/
theorem ePhase_eq_stdAddChar (x : ZMod c) : ePhase c x = ZMod.stdAddChar x := by
  have hx : ((x.val : ℤ) : ZMod c) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hx, ePhase_intCast, ZMod.stdAddChar_coe, mul_div_assoc]

/-- The inverse constraint produces exactly the project's integer-frequency sum. -/
theorem sum_ePhase_eq_kloosterman (a b : ℤ) :
    (∑ x : ZMod c, ∑ y : ZMod c,
      if x * y = 1 then ePhase c ((a : ZMod c) * x + (b : ZMod c) * y) else 0) =
      kloosterman a b c := by
  rw [sum_mul_eq_one (fun x y : ZMod c ↦ ePhase c ((a : ZMod c) * x + (b : ZMod c) * y))]
  unfold kloosterman
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have he : ((a * n + b * invMod n c : ℤ) : ZMod c) =
      (a : ZMod c) * n + (b : ZMod c) * invMod n c := by push_cast; rfl
  rw [← he, ePhase_intCast]
  unfold eAdd
  congr 1
  push_cast
  ring

theorem sum_stdAddChar_eq_kloosterman (a b : ℤ) :
    (∑ x : ZMod c, ∑ y : ZMod c,
      if x * y = 1 then ZMod.stdAddChar ((a : ZMod c) * x + (b : ZMod c) * y) else 0) =
      kloosterman a b c := by
  simpa only [ePhase_eq_stdAddChar] using sum_ePhase_eq_kloosterman (c := c) a b

/-- Residue frequencies, using their least nonnegative representatives. -/
theorem sum_ePhase_val_eq_kloosterman (a b : ZMod c) :
    (∑ x : ZMod c, ∑ y : ZMod c, if x * y = 1 then ePhase c (a * x + b * y) else 0) =
      kloosterman a.val b.val c := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    sum_ePhase_eq_kloosterman (c := c) a.val b.val

theorem sum_stdAddChar_val_eq_kloosterman (a b : ZMod c) :
    (∑ x : ZMod c, ∑ y : ZMod c, if x * y = 1 then ZMod.stdAddChar (a * x + b * y) else 0) =
      kloosterman a.val b.val c := by
  simpa only [ePhase_eq_stdAddChar] using sum_ePhase_val_eq_kloosterman a b

/-- Swapping the coordinates preserves the inverse constraint. -/
theorem sum_linear_symm {A : Type*} [AddCommMonoid A] (χ : ZMod c → A) (a b : ZMod c) :
    (∑ x : ZMod c, ∑ y : ZMod c, if x * y = 1 then χ (a * x + b * y) else 0) =
      ∑ x : ZMod c, ∑ y : ZMod c, if x * y = 1 then χ (b * x + a * y) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm x y, add_comm (a * x)]

/-- At modulus zero the project uses the empty range. -/
theorem kloosterman_symm (a b : ℤ) (d : ℕ) :
    kloosterman a b d = kloosterman b a d := by
  by_cases hd : d = 0
  · subst d
    simp [kloosterman]
  let : NeZero d := ⟨hd⟩
  rw [← sum_ePhase_eq_kloosterman, ← sum_ePhase_eq_kloosterman]
  exact sum_linear_symm (ePhase d) a b

end H03
end R11
end GoldbachBelowTwo.Hydra051.Independent
