import Hyper11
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

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open scoped BigOperators
open GoldbachBelowTwo.Spectral
namespace Selberg
variable {c p : ℕ} [NeZero c]

variable [NeZero p] [NeZero (p*c)]

def lift (p : ℕ) (x : ZMod c) : ZMod (p*c) := ((p*x.val:ℕ):ZMod (p*c))
omit [NeZero (p*c)] in
theorem lift_val (x : ZMod c) : (lift p x).val = p*x.val :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos p))

theorem sum_dvd (F : ZMod (p*c) → ℂ) :
    ∑ x ∈ (Finset.univ : Finset (ZMod (p*c))).filter (fun x => p ∣ x.val), F x =
    ∑ z : ZMod c, F (lift p z) := by
  symm
  apply Finset.sum_bij (fun z _ => lift p z)
  · intro z _
    simp [lift_val]
  · intro z _ w _ eq
    have he := congrArg ZMod.val eq
    rw [lift_val,lift_val] at he
    have h := Nat.eq_of_mul_eq_mul_left (NeZero.pos p) he
    simpa using congrArg (fun n : ℕ => (n:ZMod c)) h
  · intro x hx
    obtain ⟨m,hm⟩ := (Finset.mem_filter.mp hx).2
    have lt : m < c := by
      have k := x.val_lt
      rw [hm] at k
      exact Nat.lt_of_mul_lt_mul_left k
    refine ⟨(m:ZMod c),Finset.mem_univ _,?_⟩
    unfold lift
    rw [ZMod.val_natCast_of_lt lt,← hm,ZMod.natCast_zmod_val]
  · intros; rfl

theorem condition (x y : ZMod c) (j : ZMod p) :
    lift p x * ((y.val:ZMod (p*c)) + c * (j.val:ZMod (p*c))) = (p:ZMod (p*c)) ↔
    x*y = 1 := by
  have van : (p:ZMod (p*c)) * (c:ZMod (p*c)) = 0 := by
    rw [← Nat.cast_mul,ZMod.natCast_self]
  have e : lift p x * ((y.val:ZMod (p*c)) + c * (j.val:ZMod (p*c))) =
      ((p*(x.val*y.val):ℕ):ZMod (p*c)) := by
    unfold lift
    push_cast
    linear_combination (x.val:ZMod (p*c)) * j.val * van
  rw [e]
  constructor
  · intro h
    have g : p * (x.val*y.val) ≡ p*1 [MOD p*c] := by
      rw [Nat.mul_one,← ZMod.natCast_eq_natCast_iff]
      exact h
    have h' : x.val*y.val ≡ 1 [MOD c] := Nat.ModEq.mul_left_cancel' (NeZero.ne p) g
    simpa only [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h'
  · intro h
    have h' : x.val*y.val ≡ 1 [MOD c] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val,Nat.cast_one,h]
    simpa only [Nat.mul_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h'.mul_left' p)

theorem phase_reduce (p : ℕ) [NeZero p] [NeZero (p*c)] (a b : ℤ) (x y : ZMod c) :
    ePhase (p*c) ((a:ZMod (p*c))*lift p x + ((↑p * b : ℤ) : ZMod (p*c))*y.val) =
    ePhase c ((a:ZMod c)*x + (b:ZMod c)*y) := by
  let z : ℤ := a*x.val+b*y.val
  have e : (a:ZMod (p*c))*lift p x + ((↑p * b : ℤ) : ZMod (p*c))*y.val =
      ((p*z : ℤ):ZMod (p*c)) := by
    unfold z lift
    push_cast
    ring
  have t : (a:ZMod c)*x + (b:ZMod c)*y = (z:ZMod c) := by
    unfold z
    push_cast
    simp
  rw [e,t,R1b.ePhase_intCast,R1b.ePhase_intCast]
  push_cast
  rw [mul_div_mul_left _ _ (by exact_mod_cast NeZero.ne p : (p:ℂ) ≠ 0)]

#print axioms sum_dvd
#print axioms condition
#print axioms phase_reduce
end Selberg
end R11
end GoldbachBelowTwo.Hydra051.Independent
