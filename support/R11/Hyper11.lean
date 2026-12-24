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

def packet (c : ℕ) [NeZero c] (p : ℕ) (a b : ℤ) (x y : ZMod c) : ℂ :=
  if x * y = (p : ZMod c) then ePhase c ((a : ZMod c)*x + (b:ZMod c)*y) else 0

def total (c : ℕ) [NeZero c] (p : ℕ) (a b : ℤ) : ℂ :=
  ∑ x : ZMod c, ∑ y : ZMod c, packet c p a b x y

def unitPart (c : ℕ) [NeZero c] (a b : ℤ) : ℂ :=
  ∑ x : ZMod c, if IsUnit x then ePhase c ((a : ZMod c)*x + (b:ZMod c)*x⁻¹) else 0

def rest (c : ℕ) [NeZero c] (p : ℕ) (a b : ℤ) : ℂ :=
  ∑ x : ZMod c, if IsUnit x then 0 else ∑ y : ZMod c, packet c p a b x y

theorem swap (c p : ℕ) [NeZero c] (a b : ℤ) : total c p a b = total c p b a := by
  unfold total
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [packet,mul_comm x y,add_comm ((a:ZMod c)*x)]

theorem split_total (c p : ℕ) [NeZero c] (a b : ℤ) :
    total c p a b = unitPart c a (p*b) + rest c p a b := by
  unfold total unitPart rest
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x
  · simp only [ite_eq_left hx,add_zero]
    have e : ∀ y : ZMod c, x*y = ↑p ↔ y = ↑p*x⁻¹ := by
      intro y
      rw [← hx.mul_right_inj (b := y) (c := ↑p*x⁻¹),mul_left_comm x (p:ZMod c),
        ZMod.mul_inv_of_unit _ hx,mul_one]
    simp only [packet,e,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    congr 1
    push_cast
    ring
  · simp only [ite_eq_right hx,zero_add]

theorem support {x y : ZMod c} (e : x*y = (p:ZMod c)) :
    Nat.gcd x.val c ∣ p := by
  have he : (↑(x.val*y.val) : ZMod c) = p := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,e]
  have hv := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).symm.of_dvd (Nat.gcd_dvd_right x.val c)
  exact Nat.modEq_zero_iff_dvd.mp (hv.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_left x.val c) y.val)))

theorem bad_iff (hp : p.Prime) (hd : p ∣ c) {x y : ZMod c} (e : x*y = (p:ZMod c)) :
    ¬IsUnit x ↔ p ∣ x.val := by
  have h : IsUnit x ↔ Nat.gcd x.val c = 1 := by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val c)
  rw [h]
  constructor
  · intro hne
    have eg := (hp.eq_one_or_self_of_dvd _ (support e)).resolve_left hne
    exact eg ▸ Nat.gcd_dvd_left x.val c
  · intro d eq
    exact hp.not_dvd_one (eq ▸ Nat.dvd_gcd d hd)

theorem rest_sum (hp : p.Prime) (hd : p ∣ c) (a b : ℤ) :
    rest c p a b =
      ∑ x ∈ (Finset.univ : Finset (ZMod c)).filter (fun x => p ∣ x.val),
        ∑ y : ZMod c, packet c p a b x y := by
  rw [rest,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hex : ∃ y : ZMod c, x*y = (p:ZMod c)
  · obtain ⟨y,he⟩ := hex
    have eq := bad_iff hp hd he
    by_cases u : IsUnit x
    · have d : ¬ p ∣ x.val := fun h => eq.mpr h u
      simp [u,d]
    · simp [u,eq.mp u]
  · push Not at hex
    simp [packet,hex]

theorem rest_coprime (hd : p.Coprime c) (a b : ℤ) : rest c p a b = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hu : IsUnit x
  · simp [hu]
  · rw [ite_eq_right hu]
    apply Finset.sum_eq_zero
    intro y _
    unfold packet
    split
    · rename_i h
      have ux : IsUnit (x*y) := h ▸ (ZMod.isUnit_iff_coprime _ _).mpr hd
      exact (hu (isUnit_of_mul_isUnit_left ux)).elim
    · rfl

theorem one (c : ℕ) [NeZero c] (a b : ℤ) : total c 1 a b = unitPart c a b := by
  rw [split_total,rest_coprime (Nat.coprime_one_left _),add_zero,Nat.cast_one,one_mul]

theorem up_symm (c : ℕ) [NeZero c] (a b : ℤ) : unitPart c a b = unitPart c b a := by
  rw [← one,swap,one]

#print axioms split_total
#print axioms rest_sum
end Selberg
end R11
end GoldbachBelowTwo.Hydra051.Independent
