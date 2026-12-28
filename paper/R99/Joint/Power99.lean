import Boundary99
import A99N01

/-! Use the power gap in the discarded products before taking a numerical
bound. The explicit loss for the family maximum comes from the boundary
remainders 0 and 1 and from rejected products. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Power99
open Real Finset
open A90N09 (edge)
open Distinct94 (outputs accepted short)
open Square94 (repeated simple)
open Cover94 (primeBox primeShell)
open A95N19 (exclusions)
open Boundary99 (best)
open A99N12.Fine (shellCash)
open A97N11 (joint)
variable {N : ℕ}

theorem rejected (hn : threshold ≤ N) : (((outputs N) \ accepted N).card:ℝ) ≤ A93N10.power N edge := by
  have h : ((outputs N) \ accepted N).card ≤ (Icc 1 ⌊A93N10.power N edge⌋₊).card := by
    apply card_le_card_of_injOn (fun m ↦ N-m)
    · intro m hm
      obtain ⟨hm,hu⟩ := mem_sdiff.mp hm
      obtain ⟨hl,h⟩ := Distinct94.short hn hm
      exact mem_Icc.mpr ⟨show 1 ≤ N-m by omega,Nat.le_floor
        (h.resolve_left fun t ↦ hu (mem_filter.mpr ⟨hm,t⟩))⟩
    intro m hm n hn' e
    have ha := (Distinct94.short hn (mem_sdiff.mp hm).1).1
    have hb := (Distinct94.short hn (mem_sdiff.mp hn').1).1
    change N-m = N-n at e
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by unfold A93N10.power; positivity))

theorem small (hn : threshold ≤ N) :
    (((outputs N) \ accepted N).card:ℝ) ≤ H N / 10^300 ∧
    ((repeated N).card:ℝ) ≤ H N / 10^300 ∧ ((B95N17.bad N).card:ℝ) ≤ H N / 10^300 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  have shift {x : ℝ} (h : x * 10^150 ≤ Sector.tiny N) : x ≤ H N / 10^300 := by
    linarith only [h,Sector.tiny_bound hn]
  have h10 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  have hq := D89N06.tiny_log_fine hn
  have hl := Grid80.tall hn
  refine ⟨(rejected hn).trans (shift ?_), (A99N01.square_cap hn).trans (shift ?_),
    (B95N17.power_bound hn).trans (shift ?_)⟩
  · unfold A93N10.power
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_rpow hp,log_pow]
    push_cast
    unfold edge b170
    linarith only [hq,hl,h10]
  · unfold Square94.cut
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_mul (by norm_num) hp.ne',log_rpow hp,log_pow]
    push_cast
    linarith only [hq,hl,h10,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  · rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_mul (by norm_num) hp.ne',log_rpow hp,log_pow]
    push_cast
    linarith only [hq,hl,h10,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]

theorem count (hn : threshold ≤ N) :
    ((primeBox N).card:ℝ) + ((primeShell N).card:ℝ) / 2 + exclusions N +
      (A93N10.hits N).card + (A95N18.supplement N).card ≤
      (D b170 N:ℝ) + 2*(H N / 10^300) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  have ht : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have hv := congrArg (Nat.cast (R:=ℝ)) ht
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at h hv hu
  linarith only [h,hv,hu,Unrounded99.orientation hn,A95N19.bill_eq hn,(small hn).1,(small hn).2.1]

theorem boundary (hn : threshold ≤ N) (he : Even N) :
    best N + exclusions N + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + 1.001e-220 * H N := by
  linarith only [Boundary99.best_bound hn he,count hn,A99N12.four_tiny hn,P13.hpos (above hn)]

theorem rest (hn : threshold ≤ N) (he : Even N) :
    Gap98.rest N + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + (1e-98 + 1.101e-219) * H N := by
  have hj : joint N + shellCash N / 2 ≤ best N := by
    obtain ⟨P,hp,hv⟩ := A97N11.attained N
    have h := Boundary99.le_best hp
    rw [Boundary99.estimate,hv,Boundary99.saving_eq] at h
    have hs : 0 ≤ (1e-99 - 1e-219) * H N :=
      mul_nonneg (by norm_num) (P13.hpos (above hn)).le
    linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.card) hs]
  have hs : Unrounded99.side N ≤ shellCash N + 2 * A99N12.Fine.fee N := by
    unfold Unrounded99.side
    linarith only [A97N12.secondary_eq hn,A99N12.shell_exact hn he]
  unfold A99N12.Fine.fee at hs
  linarith only [Unrounded99.identity N,boundary hn he,hj,hs,(small hn).2.2,P13.hpos (above hn)]

theorem sandwich (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    Gap98.rest N ∈ Set.Ico (1e-98 * H N) ((1e-98 + 1.101e-219) * H N) := by
  have h := rest hn he
  rw [hz,Nat.cast_zero] at h
  exact ⟨Unrounded99.floor hn he,by
    linarith only [h,Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
      Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]⟩

#print axioms small
#print axioms boundary
#print axioms rest
#print axioms sandwich
end Article169.Power99
