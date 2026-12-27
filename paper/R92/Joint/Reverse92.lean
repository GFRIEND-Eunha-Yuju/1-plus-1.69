import Close91
import Projection91

/-! Reverse the usual marking inequality on the bad two-factor rows.
Every bad row outside the exceptional set contributes exactly two units
at the moving cut and is disjoint from both triple classes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.Reverse92
open Finset Real
open A90N18 (marksAt M core wing Y)
open Clip90 (debit saved)
open A90N13 (badRows)
open private Article169.C89N06.strict_cut from C89N06
variable {N p : ℕ}

def retained (N : ℕ) := badRows N \ Exceptions.removed N

theorem marked_zero (hn : threshold ≤ N) (hp : p ∈ retained N) :
    p ∈ Base57.clean N ∧ Two (N-p) ∧ marksAt N p Y = 0 := by
  obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
  obtain ⟨hp,r,q,hr,hq,hle,heq,hbad⟩ := mem_filter.mp hp
  have hv : 1 < N-p := by
    rw [heq]
    exact hr.one_lt.trans_le (Nat.le_mul_of_pos_right _ hq.pos)
  have hbig : Sector.tiny N < ((N-p : ℕ):ℝ) := by
    by_contra! h
    exact ho (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)))
  rw [heq,Nat.cast_mul] at hbig
  have hu : ¬ p ∣ N := by
    intro hd
    exact ho (mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨(mem_filter.mp hp).2,hd, (zero_lt_one.trans (above hn)).ne'⟩))
  have hl : 0 < log N := log_pos (by exact_mod_cast (above hn))
  have hb : 0 ≤ b170 := by norm_num [b170]
  have hgap : (1+b170) * Y * log N ≤ b170 * log (Sector.tiny N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (D89N06.tiny_log_fine hn) hb)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [b170,Y]) hl.le
  have hcut := Article169.C89N06.strict_cut hn hb hgap hr hq hbad hbig
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have hmin (a : ℕ) (ha : a ∈ (N-p).primeFactors) : Y ≤ V04.size N a := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp ha
    rw [heq] at hd
    have hle' : r ≤ a := by
      rcases hpr.dvd_mul.mp hd with h|h
      · exact (Nat.prime_dvd_prime_iff_eq hpr hr |>.mp h).symm.le
      · exact hle.trans_eq (Nat.prime_dvd_prime_iff_eq hpr hq |>.mp h).symm
    have ht := log_lt_log (rpow_pos_of_pos hN _) (hcut.trans_le (Nat.cast_le.mpr hle'))
    rw [log_rpow hN] at ht
    exact (le_div_iff₀ hl).mpr ht.le
  refine ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hv,hu⟩,hv,
    fun a ha ↦ le_trans (by norm_num [Y] : (100:ℝ)/1149 ≤ Y) (hmin a ha)⟩,
    mem_sdiff.mpr ⟨hp,ho⟩⟩,Or.inr ⟨r,q,hr,hq,hle,heq⟩,?_⟩
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_
  exact (hmin a (mem_filter.mp ha).1).not_gt (mem_filter.mp ha).2

/-- Pointwise certificate shared by the two different subsets below. -/
def supported (N : ℕ) (S : Finset ℕ) := ∀ ⦃p⦄, p ∈ S →
    p ∈ Base57.clean N ∧ Two (N-p) ∧ marksAt N p Y = 0

theorem fee {S : Finset ℕ} (hs : supported N S) (_hp : p ∈ V20.survivors N) :
    ((min (marksAt N p Y) 2 : ℕ):ℝ) +
      (if p ∈ wing N Y then (1:ℝ) else 0) +
      2 * (if p ∈ core N Y then (1:ℝ) else 0) +
      2 * (if p ∈ S then (1:ℝ) else 0) ≤ 2 := by
  by_cases hr : p ∈ S
  · obtain ⟨_,ht,hz⟩ := hs hr
    simp [wing,core,A90N18.tail,ht,hz,hr]
  rw [ite_eq_right hr,mul_zero,add_zero]
  by_cases hw : p ∈ wing N Y
  · have h1 := (mem_filter.mp hw).2
    have hc : p ∉ core N Y := fun he ↦ one_ne_zero (h1.symm.trans (mem_filter.mp he).2)
    norm_num [h1,hw,hc]
  by_cases hc : p ∈ core N Y
  · norm_num [hw,hc,(mem_filter.mp hc).2]
  simp only [ite_eq_right hw,ite_eq_right hc,mul_zero,add_zero]
  exact_mod_cast min_le_right (marksAt N p Y) 2

theorem aggregate {S : Finset ℕ} (hs : supported N S) :
    debit N Y + ((wing N Y).card:ℝ) + 2 * ((core N Y).card:ℝ) +
      2 * ((S).card:ℝ) ≤ 2 * ((V20.survivors N).card:ℝ) := by
  have ht : A90N18.tail N Y ⊆ V20.survivors N := (filter_subset _ _).trans inter_subset_left
  have hw : wing N Y ⊆ V20.survivors N := (filter_subset _ _).trans ht
  have hc : core N Y ⊆ V20.survivors N := (filter_subset _ _).trans ht
  have hr : S ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (hs hp).1).1
  have h := sum_le_sum fun p hp ↦ fee hs hp
  simp only [sum_add_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hw,
    inter_eq_right.mpr hc,inter_eq_right.mpr hr,sum_const,nsmul_eq_mul] at h
  rw [mul_comm 2 ((V20.survivors N).card:ℝ)]
  exact h

def score (N : ℕ) :=
  2 * ((V20.survivors N).card:ℝ) - M N Y + saved N Y -
    ((wing N Y).card:ℝ) - 2 * ((core N Y).card:ℝ)

theorem band (hn : threshold ≤ N) :
    2 * (B b170 N:ℝ) - 2 * H N / 10^107 ≤ score N ∧
    score N ≤ 2 * (B b170 N:ℝ) + 2 * (D b170 N:ℝ) + 2 * H N / 10^107 := by
  have h : (B b170 N:ℝ) ≤ ((retained N).card:ℝ) + (Exceptions.removed N).card := by
    change ((badRows N).card:ℝ) ≤ _
    have he := card_sdiff_add_card_inter (badRows N) (Exceptions.removed N)
    exact_mod_cast (he.symm.le.trans (Nat.add_le_add_left (card_le_card inter_subset_right) _))
  have hc := Clip90.chen_cut hn Y
  rw [P01.split b170,Nat.cast_add] at hc
  unfold score
  constructor
  · linarith only [h,aggregate (S:=retained N) (fun _ hp ↦ marked_zero hn hp),Clip90.split N Y,Exceptions.removed_card hn]
  · linarith only [hc,Clip90.split N Y]

theorem failure (hn : threshold ≤ N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    |score N - 2 * (B b170 N:ℝ)| ≤ (0.000006878516 + 2/10^107)*H N := by
  obtain ⟨h1,h2⟩ := band hn
  rw [abs_le]
  constructor <;> linarith only [h1,h2,hd,P13.hpos (above hn)]

open B90N20
def required (s : Data) (t : Detail) : Prop :=
  2*s.b - 2*s.h/10^107 ≤ 2*t.mass - t.first + t.excess - t.wing - 2*t.core

theorem projected (hn : threshold ≤ N) : required (actual N) (observed N) :=
  (band hn).1

theorem excludes_sample : ¬ required witness sample := by
  norm_num [required,witness,sample]

#print axioms marked_zero
#print axioms aggregate
#print axioms band
#print axioms failure
#print axioms projected
#print axioms excludes_sample
end Article169.Reverse92

