import Route52.J15a

/-! Exact b170 chart. Both ends of the product interval are strict.
The right endpoint is J15a.stop, not the bAll endpoint of R70A19. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384
open scoped Classical
namespace Article169.Side75A09
open Finset Real OffDiagonal
variable {N r q k z : ℕ}

def edge (k : ℕ) : ℝ := 349999 / 849999 * log ((k:ℝ)+1)

def band (N k : ℕ) := (U15.rows N).filter fun r : ℕ ↦ edge k < log r

def row (N k z r : ℕ) :=
  (Ioc (max r (k/r)) (J15a.stop N r z)).filter fun q ↦ q.Prime ∧ (N-r*q).Prime

def actual (N : ℕ) :=
  (primes N).filter fun p ↦ Sector.high (N-p) N ∧ Squarefree (N-p)

def core (N k z : ℕ) := (actual N).filter fun p ↦ k < N-p ∧ z < p

theorem row_eq (hr : r.Prime) (N k z : ℕ) :
    row N k z r = (Q16.Q N r).filter fun q ↦ k < r*q ∧ z < N-r*q := by
  rw [show ((Q16.Q N r).filter fun q ↦ k < r*q ∧ z < N-r*q) =
      (((Q16.Q N r).filter fun q ↦ z < N-r*q).filter fun q ↦ k < r*q) by
        rw [filter_filter]; simp only [and_comm]]
  rw [J15a.row_eq hr]
  ext q
  simp only [row, mem_filter, mem_Ioc, max_lt_iff, Nat.div_lt_iff_lt_mul hr.pos,
    Nat.mul_comm q r]
  tauto

theorem support (hr : r ∈ outer N) (hq : q ∈ Q16.Q N r) (hk : k < r*q) :
    r ∈ band N k := by
  obtain ⟨hm,_,_,_,hb⟩ := mem_filter.mp hq
  have pr := (mem_filter.mp (mem_filter.mp hr).1).2
  have pq := (mem_filter.mp hm).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hr,U15.r_sq_lt hq⟩,?_⟩
  have hle := log_le_log (show 0 < (k:ℝ)+1 by positivity)
    (show (k:ℝ)+1 ≤ (r:ℝ)*q by exact_mod_cast Nat.succ_le_of_lt hk)
  unfold edge
  linarith only [hle,Sector.angle pr pq hb]

/-- Transfer arbitrary signed prime weights to the shorter chart without multiplicity. -/
theorem weighted {A : Type*} [AddCommMonoid A] (N k z : ℕ) (w : ℕ → A) :
    (∑ p ∈ core N k z, w p) =
      ∑ r ∈ band N k, ∑ q ∈ row N k z r, w (N-r*q) := by
  rw [core,sum_filter,actual,← V15.sum_remainders]
  have hs : band N k ⊆ outer N := fun _ h ↦ (mem_filter.mp (mem_filter.mp h).1).1
  symm
  refine Eq.trans ?_ (sum_subset hs ?_)
  · refine sum_congr rfl fun r hr ↦ ?_
    rw [row_eq (U15.row_prime (mem_filter.mp hr).1),sum_filter]
    refine sum_congr rfl fun q hq ↦ ?_
    rw [Nat.sub_sub_self (mem_filter.mp hq).2.2.1.le]
  · intro r hr h
    refine sum_eq_zero fun q hq ↦ ?_
    rw [Nat.sub_sub_self (mem_filter.mp hq).2.2.1.le]
    exact ite_eq_right fun hh ↦ h (support hr hq hh.1)

theorem core_count (N k z : ℕ) :
    (core N k z).card = ∑ r ∈ band N k, (row N k z r).card := by
  simpa using weighted N k z (fun _ ↦ (1:ℕ))

/-- Two endpoint losses can be charged by their lengths globally. -/
theorem bridge (N k z : ℕ) :
    OffDiagonal.count N ≤ (∑ r ∈ band N k, (row N k z r).card) + k + z.primeCounting := by
  let s := (actual N).filter fun p ↦ N-p ≤ k
  have hs : s.card ≤ k := by
    have h : s.card ≤ (Icc 1 k).card := by
      apply card_le_card_of_injOn (fun p ↦ N-p)
      · intro p hp
        obtain ⟨hm,hl⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt
          (mem_range.mp (mem_filter.mp (mem_filter.mp hm).1).1),hl⟩
      · intro p hp q hq he
        have a := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
        have b := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        change N-p = N-q at he
        omega
    rw [Nat.card_Icc] at h
    omega
  have hu : actual N ⊆ core N k z ∪ s ∪ z.primesLE := by
    intro p hp
    by_cases hz : p ≤ z
    · exact mem_union_right _ (Nat.mem_primesLE.mpr
        ⟨hz,(mem_filter.mp (mem_filter.mp hp).1).2⟩)
    apply mem_union_left
    by_cases hk : N-p ≤ k
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hk⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hp,lt_of_not_ge hk,lt_of_not_ge hz⟩)
  rw [V15.count_eq,← core_count,← Nat.primesLE_card_eq_primeCounting]
  exact (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left hs _)) _))

def cutoff (N : ℕ) := ⌊Sector.tiny N⌋₊

/-- Strictly beyond the 1 - 10^-20 multiplier, even after taking the floor. -/
theorem improved_edge (hn : threshold ≤ N) :
    (1 - 1/10^40) * b170 / (1+b170) * log N < edge (cutoff N) := by
  have hl := K15.huge hn
  have hp : 0 < 1 + log N := by linarith only [hl]
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hs := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le] at hs
  have hb : √(1 + log N) < log N / 10^60 := by
    rw [sqrt_lt hp.le (by linarith only [hl])]
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ log N by positivity)]
  have hx := log_lt_log (div_pos hn0 (pow_pos hp 12)) (Nat.lt_floor_add_one (Sector.tiny N))
  rw [log_div hn0.ne' (pow_pos hp 12).ne',log_pow,Nat.cast_ofNat] at hx
  unfold edge cutoff b170
  linarith only [hl,hs,hb,hx]

/-- This lower endpoint beats the earlier 1 - 10^-20 angular factor strictly. -/
theorem window (hn : threshold ≤ N) (hr : r ∈ band N (cutoff N)) :
    0.99999999999999999999 * b170 / (1+b170) <
      (1 - 1/10^40) * b170 / (1+b170) ∧
    (1 - 1/10^40) * b170 / (1+b170) < log r / log N ∧ log r / log N < 1/2 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  obtain ⟨hm,h⟩ := mem_filter.mp hr
  have hs : (r:ℝ)^2 < N := by exact_mod_cast (mem_filter.mp hm).2
  have hr0 : (0:ℝ) < r := by exact_mod_cast (U15.row_prime hm).pos
  have hu := log_lt_log (pow_pos hr0 2) hs
  rw [log_pow,Nat.cast_ofNat] at hu
  exact ⟨by norm_num [b170], (lt_div_iff₀ hl).mpr ((improved_edge hn).trans h),
    (div_lt_iff₀ hl).mpr (by linarith only [hu])⟩

/-- On the product tail, the high-sector predicate is redundant. -/
theorem core_eq (hn : threshold ≤ N) (z : ℕ) :
    core N (cutoff N) z =
      (primes N).filter fun p ↦ wedge b170 (N-p) ∧ cutoff N < N-p ∧ z < p := by
  ext p
  simp only [core,actual,mem_filter]
  constructor
  · rintro ⟨⟨hp,⟨r,q,pr,pq,hle,he,hb,_⟩,hs⟩,hk,hz⟩
    rw [he] at hs
    have hne := (Nat.coprime_primes pr pq).mp (Nat.coprime_of_squarefree_mul hs)
    exact ⟨hp,⟨r,q,pr,pq,hle.lt_of_ne hne,he,hb⟩,hk,hz⟩
  · rintro ⟨hp,⟨r,q,pr,pq,hlt,he,hb⟩,hk,hz⟩
    rw [he] at hk
    have hle := log_le_log (show 0 < (cutoff N:ℝ)+1 by positivity)
      (show (cutoff N:ℝ)+1 ≤ (r:ℝ)*q by exact_mod_cast Nat.succ_le_of_lt hk)
    have hl := improved_edge hn
    unfold edge b170 at hl
    have hhigh : 0.41175 * log N < log r := by
      linarith only [Sector.at_tower hn,hl,hle,Sector.angle pr pq hb]
    refine ⟨⟨hp,⟨r,q,pr,pq,hlt.le,he,hb,hhigh⟩,?_⟩,he.symm ▸ hk,hz⟩
    rw [he]
    exact (Nat.squarefree_mul ((Nat.coprime_primes pr pq).mpr hlt.ne)).mpr
      ⟨pr.squarefree,pq.squarefree⟩

theorem wedge_chart {A : Type*} [AddCommMonoid A] (hn : threshold ≤ N) (z : ℕ)
    (w : ℕ → A) :
    (∑ p ∈ (primes N).filter (fun p ↦ wedge b170 (N-p) ∧ cutoff N < N-p ∧ z < p), w p) =
      ∑ r ∈ band N (cutoff N), ∑ q ∈ row N (cutoff N) z r, w (N-r*q) := by
  rw [← core_eq hn,weighted]

/-- Pay both discarded tails once. At z=0 the additional prime-count error vanishes. -/
theorem paid (hn : threshold ≤ N) (z : ℕ) :
    (OffDiagonal.count N:ℝ) ≤
      (∑ r ∈ band N (cutoff N), ((row N (cutoff N) z r).card:ℝ)) +
        H N / 10^150 + z.primeCounting := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (bridge N (cutoff N) z)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sum] at h
  have ht : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [Sector.at_tower hn]) _)
  exact h.trans (add_le_add (add_le_add le_rfl
    ((Nat.floor_le ht).trans (Sector.tiny_bound hn))) le_rfl)

/-- Same prime cutoff as R70A19.cut, keeping the result independent of its bAll imports. -/
def primeCut (N : ℕ) := ⌊exp (0.245 * log N)⌋₊

theorem cut_le (hn : threshold ≤ N) : primeCut N ≤ cutoff N := by
  have h := improved_edge hn
  unfold edge b170 at h
  have t : 0.245 * log N < log ((cutoff N:ℝ)+1) := by
    linarith only [h,Sector.at_tower hn]
  have hlt := (lt_log_iff_exp_lt (by positivity : 0 < (cutoff N:ℝ)+1)).mp t
  have hh : primeCut N < cutoff N + 1 := by
    apply (Nat.floor_lt (exp_pos _).le).mpr
    simpa using hlt
  omega

theorem chart_paid (hn : threshold ≤ N) :
    (OffDiagonal.count N:ℝ) ≤
      (∑ r ∈ band N (cutoff N), ((row N (cutoff N) (primeCut N) r).card:ℝ)) +
        2 * (H N / 10^150) := by
  have hc : (primeCut N).primesLE ⊆ Icc 1 (cutoff N) := by
    intro p hp
    obtain ⟨hle,pr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pr.one_le,hle.trans (cut_le hn)⟩
  have h := card_le_card hc
  rw [Nat.primesLE_card_eq_primeCounting,Nat.card_Icc] at h
  have ht : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [Sector.at_tower hn]) _)
  have hx : ((primeCut N).primeCounting:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr (show (primeCut N).primeCounting ≤ cutoff N by omega)).trans
      ((Nat.floor_le ht).trans (Sector.tiny_bound hn))
  linarith only [paid hn (primeCut N),hx]

/-- Uniform signed-weight discrepancy for the actual primes counted by OffDiagonal. -/
theorem weighted_error (hn : threshold ≤ N) (w : ℕ → ℝ)
    (hw : ∀ p ∈ actual N, |w p| ≤ 1) :
    |(∑ p ∈ actual N, w p) -
       ∑ r ∈ band N (cutoff N), ∑ q ∈ row N (cutoff N) (primeCut N) r, w (N-r*q)| ≤
      2 * (H N / 10^150) := by
  have hs : core N (cutoff N) (primeCut N) ⊆ actual N := filter_subset _ _
  rw [← weighted,← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun p hp ↦ hw p (mem_sdiff.mp hp).1)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs),core_count,Nat.cast_sum]
  have he : (actual N).card = OffDiagonal.count N := (V15.count_eq N).symm
  rw [he]
  linarith only [chart_paid hn]

#print axioms weighted
#print axioms bridge
#print axioms window
#print axioms wedge_chart
#print axioms chart_paid
#print axioms weighted_error
end Article169.Side75A09
