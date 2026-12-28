import Overlap93
import A93N18

/-! Disjoint direct rows in the shell and the signed ledger. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A94N18
open Finset Real
open A93N18 (direct)
open A93N11 (outer mid shell excess)
open A88N05 (survivors region)
open A90N18 (marksAt Y)
open A93N10 (fitsRows)
open B90N07 (cleanTwo)
open B90N16 (spare)
open B90N05 (paid)
open C86N05 (rem)
variable {N p r q : ℕ}

/-- Clean two-factor rows charged by the moving cutoff. -/
def marked (N : ℕ) := (cleanTwo N).filter fun p => 0 < marksAt N p Y

theorem marked_sub (hn : threshold ≤ N) : marked N ⊆ fitsRows N := by
  intro p hp
  obtain ⟨hc,hm⟩ := mem_filter.mp hp
  have h := A92N11.mark_le hn hc
  refine mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp (mem_filter.mp hc).1).2).1,?_⟩
  by_contra hf
  rw [ite_eq_right hf,A92N11.mark] at h
  exact (Nat.cast_pos.mpr (show 0 < min (marksAt N p Y) 2 by omega)).not_ge h

theorem marked_eq (hn : threshold ≤ N) : ((marked N).card:ℝ) = paid N Y := by
  rw [A92N11.paid_eq,marked,← sum_boole]
  refine sum_congr rfl fun p hp => ?_
  have h := A92N11.mark_le hn hp
  have hu : A92N11.mark N p ≤ 1 := h.trans (by split <;> norm_num)
  unfold A92N11.mark at hu ⊢
  by_cases hm : 0 < marksAt N p Y
  · rw [ite_eq_left hm]
    exact le_antisymm (Nat.one_le_cast.mpr (by omega)) hu
  rw [ite_eq_right hm,show min (marksAt N p Y) 2 = 0 by omega,Nat.cast_zero]

theorem separate (N : ℕ) : Disjoint (direct N) (marked N) :=
  disjoint_left.mpr fun _ hd hm =>
    (mem_sdiff.mp (mem_filter.mp hd).1).2 (mem_filter.mp (mem_filter.mp hm).1).1

theorem direct_sub (N : ℕ) : direct N ⊆ fitsRows N := by
  intro p hp
  obtain ⟨hs,hf⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hs).1).1,hf⟩

theorem sparse (hn : threshold ≤ N) :
    ((direct N).card:ℝ) + paid N Y ≤ (D b170 N:ℝ) := by
  rw [← marked_eq hn,← Nat.cast_add,← card_union_of_disjoint (separate N)]
  exact Nat.cast_le.mpr (card_le_card (union_subset (direct_sub N) (marked_sub hn)))

/-- The full large-factor box, without the residual sieve. -/
def outerPairs (N : ℕ) := survivors (outer N) (outer N) N
def outerRows (N : ℕ) := (outerPairs N).image (rem N)
def midPairs (N : ℕ) := survivors (mid N) (mid N) N
def shellPairs (N : ℕ) := outerPairs N \ midPairs N
def otherPairs (N : ℕ) := midPairs N \ A93N10.live N
def allTwo (N : ℕ) := (primes N).filter fun p => Two (N-p)
def outside (N : ℕ) := allTwo N \ outerRows N

theorem facts (h : (r,q) ∈ outerPairs N) :
    r ∈ outer N ∧ q ∈ outer N ∧ r*q ≤ N ∧ (N-r*q).Prime := by
  obtain ⟨hx,hp⟩ := mem_filter.mp h
  obtain ⟨hx,hN⟩ := mem_filter.mp hx
  exact ⟨(mem_product.mp hx).1,(mem_product.mp hx).2,hN,hp⟩

theorem outer_sub (N : ℕ) : outerRows N ⊆ allTwo N := by
  intro p hp
  obtain ⟨⟨r,q⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,hq,hu,hp⟩ := facts hx
  have pr := (mem_filter.mp hr).2.1
  have pq := (mem_filter.mp hq).2.1
  have hpos := Nat.mul_pos pr.pos pq.pos
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (show N-r*q < N by omega),hp⟩,Or.inr ?_⟩
  change ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ N-(N-r*q) = a*b
  rw [Nat.sub_sub_self hu]
  rcases le_total r q with h|h
  · exact ⟨r,q,pr,pq,h,rfl⟩
  exact ⟨q,r,pq,pr,h,Nat.mul_comm r q⟩

theorem outer_card (N : ℕ) :
    (outerPairs N).card + 2 * (outside N).card ≤ 2 * D12 N := by
  let f (x : ℕ × ℕ) := (rem N x, decide (x.1 < x.2))
  have h : (outerPairs N).card ≤ (outerRows N ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => mem_product.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,mem_univ _⟩
    rintro ⟨r,q⟩ hx ⟨s,t⟩ hy hf
    obtain ⟨hr,hq,hu,_⟩ := facts hx
    obtain ⟨hs,ht,hv,_⟩ := facts hy
    have he : N-r*q = N-s*t := congrArg Prod.fst hf
    have hd : decide (r < q) = decide (s < t) := congrArg Prod.snd hf
    have hord : r < q ↔ s < t := by simpa using congrArg (fun b : Bool => b = true) hd
    have hor := A92N01.same_product (mem_filter.mp hr).2.1 (mem_filter.mp hq).2.1
      (mem_filter.mp hs).2.1 (mem_filter.mp ht).2.1 (by omega : r*q = s*t)
    exact Prod.ext (show r = s by omega) (show q = t by omega)
  rw [card_product,show (univ : Finset Bool).card = 2 by decide] at h
  have e : (outside N).card + (outerRows N).card = D12 N :=
    card_sdiff_add_card_eq_card (outer_sub N)
  omega

theorem large (hn : threshold ≤ N) (hp : p ∈ outerRows N) :
    Tables.rough N (N-p) ∧ marksAt N p Y = 0 ∧ ¬ (N-p).Prime ∧
      ∀ s ∈ (N-p).primeFactors, 0.41175 * log N < log s := by
  obtain ⟨⟨r,q⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,hq,hu,_⟩ := facts hx
  have pr := (mem_filter.mp hr).2.1
  have pq := (mem_filter.mp hq).2.1
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have e : N-rem N (r,q) = r*q := Nat.sub_sub_self hu
  have h (s : ℕ) (hs : s ∈ (N-rem N (r,q)).primeFactors) : 0.41175 * log N < log s := by
    rw [e,Nat.primeFactors_mul pr.ne_zero pq.ne_zero,pr.primeFactors,pq.primeFactors] at hs
    have h' : (N:ℝ) ^ (0.41175:ℝ) < s := by
      rcases mem_union.mp hs with h|h
      · rw [mem_singleton.mp h]; exact (mem_filter.mp hr).2.2
      rw [mem_singleton.mp h]; exact (mem_filter.mp hq).2.2
    simpa only [log_rpow hn'] using log_lt_log (rpow_pos_of_pos hn' _) h'
  refine ⟨⟨?_,?_⟩,?_,?_,h⟩
  · rw [e]
    exact one_lt_mul_of_lt_of_le pr.one_lt pq.one_lt.le
  · intro s hs
    exact (le_div_iff₀ hl).mpr (by linarith only [h s hs,hl])
  · rw [marksAt,card_eq_zero,filter_eq_empty_iff]
    intro s hs
    unfold V04.size Y
    exact not_lt.mpr ((le_div_iff₀ hl).mpr (by linarith only [h s hs,hl]))
  · rw [e]
    intro hk
    have eq := (Nat.prime_dvd_prime_iff_eq pr hk).mp (dvd_mul_right r q)
    exact pq.ne_one (Nat.mul_left_cancel pr.pos (by rw [← eq,Nat.mul_one]))

theorem spare_large (hn : threshold ≤ N) :
    spare N ∩ outerRows N ⊆ Exceptions.removed N := by
  intro p h
  obtain ⟨hs,ho⟩ := mem_inter.mp h
  obtain ⟨ht,hc⟩ := mem_sdiff.mp hs
  have hp := (mem_filter.mp ht).1
  have hlt := mem_range.mp (mem_filter.mp hp).1
  by_contra he
  have hd : ¬p ∣ N := fun h => he (mem_union_right _
    (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,h,by omega⟩))
  have hr := (large hn ho).1
  exact hc (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hr.1,hd⟩,hr⟩,
    mem_sdiff.mpr ⟨hp,he⟩⟩)

theorem marked_out (hn : threshold ≤ N) : marked N ⊆ outside N := by
  intro p h
  obtain ⟨hc,hm⟩ := mem_filter.mp h
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp
    (mem_filter.mp hc).1).2).1,(mem_filter.mp hc).2⟩,
      fun ho => hm.ne' (large hn ho).2.1⟩


/-- Unmarked clean direct candidates outside the outer box, including all
clean prime complements. No additional primality conjecture enters the count. -/
def free (N : ℕ) := (cleanTwo N \ outerRows N) \ marked N

theorem free_sub (hn : threshold ≤ N) : free N ⊆ fitsRows N := by
  intro p hp
  obtain ⟨hc,ho⟩ := mem_sdiff.mp (mem_sdiff.mp hp).1
  obtain ⟨hc,ht⟩ := mem_filter.mp hc
  have hpr := (mem_sdiff.mp (mem_inter.mp hc).2).1
  have hlt := mem_range.mp (mem_filter.mp hpr).1
  refine mem_filter.mpr ⟨hpr,?_⟩
  by_contra hf
  obtain ⟨r,q,hr,hq,h,e,hbad,hl⟩ := BG05.obstruction hn hc ht hf
  have htiny := (Exceptions.conditions (mem_inter.mp hc).2
    (mem_filter.mp (mem_inter.mp hc).1).2).2.2.2.1
  have hrmem : r ∈ (N-p).primeFactors := by
    rw [e,Nat.primeFactors_mul hr.ne_zero hq.ne_zero,hr.primeFactors]
    exact mem_union_left _ (mem_singleton_self _)
  have hbig := A93N18.large_factor hn ⟨r,q,hr,hq,h,e,hbad⟩ htiny hrmem
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (zero_lt_one.trans (above hn))
  have hb : (N:ℝ) ^ (0.41175:ℝ) < r := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr hr.pos),log_rpow hN]
    linarith only [hbig,Grid80.tall hn]
  have hu : r*q ≤ N := e.symm.trans_le (Nat.sub_le _ _)
  have hqn := (Nat.le_mul_of_pos_left q hr.pos).trans hu
  have hr' : r ∈ outer N :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.trans hqn)),hr,hb⟩
  have hq' : q ∈ outer N := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,
    hb.trans_le (Nat.cast_le.mpr h)⟩
  have he : N-r*q = p := by rw [← e,Nat.sub_sub_self hlt.le]
  apply ho
  exact mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr',hq'⟩,hu⟩,
    (show (N-r*q).Prime by rw [he]; exact (mem_filter.mp hpr).2)⟩,he⟩

theorem outside_split (hn : threshold ≤ N) :
    (outside N).card + (spare N ∩ outerRows N).card =
      (spare N).card + (marked N).card + (free N).card := by
  have e : outside N = (spare N \ outerRows N) ∪ (cleanTwo N \ outerRows N) := by
    ext p
    have hpr : p ∈ Base57.clean N → p ∈ primes N :=
      fun h => (mem_sdiff.mp (mem_inter.mp h).2).1
    simp only [outside,allTwo,spare,cleanTwo,mem_union,mem_sdiff,mem_filter]
    tauto
  have hd : Disjoint (spare N \ outerRows N) (cleanTwo N \ outerRows N) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (mem_sdiff.mp h).1).2
      (mem_filter.mp (mem_sdiff.mp k).1).1
  have hm : marked N ⊆ cleanTwo N \ outerRows N :=
    fun _ hp => mem_sdiff.mpr ⟨(mem_filter.mp hp).1,(mem_sdiff.mp (marked_out hn hp)).2⟩
  rw [e,card_union_of_disjoint hd,free]
  have := card_sdiff_add_card_eq_card hm
  have := card_sdiff_add_card_inter (spare N) (outerRows N)
  omega

/-- The inner live pairs, the unused part of the middle box, the shell
and the outside rows occupy disjoint slots. -/
theorem slots (hn : threshold ≤ N) :
    2 * ((outside N).card:ℝ) + (otherPairs N).card + (shellPairs N).card +
      2 * (A93N10.hits N).card ≤ 2 * (D b170 N:ℝ) + 2 * A93N10.defect N := by
  have sub : midPairs N ⊆ outerPairs N :=
    filter_subset_filter _ (filter_subset_filter _ (product_subset_product
      (A93N11.nested hn) (A93N11.nested hn)))
  have h : (shellPairs N).card + (otherPairs N).card + (A93N10.live N).card +
      2 * (outside N).card ≤ 2 * D12 N := by
    have hs : (shellPairs N).card + (midPairs N).card = (outerPairs N).card :=
      card_sdiff_add_card_eq_card sub
    have hm : (otherPairs N).card + (A93N10.live N).card = (midPairs N).card :=
      card_sdiff_add_card_eq_card (Shell93.inner_live hn)
    have := outer_card N
    omega
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  linarith only [h',A93N10.mass_card N,A93N10.gap_identity hn]

def bonus (N : ℕ) := ((spare N).card:ℝ) + paid N Y + (free N).card +
  ((otherPairs N).card:ℝ)/2

theorem slots_full (hn : threshold ≤ N) :
    2 * bonus N + (shellPairs N).card + 2 * (A93N10.hits N).card ≤
      2 * (D b170 N:ℝ) + 3 * H N / 10^107 := by
  have h := congrArg (Nat.cast (R:=ℝ)) (outside_split hn)
  push_cast at h
  have he := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (spare_large hn))).trans
    (Exceptions.removed_card hn)
  unfold bonus
  linarith only [slots hn,h,marked_eq hn,he,(A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem shell_cover (hn : threshold ≤ N) :
    ((A93N11.hits N (shell N)).card:ℝ) ≤ (excess N).card + ((shellPairs N).card:ℝ) +
      H N / 10^99 := by
  let P := shellPairs N
  have hs : A93N11.hits N (shell N) ⊆ (excess N ∪ P) ∪ Product85.tiny N 1 := by
    intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    obtain ⟨ho,hi⟩ := mem_sdiff.mp hx
    have hb := ho
    rw [A93N11.base_eq hn] at hb
    by_cases ht : N-x.1*x.2 ≤ 1
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,ht⟩)
    apply mem_union_left
    by_cases hp : (N-x.1*x.2).Prime
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ho,hp⟩,
        fun h ↦ hi (mem_filter.mp h).1⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨hb,fun h ↦ hp (mem_filter.mp h).2⟩,lt_of_not_ge ht,hf⟩,fun h ↦ hi (mem_inter.mp h).2⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (Product85.tiny_le N 1))))
  push_cast at hc
  unfold P at hc
  linarith only [hc,A92N20.four_small hn,P13.hpos (above hn)]

theorem interval (hn : threshold ≤ N) (he : Even N) :
    0.00064165964140726897193049 * H N + 2 * (A93N10.hits N).card + 2 * bonus N <
      ((excess N).card:ℝ) + 2 * (D b170 N:ℝ) := by
  linarith only [(Shell93.hit_bounds hn he).1,shell_cover hn,slots_full hn,P13.hpos (above hn)]

open Sift Tables
open private Article169.Ledger77.apart from Ledger77
open private Article169.Clip76.paid from Union76
open private Article169.A76N18.fits from A76N18
/-- Reimburse every unused part of the weight 18 on the clean short
complements. This includes the first three bands of Ledger77. -/
def debit (N : ℕ) := ∑ p ∈ cleanTwo N, (18 - V17.positive N (N-p))
def extra (N : ℕ) := debit N - Ledger77.refund N

theorem fits_two {m : ℕ} (h : Fits b170 m) : Two m := by
  rcases h with h|⟨r,q,hr,hq,hle,h,_⟩
  · exact Or.inl h
  exact Or.inr ⟨r,q,hr,hq,hle,h⟩

theorem back_exact (hn : threshold ≤ N) :
    (∑ p ∈ cleanTwo N, A92N11.back N p) = Ledger77.refund N := by
  have ha : Band59.short N ⊆ cleanTwo N := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,
      fits_two (mem_filter.mp (Article169.Clip76.paid hn h)).2⟩
  have hb : A76N18.short N ⊆ cleanTwo N := fun _ h =>
    mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).2,
      fits_two (mem_filter.mp (Article169.A76N18.fits hn h (b:=b170)
        (by norm_num [A76N18.index,b170]))).2⟩
  have hc : Ledger77.lowerSide N ⊆ cleanTwo N := (filter_subset _ _).trans hb
  simp only [A92N11.back,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr ha,inter_eq_right.mpr hb,inter_eq_right.mpr hc,
    sum_const,nsmul_eq_mul,Ledger77.refund]
  ring

theorem back_le (hn : threshold ≤ N) (h : p ∈ cleanTwo N) :
    A92N11.back N p ≤ 18 - V17.positive N (N-p) := by
  by_cases ha : p ∈ Band59.short N
  · have hb := disjoint_left.mp (Article169.Ledger77.apart N) ha
    have hl : p ∉ Ledger77.lowerSide N := fun hh => hb (mem_filter.mp hh).1
    rw [A92N11.back,ite_eq_left ha,ite_eq_right hb,ite_eq_right hl,Exchange77.anchor hn ha]
    norm_num
  by_cases hb : p ∈ A76N18.short N
  · rw [A92N11.back,ite_eq_right ha,ite_eq_left hb,Exchange77.side hn hb]
    simp only [Ledger77.lowerSide,mem_filter,hb,true_and]
    split <;> norm_num
  have hl : p ∉ Ledger77.lowerSide N := fun hh => hb (mem_filter.mp hh).1
  rw [A92N11.back,ite_eq_right ha,ite_eq_right hb,ite_eq_right hl,zero_add,zero_add]
  exact sub_nonneg.mpr (max_le (Tables.cap _ _ (mem_filter.mp h).2) (by norm_num))

theorem extra_bounds (hn : threshold ≤ N) :
    0 ≤ extra N ∧ extra N ≤ 12.1698113 * B90N05.paid N Y := by
  rw [extra,debit,← back_exact hn,← sum_sub_distrib,A92N11.paid_eq,mul_sum]
  constructor
  · exact sum_nonneg fun _ h => sub_nonneg.mpr (back_le hn h)
  apply sum_le_sum
  intro p h
  unfold V17.positive
  linarith only [A92N11.ticket hn h]

/-- All the low bands omitted by the three short-band refunds. -/
def middle (N : ℕ) := (cleanTwo N).filter fun p =>
  ∃ i : ℕ, 3 ≤ i ∧ i < 16 ∧ V20.low N (N-p) = [i]

theorem middle_pay (hn : threshold ≤ N) (h : p ∈ middle N) :
    3.1698113 ≤ 18 - V17.positive N (N-p) - A92N11.back N p := by
  obtain ⟨hc,i,hi,hj,he⟩ := mem_filter.mp h
  have hd : 3.1698113 ≤ V20.debit i ∧ V20.debit i ≤ 12.1698113 := by
    interval_cases i <;> norm_num [V20.debit,V20.debits,List.getD]
  have hw : V17.positive N (N-p) = 18 - V20.debit i := by
    rw [V17.positive,F06.W_single (mem_filter.mp (mem_inter.mp (mem_filter.mp hc).1).1).2 he,
      max_eq_left (by linarith only [hd.2])]
  have ha : p ∉ Band59.short N := by
    intro h
    linarith only [Exchange77.anchor hn h,hw,hd.2]
  have hb : p ∉ A76N18.short N := by
    intro h
    have hh := Exchange77.side hn h
    split at hh <;> linarith only [hh,hw,hd.2]
  have hl : p ∉ Ledger77.lowerSide N := fun hh => hb (mem_filter.mp hh).1
  rw [hw,A92N11.back,ite_eq_right ha,ite_eq_right hb,ite_eq_right hl]
  linarith only [hd.1]

theorem middle_credit (hn : threshold ≤ N) :
    3.1698113 * (middle N).card ≤ extra N := by
  rw [extra,debit,← back_exact hn,← sum_sub_distrib,mul_comm,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun _ h => middle_pay hn h)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ h _ => sub_nonneg.mpr (back_le hn h))

theorem middle_sub (hn : threshold ≤ N) : middle N ⊆ marked N := by
  intro p h
  have hc := (mem_filter.mp h).1
  refine mem_filter.mpr ⟨hc,?_⟩
  by_contra! hz
  have ht := A92N11.ticket hn hc
  rw [A92N11.mark,show min (marksAt N p Y) 2 = 0 by omega,Nat.cast_zero] at ht
  have hm := middle_pay hn h
  unfold V17.positive at hm
  linarith only [ht,hm]

/-- The exceptional rows are the only possible positive contribution to
the clipped sum outside the clean two-factor rows and the live rows. -/
theorem discarded (hn : threshold ≤ N) :
    (∑ p ∈ (pool N \ Article169.Angle.live N) \ cleanTwo N, V17.positive N (N-p)) ≤
      2 * (H N / 10^143) := by
  let E := V20.survivors N \ Base57.clean N
  let S := (pool N \ Article169.Angle.live N) \ cleanTwo N
  have hi : (∑ p ∈ S, V17.positive N (N-p)) ≤ ∑ p ∈ S, if p ∈ E then (10:ℝ)^7 else 0 := by
    apply sum_le_sum
    intro p h
    obtain ⟨hh,ht⟩ := mem_sdiff.mp h
    obtain ⟨hp,hl⟩ := mem_sdiff.mp hh
    by_cases hr : Tables.rough N (N-p)
    · have hne : p ∉ Base57.clean N := by
        intro hc
        exact hl (mem_filter.mpr ⟨(mem_inter.mp hc).2,hr,fun h => ht (mem_filter.mpr ⟨hc,h⟩)⟩)
      have he : p ∈ E := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,hr⟩,hne⟩
      rw [ite_eq_left he]
      exact max_le (le_trans (le_abs_self _) (Joint.abs_weight (tower_facts.2.1.trans hn)
        (mem_filter.mp hp).1)) (by norm_num)
    simp only [V17.positive,W,ite_eq_right hr,max_self]
    split <;> norm_num
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul] at hi
  have hc : ((S ∩ E).card:ℝ) ≤ 2 * (H N / 10^150) :=
    (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (BN09.exceptional_card hn)
  change (∑ p ∈ S, V17.positive N (N-p)) ≤ _
  linarith only [hi,hc]

theorem clean_ledger (hn : threshold ≤ N) :
    Budget64.S N + A76N20.negative N + debit N - Sharp54.bill N +
      18 * (OffDiagonal.count N:ℝ) ≤ 18 * ((cleanTwo N).card:ℝ) + 2 * (H N / 10^143) := by
  have hs : cleanTwo N ⊆ pool N \ Article169.Angle.live N := by
    intro p hp
    obtain ⟨hc,ht⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_inter.mp hc).1).1,fun h => (mem_filter.mp h).2.2 ht⟩
  have he := sum_sdiff (f:=fun p => V17.positive N (N-p)) hs
  have h := A92N11.outside N
  unfold A85N05.other at h
  have hc := A76N20.signed_bill hn
  have hd := discarded hn
  unfold debit
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold V17.positive at he hd ⊢
  linarith only [h,hc,hd,he]

/-- Every discarded bad row was already in spare. -/
theorem leftover_sub (hn : threshold ≤ N) : A90N13.leftover N ⊆ A93N18.overlap N := by
  intro p h
  have hb := (mem_sdiff.mp h).1
  refine mem_inter.mpr ⟨?_,hb⟩
  rcases mem_union.mp (A92N20.leftover_sub hn h) with ht|hd
  · obtain ⟨_,r,q,hr,hq,ho,e,_⟩ := mem_filter.mp hb
    exact B90N16.tiny_sub N (mem_filter.mpr ⟨ht,Or.inr ⟨r,q,hr,hq,ho,e⟩⟩)
  exact B90N16.diagonal_sub N hd

theorem clean_exact (N : ℕ) :
    ((cleanTwo N).card:ℝ) + (spare N).card = (D b170 N:ℝ) + (B b170 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [P01.split b170,Nat.cast_add,Nat.cast_add] at h
  rw [add_comm]
  exact h

def refund (N : ℕ) := A76N20.negative N + debit N

theorem upgrade (hn : threshold ≤ N) :
    A76N20.negative N + Ledger77.refund N + 3.1698113 * (middle N).card ≤ refund N := by
  unfold refund
  have h := middle_credit hn
  unfold extra at h
  linarith only [h]

theorem refund_nn (N : ℕ) : 0 ≤ refund N :=
  add_nonneg (A76N20.negative_nonneg N) (sum_nonneg fun _ h =>
    sub_nonneg.mpr (max_le (Tables.cap _ _ (mem_filter.mp h).2) (by norm_num)))

theorem ledger (hn : threshold ≤ N) :
    Budget64.S N + refund N + 18 * (direct N).card - Sharp54.bill N ≤
      18 * (D b170 N:ℝ) + 2 * H N / 10^143 := by
  have hb := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  have hs := congrArg (Nat.cast (R:=ℝ)) (A93N18.split N)
  rw [Nat.cast_add] at hb hs
  unfold refund
  linarith only [clean_exact N,clean_ledger hn,hb,hs,
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (leftover_sub hn))]

theorem ledger_full (hn : threshold ≤ N) :
    Budget64.S N + refund N + 18 * (spare N).card - Sharp54.bill N ≤
      18 * (D b170 N:ℝ) + 2.0000001 * H N / 10^143 := by
  linarith only [ledger hn,(A93N18.spare_credit hn).1,P13.hpos (above hn)]

/-- The threshold margin, keeping the original logarithm. -/
theorem numerical :
    18 * ((3439258:ℝ)/10^12) + 1.34378065035649478998e-11 <
      R - P - A - 18/25000 - 18 * Budget64.price := by
  have h : log (500000/349999) ≤ 0.356677801085671162197797932664172 :=
    (log_le_log (by norm_num) (by norm_num [A90N09.edge] :
      (500000:ℝ)/349999 ≤ (1-A90N09.edge)/A90N09.edge)).trans A93N08.edge_log
  have hs : Pricing.saving = 873719630599 := by decide +kernel
  have hx : Pricing.adjusted ≤ 6.633776680678949067894906789490679 := by
    rw [Pricing.adjusted,Pricing.revised,hs]
    norm_num
  have hc : Budget64.price ≤
      6.633776680678949067894906789490679 * 0.356677801085671162197797932664172 :=
    mul_le_mul hx h (log_nonneg (by norm_num)) (by norm_num)
  unfold R P A
  linarith only [hc]

def gain (N : ℕ) := refund N + 18 * (spare N).card + 1.34378065035649478998e-11 * H N

theorem gain_pos (hn : threshold ≤ N) : 0 < gain N :=
  add_pos_of_nonneg_of_pos (add_nonneg (refund_nn N) (by positivity))
    (mul_pos (by norm_num) (P13.hpos (above hn)))

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Rows93.cap N + gain N - Top.total N) / 18 <
      (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hu : (OffDiagonal.count N:ℝ) = (Budget64.price + Budget64.edgeFee N) * H N := by
    rw [Budget64.edgeFee,add_sub_cancel,div_mul_cancel₀ _ hp.ne']
  have heq : Budget64.edgeFee N * H N = Pooled92.estimate N * H N +
      A93N10.defect N - (A93N10.hits N).card := by
    rw [A93N10.edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  have hl := ledger_full hn
  unfold Sharp54.bill at hl
  unfold gain Rows93.cap Pooled92.cap Pooled92.room
  linarith only [hl,Rows93.lower hn he,hu,heq,mul_lt_mul_of_pos_right numerical hp,hp]

theorem ranked (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Rows93.limit N + gain N - Rows93.ranks N) / 18 <
      (D b170 N:ℝ) := by
  unfold Rows93.limit Rows93.ranks
  linarith only [margin hn he,A93N02.total_upper hn he]

theorem bad_refund (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + (A93N10.hits N).card + A90N09.refund N A90N09.edge / 2 <
      2.853422408685369297696520357660796 * H N := by
  have h : B90N09.mass N = B90N03.negative N + B90N03.falsePlus N + B90N09.primeMass N :=
    B90N03.rough_eq N
  have ht := A93N08.mass_bound hn he
  unfold B90N03.unused at ht
  linarith only [h,ht,A93N10.bad_exact hn,(A93N10.defect_bounds hn).2,P13.hpos (above hn)]

/-- With zero moving-cut marks, the low list is empty. Such a clean row
takes the full eighteen units, including every unmarked large-factor row. -/
theorem unmarked (h : p ∈ cleanTwo N) (hz : p ∉ marked N) :
    V17.positive N (N-p) = 18 := by
  have he : V20.low N (N-p) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    have hi' : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
    have hmem := (List.mem_filter.mp hi).1
    rw [Tables.marks,List.mem_insertionSort] at hmem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hmem
    have hq' := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hq)
    have hq'' : V04.size N q < 0.2945 := lt_of_not_ge fun h' =>
      hi'.not_ge (eq ▸ V20.level_ge h')
    exact hz (mem_filter.mpr ⟨h,card_pos.mpr
      ⟨q,mem_filter.mpr ⟨hq',hq''.trans (by norm_num [Y])⟩⟩⟩)
  rw [V17.positive,F06.W_nil (mem_filter.mp (mem_inter.mp (mem_filter.mp h).1).1).2 he]
  norm_num

theorem sparse_debit (N : ℕ) :
    debit N = ∑ p ∈ marked N, (18 - V17.positive N (N-p)) := by
  symm
  exact sum_subset (filter_subset _ _) fun _ hp hz => sub_eq_zero.mpr (unmarked hp hz).symm

theorem debit_le (hn : threshold ≤ N) :
    debit N ≤ 14.8301887 * B90N05.paid N Y := by
  rw [sparse_debit,← marked_eq hn,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hc,ht⟩ := mem_filter.mp (mem_filter.mp h).1
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  have hr := (mem_filter.mp hv).2
  have hl : (V20.low N (N-p)).length ≤ 1 := by
    by_contra! h
    have hcut := F05.two_lt_cut hn ht h
    rw [Cut.z,Nat.lt_ceil] at hcut
    exact (Exceptions.conditions he hr).2.2.2.1.not_ge (hcut.trans (F05.pow_lt_tiny hn)).le
  match h' : V20.low N (N-p) with
  | [] =>
    rw [V17.positive,F06.W_nil hr h']
    norm_num
  | [i] =>
    have hi : i ∈ V20.low N (N-p) := by rw [h']; simp
    have hi' : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
    have hd : V20.debit i ≤ 14.8301887 := by
      interval_cases i <;> norm_num [V20.debit,V20.debits,List.getD]
    rw [V17.positive,F06.W_single hr h']
    linarith only [hd,le_max_left (18 - V20.debit i) 0]
  | _ :: _ :: _ => simp [h'] at hl

theorem disjoint_credit (hn : threshold ≤ N) :
    ((direct N).card:ℝ) + B90N05.paid N Y + (free N).card ≤ (D b170 N:ℝ) := by
  have hd : Disjoint (direct N ∪ marked N) (free N) := by
    refine disjoint_left.mpr fun p hp hf => ?_
    rcases mem_union.mp hp with h|h
    · exact (mem_sdiff.mp (mem_filter.mp h).1).2
        (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hf).1).1).1
    exact (mem_sdiff.mp hf).2 h
  have hsub := union_subset (union_subset (direct_sub N) (marked_sub hn)) (free_sub hn)
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd,card_union_of_disjoint (separate N)] at h
  rw [← marked_eq hn]
  change _ ≤ ((fitsRows N).card:ℝ)
  exact_mod_cast h

theorem strict_credit (hn : threshold ≤ N) :
    18 * ((direct N).card:ℝ) + debit N + 3.1698113 * B90N05.paid N Y +
      18 * (free N).card ≤ 18 * (D b170 N:ℝ) := by
  linarith only [disjoint_credit hn,debit_le hn]

theorem pressure (hn : threshold ≤ N) (he : Even N) :
    A93N19.premium N + A93N19.surplus N + 2 * (A93N10.hits N).card <
      0.900601601434743593393040715321592 * H N := by
  linarith only [bad_refund hn he,A93N19.sharp hn he]

/-- The new part of the refund is supported exactly on singleton
low labels 3 through 15. All other rows have zero remaining debit. -/
theorem extra_support (hn : threshold ≤ N) (hp : p ∈ cleanTwo N) (ho : p ∉ middle N) :
    18 - V17.positive N (N-p) - A92N11.back N p = 0 := by
  obtain ⟨hc,ht⟩ := mem_filter.mp hp
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  have hr := (mem_filter.mp hv).2
  have hl : (V20.low N (N-p)).length ≤ 1 := by
    by_contra! h
    have hcut := F05.two_lt_cut hn ht h
    rw [Cut.z,Nat.lt_ceil] at hcut
    exact (Exceptions.conditions he hr).2.2.2.1.not_ge (hcut.trans (F05.pow_lt_tiny hn)).le
  have hs := B90N07.short _ ht
  have hh := back_le hn (mem_filter.mpr ⟨hc,ht⟩)
  match h : V20.low N (N-p) with
  | [] =>
    have h0 : V17.positive N (N-p) = 18 := by rw [V17.positive,F06.W_nil hr h]; norm_num
    have ha : 0 ≤ A92N11.back N p := by unfold A92N11.back; split_ifs <;> norm_num
    linarith only [h0,ha,hh]
  | [i] =>
    have hi : i ∈ V20.low N (N-p) := by rw [h]; simp
    have hi' : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
    have hi3 : i < 3 := lt_of_not_ge fun hg =>
      ho (mem_filter.mpr ⟨mem_filter.mpr ⟨hc,ht⟩,i,hg,hi',h⟩)
    have hz := BN01.card hn hv
    rw [h] at hz
    by_cases h0 : i = 0
    · subst i
      have hu : p ∈ Band59.short N := mem_filter.mpr
        ⟨mem_filter.mpr ⟨hc,by simpa using hz⟩,by omega⟩
      have hb := disjoint_left.mp (Article169.Ledger77.apart N) hu
      have hn' : p ∉ Ledger77.lowerSide N := fun hh => hb (mem_filter.mp hh).1
      rw [Exchange77.anchor hn hu,A92N11.back,ite_eq_left hu,ite_eq_right hb,ite_eq_right hn']
      norm_num
    have hza : Base60.a N p = 0 := by
      rw [Base60.a,hz]
      simp [h0]
    have hzb : Base60.b N p = 1 := by
      rw [Base60.b,hza,Base60.h,h]
      simp [Duo55.hits,hi3]
    have hu : p ∈ A76N18.short N := mem_filter.mpr ⟨mem_inter.mpr
      ⟨mem_filter.mpr ⟨hv,hza,by omega,by omega⟩,hc⟩,by omega⟩
    have ha := disjoint_left.mp (Article169.Ledger77.apart N).symm hu
    rw [Exchange77.side hn hu,A92N11.back,ite_eq_right ha,ite_eq_left hu]
    simp only [Ledger77.lowerSide,mem_filter,hu,true_and]
    split <;> norm_num
  | _ :: _ :: _ => simp [h] at hl

theorem extra_exact (hn : threshold ≤ N) :
    extra N = ∑ p ∈ middle N, (18 - V17.positive N (N-p) - A92N11.back N p) := by
  rw [extra,debit,← back_exact hn,← sum_sub_distrib]
  exact (sum_subset (filter_subset _ _) (fun _ hp ho => extra_support hn hp ho)).symm

theorem middle_range (hn : threshold ≤ N) :
    3.1698113 * (middle N).card ≤ extra N ∧ extra N ≤ 12.1698113 * (middle N).card := by
  refine ⟨middle_credit hn,?_⟩
  rw [extra_exact hn,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p h => ?_
  have hc := (mem_filter.mp h).1
  have hg := A92N11.mark_le hn hc
  have h1 : A92N11.mark N p ≤ 1 := hg.trans (by split <;> norm_num)
  unfold V17.positive
  linarith only [A92N11.ticket hn hc,h1]

/-- Uniform improvement even before evaluating sparse credits. -/
theorem gain_lower (hn : threshold ≤ N) :
    1.34378065035649478998e-11 * H N + 18 * (spare N).card +
      A76N20.negative N + Ledger77.refund N + 3.1698113 * (middle N).card ≤ gain N := by
  unfold gain
  linarith only [upgrade hn]

/-- The bad-pair price keeps both the hit correction and the rejected
pairs' actual payments, on the same scale as Budget64.edgeFee. -/
theorem edge_upper (hn : threshold ≤ N) (he : Even N) :
    Budget64.edgeFee N + Budget64.price +
      (((A90N13.leftover N).card:ℝ) + (A93N10.hits N).card +
        A90N09.refund N A90N09.edge / 2) / H N <
        2.853422408685369297696520357660796 := by
  have h := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at h
  rw [Budget64.edgeFee,sub_add_cancel,← add_div,div_lt_iff₀ (P13.hpos (above hn))]
  linarith only [h,bad_refund hn he]

/-- A common target gap. The three tests share the same spare count,
so their bounds are maximized and never added together. -/
def shellGain (N : ℕ) :=
  0.00063478112540726897193049 * H N + 2 * bonus N - Close93.cost N

def eulerGain (N : ℕ) :=
  Overlap93.limit N - A90N09.Joint.mass N * (B90N09.box N).card

def best (N : ℕ) := max (shellGain N / 2) (max (eulerGain N / 2)
  ((Rows93.limit N + gain N - Rows93.ranks N) / 18))

theorem joint (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + best N < (D b170 N:ℝ) := by
  rw [best,add_max,add_max,max_lt_iff,max_lt_iff]
  refine ⟨?_,?_,ranked hn he⟩
  · unfold shellGain Close93.cost
    linarith only [interval hn he]
  unfold eulerGain Overlap93.limit
  linarith only [Overlap93.margin hn he]

#print axioms sparse
#print axioms free_sub
#print axioms outside_split
#print axioms slots_full
#print axioms interval
#print axioms extra_exact
#print axioms middle_range
#print axioms sparse_debit
#print axioms strict_credit
#print axioms disjoint_credit
#print axioms ledger
#print axioms ledger_full
#print axioms numerical
#print axioms gain_pos
#print axioms gain_lower
#print axioms margin
#print axioms ranked
#print axioms bad_refund
#print axioms edge_upper
#print axioms pressure
#print axioms joint
end Article169.A94N18
