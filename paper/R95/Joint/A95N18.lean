import Square94
import Focus94

/-! Outside the product region used for the squarefree count, retain
all prime complements and the small-factor clean rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A95N18
open Finset Real
open Distinct94 (accepted outputs)
open Square94 (simple rest)
open A93N10 (hits fitsRows)
open A93N18 (direct)
open B90N16 (spare)
open B90N07 (cleanTwo)
open Annulus94 (support)
open C86N05 (rem)
variable {N p : ℕ}

/-- These rows were missed by both the squarefree count and the inner hits. -/
def low (N : ℕ) := (cleanTwo N).filter fun p =>
  (N-p).Prime ∨ ∃ r ∈ (N-p).primeFactors, log r ≤ (1/6) * log N

def primeRows (N : ℕ) := (simple N).filter Nat.Prime
def seen (N : ℕ) := primeRows N ∪ hits N

theorem low_sub (hn : threshold ≤ N) : low N ⊆ fitsRows N := by
  intro p hp
  obtain ⟨hc,h⟩ := mem_filter.mp hp
  obtain ⟨hc,ht⟩ := mem_filter.mp hc
  have hp := (mem_sdiff.mp (mem_inter.mp hc).2).1
  refine mem_filter.mpr ⟨hp,?_⟩
  rcases h with h | ⟨s,hs,hl⟩
  · exact Or.inl h
  by_contra hf
  obtain ⟨r,q,hr,hq,h,e,hbad,_⟩ := BG05.obstruction hn hc ht hf
  have htiny := (Exceptions.conditions (mem_inter.mp hc).2
    (mem_filter.mp (mem_inter.mp hc).1).2).2.2.2.1
  have hb := A93N18.large_factor hn ⟨r,q,hr,hq,h,e,hbad⟩ htiny hs
  linarith only [hb,hl,Grid80.tall hn]

theorem seen_sub (hn : threshold ≤ N) : seen N ⊆ fitsRows N := by
  apply union_subset _ inter_subset_right
  intro p hp
  obtain ⟨hm,hp⟩ := mem_filter.mp hp
  obtain ⟨hl,hb,_⟩ := Distinct94.shape hn (mem_filter.mp hm).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,hp⟩,Or.inr hb⟩

theorem seen_pairs (hn : threshold ≤ N) (h : p ∈ seen N) :
    ∃ r q, r ∈ support N ∧ q ∈ support N ∧ N-p = r*q := by
  rcases mem_union.mp h with h|h
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    have hs : x ∈ A88N05.region (support N) (support N) N := by
      rcases mem_union.mp hx with h|h
      · exact Composite94.wide_sub hn (Distinct94.W_sub _ h)
      exact Composite94.shell_sub hn (Distinct94.T_sub _ h)
    obtain ⟨he,hu⟩ := mem_filter.mp hs
    exact ⟨x.1,x.2,(mem_product.mp he).1,(mem_product.mp he).2,Nat.sub_sub_self hu⟩
  obtain ⟨r,q,hx,_,rfl⟩ := A93N10.sorted (mem_inter.mp h).1
  obtain ⟨hr,hq,hu,_⟩ := A93N10.facts hx
  have hs := Annulus94.support_sub hn (a:=A90N09.edge) (by norm_num [A90N09.edge])
  exact ⟨r,q,hs hr,hs hq,Nat.sub_sub_self hu⟩

theorem seen_large (hn : threshold ≤ N) (h : p ∈ seen N) :
    ¬(N-p).Prime ∧ Tables.rough N (N-p) ∧
      ∀ s ∈ (N-p).primeFactors, (1/6) * log N < log s := by
  obtain ⟨r,q,hr,hq,e⟩ := seen_pairs hn h
  have pr := (mem_filter.mp hr).2.1
  have pq := (mem_filter.mp hq).2.1
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hb (s : ℕ) (hs : s ∈ (N-p).primeFactors) : (1/6) * log N < log s := by
    rw [e,Nat.primeFactors_mul pr.ne_zero pq.ne_zero,pr.primeFactors,pq.primeFactors] at hs
    have h' : (N:ℝ) ^ (1/6:ℝ) < s := by
      rcases mem_union.mp hs with h|h
      · rw [mem_singleton.mp h]; exact (mem_filter.mp hr).2.2
      rw [mem_singleton.mp h]; exact (mem_filter.mp hq).2.2
    simpa only [log_rpow hn'] using log_lt_log (rpow_pos_of_pos hn' _) h'
  refine ⟨?_,⟨?_,?_⟩,hb⟩
  · rw [e]
    intro hk
    have eq := (Nat.prime_dvd_prime_iff_eq pr hk).mp (dvd_mul_right r q)
    exact pq.ne_one (Nat.mul_left_cancel pr.pos (by rw [← eq,Nat.mul_one]))
  · rw [e]
    exact one_lt_mul_of_lt_of_le pr.one_lt pq.one_lt.le
  intro s hs
  exact (le_div_iff₀ hl).mpr (by linarith only [hb s hs,hl])

theorem separate (hn : threshold ≤ N) : Disjoint (low N) (seen N) := by
  refine disjoint_left.mpr fun p hp h => ?_
  obtain ⟨hnp,_,hb⟩ := seen_large hn h
  rcases (mem_filter.mp hp).2 with h|⟨s,hs,h⟩
  · exact hnp h
  exact h.not_gt (hb s hs)

theorem common (hn : threshold ≤ N) : spare N ∩ seen N ⊆ Exceptions.removed N := by
  intro p h
  obtain ⟨hs,ho⟩ := mem_inter.mp h
  obtain ⟨ht,hc⟩ := mem_sdiff.mp hs
  have hp := (mem_filter.mp ht).1
  have hlt := mem_range.mp (mem_filter.mp hp).1
  by_contra he
  have hd : ¬p ∣ N := fun h => he (mem_union_right _
    (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,h,by omega⟩))
  have hr := (seen_large hn ho).2.1
  exact hc (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hr.1,hd⟩,hr⟩,
    mem_sdiff.mpr ⟨hp,he⟩⟩)

theorem count_seen (hn : threshold ≤ N) :
    (seen N).card + (rest N).card = (simple N).card + (hits N).card := by
  have hd : Disjoint (primeRows N) (hits N) := by
    refine Disjoint.mono ?_ (Subset.refl _) (Distinct94.outside hn)
    intro p h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have he : (simple N).filter (fun m => ¬m.Prime) = rest N := by
    ext m
    simp only [rest,simple,Distinct94.composites,mem_filter]
    tauto
  have hc := card_filter_add_card_filter_not (s:=simple N) Nat.Prime
  rw [he] at hc
  rw [seen,card_union_of_disjoint hd,primeRows]
  omega

/-- The exact rows that can be added without repeating an accepted remainder. -/
def supplement (N : ℕ) := low N ∪ (direct N \ seen N)

theorem supplement_card (N : ℕ) :
    (supplement N).card + (direct N ∩ seen N).card = (low N).card + (direct N).card := by
  have hd : Disjoint (low N) (direct N \ seen N) := by
    refine disjoint_left.mpr fun p h k => ?_
    exact (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp k).1).1).2
      (mem_filter.mp (mem_filter.mp h).1).1
  rw [supplement,card_union_of_disjoint hd,add_assoc,card_sdiff_add_card_inter]

theorem exact_split (hn : threshold ≤ N) :
    (simple N).card + (hits N).card + (supplement N).card ≤ (rest N).card + D b170 N := by
  have hs : supplement N ⊆ fitsRows N :=
    union_subset (low_sub hn) (sdiff_subset.trans (A94N18.direct_sub _))
  have hd : Disjoint (supplement N) (seen N) :=
    disjoint_left.mpr fun _ h k => (mem_union.mp h).elim
      (fun t => disjoint_left.mp (separate hn) t k) (fun t => (mem_sdiff.mp t).2 k)
  have hu := card_le_card (union_subset hs (seen_sub hn))
  rw [card_union_of_disjoint hd] at hu
  change (supplement N).card + (seen N).card ≤ D b170 N at hu
  have := count_seen hn
  omega

/-- The non-fitting spare rows and the already seen spare rows are both
covered by the same exceptional set. It is charged only once. -/
theorem supplement_lower (hn : threshold ≤ N) :
    ((low N).card:ℝ) + (spare N).card ≤ (supplement N).card + H N / 10^107 := by
  have hd : Disjoint (direct N ∩ seen N) (A93N18.overlap N) := by
    refine disjoint_left.mpr fun p h k => ?_
    exact P01.disjoint b170 (N-p) ⟨(mem_filter.mp (mem_inter.mp h).1).2,
      (mem_filter.mp (mem_inter.mp k).2).2⟩
  have hs : (direct N ∩ seen N) ∪ A93N18.overlap N ⊆ Exceptions.removed N := by
    rw [A93N18.overlap_eq hn]
    refine union_subset ?_ inter_subset_right
    intro p h
    exact common hn (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩)
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd] at hc
  have he : (low N).card + (spare N).card ≤ (supplement N).card + (Exceptions.removed N).card := by
    have := supplement_card N
    have := A93N18.split N
    omega
  have hr := Nat.cast_le (α:=ℝ) |>.mpr he
  rw [Nat.cast_add,Nat.cast_add] at hr
  linarith only [hr,Exceptions.removed_card hn]

/-- Retain the signed grouping gain in the narrow shell. Its base price
already deducts the conductor allowance, hence use lower_mass minus it. -/
theorem shell_price (hn : threshold ≤ N) (he : Even N) :
    0.00064165980855511749426380 * H N < A94N19.lowPrice N * (A93N11.shell N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hp : 5.545177444478562474491 * CN N / log N ≤ A94N19.lowPrice N := by
    unfold A94N19.lowPrice
    rw [le_sub_iff_add_le,← add_div,← add_mul]
    exact le_trans (by norm_num : (5.545177444478562474491 + 1 / 10^12) * CN N / log N ≤
      5.545177444479562474491 * CN N / log N) (A94N11.lower_mass hn he)
  have h := mul_le_mul_of_nonneg_left (Shell93.volume hn).1
    (by positivity : 0 ≤ 5.545177444478562474491 * CN N / log N)
  rw [show 5.545177444478562474491 * CN N / log N *
      (0.00011571492796754957585810 * ((N:ℝ)/log N)) =
      5.545177444478562474491 * 0.00011571492796754957585810 * H N by unfold H; ring] at h
  exact lt_of_lt_of_le (by linarith only [P13.hpos (above hn)])
    (h.trans (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)))

theorem narrow (hn : threshold ≤ N) (he : Even N) :
    0.00064165980855511749426379 * H N + A94N19.gain N <
      ((A94N19.tight N).card:ℝ) + (Cover94.primeShell N).card := by
  linarith only [A94N19.shell_live hn he,Composite94.live_cap hn,A94N19.best_eq N,
    shell_price hn he,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    6.94677711279264201109493 * H N + Composite94.saved N + A94N19.gain N / 2 <
      ((simple N).card:ℝ) := by
  have dw : Disjoint (Composite94.wide N) (Cover94.primeBox N) :=
    disjoint_left.mpr fun _ h k => (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (A94N19.tight N) (Cover94.primeShell N) :=
    disjoint_left.mpr fun _ h k => (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Distinct94.orientations N)
  rw [show (Distinct94.T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  have htotal : ((outputs N).card:ℝ) =
      ((Composite94.wide N).card:ℝ) + (Cover94.primeBox N).card +
        ((Distinct94.T N).image (rem N)).card := by
    unfold outputs
    rw [image_union,card_union_of_disjoint (Distinct94.separate hn),
      card_image_of_injOn ((Composite94.residue_injective hn).mono (Distinct94.W_sub N)),
      show (Distinct94.W N).card = _ from card_union_of_disjoint dw]
    push_cast
    rfl
  have ha := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show accepted N ⊆ outputs N from filter_subset _ _))
  have hb := congrArg (Nat.cast (R:=ℝ)) (show (simple N).card + (Square94.repeated N).card =
      (accepted N).card from card_filter_add_card_filter_not Squarefree)
  rw [Nat.cast_add] at ha hb
  linarith only [h,htotal,Composite94.wide_bound hn he,narrow hn he,ha,hb,
    Distinct94.tail hn,Square94.tiny hn,P13.hpos (above hn)]

def gain (N : ℕ) := 3.12494512e-15 * H N + (low N).card + (spare N).card

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Square94.limit N + gain N - (rest N).card) < (D b170 N:ℝ) := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (exact_split hn)
  push_cast at hs
  unfold Square94.limit Composite94.credit gain
  linarith only [hs,count hn he,supplement_lower hn,P13.hpos (above hn)]

/-- The early part of the clean count is the actual support available for
debits exceeding band 5. Prime complements are kept separately. -/
def early (N : ℕ) := (low N).filter fun p => ¬(N-p).Prime
def gold (N : ℕ) := (cleanTwo N).filter fun p => (N-p).Prime

theorem low_card (N : ℕ) :
    (gold N).card + (early N).card = (low N).card := by
  have h : (low N).filter (fun p => (N-p).Prime) = gold N := by
    ext p
    simp only [low,gold,mem_filter]
    tauto
  rw [← h,early,card_filter_add_card_filter_not]

theorem fifth (hn : threshold ≤ N) {q : ℕ} (hq : (1/6) * log N < log q) :
    5 ≤ Tables.level N q := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  rw [Tables.level,← card_range 5]
  apply card_le_card
  intro i hi
  have hi := mem_range.mp hi
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  have h : (1:ℝ)/6 < log q / log N := (lt_div_iff₀ hl).mpr hq
  refine le_trans ?_ h.le
  interval_cases i <;> norm_num [Tables.edges,List.getD]

theorem row_price (hn : threshold ≤ N) (hp : p ∈ A94N18.marked N) :
    18 - V17.positive N (N-p) ≤
      10.9811321 + (if p ∈ early N then 3.8490566 else 0) := by
  have hc := (mem_filter.mp hp).1
  obtain ⟨hclean,ht⟩ := mem_filter.mp hc
  obtain ⟨hv,he⟩ := mem_inter.mp hclean
  have hr := (mem_filter.mp hv).2
  have hl : (V20.low N (N-p)).length ≤ 1 := by
    by_contra! h
    have hcut := F05.two_lt_cut hn ht h
    rw [Cut.z,Nat.lt_ceil] at hcut
    exact (Exceptions.conditions he hr).2.2.2.1.not_ge (hcut.trans (F05.pow_lt_tiny hn)).le
  match h : V20.low N (N-p) with
  | [] =>
    rw [V17.positive,F06.W_nil hr h]
    split <;> norm_num
  | [i] =>
    have hi : i ∈ V20.low N (N-p) := by rw [h]; simp
    have hi' : i < 16 := of_decide_eq_true (List.mem_filter.mp hi).2
    rw [V17.positive,F06.W_single hr h]
    have hcap := le_max_left (18 - V20.debit i) (0:ℝ)
    by_cases hi5 : 5 ≤ i
    · have hd : V20.debit i ≤ 10.9811321 := by
        interval_cases i <;> norm_num [V20.debit,V20.debits,List.getD]
      split <;> linarith only [hd,hcap]
    have hmem := (List.mem_filter.mp hi).1
    rw [Tables.marks,List.mem_insertionSort] at hmem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hmem
    have hq' := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hq)
    have hq'' : log q ≤ (1/6) * log N := le_of_not_gt fun h' =>
      hi5 (eq ▸ fifth hn h')
    have hnp : ¬(N-p).Prime := by
      intro hprime
      rw [hprime.primeFactors,mem_singleton] at hq'
      subst q
      have hl' := (Exceptions.conditions he hr).2.2.2.1
      have hx := (A90N02.tiny_log hn).2.trans_lt (log_lt_log (A90N02.tiny_log hn).1 hl')
      linarith only [hq'',hx,Grid80.tall hn]
    have hearly : p ∈ early N := mem_filter.mpr
      ⟨mem_filter.mpr ⟨hc,Or.inr ⟨q,hq',hq''⟩⟩,hnp⟩
    rw [ite_eq_left hearly]
    have hi4 : i ≤ 4 := by omega
    have hd : V20.debit i ≤ 14.8301887 := by
      interval_cases i <;> norm_num [V20.debit,V20.debits,List.getD]
    linarith only [hd,hcap]
  | _ :: _ :: _ => simp [h] at hl

theorem debit_bound (hn : threshold ≤ N) :
    A94N18.debit N ≤ 10.9811321 * B90N05.paid N A90N18.Y + 3.8490566 * (early N).card := by
  have h := sum_le_sum (s:=A94N18.marked N) fun _ hp => row_price hn hp
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,A94N18.marked_eq hn] at h
  have hi : ((A94N18.marked N ∩ early N).card:ℝ) ≤ (early N).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  rw [A94N18.sparse_debit]
  linarith only [h,hi]

def returned (N : ℕ) := max 0
  ((A94N18.debit N - 10.9811321 * B90N05.paid N A90N18.Y) / 3.8490566)

theorem returned_le (hn : threshold ≤ N) : returned N ≤ ((early N).card:ℝ) :=
  max_le (Nat.cast_nonneg _) (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3.8490566)]; linarith only [debit_bound hn])

theorem lower (hn : threshold ≤ N) :
    ((direct N).card:ℝ) + (gold N).card + returned N ≤ (D b170 N:ℝ) := by
  have hd : Disjoint (direct N) (low N) := by
    refine disjoint_left.mpr fun _ h k => ?_
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_filter.mp (mem_filter.mp k).1).1
  have h := card_le_card (union_subset (A94N18.direct_sub N) (low_sub hn))
  rw [card_union_of_disjoint hd,← low_card] at h
  change _ ≤ D b170 N at h
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  linarith only [h',returned_le hn]

theorem charged (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Square94.limit N + 3.12494512e-15 * H N +
      (spare N).card + (gold N).card + returned N - (rest N).card) < (D b170 N:ℝ) := by
  have h := margin hn he
  have hc := congrArg (Nat.cast (R:=ℝ)) (low_card N)
  rw [Nat.cast_add] at hc
  unfold gain at h
  linarith only [h,hc,returned_le hn]

theorem gain_pos (hn : threshold ≤ N) : 0 < gain N := by
  have hp := P13.hpos (above hn)
  unfold gain
  positivity

/-- Evaluate the logarithm at 1/b170 itself. This avoids the slack from
the separate exponent rounded down for the balanced box. -/
theorem price_log :
    log (500000/349999) ≤ 0.356677801085671162197397839420317 := by
  have h := Real.sum_range_sub_log_div_le (x:=(150001:ℝ)/849999) (by norm_num) 24
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem price :
    18 * ((3439258:ℝ)/10^12) + 1.34378065035649478998e-11 + 4.77743261e-20 <
      R - P - A - 18/25000 - 18 * Budget64.price := by
  have hs : Pricing.saving = 873719630599 := by decide +kernel
  have hx : Pricing.adjusted ≤ 6.633776680678949067894906789490679 := by
    rw [Pricing.adjusted,Pricing.revised,hs]
    norm_num
  have hc : Budget64.price ≤
      6.633776680678949067894906789490679 * 0.356677801085671162197397839420317 :=
    mul_le_mul hx price_log (log_nonneg (by norm_num)) (by norm_num)
  unfold R P A
  linarith only [hc]

theorem ranked (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (Focus94.limit N + 4.77743261e-20 * H N -
      Rows93.ranks N) / 18 < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hu : (OffDiagonal.count N:ℝ) = (Budget64.price + Budget64.edgeFee N) * H N := by
    rw [Budget64.edgeFee,add_sub_cancel,div_mul_cancel₀ _ hp.ne']
  have heq : Budget64.edgeFee N * H N = Pooled92.estimate N * H N +
      A93N10.defect N - (hits N).card := by
    rw [A93N10.edge_exact hn,add_mul,div_mul_cancel₀ _ hp.ne',add_sub_assoc]
  have hl := A94N18.ledger_full hn
  unfold Sharp54.bill at hl
  have hfee := mul_lt_mul_of_pos_right price hp
  unfold Focus94.limit
  rcases le_total (A94N13.boost N) (Rows94.gain N) with h|h
  · rw [max_eq_left h]
    unfold A94N18.gain Rows93.limit Rows93.cap Pooled92.cap Pooled92.room Rows93.ranks
    linarith only [hl,Focus94.pooled hn he,hu,heq,hfee,hp,A93N02.total_upper hn he]
  rw [max_eq_right h]
  unfold A94N18.gain Rows93.limit Rows93.cap Pooled92.cap Pooled92.room
  linarith only [hl,A94N13.lower hn he,hu,heq,hfee,hp,A94N13.total_eq N]

/-- Same threshold and exponent, with the two routes compared on a common
count scale. The shared prime rows cannot be charged twice. -/
def room (N : ℕ) := max (Square94.limit N + gain N - ((rest N).card:ℝ))
  ((Focus94.limit N + 4.77743261e-20 * H N - Rows93.ranks N) / 18)

theorem joint (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + room N < (D b170 N:ℝ) := by
  rw [room,add_max,max_lt_iff]
  exact ⟨margin hn he,ranked hn he⟩

#print axioms low_sub
#print axioms seen_large
#print axioms exact_split
#print axioms supplement_lower
#print axioms shell_price
#print axioms count
#print axioms row_price
#print axioms debit_bound
#print axioms returned_le
#print axioms lower
#print axioms gain_pos
#print axioms margin
#print axioms charged
#print axioms price_log
#print axioms price
#print axioms ranked
#print axioms joint
end Article169.A95N18
