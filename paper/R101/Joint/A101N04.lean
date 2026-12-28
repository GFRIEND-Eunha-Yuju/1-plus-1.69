import A100N04

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.A101N04
open Finset Real Tables Angle Pricing Sift A99N04 Charge55
open V04 (size)
open private Article169.M67.transpose from Article169.M67
open private Article169.R66A17.pool_of_live from R66A17
variable {N p q : ℕ}
/-- Lower endpoints of the first seven levels, in units of 1/100000.
Level 15 is provisionally priced at 0.28. The shortfall below that
endpoint is covered by the actual band 0--19 in the tariff. -/
def floorTag (i : ℕ) : ℕ :=
  if i = 15 then 28000 else if 16 ≤ i then 31370 else
    [8703,10500,11950,13450,14275,15175,16675,8703,8703,8703,8703,8703,8703,24125,25575].getD i 8703

def disc (i : ℕ) : ℕ := 31370 - floorTag i
def credit (s : List ℕ) := (s.map disc).sum
def edgeQ (i : ℕ) : ℚ := 2945/10000 + 10*(i+1:ℚ)/100000
def top (i : ℕ) : ℝ := (edgeQ i:ℝ)
def hits (N p i : ℕ) := (N-p).primeFactors.filter fun q =>
  0.2945 ≤ size N q ∧ size N q < top i

def total (N p : ℕ) := ∑ i ∈ range 192, (hits N p i).card

def tag (i : ℕ) : ℕ := if i = 15 then 1 else 0

def need (s : List ℕ) (b : ℕ) :=
  (4*31370 - (100000 + credit s + 1725*b) + 9) / 10

def ok (s : List ℕ) (b : ℕ) : Prop :=
  b ≤ (s.map tag).sum →
    A99N04.eval s ≤ 2 + 7924528 * (b : ℤ) + 112405 * (need s b : ℤ)

instance (s : List ℕ) (b : ℕ) : Decidable (ok s b) := by unfold ok; infer_instance

set_option maxHeartbeats 50000000 in
theorem table : positive.all (fun s => decide (∀ b : Fin 5, ok s b)) = true := by
  decide +kernel

lemma strip_eq (s : List ℕ) : credit (s.filter (· < 16)) = credit s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    by_cases hi : i < 16
    · simp [credit] at ih
      simp [credit,hi,ih]
    · have he : disc i = 0 := by simp [disc,floorTag,not_lt.mp hi,show i ≠ 15 by omega]
      simp [credit] at ih
      simp [credit,hi,ih,he]

lemma credit_eq (N m : ℕ) :
    credit (V20.low N m) = ∑ q ∈ m.primeFactors, disc (level N q) := by
  rw [V20.low,strip_eq,credit,marks,
      ((List.perm_insertionSort (· ≤ ·) _).map disc).sum_eq,List.map_map]
  change _ = ∑ q ∈ m.primeFactorsList.toFinset, _
  rw [← List.sum_toFinset (disc ∘ level N) (List.nodup_dedup _),List.toFinset_dedup]
  rfl

lemma edge (i : ℕ) (hi : i < 16) (h : i ≠ 15) :
    floorTag i = 8703 ∨ (1 ≤ i ∧ (floorTag i:ℚ) / 100000 ≤ edges.getD i 0) := by
  have ht : ∀ j : Fin 15, floorTag j = 8703 ∨
      (1 ≤ j.val ∧ (floorTag j:ℚ) / 100000 ≤ edges.getD j 0) := by decide +kernel
  exact ht ⟨i,by omega⟩

lemma layers (hq : q ∈ (N-p).primeFactors) (hl : 0.2945 ≤ size N q) (n : ℕ) :
    29450 + 10 * (n:ℝ) ≤ 100000 * size N q +
      ∑ i ∈ range n, (if q ∈ hits N p i then (10:ℝ) else 0) := by
  induction n with
  | zero => simp only [Nat.cast_zero,range_zero,sum_empty]; linarith
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    split
    · linarith
    · rename_i h
      have hv : top n ≤ size N q := le_of_not_gt fun ht =>
        h (mem_filter.mpr ⟨hq,hl,ht⟩)
      unfold top edgeQ at hv
      push_cast at hv
      have he : 0 ≤ ∑ i ∈ range n, (if q ∈ hits N p i then (10:ℝ) else 0) :=
        sum_nonneg fun _ _ => ite_nonneg (by norm_num) le_rfl
      linarith only [hv,he]

lemma local_size (hr : rough N (N-p)) (hq : q ∈ (N-p).primeFactors) :
    (31370:ℝ) ≤ 100000 * size N q + disc (level N q) +
      (if q ∈ U18.band N (N-p) 0 19 then 1725 else 0) +
      (∑ i ∈ range 192, if q ∈ hits N p i then (10:ℝ) else 0) := by
  have hlo : 0.08703 ≤ size N q := le_trans (by norm_num : (0.08703:ℝ) ≤ 100/1149) (hr.2 q hq)
  have hd : (31370:ℝ) ≤ (floorTag (level N q):ℝ) + disc (level N q) := by
    exact_mod_cast (show 31370 ≤ floorTag (level N q) + disc (level N q) by unfold disc; omega)
  have hn : 0 ≤ ∑ i ∈ range 192, (if q ∈ hits N p i then (10:ℝ) else 0) :=
    sum_nonneg fun _ _ => ite_nonneg (by norm_num) le_rfl
  by_cases ht : 16 ≤ level N q
  · have hh := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp ht
    change ((589/2000 : ℚ) : ℝ) ≤ size N q at hh
    push_cast at hh
    have h0 : 0 ≤ (disc (level N q):ℝ) := by positivity
    have hi := layers hq (by linarith : 0.2945 ≤ size N q) 192
    norm_num only [Nat.cast_ofNat] at hi
    split <;> linarith
  by_cases he : level N q = 15
  · have hh := (V18.le_level_iff (by decide : 1 ≤ 15) (by decide)).mp he.ge
    change ((1051/4000 : ℚ) : ℝ) ≤ size N q at hh
    push_cast at hh
    rw [he,show disc 15 = 3370 by decide,Nat.cast_ofNat]
    by_cases hm : size N q < 0.28
    · have hb : q ∈ U18.band N (N-p) 0 19 := by
        refine mem_filter.mpr ⟨hq,?_,?_⟩
        · change (483039600:ℝ)/1838400000 ≤ size N q
          linarith
        · change size N q < (514960256:ℝ)/1838400000
          linarith
      rw [ite_eq_left hb]
      linarith
    split <;> linarith
  have hf : (floorTag (level N q):ℝ) ≤ 100000 * size N q := by
    rcases edge _ (not_le.mp ht) he with h|⟨hi,h⟩
    · rw [h,Nat.cast_ofNat]; linarith
    have hv := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hv
    have hl := (V18.le_level_iff (N:=N) (q:=q) hi (by omega)).mp le_rfl
    change _ ≤ size N q at hl
    linarith
  split <;> linarith

lemma tag_eq (N m : ℕ) :
    ((V20.low N m).map tag).sum = ∑ q ∈ m.primeFactors, tag (level N q) := by
  have hs (s : List ℕ) : ((s.filter (· < 16)).map tag).sum = (s.map tag).sum := by
    induction s with
    | nil => rfl
    | cons i s ih =>
      by_cases hi : i < 16
      · simp [hi,ih]
      · have he : tag i = 0 := by simp [tag,show i ≠ 15 by omega]
        simp [hi,ih,he]
  rw [V20.low,hs,marks,
      ((List.perm_insertionSort (· ≤ ·) _).map tag).sum_eq,List.map_map]
  change _ = ∑ q ∈ m.primeFactorsList.toFinset, _
  rw [← List.sum_toFinset (tag ∘ level N) (List.nodup_dedup _),List.toFinset_dedup]
  rfl

lemma tariff_count (N m : ℕ) :
    (U18.band N m 0 19).card ≤ ((V20.low N m).map tag).sum := by
  rw [tag_eq]
  simp only [tag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply card_le_card
  intro q hq
  obtain ⟨hf,ha,hb⟩ := mem_filter.mp hq
  change (483039600:ℝ)/1838400000 ≤ log q / log N at ha
  change log q / log N < (514960256:ℝ)/1838400000 at hb
  refine mem_filter.mpr ⟨hf,?_⟩
  have hl : 15 ≤ level N q := by
    apply (V18.le_level_iff (by decide : 1 ≤ 15) (by decide)).mpr
    change ((1051/4000 : ℚ) : ℝ) ≤ log q / log N
    push_cast
    linarith
  have hu : ¬16 ≤ level N q := by
    intro h
    have hh := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp h
    change ((589/2000 : ℚ) : ℝ) ≤ log q / log N at hh
    push_cast at hh
    linarith
  omega

lemma four (hp : p ∈ rows4 N) : (N-p).primeFactors.card = 4 := by
  obtain ⟨hl,h4⟩ := mem_filter.mp hp
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hl
  exact (List.toFinset_card_of_nodup
    (Exceptions.conditions hc hr).2.2.2.2.nodup_primeFactorsList).trans h4

lemma volume (hn : threshold ≤ N) (hp : p ∈ rows4 N) :
    4*31370 ≤ 100000 + credit (V20.low N (N-p)) +
      1725 * (U18.band N (N-p) 0 19).card + 10 * total N p := by
  have hr := (mem_filter.mp (mem_filter.mp hp).1).2.1
  have h := sum_le_sum (s:=(N-p).primeFactors) fun q hq => local_size hr hq
  have hb : U18.band N (N-p) 0 19 ⊆ (N-p).primeFactors := filter_subset _ _
  have hk : (∑ q ∈ (N-p).primeFactors, ∑ i ∈ range 192,
      if q ∈ hits N p i then (10:ℝ) else 0) = (total N p:ℝ) * 10 := by
    rw [sum_comm,total,Nat.cast_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show hits N p i ⊆ (N-p).primeFactors from filter_subset _ _),sum_const,nsmul_eq_mul]
  rw [sum_const,nsmul_eq_mul,four hp,Nat.cast_ofNat,sum_add_distrib,sum_add_distrib,
      sum_add_distrib,← mul_sum,← Nat.cast_sum,← credit_eq,← sum_filter,
      filter_mem_eq_inter,inter_eq_right.mpr hb,sum_const,nsmul_eq_mul,hk] at h
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast
  have hu : (∑ q ∈ (N-p).primeFactors, size N q) ≤ 1 :=
    BG02.sum_size (above hn) (Nat.sub_le N p)
  linarith only [h,hu]

/-- Extra payments in the two early prefixes of the actual tariff. -/
def early (N p : ℕ) : ℝ :=
  (((U18.band N (N-p) 0 1).card:ℝ) * 5660377 +
    ((U18.band N (N-p) 0 5).card:ℝ) * 2264151) / 10^7

def required (N p : ℕ) :=
  need (V20.low N (N-p)) (U18.band N (N-p) 0 19).card

/-- Charges on paying rows which the upper sieve need not spend. -/
def extra (N p : ℕ) :=
  early N p + 0.0112405 * ((total N p:ℝ) - required N p)

lemma enough (hn : threshold ≤ N) (hp : p ∈ rows4 N) : required N p ≤ total N p := by
  have h := volume hn hp
  unfold required need
  omega

lemma extra_nn (hn : threshold ≤ N) (hp : p ∈ A100N04.paying N) : 0 ≤ extra N p := by
  have h := enough hn (mem_filter.mp (mem_filter.mp hp).1).1
  exact add_nonneg (by unfold early; positivity)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr h)))

theorem row (hp : p ∈ A100N04.paying N) :
    cost N p + extra N p ≤ 0.0000002 + 0.0112405 * total N p := by
  obtain ⟨hr,hs⟩ := mem_filter.mp (mem_filter.mp hp).1
  have h4 := four hr
  have hb := card_le_card (show U18.band N (N-p) 0 19 ⊆ (N-p).primeFactors from filter_subset _ _)
  have hu := of_decide_eq_true (List.all_eq_true.mp table _ hs)
    ⟨(U18.band N (N-p) 0 19).card,by omega⟩ (tariff_count N (N-p))
  have hx := (Int.cast_le (R:=ℝ)).mpr hu
  dsimp only at hx
  push_cast at hx
  have eq : units (V20.low N (N-p)) = A99N04.eval (V20.low N (N-p)) := by
    rw [units,Article169.M67.transpose]
    rfl
  have hp' := (mem_filter.mp hp).2
  unfold cost at hp' ⊢
  rw [max_eq_left (le_of_not_gt fun h => hp' (max_eq_right h.le)),
    W,ite_eq_left (mem_filter.mp (mem_filter.mp hr).1).2.1,V20.units_low,eq,V19.pay_eq_three]
  unfold extra early required
  linarith only [hx]

lemma sub (N : ℕ) : A100N04.paying N ⊆ V20.survivors N := by
  intro p hp
  have hl := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  exact mem_filter.mpr ⟨Article169.R66A17.pool_of_live hl,(mem_filter.mp hl).2.1⟩

lemma small_bill (hn : threshold ≤ N) (he : Even N) :
    ((A100N04.paying N).card:ℝ) ≤ 19.777197282851 * H N := by
  refine le_trans ?_ (C89N02.M_bound hn he)
  unfold C89N02.M
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sub N) (fun _ _ _ => by positivity))
  rw [← mul_one ((A100N04.paying N).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hk,hc⟩ := mem_filter.mp hp
  obtain ⟨q,hq,hd,_⟩ := A100N04.pivot_exists hn (mem_filter.mp hk).1 hc
  have hs := V04.mem_band.mp (A100N04.late_subset hn hq)
  have hr := (mem_filter.mp (sub N hp)).2
  apply Nat.one_le_cast.mpr
  exact card_pos.mpr ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨(mem_filter.mp hs.1).2,hd,(zero_lt_one.trans hr.1).ne'⟩,hs.2.2.2⟩⟩

def window (N i : ℕ) := V04.band N 0.2945 (top i)

lemma top_range {i : ℕ} (hi : i ∈ range 192) : 0.2945 ≤ top i ∧ top i ≤ 1/3 := by
  have hh : (i:ℝ) < 192 := by exact_mod_cast mem_range.mp hi
  unfold top edgeQ
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]

lemma subset_marks (N : ℕ) {i : ℕ} (hi : i ∈ range 192) : window N i ⊆ C89N02.marks N := by
  intro q hq
  obtain ⟨hp,hd,hl,hu⟩ := V04.mem_band.mp hq
  exact V04.mem_band.mpr ⟨hp,hd,(by norm_num [ordinary] : ordinary ≤ 0.2945).trans hl,
    hu.trans_le (top_range hi).2⟩

lemma count_eq (N i : ℕ) :
    (∑ p ∈ V20.survivors N, ((hits N p i).card:ℝ)) =
      ∑ q ∈ window N i, S14.count N q := by
  simp only [hits,S14.count,← sum_boole]
  rw [sum_comm (s := window N i)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_boole,sum_boole]
  congr 2
  obtain ⟨hpool,hr⟩ := mem_filter.mp hp
  have hne := (zero_lt_one.trans hr.1).ne'
  have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hpool).1).2
  ext q
  simp only [window,mem_filter,V04.mem_band]
  constructor
  · rintro ⟨hq,hl,hu⟩
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hlt : q < N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans_lt
      (Nat.sub_lt (by omega) hpr.pos)
    exact ⟨⟨mem_filter.mpr ⟨mem_range.mpr hlt,pr⟩,F11.not_dvd_of_hit hpool pr hd,hl,hu⟩,hd⟩
  · rintro ⟨⟨hq,_,hl,hu⟩,hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hq).2,hd,hne⟩,hl,hu⟩


def cell (i : ℕ) : ℚ :=
  let a : ℚ := 0.2945
  let b := edgeQ i
  (3.562145200003 / 11.49) / ((0.499899999999-a)*(0.499899999999-b)) *
    (b-a+1/10^12 - (a+b-0.499899999999) * (2*((b-a)/(b+a)) - 2/10^12))

set_option maxHeartbeats 250000000 in
theorem numeric : (∑ i ∈ range 192, cell i) ≤ 9.60543989834146 := by decide +kernel

lemma window_mass (hn : threshold ≤ N) :
    (∑ i ∈ range 192, ∑ q ∈ window N i, C89N02.term N q) ≤ 9.60543989834146 := by
  have h := (Rat.cast_le (K:=ℝ)).mpr numeric
  push_cast at h
  refine le_trans (sum_le_sum fun i hi => ?_) h
  refine (C89N02.cell hn le_rfl (top_range hi).1 (top_range hi).2).trans_eq ?_
  unfold C89N02.cellCost cell top
  push_cast
  rfl

lemma single (hn : threshold ≤ N) (he : Even N) {i : ℕ} (hi : i ∈ range 192) :
    (∑ p ∈ V20.survivors N, ((hits N p i).card:ℝ)) ≤
      (∑ q ∈ window N i, C89N02.term N q) * BE11.base N + 0.000000000000504 * H N := by
  have h := (sum_le_sum_of_subset_of_nonneg (subset_marks N hi)
    (f := excess N (R70A12.wide N)) (fun _ _ _ => abs_nonneg _)).trans (C89N02.fullBV hn he)
  rw [count_eq]
  refine le_trans (sum_le_sum fun q hq =>
    C89N02.upper_test hn he (mem_filter.mp (V04.mem_band.mp hq).1).2) ?_
  rw [sum_add_distrib,← sum_mul]
  exact add_le_add le_rfl h

theorem window_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, (total N p:ℝ)) ≤ 123.932646029643 * H N := by
  have hm : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hx := (mul_le_mul_of_nonneg_right (window_mass hn) hm).trans
    (mul_le_mul_of_nonneg_left (Triples74.scale hn he) (by norm_num))
  simp only [total,Nat.cast_sum]
  rw [sum_comm]
  refine le_trans (sum_le_sum fun _ hi => single hn he hi) ?_
  rw [sum_add_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [hx,P13.hpos (above hn)]

def refund (N : ℕ) :=
  0.0112405 * (∑ p ∈ V20.survivors N \ A100N04.paying N, (total N p:ℝ)) +
    ∑ p ∈ A100N04.paying N, extra N p

theorem refund_nn (hn : threshold ≤ N) : 0 ≤ refund N :=
  add_nonneg (by positivity) (sum_nonneg fun _ hp => extra_nn hn hp)

lemma exact (hn : threshold ≤ N) :
    reduced N (charge N) 4 = ∑ p ∈ A100N04.paying N, cost N p := by
  rw [support hn]
  symm
  refine sum_subset (filter_subset _ _) ?_
  exact fun p hp ho => Classical.byContradiction fun hc => ho (mem_filter.mpr ⟨hp,hc⟩)

theorem rank4_refund (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 + refund N ≤ 1.393068863137 * H N := by
  have hr := sum_le_sum fun p hp => row (N:=N) (p:=p) hp
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hr
  have hw := window_bound hn he
  rw [← sum_sdiff (sub N)] at hw
  rw [exact hn,refund]
  linarith only [hr,hw,small_bill hn he,P13.hpos (above hn)]

theorem rank4 (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 ≤ 1.393068863137 * H N :=
  (le_add_of_nonneg_right (refund_nn hn)).trans (rank4_refund hn he)

/-- The two switches spend different fees on the same rows. Take their
minimum to retain both independent caps without adding their refunds. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 4 ≤ min (1.393068863137 * H N - refund N)
      (21.768808937143213 * H N - A100N04.refund N) :=
  le_min (le_sub_iff_add_le.mpr (rank4_refund hn he))
    (le_sub_iff_add_le.mpr (A100N04.rank4_refund hn he))

/-- Replace just the fourth summand of the signed R99 tail. -/
theorem tail (hn : threshold ≤ N) (he : Even N) :
    A99N13.tailDebt N + refund N ≤
      1.382743065112547347909264478300323228272 * H N +
      ∑ i ∈ Ico 5 8, (reduced N (charge N) i - Angle.p i * H N) := by
  have h4 : Angle.p 4 = 0.010325798024452652090735521699676771728 := by
    norm_num [Angle.p,Angle.numerators,Angle.common,List.getD]
  rw [A99N13.tailDebt,show Ico 4 8 = insert 4 (Ico 5 8 : Finset ℕ) by decide,
      sum_insert (by decide : 4 ∉ (Ico 5 8 : Finset ℕ)),h4]
  linarith only [rank4_refund hn he]

#print axioms tail
#print axioms joint
#print axioms refund_nn
#print axioms rank4_refund
#print axioms rank4


end Article169.A101N04
