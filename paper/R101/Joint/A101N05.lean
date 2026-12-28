import High100

/-! A bad pair may have a high three-prime remainder. Such a row cannot
serve either prime count. Retain both charges with the orientation factor. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.A101N05
open Finset Real Sift Charge55 Angle Tables Pricing
open A100N02 (core peak actual remainder modSet box)
open A99N05 (central)
open A90N13 (badRows)
open A95N10 (cells term u count bill prod)
open C86N05 (rem)
open B95N20 (excess rate discrepancy)
variable {N p : ℕ}

theorem disjoint_bad (N : ℕ) : Disjoint (A99N05.rank N) (badRows N) := by
  refine disjoint_left.mpr fun p hp hb ↦ ?_
  obtain ⟨_,a,b,ha,hb,_,e,_⟩ := mem_filter.mp hb
  have h := (mem_filter.mp hp).2
  rw [e,A95N07.pair_length ha hb] at h
  contradiction

/-- Ordered pairs already rejected on the two-prime side. -/
def crossed (N : ℕ) := (B90N03.minusRows N).filter fun x ↦ rem N x ∈ core N

/-- A composite complement prevents the use of the triple by a prime row. -/
def blocked (N : ℕ) := (core N).filter fun m ↦ ¬ (N-m).Prime

theorem other_sub (hn : threshold ≤ N) : crossed N ⊆ A95N02.other N := by
  intro x hx
  obtain ⟨hm,hc⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hm,fun hs ↦ ?_⟩
  have h2 := (A95N07.complement hn (mem_filter.mp hs).2).2.2.1
  have h3 := (mem_filter.mp (mem_filter.mp hc).1).2.2.1
  change (N-x.1*x.2).primeFactorsList.length = 3 at h3
  omega

lemma pair_info {a b : ℕ} (h : (a,b) ∈ crossed N) :
    a.Prime ∧ b.Prime ∧ a*b ≤ N ∧ N-a*b ∈ blocked N := by
  obtain ⟨hm,hc⟩ := mem_filter.mp h
  obtain ⟨hab,hN⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hm).1).1
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have pa := (mem_filter.mp ha).2.1
  have pb := (mem_filter.mp hb).2.1
  change a*b ≤ N at hN
  refine ⟨pa,pb,hN,mem_filter.mpr ⟨hc,?_⟩⟩
  rw [Nat.sub_sub_self hN]
  exact Nat.not_prime_mul pa.ne_one pb.ne_one

theorem orientations (N : ℕ) : (crossed N).card ≤ 2 * (blocked N).card := by
  have h : (crossed N).card ≤ ((blocked N) ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn (fun x ↦ (rem N x,decide (x.1 < x.2))) ?_ ?_
    · rintro ⟨a,b⟩ hx
      exact mem_product.mpr ⟨(pair_info hx).2.2.2,mem_univ _⟩
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy e
    obtain ⟨pa,pb,hx,_⟩ := pair_info hx
    obtain ⟨pc,pd,hy,_⟩ := pair_info hy
    have he : N-a*b = N-c*d := congrArg Prod.fst e
    have hd : decide (a<b) = decide (c<d) := congrArg Prod.snd e
    have hi : a < b ↔ c < d := by simpa using hd
    rcases A92N01.same_product pa pb pc pd (by omega) with h|h <;>
      apply Prod.ext <;> dsimp <;> omega
  rw [card_product,card_univ,Fintype.card_bool,mul_comm] at h
  exact h

theorem central_sub (hn : threshold ≤ N) :
    peak N \ A97N02.tiny N ⊆ central N := by
  intro p hp
  obtain ⟨h,hp⟩ := mem_sdiff.mp hp
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp (A100N02.switched hn h hp)).1⟩

theorem peak_blocked (hn : threshold ≤ N) :
    ((peak N).card:ℝ) + (blocked N).card ≤ (core N).card + H N / 10^150 := by
  have hi : (peak N \ A97N02.tiny N).card ≤ (core N \ blocked N).card := by
    have aux {q : ℕ} (h : q ∈ peak N \ A97N02.tiny N) :=
      A99N05.prime_left (mem_filter.mp (central_sub hn h)).1
    refine card_le_card_of_injOn (fun p ↦ N-p) ?_ ?_
    · intro p hp
      obtain ⟨pr,hl,_⟩ := aux hp
      refine mem_sdiff.mpr ⟨A100N02.switched hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2,?_⟩
      intro h
      exact (mem_filter.mp h).2 (by rwa [Nat.sub_sub_self hl.le])
    intro p hp q hq e
    have a := (aux hp).2.1
    have b := (aux hq).2.1
    change N-p = N-q at e
    omega
  have hb := card_sdiff_add_card_eq_card (show blocked N ⊆ core N from filter_subset _ _)
  have hu := card_le_card (show peak N ⊆ (peak N \ A97N02.tiny N) ∪ A97N02.tiny N by
    intro p hp
    by_cases h : p ∈ A97N02.tiny N
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩))
  have ht := hu.trans (card_union_le _ _)
  refine le_trans ?_ (add_le_add le_rfl (A97N02.tiny_le hn))
  exact_mod_cast (show (peak N).card + (blocked N).card ≤
    (core N).card + (A97N02.tiny N).card by omega)

theorem actual_eq (N : ℕ) : (actual N).card = (peak N).card := by
  rw [← A100N02.image_peak,card_image_of_injOn (A99N02.unique.mono
    (show (↑(actual N) : Set A99N02.Triple) ⊆ ↑(A99N02.triples N)
      from fun _ ht ↦ (mem_filter.mp ht).1))]

#print axioms peak_blocked
#print axioms orientations

open A88N05 (region)
open V04 (size)
open A95N10 (logpos info)

/-- Keep the actual discrepancy of each modulus on the side not used by the
upper estimate. The volume is precisely High100.volume. -/
def volume : ℝ := 0.031549374 * 1.00000000000000000000000000000000001
def reserve (N : ℕ) := ∑ s ∈ modSet N,
  (max 0 (discrepancy N s) - u N s * discrepancy N s)
def unspent (N : ℕ) :=
  reserve N + volume * A94N20.densitySave N +
    rate N * (volume * ((N:ℝ)/log N) - ∑ s ∈ modSet N, u N s * count N s)

theorem capacity (hn : threshold ≤ N) :
    (∑ s ∈ modSet N, u N s * count N s) ≤ volume * ((N:ℝ)/log N) := by
  have hl := logpos hn
  have h := sum_le_sum (s:=modSet N) fun _ hs ↦ A95N10.row hn (mem_filter.mp hs).1
  rw [← mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (High100.volume hn) (by positivity)).trans_eq ?_)
  unfold volume
  ring

theorem unspent_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ unspent N := by
  have h : 0 ≤ reserve N := by
    refine sum_nonneg fun s hs ↦ sub_nonneg.mpr ?_
    have hi := info hn (mem_filter.mp hs).1
    rcases le_total 0 (discrepancy N s) with hu|hu
    · exact (mul_le_of_le_one_left hu hi.2.2.2).trans (le_max_right _ _)
    exact (mul_nonpos_of_nonneg_of_nonpos (B95N20.dp.le.trans hi.2.2.1) hu).trans
      (le_max_left _ _)
  exact add_nonneg (add_nonneg h (mul_nonneg (by norm_num [volume])
    (A94N20.densitySave_nn hn he))) (mul_nonneg (B95N20.rate_nn hn he)
      (sub_nonneg.mpr (capacity hn)))

theorem pay (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, term N x) + unspent N + H N / 10^150 <
      0.252394992000000000010096 * H N := by
  have hr : reserve N + (∑ s ∈ modSet N, u N s * discrepancy N s) ≤ H N / 10^241 := by
    have h := B95N20.transfer hn he (T:=(modSet N).filter fun s ↦ 0 ≤ discrepancy N s)
      (fun _ hs ↦ (mem_filter.mp (mem_filter.mp hs).1).1)
    rw [sum_filter] at h
    rw [reserve,← sum_add_distrib]
    refine le_trans (le_of_eq (sum_congr rfl fun s _ ↦ ?_)) h
    rw [sub_add_cancel]
    split
    · exact max_eq_right (by assumption)
    exact max_eq_left (le_of_not_ge (by assumption))
  have hf : (∑ x ∈ box N, term N x) = ∑ s ∈ modSet N, u N s * bill N s := by
    have h : ∑ s ∈ modSet N, ∑ x ∈ region {s} (A95N10.P N) N, term N x =
        ∑ x ∈ box N, term N x := by
      simpa [A100N02.box] using
        Clip94.fibers N (modSet N) (A95N10.P N) (fun _ ↦ True) (term N)
    rw [← h]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [bill,mul_sum]
    exact sum_congr rfl fun x hx ↦ by
      rw [A95N10.term,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
  unfold discrepancy at hr
  simp only [mul_sub,mul_left_comm (u N _) (rate N),sum_sub_distrib,← mul_sum] at hr
  have ht : volume * A94N20.coeff + 1/10^241 + 1/10^150 <
      0.252394992000000000010096 := by
    norm_num [volume,A94N20.coeff,A94N20.massCap,A94N20.excCap]
  rw [hf]
  unfold unspent
  linarith only [hr,congrArg (fun y : ℝ ↦ volume * y) (A97N05.identity N),
    mul_lt_mul_of_pos_right ht (P13.hpos (above hn))]

def used (N : ℕ) := (core N).biUnion (cells N)
def spill (N : ℕ) := ∑ x ∈ box N \ used N, term N x

theorem used_sub (hn : threshold ≤ N) : used N ⊆ box N := by
  rintro ⟨s,c⟩ hx
  obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hr,e⟩ := mem_filter.mp hx
  obtain ⟨ht,hb⟩ := mem_filter.mp hr
  obtain ⟨hs,hc⟩ := mem_product.mp ht
  change s*c = m at e
  subst m
  have low := (mem_filter.mp hm).2
  have pc := (A95N10.pinfo hn hc).1
  have ls : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (info hn hs).1).1
  have h₁ : size N s + size N c ≤ 1 := by
    unfold size
    rw [← add_div,← log_mul (by exact_mod_cast ls.ne') (by exact_mod_cast pc.ne_zero),
      ← Nat.cast_mul,div_le_iff₀ (logpos hn),one_mul]
    exact log_le_log (Nat.cast_pos.mpr (Nat.mul_pos ls pc.pos)) (Nat.cast_le.mpr hb)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hs,
    fun p hp hd ↦ low p hp (dvd_mul_of_dvd_left hd c),
    by linarith only [h₁,low c pc (dvd_mul_left c s)]⟩,hc⟩,hb⟩

theorem term_nn (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ box N) :
    0 ≤ term N x := by
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  obtain ⟨hs,hc⟩ := mem_product.mp h
  exact A95N10.nn hn (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hs).1,hc⟩,hx⟩)

def relief (N : ℕ) :=
  ((blocked N).card:ℝ) + excess N (core N) + spill N + unspent N

theorem relief_floor (hn : threshold ≤ N) (he : Even N) :
    ((crossed N).card:ℝ) / 2 ≤ relief N := by
  have h : ((crossed N).card:ℝ) ≤ 2 * (blocked N).card := by exact_mod_cast orientations N
  have hs : 0 ≤ spill N := sum_nonneg fun _ hx ↦ term_nn hn (mem_sdiff.mp hx).1
  have hx : 0 ≤ excess N (core N) := B95N20.excess_nn hn (filter_subset _ _)
  unfold relief
  linarith only [h,hs,hx,unspent_nn hn he]

theorem peak_upper (hn : threshold ≤ N) (he : Even N) :
    ((peak N).card:ℝ) + relief N < 0.252394992000000000010096 * H N := by
  have h : spill N + ∑ x ∈ used N, term N x = ∑ x ∈ box N, term N x :=
    sum_sdiff (used_sub hn)
  have ht : ((core N).card:ℝ) + excess N (core N) ≤ ∑ x ∈ used N, term N x :=
    B95N20.subtotal hn (filter_subset _ _)
  unfold relief
  linarith only [peak_blocked hn,h,ht,pay hn he]

#print axioms peak_upper
#print axioms relief_floor

theorem rank_joint (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + (peak N).card + (A95N02.far N).card + B95N09.refund N +
      B95N09.stripBonus N / 2 + relief N <
        3.105817400685369297706616357660792 * H N := by
  linarith only [A100N05.two hn he,peak_upper hn he,P13.hpos (above hn)]

/-- Other negative rows pay once. A crossed ordered row pays half a unit
in each sieve. No exceptional square needs division by a guessed multiplicity. -/
def rest (N : ℕ) := A95N02.other N \ crossed N
def pairCredit (N : ℕ) :=
  (((rest N).card:ℝ) + B90N03.falsePlus N + B90N03.unused N + B95N09.edgeSaving N +
    B95N09.stripBonus N) / 2 + (A93N10.hits N).card + (A95N02.far N).card

theorem crossed_bound (hn : threshold ≤ N) (he : Even N) :
    (((badRows N ∪ peak N).card:ℝ) + (crossed N).card + pairCredit N) <
      3.105817400685369297706616357660792 * H N := by
  have hd : Disjoint (badRows N) (peak N) :=
    (disjoint_bad N).symm.mono_right (filter_subset _ _)
  rw [card_union_of_disjoint hd,Nat.cast_add]
  have hc : ((rest N).card:ℝ) + (crossed N).card = (A95N02.other N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (other_sub hn)
  have hh := rank_joint hn he
  change (B b170 N:ℝ) + _ + _ + _ < _
  unfold B95N09.refund at hh
  unfold pairCredit
  linarith only [hh,hc,relief_floor hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (8.535265028254646207469072 * H N + Rank100.credits N + 18 * relief N -
        A99N13.tailDebt N - A100N02.remainder N) / 18 < (D b170 N:ℝ) := by
  have h := Rank100.rank3 hn he
  rw [A100N02.rank_identity,actual_eq] at h
  linarith only [h,peak_upper hn he]

theorem gain (hn : threshold ≤ N) (he : Even N) :
    8.53526470425464620765080 * H N + 3.23999999999818272e-7 * H N +
      9 * (crossed N).card ≤ 8.535265028254646207469072 * H N + 18 * relief N := by
  linarith only [relief_floor hn he]

#print axioms rank_joint
#print axioms crossed_bound
#print axioms margin
#print axioms gain

open GoldbachBelowTwo.Lower170 (siftInd)
open A99N02 (triples shift label)

/-- The same AP box pays also for some triples below the high cut.
Only cells outside the full three-cell charge of the core are available. -/
def lowCells (N : ℕ) := (box N \ used N).filter fun x ↦ rem N x ∈ central N
def lowMass (N : ℕ) := ∑ x ∈ lowCells N, u N x.1
def rebate (N p : ℕ) := ∑ x ∈ lowCells N with rem N x = p, u N x.1

lemma locate {x : ℕ × ℕ} (hx : x ∈ lowCells N) :
    x ∈ region (A95N10.S N) (A95N10.P N) N ∧
    prod x ∈ B95N20.triples N ∧ prod x ∉ core N := by
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨hb,hu⟩ := mem_sdiff.mp hx
  obtain ⟨h,hN⟩ := mem_filter.mp hb
  obtain ⟨hs,hc⟩ := mem_product.mp h
  have hr : x ∈ region (A95N10.S N) (A95N10.P N) N :=
    mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hs).1,hc⟩,hN⟩
  have hm := (mem_filter.mp hp).2
  change N-(N-prod x) ∈ B95N20.triples N at hm
  change prod x ≤ N at hN
  rw [Nat.sub_sub_self hN] at hm
  refine ⟨hr,hm,fun hcore ↦ hu ?_⟩
  exact mem_biUnion.mpr ⟨prod x,hcore,mem_filter.mpr ⟨hr,rfl⟩⟩

lemma unit_price {x : ℕ × ℕ} (hx : x ∈ lowCells N) : 0.2945 ≤ u N x.1 := by
  have hb := (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hs := (mem_product.mp (mem_filter.mp hb).1).1
  unfold u
  linarith only [(mem_filter.mp hs).2.2]

theorem low_floor (N : ℕ) : 0.2945 * (lowCells N).card ≤ lowMass N := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hx ↦ unit_price hx

theorem low_le (hn : threshold ≤ N) : lowMass N ≤ spill N := by
  have hs : lowCells N ⊆ box N \ used N := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=A95N10.term N) hs
    (fun _ hx _ ↦ term_nn hn (mem_sdiff.mp hx).1))
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hr,hm,_⟩ := locate hx
  have ht : 1 ≤ A90N09.Joint.payment N (A90N09.Joint.weight N) x := by
    refine le_trans ?_ (A90N09.Joint.Flex.dominates _ _ hn hr)
    change 1 ≤ siftInd (A90N09.Joint.cutPrimes N) (N-prod x)
    rw [siftInd,ite_eq_left (mem_filter.mp hm).2.2.2.2]
  exact le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 0.2945).trans (unit_price hx)) ht

theorem low_image {x : ℕ × ℕ} (hx : x ∈ lowCells N) :
    rem N x ∈ (triples N \ actual N).image (shift N) := by
  have hp := (mem_filter.mp hx).2
  obtain ⟨t,ht,he⟩ := A99N02.ordered (mem_filter.mp hp).1
  refine mem_image.mpr ⟨t,mem_sdiff.mpr ⟨ht,?_⟩,he⟩
  intro ha
  have hc := (mem_filter.mp (mem_filter.mp ha).2).2
  rw [he] at hc
  have hn := (mem_filter.mp (locate hx).1).2
  change Sift.cut 0.2945 N (N-(N-prod x)) at hc
  change prod x ≤ N at hn
  rw [Nat.sub_sub_self hn] at hc
  obtain ⟨_,hm,ho⟩ := locate hx
  have hpos := (mem_Ioo.mp (mem_filter.mp hm).1).1
  exact ho (mem_filter.mpr ⟨hm,fun q hq hd ↦ hc.2 q (hq.mem_primeFactors hd (by omega))⟩)

theorem low_eq (N : ℕ) :
    (∑ t ∈ triples N \ actual N, rebate N (shift N t)) = lowMass N := by
  have hf := sum_fiberwise_of_maps_to (s:=lowCells N)
    (t:=(triples N \ actual N).image (shift N)) (g:=rem N)
    (fun _ hx ↦ low_image hx) (fun x ↦ u N x.1)
  rw [sum_image (A99N02.unique.mono (show (↑(triples N \ actual N) : Set A99N02.Triple) ⊆
    ↑(triples N) from fun _ ht ↦ (mem_sdiff.mp ht).1))] at hf
  exact hf

/-- Signed cost on the actual remaining prime triples. The cell credit is
kept even if the original tariff on that triple was already small. -/
def net (N : ℕ) := ∑ t ∈ triples N \ actual N,
  (A99N02.weight (label N t) - 18 * rebate N (shift N t))

theorem net_eq (N : ℕ) : net N = A100N02.remainder N - 18 * lowMass N := by
  rw [net,sum_sub_distrib,← mul_sum,low_eq]
  rfl

theorem net_bound (N : ℕ) :
    net N + 5.301 * (lowCells N).card ≤ A100N02.remainder N := by
  rw [net_eq]
  linarith only [low_floor N]

def kept (N : ℕ) := ((blocked N).card:ℝ) + excess N (core N) + unspent N

theorem kept_floor (hn : threshold ≤ N) (he : Even N) :
    ((crossed N).card:ℝ) / 2 ≤ kept N := by
  have h : ((crossed N).card:ℝ) ≤ 2 * (blocked N).card := by exact_mod_cast orientations N
  have hx : 0 ≤ excess N (core N) := B95N20.excess_nn hn (filter_subset _ _)
  unfold kept
  linarith only [h,hx,unspent_nn hn he]

theorem net_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (8.535265028254646207469072 * H N + Rank100.credits N + 18 * kept N -
        A99N13.tailDebt N - net N) / 18 < (D b170 N:ℝ) := by
  have h := margin hn he
  unfold relief at h
  rw [net_eq]
  unfold kept
  linarith only [h,low_le hn]

#print axioms low_le
#print axioms low_eq
#print axioms net_bound
#print axioms net_margin

/-- This set can be counted without testing any sieve coefficients. -/
theorem crossed_eq (N : ℕ) :
    crossed N = (B90N03.domain N).filter fun x ↦ rem N x ∈ core N := by
  ext x
  constructor
  · intro hx
    obtain ⟨h,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,hx⟩
  intro hx
  obtain ⟨hd,hc⟩ := mem_filter.mp hx
  obtain ⟨hm,hcut⟩ := mem_filter.mp hc
  have h3 := (mem_filter.mp hm).2.2.1
  have hp : ¬ (rem N x).Prime := by
    intro hp
    simp [Nat.primeFactorsList_prime hp] at h3
  have hk : ¬ B90N03.plus (rem N x) := by norm_num [B90N03.plus,h3]
  have hh : B90N03.test N x = 1 := by
    rw [B90N03.test,siftInd]
    apply ite_eq_left
    intro t ht hdiv
    obtain ⟨ht,hl,_⟩ := mem_filter.mp ht
    have h := hcut t (mem_filter.mp ht).2 hdiv
    change size N t < 0.16666666666666666666 at hl
    linarith only [h,hl]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hd,
    fun h ↦ hp (mem_filter.mp h).2⟩,hk,hh⟩,hc⟩

/-- Improvement in the numerator of the High100 estimate, keeping its
original credits unchanged. -/
theorem saving (hn : threshold ≤ N) (he : Even N) :
    8.53526470425464620765080 * H N - A100N02.remainder N +
      3.23999999999818272e-7 * H N + 9 * (crossed N).card + 5.301 * (lowCells N).card ≤
      8.535265028254646207469072 * H N + 18 * kept N - net N := by
  linarith only [kept_floor hn he,net_bound N]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    A99N13.tailDebt N + net N ≤
      8.535265028254646207469072 * H N + Rank100.credits N + 18 * kept N) : Statement312 := by
  intro N he hn
  linarith only [net_margin hn he,h N he hn]

#print axioms crossed_eq
#print axioms saving
#print axioms article

/-- Recover the unique factor below 0.2945. All prime divisors of the
two-factor modulus are above the cut. -/
lemma recover_low (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ lowCells N)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ prod x) (hs : size N q < 0.2945) :
    q = x.2 := by
  have hb := (mem_sdiff.mp (mem_filter.mp hx).1).1
  obtain ⟨ha,hc⟩ := mem_product.mp (mem_filter.mp hb).1
  rcases hq.dvd_mul.mp hd with h|h
  · exact False.elim (hs.not_ge ((mem_filter.mp ha).2.1 q hq h))
  exact (Nat.prime_dvd_prime_iff_eq hq (A95N10.pinfo hn hc).1).mp h

theorem injective (hn : threshold ≤ N) : Set.InjOn (rem N) (lowCells N) := by
  intro x hx y hy he
  obtain ⟨hr,hm,ho⟩ := locate hx
  have hxN : prod x ≤ N := (mem_filter.mp hr).2
  have hyN : prod y ≤ N := (mem_filter.mp (locate hy).1).2
  change N-prod x = N-prod y at he
  have e : prod x = prod y := by omega
  have hlow : ¬ ∀ q : ℕ, q.Prime → q ∣ prod x → 0.2945 ≤ size N q :=
    fun h ↦ ho (mem_filter.mpr ⟨hm,h⟩)
  push Not at hlow
  obtain ⟨q,hq,hd,hs⟩ := hlow
  have ex := recover_low hn hx hq hd hs
  have ey := recover_low hn hy hq (e ▸ hd) hs
  unfold prod at e
  rw [← ex,← ey] at e
  exact Prod.ext (Nat.mul_right_cancel hq.pos e) (ex.symm.trans ey)

def lowPrimes (N : ℕ) := (lowCells N).image (rem N)

theorem low_sub (N : ℕ) : lowPrimes N ⊆ central N \ (badRows N ∪ peak N) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  have hc := (mem_filter.mp hx).2
  refine mem_sdiff.mpr ⟨hc,?_⟩
  intro h
  rcases mem_union.mp h with hb|hp
  · exact disjoint_left.mp (disjoint_bad N) (mem_filter.mp hc).1 hb
  obtain ⟨t,ht,e⟩ := mem_image.mp (low_image hx)
  exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,e ▸ hp⟩)

/-- Distinct prime counts in the two disjoint sectors. The extra low-prime
term uses only cells excluded from the high charge. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + (peak N).card + 0.2945 * (lowPrimes N).card +
      (crossed N).card + pairCredit N <
        3.105817400685369297706616357660792 * H N := by
  rw [lowPrimes,card_image_of_injOn (injective hn)]
  have h := rank_joint hn he
  have hc : ((rest N).card:ℝ) + (crossed N).card = (A95N02.other N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (other_sub hn)
  have hk := kept_floor hn he
  unfold kept at hk
  unfold B95N09.refund relief at h
  unfold pairCredit
  linarith only [h,hc,hk,low_floor N,low_le hn]

theorem explicit_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (8.535265028254646207469072 * H N + Rank100.credits N +
        9 * (crossed N).card + 5.301 * (lowPrimes N).card -
        A99N13.tailDebt N - A100N02.remainder N) / 18 < (D b170 N:ℝ) := by
  rw [lowPrimes,card_image_of_injOn (injective hn)]
  linarith only [net_margin hn he,saving hn he]

#print axioms injective
#print axioms low_sub
#print axioms joint
#print axioms explicit_margin

/-- Extend the joint estimate to the entire central set, without imposing
the high cut on any of the three factors. -/
def allCross (N : ℕ) :=
  (A95N02.other N).filter fun x ↦ rem N x ∈ B95N20.triples N

theorem crossed_sub (hn : threshold ≤ N) : crossed N ⊆ allCross N :=
  fun _ hx ↦ mem_filter.mpr ⟨other_sub hn hx,(mem_filter.mp (mem_filter.mp hx).2).1⟩

theorem all_orientations (N : ℕ) :
    (allCross N).card ≤ 2 * ((Square94.part N 3).card + (A100N05.compositeRows N).card) := by
  let T := Square94.part N 3 ∪ A100N05.compositeRows N
  have aux {a b : ℕ} (h : (a,b) ∈ allCross N) :
      a.Prime ∧ b.Prime ∧ a*b ≤ N ∧ N-a*b ∈ T := by
    obtain ⟨ho,ht⟩ := mem_filter.mp h
    have hm := (mem_sdiff.mp ho).1
    obtain ⟨hab,hN⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hm).1).1
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have pa := (mem_filter.mp ha).2.1
    have pb := (mem_filter.mp hb).2.1
    change a*b ≤ N at hN
    refine ⟨pa,pb,hN,?_⟩
    by_cases hh : N-a*b ∈ Square94.part N 3
    · exact mem_union_left _ hh
    refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,hh⟩,?_⟩)
    rw [Nat.sub_sub_self hN]
    exact Nat.not_prime_mul pa.ne_one pb.ne_one
  have hi : (allCross N).card ≤ (T ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn (fun x ↦ (rem N x,decide (x.1 < x.2))) ?_ ?_
    · rintro ⟨a,b⟩ hx
      exact mem_product.mpr ⟨(aux hx).2.2.2,mem_univ _⟩
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy e
    obtain ⟨pa,pb,hx,_⟩ := aux hx
    obtain ⟨pc,pd,hy,_⟩ := aux hy
    have he : N-a*b = N-c*d := congrArg Prod.fst e
    have hd : decide (a<b) = decide (c<d) := congrArg Prod.snd e
    have hu : a < b ↔ c < d := by simpa using hd
    rcases A92N01.same_product pa pb pc pd (by omega) with h|h <;>
      apply Prod.ext <;> dsimp <;> omega
  rw [card_product,card_univ,Fintype.card_bool,mul_comm] at hi
  exact hi.trans (Nat.mul_le_mul_left 2 (card_union_le _ _))

def allRefund (N : ℕ) :=
  ((((A95N02.other N \ allCross N).card:ℝ) + B90N03.falsePlus N + B90N03.unused N +
    B95N09.edgeSaving N + B95N09.stripBonus N) / 2 + (A93N10.hits N).card +
    (A95N02.far N).card) + A96N10.lost N + (B95N20.saving N - A97N05.freed * H N) +
    excess N (B95N20.triples N) + A96N10.extra N

theorem central_joint (hn : threshold ≤ N) (he : Even N) :
    ((badRows N ∪ central N).card:ℝ) + (allCross N).card + allRefund N <
      8.322877920731041514168139734791754931672573 * H N := by
  have hd : Disjoint (badRows N) (central N) :=
    (disjoint_bad N).symm.mono_right (filter_subset _ _)
  rw [card_union_of_disjoint hd,Nat.cast_add]
  have hi : ((allCross N).card:ℝ) ≤
      2 * (((Square94.part N 3).card:ℝ) + (A100N05.compositeRows N).card) := by
    exact_mod_cast all_orientations N
  have hc : ((A95N02.other N \ allCross N).card:ℝ) + (allCross N).card =
      (A95N02.other N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card
      (show allCross N ⊆ A95N02.other N from filter_subset _ _)
  have h := A100N05.two hn he
  have ht := A100N05.joint3 hn he
  unfold B95N09.refund at h
  unfold A100N05.returns3 at ht
  change (B b170 N:ℝ) + _ + _ + _ < _
  unfold allRefund
  linarith only [h,hi,hc,ht,P13.hpos (above hn)]

#print axioms central_joint

/-- Interface for a joint AP bound. Both gross sums are still unpriced.
No volume, density or strip refund has been spent on this side. -/
def gross (N : ℕ) := A95N08.gross N / 2 + ∑ x ∈ box N, A95N10.term N x

def unpaid (N : ℕ) :=
  (((rest N).card:ℝ) + B90N03.falsePlus N + B90N03.unused N) / 2 +
    (A93N10.hits N).card + (A95N02.far N).card + excess N (core N)

theorem before_transfer (hn : threshold ≤ N) :
    (B b170 N:ℝ) + (peak N).card + lowMass N + (crossed N).card + unpaid N ≤
      gross N + A93N10.defect N + H N / 10^150 := by
  have hc : ((rest N).card:ℝ) + (crossed N).card = (A95N02.other N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (other_sub hn)
  have ho : ((crossed N).card:ℝ) ≤ 2 * (blocked N).card := by exact_mod_cast orientations N
  have h : spill N + ∑ x ∈ used N, A95N10.term N x = ∑ x ∈ box N, A95N10.term N x :=
    sum_sdiff (used_sub hn)
  have ht : ((core N).card:ℝ) + excess N (core N) ≤ ∑ x ∈ used N, A95N10.term N x :=
    B95N20.subtotal hn (filter_subset _ _)
  unfold unpaid gross
  linarith only [h,ht,hc,ho,peak_blocked hn,low_le hn,A95N08.gross_eq hn,
    A95N02.account hn,A93N10.bad_exact hn]

#print axioms before_transfer
end Article169.A101N05
