import Close84
import B81N14
import A81N01

/-! Recover the unused ordered incidences on the .22808 short window.
We take the first two small strips at actual multiplicity and retain
the surplus of the common projection only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.A85N07
open Finset Sift Charge55 Window78
open A79N16 (debit fee_nn orient lower_error)
open A80N14 (leftTotal cornerGain)
open A80N14.Exclusion (released)
open A79N08 (earlyPrice shortChoice)
open A80N03 (losses)
open private Article169.A81N16.short_raw Article169.A81N16.buffer
  Article169.A81N16.booked Article169.A81N16.paid Article169.A81N16.through216
  Article169.A81N16.second_saved Article169.A81N16.qsmall from A81N16
open private Article169.B81N14.panel_strip Article169.B81N14.strip_upper from B81N14
open private Article169.Next75A01.split from Next75A01
open private Article169.A80N16.floor from A80N16
open private Article169.A80N14.Exclusion.aggregate from A80N14
open private Article169.A77N16.loss Article169.A77N16.loss_nn
  Article169.A77N16.shared Article169.A77N16.shared_nn Article169.A77N16.exact0 from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.R71A12.family from R71A12
open private Article169.A76N13.family from A76N13
variable {N : ℕ}

private theorem early (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N +
      Panel74.unused N + A81N14.saved N + Next75A01.missed N 0.1345 ≤
      R66A12.bill N (R70A04.price N) + Next75A18.tailFrom N 0.1345 +
        0.011396420801652 * H N + (100/1698) * Anchor57.loss N 1 +
          (149/1698) * Anchor57.loss N 2 := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  rw [Article169.Next75A01.split N (by norm_num)] at h
  unfold Panel74.tail at h
  unfold A81N14.saved A81N14.overcharge losses A80N03.before
  rw [← sum_filter_add_sum_filter_not (R70A01.panel N)
    (fun x => V04.size N x.2 < 0.1165)]
  simp only [mul_sub,sum_sub_distrib]
  linarith only [h,Article169.B81N14.panel_strip hn he,Article169.B81N14.strip_upper hn he,
    Article169.A81N16.second_saved hn he]

/-- Direct debit on the two ranks. This returns the early losses and
all ordered quotients outside rank three, including the unpaid tail. -/
theorem remaining (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N +
      Panel74.unused N + A81N14.saved N + leftTotal N + cornerGain N +
      A78N03.credit N 0.22808 + shortChoice N ≤
      Strip77.rest N + Rank75.credit N + 0.10597 * Next75A15.singlePairs N +
      0.627761148527762 * H N + Article169.A81N16.paid N + (41/1698)*Anchor57.loss N 1 := by
  have hs := A79N08.net_split N (by norm_num : (0.216:ℝ) ≤ 0.222)
    (by norm_num : (0.222:ℝ) ≤ 0.22808)
  rw [A79N08.net_short hn] at hs
  unfold A79N08.net Middle76.charge at hs
  have hx : Next75A18.tailFrom N 0.216 =
      (∑ x ∈ Middle76.region N, Panel74.residue N x * BP03.orderedActual N x) +
        A78N05.corner N :=
    A78N05.exact_ordered N (by norm_num [A77N08.Valid] : A77N08.Valid 0.216)
  unfold cornerGain shortChoice A79N08.increment Article169.A81N16.paid
  linarith only [hs,hx,early hn he,Article169.A81N16.through216 hn he,A80N14.all_cuts hn he]

#print axioms remaining

/-- Keep the actual difference between the quartic upper estimate and
the measured incidence. -/
def quartic (N : ℕ) := 4 * (0.0018127252336441469372391 * H N +
    1.00000000000001 * A79N16.fee N 4 - Quartic70.fourth N)

/-- The mixed loss has already been debited twice in the short bound. -/
def cubic (N : ℕ) := 3 * (Base58.triples N + 1.00000000000001 * A79N16.fee N 3 -
    0.00749985724539 * (H N + 0.99999999999 * (H N / Real.log N))) -
    2 * Article169.A77N16.shared N

theorem moment_returns (hn : threshold ≤ N) (he : Even N) :
    4.00000000000004 * A81N18.Reserve.spare N ≤ quartic N ∧
    Article169.A77N16.shared N + 3 * A81N18.Reserve.third N ≤ cubic N := by
  unfold quartic cubic A81N18.Reserve.spare
  constructor
  · linarith only [A81N18.Reserve.fourth_sharp hn he]
  linarith only [Article169.A77N16.exact0 hn he,A81N18.Reserve.third_joint hn he]

/-- Evaluate the two ranks before they are projected onto the paid
strips. In particular no upper estimate of the fourth moment is needed. -/
private theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / Real.log N) +
      3 * Base58.triples N - debit N - 0.6142 * Article169.A77N16.shared N -
      (R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + Panel74.surplus N + Panel74.unused N) +
      0.000244380801652 * H N + (41/1698) * Anchor57.loss N 1 +
      Rank75.credit N + 0.10597 * Next75A15.singlePairs N +
      A78N16.rebate N + orient N + released N + Article169.A81N16.booked N + quartic N <
      ((Band59.short N).card:ℝ) := by
  have ha := Article169.A81N16.short_raw hn he
  unfold Finish67.charge at ha
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold debit Article169.A77N16.shared Article169.A81N16.booked Rank75.credit quartic
  linarith only [ha,Article169.A80N14.Exclusion.aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),A79N16.lower011 hn he,
    P13.hpos (above hn),hq,Article169.A81N16.qsmall hn,
    Article169.A77N16.loss_nn N (Article169.R71A12.family N)]

/-- The signed short inequality before charging any layer at its worst price. -/
theorem exact_short (hn : threshold ≤ N) (he : Even N) :
    0.00243795465938234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      A80N16.shortBill N - shortNet N + A81N16.kept N + A81N14.saved N +
      shortChoice N + orient N + Article169.A81N16.booked N - Article169.A81N16.paid N +
      quartic N + cubic N < ((Band59.short N).card:ℝ) := by
  unfold A80N16.shortBill shortNet shortCredit A78N16.saved A81N16.kept cubic
  linarith only [raw hn he,remaining hn he,
    div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)]

/-- The fourth layer is the only one charged at four. The last summand
also returns every modulus outside the four layers. -/
def layers (N : ℕ) :=
  3 * A79N16.fee N 1 + 0.777 * A79N16.fee N 2 + 0.99997 * A79N16.fee N 3 +
    4 * (totalErr N - (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3 + A79N16.fee N 4))

theorem layers_nn (N : ℕ) : 0 ≤ layers N := by
  unfold layers
  linarith only [A79N16.split_error N,fee_nn N 1,fee_nn N 2,fee_nn N 3]

def fixedGain (N : ℕ) :=
  0.277 * orient N + 0.5 * A78N15.pairBudget N + 0.723 * A79N16.fee N 2

def movingGain (N : ℕ) :=
  orient N + A79N08.returned N + 0.59285 * A79N16.fee N 2 - 0.679000000000679 * totalErr N

def gain (N : ℕ) := shortChoice N + max (fixedGain N) (movingGain N)

theorem allocation (hn : threshold ≤ N) (he : Even N) :
    A80N16.shortBill N + layers N + gain N + Article169.A81N16.paid N ≤
      4.00000000000004 * totalErr N + shortChoice N + orient N + Article169.A81N16.booked N := by
  unfold gain fixedGain movingGain A80N16.shortBill debit layers
  rw [add_max,add_max,max_add]
  apply max_le
  · linarith only [A81N16.fixed hn he,A79N16.split_error N,fee_nn N 1,fee_nn N 2,
      fee_nn N 3,fee_nn N 4]
  linarith only [A81N16.moving hn he,A79N16.split_error N,fee_nn N 1,fee_nn N 2,
    fee_nn N 3,fee_nn N 4]

def refund (N : ℕ) := gain N + A81N16.kept N + layers N + quartic N + cubic N + A81N14.saved N

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.00243795465938234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - shortNet N + refund N < ((Band59.short N).card:ℝ) := by
  unfold refund
  linarith only [exact_short hn he,allocation hn he]

#print axioms moment_returns
#print axioms raw
#print axioms exact_short
#print axioms allocation
#print axioms short

open Base59 Anchor57
open R66A13 (both)
open private Article169.A81N14.transpose Article169.A81N14.left_eq Article169.A81N14.surv
  Article169.A81N14.side_low Article169.A81N14.toll_nn Article169.A81N14.cap_pos
  Article169.A81N14.actual_sub from A81N14
open private Article169.A80N14.Exclusion.narrow from A80N14
open private Article169.R66A12.hit from R66A12
open private Article169.A80N03.key_panel from A80N03
variable {p q j : ℕ}

def legacy (N : ℕ) := 0.13074*((Side75A15.collisions N).card:ℝ) +
  0.10597*Next75A15.singlePairs N + A81N14.shortfall N + 0.00000017077*H N +
  max 0 (A77N03.Left.base N - 0.076584186333421*H N) +
  (409/566)*B76N08.error N + A78N03.credit N 0.222 + Window78.shortCredit N

theorem transpose_short (hn : threshold ≤ N) :
    shortNet N - A81N16.kept N - A81N14.saved N =
      A81N14.signed N - A81N14.unused N + A81N14.multi N - legacy N -
        A79N08.bill N 0.222 0.22808 := by
  have hs := A79N08.net_split N (by norm_num : (0.216:ℝ) ≤ 0.222)
    (by norm_num : (0.222:ℝ) ≤ 0.22808)
  rw [A79N08.net_pair hn,A79N08.net_short hn] at hs
  unfold Pair77.rest A77N08.remaining Rank75.credit at hs
  have ht := Article169.A81N14.transpose hn
  unfold A78N05.ordered A81N14.misses at ht
  unfold shortNet A81N16.kept A80N14.Exclusion.released A80N14.cornerGain A81N14.multi legacy
  linarith only [hs,ht,Article169.A81N14.left_eq N]

def strip (N : ℕ) := A79N08.slice N 0.222 0.22808
def extra (N p : ℕ) := ∑ x ∈ strip N,
  if modulus {x.1,x.2} ∣ N-p then A79N08.weight N x else 0
def row (N p : ℕ) := A81N14.row N p - extra N p
def unused (N : ℕ) := A81N14.unused N + (∑ p ∈ V20.survivors N \ both N, extra N p) +
  A78N03.refund N (strip N)

private theorem weight_nn (N : ℕ) (x : ℕ × ℕ) : 0 ≤ A79N08.weight N x :=
  add_nonneg (div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))) (le_max_left _ _)

theorem extra_nn (N p : ℕ) : 0 ≤ extra N p :=
  sum_nonneg fun x _ => ite_nonneg (weight_nn N x) le_rfl

theorem unused_nn (N : ℕ) : 0 ≤ unused N :=
  add_nonneg (add_nonneg (A81N14.unused_nn N) (sum_nonneg fun p _ => extra_nn N p))
    (A78N03.refund_nonneg N _)

theorem reindex (N : ℕ) :
    (∑ p ∈ V20.survivors N, extra N p) + A78N03.refund N (strip N) =
      A79N08.bill N 0.222 0.22808 := by
  unfold extra A78N03.refund A79N08.bill strip
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_add,Anchor57.actual,← Prime55.count_eq,S14.count,← sum_filter,sum_const,nsmul_eq_mul]
  unfold A79N08.weight
  ring

def positive (N : ℕ) := (both N).filter fun p => 0 < row N p
def owed (N : ℕ) := ∑ p ∈ positive N, row N p
def negative (N : ℕ) := ∑ p ∈ both N, max 0 (-row N p)

theorem exact_net (hn : threshold ≤ N) :
    shortNet N - A81N16.kept N - A81N14.saved N + negative N + unused N + legacy N =
      owed N + A81N14.multi N := by
  have hu := sum_sdiff (f := extra N) (show both N ⊆ V20.survivors N from
    fun _ hp => Article169.A81N14.surv hp)
  have heq : (∑ p ∈ both N, row N p) + negative N = owed N := by
    rw [negative,← sum_add_distrib,owed,positive,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [max_eq_left (by linarith)]
      ring
    rw [max_eq_right (by linarith)]
    ring
  rw [transpose_short hn]
  unfold unused A81N14.signed
  unfold row at heq
  rw [sum_sub_distrib] at heq
  linarith only [hu,heq,reindex N]

#print axioms exact_net

/-- The missing strip is paid at full price. Every other side on
the same row is a genuine return, even when the first side is repeated. -/
theorem strip_paid (hp : p ∈ active N j) (hq : q ∈ rest N p)
    (hl : 0.222 ≤ V04.size N q) (hu : V04.size N q < 0.22808) :
    row N p + (∑ t ∈ (rest N p).erase q, A81N14.toll N p t) ≤ 0 := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (BP01.active_data hp).2.2
  have hr' : r ∈ start N p := by simp [hr]
  obtain ⟨hm,hd⟩ := Article169.R66A12.hit hp hr' hq (Article169.A81N14.side_low hp hq)
    (by linarith only [hu])
  have ht : (r,q) ∈ A79N01.keys N := by
    refine mem_filter.mpr ⟨hm,?_⟩
    unfold R70A04.price R70A04.share R66A12.high
    dsimp only
    rw [max_eq_left (show V04.size N q - 0.2945 ≤ 0 by linarith only [hu])]
    exact div_pos (lt_max_of_lt_right (by norm_num))
      (add_pos_of_pos_of_nonneg (by norm_num)
        (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))
  have hk : (r,q) ∈ strip N := mem_filter.mpr ⟨Article169.A80N03.key_panel ht,hl,hu⟩
  have hpay : A79N08.weight N (r,q) ≤ extra N p := by
    have h := single_le_sum (f := fun x : ℕ × ℕ =>
      if modulus {x.1,x.2} ∣ N-p then A79N08.weight N x else 0)
      (fun x _ => ite_nonneg (weight_nn N x) le_rfl) hk
    dsimp only at h
    rw [ite_eq_left hd] at h
    exact h
  have hpos := Article169.A81N14.cap_pos N p
  rw [R66A11.cap,hr,sum_singleton] at hpos
  have hfee : R70A01.fee N (r,q) = 1 - Base57.pay N q / R66A11.cap N p := by
    unfold R70A01.fee BN11.price
    dsimp only
    rw [R66A11.cap,hr,sum_singleton,sub_div,div_self hpos.ne']
  have htoll : A81N14.toll N p q = Base57.pay N q / R66A11.cap N p := by
    rw [A81N14.toll,ite_eq_right (by linarith only [hl] : ¬ V04.size N q < 0.1953125),
      ite_eq_right hl.not_gt]
  rw [row,A81N14.row,← add_sum_erase _ _ hq,htoll]
  unfold A79N08.weight Panel74.residue at hpay
  linarith only [hfee,hpay,le_max_right (0:ℝ) (R70A01.fee N (r,q) - R70A04.price N (r,q))]

theorem supported (hp : p ∈ positive N) :
    p ∈ A81N14.rough N ∪ A81N14.edge N ∧
      ∀ q ∈ rest N p, V04.size N q < 0.1953125 ∨ 0.22808 ≤ V04.size N q := by
  obtain ⟨hb,hr⟩ := mem_filter.mp hp
  have hold := hr.trans_le (show row N p ≤ A81N14.row N p from sub_le_self _ (extra_nn N p))
  refine ⟨(A81N14.supported (Article169.A81N14.actual_sub hb) hold).2,fun q hq => ?_⟩
  by_contra! hh
  have hl : 0.222 ≤ V04.size N q :=
    le_of_not_gt fun h => hold.not_ge (A81N14.central_free hq hh.1 h)
  have h0 : 0 ≤ ∑ t ∈ (rest N p).erase q, A81N14.toll N p t :=
    sum_nonneg fun t _ => Article169.A81N14.toll_nn N p t
  rcases mem_union.mp hb with h|h <;> linarith only [hr,h0,strip_paid h hq hl hh.2]

#print axioms strip_paid
#print axioms supported

open private Article169.B76N16.sides Article169.B76N16.bounds from B76N16
local notation "sideSet" => Article169.B76N16.sides

theorem narrow_bound (N p : ℕ) :
    Article169.A80N14.Exclusion.narrow N p ≤
      0.370395243 * (start N p).card * (sideSet N p).card := by
  have hr (r : ℕ) (hr : r ∈ start N p) (q : ℕ) (_hq : q ∈ sideSet N p) :
      R70A04.price N (r,q) ≤ 0.370395243 := by
    have hl := (BM19.start_size hr).1
    unfold ordinary at hl
    unfold R70A04.price R70A04.share R66A12.high
    dsimp only
    rw [div_le_iff₀ (by linarith only [hl] : (0:ℝ) < 0.178 + V04.size N r)]
    have h0 := le_max_left (0:ℝ) (V04.size N q - 0.2945)
    exact max_le (by linarith only [hl]) (by linarith only [hl,h0])
  refine (sum_le_sum (s := start N p) fun r h => sum_le_sum (s := sideSet N p) (hr r h)).trans ?_
  simp only [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

open private Article169.B76N16.data Article169.B76N16.limits
  Article169.B76N16.sizes Article169.B76N16.Y from B76N16

/-- A side outside label one costs at least .0145 more in logarithmic size. -/
theorem geometry (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.087 * ((start N p).card:ℝ) + 0.1195 * (sideSet N p).card ≤
      1 + 0.0145 * (BQ16.countAt N p 1:ℝ) := by
  let s := (sideSet N p).filter fun q => Tables.level N q = 1
  have hsub : s ⊆ (J12a.band N 1).filter fun q => q ∣ N-p := by
    intro q hq
    obtain ⟨h,l⟩ := mem_filter.mp hq
    obtain ⟨a,b,_⟩ := Article169.B76N16.data h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,l⟩,b⟩
  have hc : (s.card:ℝ) ≤ BQ16.countAt N p 1 := Nat.cast_le.mpr (card_le_card hsub)
  have hr := sum_le_sum (s := start N p) fun r hr => (BM19.start_size hr).1
  have hq : ∀ q ∈ sideSet N p, (0.1195:ℝ) ≤ V04.size N q +
      (if Tables.level N q = 1 then 0.0145 else 0) := by
    intro q hq
    split_ifs with h
    · linarith only [(Article169.B76N16.limits hq).1]
    have hl := (Article169.B76N16.data hq).2.2.1
    have hu := (V18.le_level_iff (N := N) (q := q) (j := 2) (by decide) (by decide)).mp
      (show 2 ≤ Tables.level N q by omega)
    change (((239/2000:ℚ):ℝ)) ≤ V04.size N q at hu
    norm_num at hu
    linarith only [hu]
  have hs := sum_le_sum hq
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul] at hs
  rw [sum_const,nsmul_eq_mul,ordinary] at hr
  have h := Article169.B76N16.sizes hn hp
  unfold Article169.B76N16.Y at h
  dsimp only [s] at hc
  linarith only [h,hr,hs,hc,Nat.cast_nonneg (α := ℝ) (start N p).card]

def rate (k j v : ℕ) : ℝ :=
  if k = 3 then 0.316185729*j else if k = 4 then 1.481580972*j - 0.20*v
  else if k = 5 then 1.851976215*j else 0

def high (k : ℕ) : ℝ := if 6 ≤ k then 0.110514168 else 0

theorem tariff {k j v : ℕ} (hne : k ≠ 1) (hb : 100*k+120*j ≤ 1148) :
    0.370395243 * k * (j:ℝ) + 0.319209514 * (if k = 2 then (j:ℝ) else 0) +
        high k ≤ A78N16.refund k j v + rate k j v := by
  have hk : k ≤ 11 := by omega
  have ht : (j:ℝ) ≤ ((1148-100*k)/120 : ℕ) :=
    by exact_mod_cast (show j ≤ (1148-100*k)/120 by omega)
  interval_cases k <;> try contradiction
  all_goals norm_num [rate,high,A78N16.refund,Nat.choose] at ht ⊢
  all_goals (first | linarith | (rw [show j = 0 from ht]; norm_num) | (have hu : (j:ℝ) ≤ _ := Nat.cast_le.mpr ht; push_cast at hu; linarith))

theorem rate_cap {k j v : ℕ} (hb : 100*k+120*j ≤ 1148)
    (hg : 0.087 * (k:ℝ) + 0.1195 * j ≤ 1 + 0.0145 * v) :
    rate k j v ≤ 2.213300103 * (k.choose 3:ℝ) := by
  by_cases h3 : k = 3
  · subst k
    have hj : (j:ℝ) ≤ 7 := by exact_mod_cast (show j ≤ 7 by omega)
    norm_num [rate,Nat.choose]
    linarith only [hj]
  by_cases h4 : k = 4
  · subst k
    have hj : (j:ℝ) ≤ 6 := by exact_mod_cast (show j ≤ 6 by omega)
    norm_num [rate,Nat.choose] at hg ⊢
    linarith only [hg,Nat.cast_nonneg (α := ℝ) v,hj]
  by_cases h5 : k = 5
  · subst k
    have hj : (j:ℝ) ≤ 5 := by exact_mod_cast (show j ≤ 5 by omega)
    norm_num [rate,Nat.choose]
    linarith only [hj]
  rw [rate,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5]
  positivity

def load (N : ℕ) := ∑ p ∈ A81N01.multi N,
  rate (start N p).card (sideSet N p).card (BQ16.countAt N p 1)
def highReturn (N : ℕ) := ∑ p ∈ A81N01.multi N, high (start N p).card

private theorem sub_multi (N : ℕ) : A81N01.multi N ⊆ V20.survivors N :=
  fun _ hp => (mem_inter.mp (mem_sdiff.mp hp).1).1

theorem multi_price (hn : threshold ≤ N) :
    A81N14.multi N + 0.319209514 * A81N01.two N + highReturn N ≤ A78N16.rebate N + load N := by
  change (∑ p ∈ A81N01.multi N, Article169.A80N14.Exclusion.narrow N p) + _ + _ ≤
    (∑ p ∈ A81N01.multi N, A78N16.refund (start N p).card (sideSet N p).card (BQ16.countAt N p 1)) + _
  rw [A81N01.two,highReturn,load,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hne : (start N p).card ≠ 1 :=
    fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  exact (add_le_add (add_le_add (narrow_bound N p) le_rfl) le_rfl).trans
    (tariff hne (Article169.B76N16.bounds hn (sub_multi N hp)).1)

theorem load_cap (hn : threshold ≤ N) :
    load N ≤ 2.213300103 * Base58.triples N := by
  have hs : (∑ p ∈ A81N01.multi N, ((start N p).card.choose 3:ℝ)) ≤ Base58.triples N :=
    sum_le_sum_of_subset_of_nonneg (sub_multi N) (fun _ _ _ => Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num))
  rw [load,mul_sum]
  exact sum_le_sum fun p hp => rate_cap (Article169.B76N16.bounds hn (sub_multi N hp)).1
    (geometry hn (sub_multi N hp))

#print axioms geometry
#print axioms multi_price
#print axioms load_cap

/-- The old rebate has been used on the multiple anchors exactly once. -/
def receipts (N : ℕ) := negative N + unused N + (legacy N - A78N16.rebate N) +
  0.319209514 * A81N01.two N + highReturn N + gain N + layers N + quartic N + cubic N
def residual (N : ℕ) := owed N + load N - receipts N

theorem net_bound (hn : threshold ≤ N) :
    shortNet N - refund N ≤ residual N := by
  unfold refund residual receipts
  linarith only [exact_net hn,multi_price hn]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.00243451540138234 * H N + 0.63745000412080076 * (H N / Real.log N) -
      4.00000000000004 * totalErr N - residual N <
        (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N := by
  have hc : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := Nat.cast_le.mpr
    (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170]))
  linarith only [hc,short hn he,net_bound hn]

theorem plain (hn : threshold ≤ N) (he : Even N) :
    (∃ p z, Page81.Candidate N p z) ∨
    0.00169051540138233256 * H N + 0.63745000412080076 * (H N / Real.log N) -
      residual N < (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · exact .inl h
  right
  linarith only [count hn he,Floor82.plain_error hn he (.inl ⟨h,rfl⟩)]

theorem alternative (hn : threshold ≤ N) (he : Even N) :
    (∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2) ∨
    0.001294515401382328 * H N + 0.63745000412080076 * (H N / Real.log N) -
      residual N < (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N := by
  rcases Range83.unique hn he with h|h
  · right
    linarith only [count hn he,h,P13.hpos (above hn)]
  exact .inl h

#print axioms net_bound
#print axioms count
#print axioms plain
#print axioms alternative

open A81N14 (small rough edge)
def gap (N p : ℕ) := ∑ q ∈ rest N p \ A81N14.small N p, Base57.pay N q

theorem gap_nn (N p : ℕ) : 0 ≤ gap N p :=
  sum_nonneg fun q _ => BG01.pay_nonneg N q

/-- The actual cap cancels for an edge row. An upper bound on the
constant toll alone would not give this strict cutoff. -/
theorem edge_price (hp : p ∈ edge N) :
    row N p * R66A11.cap N p + gap N p ≤ 589/6000 := by
  obtain ⟨_,hc,hl⟩ := mem_filter.mp hp
  obtain ⟨q,hq⟩ := card_eq_one.mp hc
  have h0 := Article169.A81N14.cap_pos N p
  have ht : 1 - (589/6000) / R66A11.cap N p ≤ A81N14.toll N p q := by
    rw [A81N14.toll,ite_eq_left (hl q (by simp [hq]))]
    exact le_max_right _ _
  have hd : (∑ t ∈ rest N p \ A81N14.small N p, A81N14.toll N p t) =
      gap N p / R66A11.cap N p := by
    rw [gap,sum_div]
    refine sum_congr rfl fun t hx => ?_
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    have h : ¬ V04.size N t < 0.222 := fun h => hb (mem_filter.mpr ⟨ha,h⟩)
    rw [A81N14.toll,ite_eq_right (by linarith only [h] : ¬ V04.size N t < 0.1953125),
      ite_eq_right h]
  apply (le_sub_iff_add_le).mp
  rw [← le_div_iff₀ h0,sub_div,row,A81N14.row,
    ← sum_sdiff (show A81N14.small N p ⊆ rest N p from filter_subset _ _),hd,hq,sum_singleton]
  linarith only [extra_nn N p,ht]

theorem edge_support (hp : p ∈ positive N) (hx : p ∈ edge N) :
    gap N p < 589/6000 ∧
    (589/2000:ℝ) * ((rest N p \ A81N14.small N p).card:ℝ) - 589/6000 <
      ∑ q ∈ rest N p \ A81N14.small N p, V04.size N q := by
  have h := mul_pos (mem_filter.mp hp).2 (Article169.A81N14.cap_pos N p)
  have hu : gap N p < 589/6000 := by linarith only [h,edge_price hx]
  have hs := sum_le_sum (s := rest N p \ A81N14.small N p) fun q _ =>
    show 0.2945 - V04.size N q ≤ Base57.pay N q from le_max_right _ _
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hs
  refine ⟨hu,?_⟩
  unfold gap at hu
  linarith only [hs,hu]

def clear (N p : ℕ) : Prop :=
  ∀ q ∈ rest N p, V04.size N q < 0.1953125 ∨ 0.22808 ≤ V04.size N q

def outer (N : ℕ) := (rough N).filter (clear N)
def inner (N : ℕ) := (edge N).filter fun p => clear N p ∧ gap N p < 589/6000

def envelope (N : ℕ) :=
  (∑ p ∈ outer N, max 0 (1 - gap N p / R66A11.cap N p)) +
  ∑ p ∈ inner N, (589/6000 - gap N p) / R66A11.cap N p

theorem owed_bound (N : ℕ) : owed N ≤ envelope N := by
  have hs : positive N ⊆ outer N ∪ inner N := by
    intro p hp
    obtain ⟨ha,hb⟩ := supported hp
    rcases mem_union.mp ha with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hb⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hb,(edge_support hp h).1⟩)
  have hd : Disjoint (outer N) (inner N) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have a := (mem_filter.mp (mem_filter.mp hp).1).2
    have b := (mem_filter.mp (mem_filter.mp hq).1).2.1
    omega
  have ht : owed N ≤ ∑ p ∈ outer N ∪ inner N, max 0 (row N p) :=
    (sum_le_sum (s := positive N) fun p _ => le_max_right 0 (row N p)).trans
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => le_max_left _ _)
  rw [sum_union hd] at ht
  refine ht.trans (add_le_add (sum_le_sum fun p hp => ?_) (sum_le_sum fun p hp => ?_))
  · obtain ⟨hc,hc0⟩ := mem_filter.mp (mem_filter.mp hp).1
    have hr := A81N14.row_bound (mem_filter.mp hc).1
    rw [hc0,Nat.cast_zero] at hr
    apply max_le_max le_rfl
    unfold row gap
    linarith only [hr,extra_nn N p]
  apply max_le (div_nonneg (sub_nonneg.mpr (mem_filter.mp hp).2.2.le)
    (Article169.A81N14.cap_pos N p).le)
  exact (le_div_iff₀ (Article169.A81N14.cap_pos N p)).mpr
    (le_sub_iff_add_le.mpr (edge_price (mem_filter.mp hp).1))

#print axioms edge_price
#print axioms edge_support
#print axioms owed_bound
/-- A common improvement over both branches of the old short gain. -/
def bonus (N : ℕ) := min (shortChoice N)
    (0.00011134 * H N + 0.59285 * A79N16.fee N 2)

theorem returns_nn (hn : threshold ≤ N) (he : Even N) :
    0 ≤ bonus N ∧ 0 ≤ quartic N ∧ 0 ≤ cubic N := by
  obtain ⟨hq,hc⟩ := moment_returns hn he
  exact ⟨le_min (A79N08.shortChoice_nonneg N) (add_nonneg
    (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)
    (mul_nonneg (by norm_num) (fee_nn N 2))),
    le_trans (mul_nonneg (by norm_num) (A81N18.Reserve.spare_nn N)) hq,
    le_trans (add_nonneg (Article169.A77N16.shared_nn N)
      (mul_nonneg (by norm_num) (A81N18.Reserve.third_nn N))) hc⟩

theorem sharpened (hn : threshold ≤ N) (he : Even N) :
    (∃ p z, Page81.Candidate N p z) ∨
    0.00169051540138233256 * H N + 0.63745000412080076 * (H N / Real.log N) +
      Window79.shortGain N + bonus N + layers N + A81N16.kept N + A81N14.saved N +
      quartic N + cubic N + 2.866279 * (0.000186 * H N - totalErr N) - shortNet N <
        (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · exact .inl h
  right
  have hb := Floor82.plain_error hn he (.inl ⟨h,rfl⟩)
  have hc : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) := Nat.cast_le.mpr
    (Band59.lower_count hn (show Band59.index ≤ b170 by norm_num [Band59.index,b170]))
  have h0 := short hn he
  unfold refund gain at h0
  have hL := le_max_left (fixedGain N) (movingGain N)
  have hR := le_max_right (fixedGain N) (movingGain N)
  have bL : bonus N ≤ shortChoice N := min_le_left _ _
  have bR : bonus N ≤ 0.00011134 * H N + 0.59285 * A79N16.fee N 2 := min_le_right _ _
  rw [Window79.shortGain]
  unfold fixedGain at h0 hL hR
  rcases le_total (0.277 * orient N + 0.5 * A78N15.pairBudget N + 0.723 * A79N16.fee N 2)
    (0.00009953196635 * H N + orient N + A79N08.returned N + shortChoice N -
      1.812721 * totalErr N) with hh|hh
  · rw [max_eq_right hh]
    unfold movingGain at hR h0
    linarith only [hc,hb,h0,hR,bR,P13.hpos (above hn)]
  rw [max_eq_left hh]
  linarith only [hc,hb,h0,hL,bL]

theorem geometric_count (hn : threshold ≤ N) (he : Even N) :
    0.00243451540138234 * H N + 0.63745000412080076 * (H N / Real.log N) +
      receipts N - 4.00000000000004 * totalErr N - envelope N - load N <
        (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N := by
  have h := count hn he
  unfold residual at h
  linarith only [h,owed_bound N]

#print axioms returns_nn
#print axioms sharpened
#print axioms geometric_count
end Article169.A85N07

