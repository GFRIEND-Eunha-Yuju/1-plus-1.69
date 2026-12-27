import Close80
import A80N18

/-! Recover the residual in the short-row inequality before subtracting
the excluded pairs. Neither the upper rows nor the singleton rows are used.
Integer rates below are in units of one ten-thousandth per side prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A81N18
open Finset Filter Sift Anchor57 Charge55 Real
open A79N16 (orient fee_nn)
open A77N16 (gap gap_bounds)
open A78N16 (refund)
open A80N14.Exclusion (released)
open private Article169.A80N14.Exclusion.narrow from A80N14
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A77N16.bonus_cap Article169.A77N16.margin from A77N16
open private Article169.A76N16.choose_cap from A76N16
open private Article169.B76N16.bounds Article169.B76N16.mass from B76N16
variable {N q i : ℕ}
open Base59 R70A15
open Base60 (b off)
open BQ16 (countAt)
open A77N16 (mixed incidence incidence_eq)
open A78N16 (rebate)
open B76N16 (demand)
open Side75A15 (collisions)
open private Article169.A78N16.cover from A78N16
open private Article169.B76N16.pair Article169.B76N16.limits Article169.B76N16.sides
  Article169.B76N16.js Article169.B76N16.paid Article169.B76N16.actual
  Article169.B76N16.revenue from B76N16
open private Article169.Refund74.pair from Refund74
open private Article169.R66A12.row from R66A12
open private Article169.A76N16.pair11 Article169.A76N16.kept11 from A76N16
open private Article169.Incidence75.cap Article169.Incidence75.kept
  Article169.Incidence75.bound Article169.Incidence75.item from Incidence75
open private Article169.R70A15.budget from R70A15
open private Article169.A77N16.w_max from A77N16
local notation "sideSet" => Article169.B76N16.sides
local notation "pair11" => Article169.A76N16.pair11
local notation "item" => Article169.Incidence75.item
variable {p : ℕ}

def liftRow (k x y : ℕ) : ℕ :=
  if k = 2 then 2615*x + 1621*y else if k = 3 then 2744*x + 1346*y
  else if k = 4 then 86*x + 347*y else 0

def liftAt (N p : ℕ) :=
  (liftRow (countAt N p 0) (countAt N p 1) (countAt N p 2):ℝ) / 10000
def fresh (N : ℕ) := ∑ p ∈ Base57.clean N \ single N, liftAt N p

theorem fresh_nn (N : ℕ) : 0 ≤ fresh N := sum_nonneg fun _ _ => by unfold liftAt; positivity

private theorem small {k j v y w u z : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 4)
    (hv : v ≤ 11) (hc : j = v+y+w+u+z) :
    0.283 * (demand k j v w u z + refund k j v + (liftRow k v y:ℝ)/10000) ≤ (k:ℝ) *
      (589/1500*j - (0.1345*j - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z)) := by
  subst j
  have h0 := Nat.cast_nonneg (α := ℝ) v
  have h2 := Nat.cast_nonneg (α := ℝ) y
  have h3 := Nat.cast_nonneg (α := ℝ) w
  have h4 := Nat.cast_nonneg (α := ℝ) u
  have h5 := Nat.cast_nonneg (α := ℝ) z
  have ht := Article169.A76N16.choose_cap hv
  interval_cases k <;> norm_num [demand,refund,liftRow,Nat.choose] <;>
    linarith only [h0,h2,h3,h4,h5,ht]

private theorem cover (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) :
    demand (start N p).card (sideSet N p).card (countAt N p 1) (countAt N p 3) (countAt N p 4) (countAt N p 5) +
      0.38 * ((start N p).card.choose 2:ℝ) * gap N p +
      refund (start N p).card (sideSet N p).card (countAt N p 1) + liftAt N p ≤
      Article169.B76N16.revenue N p := by
  obtain ⟨hb,hy,hm⟩ := Article169.B76N16.bounds hn hp

  have hc : (sideSet N p).card = countAt N p 1 + countAt N p 2 + countAt N p 3 +
      countAt N p 4 + countAt N p 5 := by
    rw [Article169.B76N16.js hp,Article169.BQ16.side_eq hp]
  have hf := Article169.A77N16.margin hp
  obtain ⟨hd,hg⟩ := gap_bounds hp
  by_cases he : 4 < (start N p).card
  · have hh := Article169.A78N16.cover hn hp hk
    have h5 : 4 < countAt N p 0 := he
    simpa [liftAt,liftRow,show countAt N p 0 ≠ 2 by omega,
      show countAt N p 0 ≠ 3 by omega,show countAt N p 0 ≠ 4 by omega] using hh
  · have hm0 : 0 ≤ Article169.B76N16.mass N p := le_trans (by positivity) hm
    have h := sum_le_sum (s := start N p) fun r hr ↦
      div_le_div_of_nonneg_left hm0
        (show 0 < 0.178 + V04.size N r by
          have hh := (BM19.start_size hr).1
          unfold ordinary at hh
          linarith only [hh])
        (show 0.178 + V04.size N r ≤ 0.283 by linarith only [(BM19.start_size hr).2])
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at h
    refine le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)).mpr ?_) h
    rw [mul_comm _ (0.283:ℝ)]
    have h1 := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (start N p).card)
    have h2 := mul_le_mul_of_nonneg_right (Article169.A77N16.bonus_cap (show (start N p).card ≤ 11 by omega)) hd
    unfold Article169.B76N16.mass
    unfold liftAt
    rw [show countAt N p 0 = (start N p).card by rfl]
    linarith only [h1,h2,small hk (by omega) (by omega) hc]

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) +
      A78N16.refund (start N p).card (sideSet N p).card (countAt N p 1) + liftAt N p ≤
        Recovery67.extra N p + Article169.A80N14.Exclusion.narrow N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv,Article169.B76N16.js hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 Article169.A80N14.Exclusion.narrow
  by_cases hk : 2 ≤ (start N p).card
  · have hr := cover hn hv hk
    rw [Article169.B76N16.js hv,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [hr,hi,h]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    have hz' : start N p = ∅ := card_eq_zero.mp hz
    have h0 : countAt N p 0 = 0 := hz
    simpa [hz',Nat.choose,A78N16.refund,liftAt,liftRow,h0] using Recovery67.nonnegative hn hc

def singleBack (N : ℕ) := ∑ p ∈ single N, B76N15.addend N p

theorem singleBack_nn (N : ℕ) : 0 ≤ singleBack N :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem aggregate (hn : threshold ≤ N) :
    mixed N - 1210 * (H N / 10^150) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N + rebate N + fresh N + singleBack N + released N ≤
      Finish67.spill N + Panel74.unused N := by
  have hw : mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, incidence N p := by
    refine Article169.Incidence75.kept hn (incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (Article169.A77N16.w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    point hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold released rebate fresh singleBack
  have hs' := B76N15.single_refund hn
  unfold outside at hs'
  linarith only [hw,h3,h04,h05,ht,h4,hv,Article169.A76N16.kept11 hn,hs']

open private Article169.A77N16.loss_nn Article169.A77N16.shared Article169.A77N16.loss from A77N16
open private Article169.A77N13.third Article169.A77N13.fourth Article169.A77N13.fifth from A77N13
open private Article169.A78N16.mixed_exact from A78N16
open private Article169.A76N13.family from A76N13
open A79N16 (short_raw debit lower011 fourth priced)
open Window78 (credit shortCredit)
open Select80 (refunds)
open private Article169.A80N14.settle from A80N14
open private Article169.A77N16.exact0 from A77N16

/- The two triple receipts are priced against their actual error sums.
There is no debit to the third layer in A80N14.unused. -/
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.first Article169.BQ14.transpose from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.R71A12.family from R71A12
open private Article169.BQ16.early from Route60.Q16
open private Article169.A77N16.W Article169.A77N16.lineCost Article169.A77N16.cost
  Article169.A77N16.scale Article169.A77N16.scale_pos from A77N16
open private Article169.A78N16.estimate Article169.A78N16.numeric1
  Article169.A78N16.numeric2 Article169.A78N16.value from A78N16
open private Article169.R66A14.X from R66A14
open private Article169.A80N18.cap Article169.A80N18.line_le Article169.A80N18.size from A80N18
local notation "rows" => Article169.BQ14.rows
local notation "pack" => Article169.BQ14.pack
local notation "linePrice" => Article169.A77N16.lineCost
local notation "cap" => Article169.A80N18.cap

def part (N i : ℕ) := (rows (J12a.band N i) (J12a.band N 0)).image pack
def loss (N i : ℕ) := Article169.A77N16.loss N (part N i)

theorem loss_nn (N i : ℕ) : 0 ≤ loss N i := Article169.A77N16.loss_nn _ _

theorem partition (N : ℕ) :
    loss N 1 + loss N 2 = Article169.A77N16.loss N (Article169.R71A12.family N) := by
  have h : Disjoint (part N 1) (part N 2) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨⟨r,u⟩,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨⟨s,v⟩,hb,e⟩ := mem_image.mp ht'
    have hr : r ∈ insert s v := by
      change insert s v = insert r u at e
      rw [e]
      exact mem_insert_self _ _
    rcases mem_insert.mp hr with rfl|hr
    · exact disjoint_left.mp (Article169.BQ13.bands_disjoint (by decide : 1 ≠ 2))
        (mem_product.mp ha).1 (mem_product.mp hb).1
    · exact disjoint_left.mp (Article169.BQ13.bands_disjoint (by decide : 1 ≠ 0))
        (mem_product.mp ha).1 ((mem_powersetCard.mp (mem_product.mp hb).2).1 hr)
  have e : Article169.R71A12.family N = part N 1 ∪ part N 2 := by
    rw [Article169.R71A12.family,Article169.BQ01.other_eq]
    unfold part Article169.BQ14.rows
    rw [union_product,image_union]
  unfold loss Article169.A77N16.loss
  rw [e,sum_union h]

theorem saved_floor (N : ℕ) :
    1.3858 * (loss N 1 + loss N 2) ≤ A78N16.saved N := by
  rw [partition,A78N16.saved,Article169.A77N16.shared]
  linarith only [Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5)]

private theorem average (hn : threshold ≤ N) (hi : i = 1 ∨ i = 2) :
    (∑ q ∈ J12a.band N i, linePrice N q) ≤ cap i * (Fine66.tri N i 0 + loss N i) := by
  let S := J12a.band N i
  let T := J12a.band N 0
  have hd : Disjoint S T := Article169.BQ13.bands_disjoint (by omega : i ≠ 0)
  have hs : S ⊆ Duo55.early N := fun _ h => Article169.BQ16.early (by omega : i < 3) h
  have ht : T ⊆ Duo55.early N := Article169.BQ14.first N
  have heq : (∑ t ∈ part N i, Article169.A77N16.cost N t) ≤ Fine66.tri N i 0 + loss N i := by
    simp only [Article169.A77N16.cost,sum_add_distrib]
    exact add_le_add (Article169.BQ14.transpose hs ht hd).symm.le le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left heq (by unfold Article169.A80N18.cap; split <;> norm_num))
  unfold part
  rw [sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,mul_sum]
  refine sum_le_sum fun q hq => ?_
  unfold Article169.A77N16.lineCost
  refine mul_le_mul_of_nonneg_right (Article169.A80N18.line_le hn hi hq) (sum_nonneg fun u _ => ?_)
  unfold Article169.A77N16.cost
  rw [← Prime55.count_eq,S14.count]
  exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
theorem two_one (hn : threshold ≤ N) (he : Even N) :
    0.01023907 * (H N + 0.999999999999 * (H N / log N)) ≤
      Fine66.tri N 1 0 + loss N 1 := by
  have h := Article169.A78N16.estimate hn he (Or.inl rfl : (1:ℕ) = 1 ∨ 1 = 2)
  have n1 := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr Article169.A78N16.numeric1)
    (Article169.A77N16.scale_pos he)
  push_cast at n1
  unfold Article169.A77N16.scale Article169.R66A14.X at h n1
  have h1 := average hn (Or.inl rfl : (1:ℕ) = 1 ∨ 1 = 2)
  norm_num [Article169.A80N18.cap] at h1
  have hp := P13.hpos (above hn)
  linarith only [h,n1,h1,R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem two_two (hn : threshold ≤ N) (he : Even N) :
    0.00393476 * (H N + 0.999999999999 * (H N / log N)) ≤
      Fine66.tri N 2 0 + loss N 2 := by
  have h := Article169.A78N16.estimate hn he (Or.inr rfl : (2:ℕ) = 1 ∨ 2 = 2)
  have n2 := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr Article169.A78N16.numeric2)
    (Article169.A77N16.scale_pos he)
  push_cast at n2
  unfold Article169.A77N16.scale Article169.R66A14.X at h n2
  have h2 := average hn (Or.inr rfl : (2:ℕ) = 1 ∨ 2 = 2)
  norm_num [Article169.A80N18.cap] at h2
  have hp := P13.hpos (above hn)
  linarith only [h,n2,h2,R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]


#print axioms saved_floor
#print axioms two_one
#print axioms two_two

/-! Pay each row in order: the new headroom, then the old side rebate,
then a capped fraction of the nonfree fee, then only the required cubic
correction. The first two prices are in millionths. -/
/-- The balance for bands 1 and 2 leaves 0.16488 and 0.12366 per band-1
hit at ranks 2 and 3. Those are exactly the respective costs of the
narrow three-copy test when there are seven band-1 hits. -/
def low (k x y : ℕ) :=
  if k = 2 then 96620*x + 115095*y else if k = 3 then 150740*x + 134600*y
  else if k = 4 then 8600*x + 34700*y else 0

def side (k x y : ℕ) :=
  if k = 2 then 61039*x else if k = 3 then 322237*x + 210685*y else if k = 4 then 200000*x else 0

def rate (k : ℕ) := if k = 4 then 1000 else if k = 5 then 818 else 0

def price (k x y : ℕ) := 157659 * (x * k.choose 2) + 115095 * (y * k.choose 2)

def residue (k x y : ℕ) := price k x y - (low k x y + side k x y)

theorem tariff : ∀ k x y : Fin 12, 100*k.val + 120*(x.val+y.val) ≤ 1148 →
    let a := k.val
    let b := x.val
    let c := y.val
    low a b c ≤ 100 * liftRow a b c ∧
    side a b c ≤ 1000 * A80N18.debit a b c ∧
    low a b c + side a b c + residue a b c = price a b c ∧
    89 * residue a b c ≤ 50 * (rate a * Balance78.units b c) + 88999110 * (a-1).choose 3 := by
  decide +kernel

theorem fee_cap : ∀ k : Fin 12, rate k.val ≤ A80N18.rate k.val := by decide +kernel

def atRow (f : ℕ → ℕ → ℕ → ℕ) (N p : ℕ) :=
  (f (countAt N p 0) (countAt N p 1) (countAt N p 2) : ℝ) / 1000000

def fromNew (N : ℕ) := ∑ p ∈ Base57.clean N \ single N, atRow low N p
def fromSide (N : ℕ) := ∑ p ∈ Base57.clean N \ single N, atRow side N p

def ceilingAt (N p : ℕ) :=
  (500/89) * ((rate (countAt N p 0) : ℝ) * Balance78.fee N p / 1000)

def feeAt (N p : ℕ) := min (atRow residue N p) (ceilingAt N p)
def cubicAt (N p : ℕ) := max (atRow residue N p - ceilingAt N p) 0

def fromFee (N : ℕ) := ∑ p ∈ V20.survivors N, feeAt N p
def fromCubic (N : ℕ) := ∑ p ∈ V20.survivors N, cubicAt N p

theorem low_caps (N : ℕ) : fromNew N ≤ fresh N ∧ fromSide N ≤ A80N18.sides N := by
  have h (p : ℕ) (hp : p ∈ Base57.clean N \ single N) :
      atRow low N p ≤ liftAt N p ∧ atRow side N p ≤ A80N18.sideAt N p := by
    have hb := Article169.A80N18.size (mem_inter.mp (mem_sdiff.mp hp).1).1
    have ht := tariff ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
      ⟨countAt N p 2,by omega⟩ hb
    have h1 := (Nat.cast_le (α:=ℝ)).mpr ht.1
    have h2 := (Nat.cast_le (α:=ℝ)).mpr ht.2.1
    dsimp only at h1 h2
    push_cast at h1 h2
    unfold atRow liftAt A80N18.sideAt
    constructor <;> linarith only [h1,h2]
  exact ⟨sum_le_sum fun p hp => (h p hp).1,sum_le_sum fun p hp => (h p hp).2⟩

theorem fee_cap_row (hp : p ∈ V20.survivors N) :
    feeAt N p ≤ (500/89) * A80N18.feeAt N p := by
  have h := Article169.A80N18.size hp
  have ht := (Nat.cast_le (α:=ℝ)).mpr (fee_cap ⟨countAt N p 0,by omega⟩)
  dsimp only at ht
  refine (min_le_right _ _).trans ?_
  unfold ceilingAt A80N18.feeAt
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht
    (show 0 ≤ Balance78.fee N p by unfold Balance78.fee; positivity)) (by norm_num)) (by norm_num)

theorem fee_support (h4 : countAt N p 0 ≠ 4) (h5 : countAt N p 0 ≠ 5) : feeAt N p = 0 := by
  simp only [feeAt,ceilingAt,rate,h4,h5,ite_false,Nat.cast_zero,zero_mul,zero_div,mul_zero]
  exact min_eq_right (by unfold atRow; positivity)

theorem cubic_cap_row (hp : p ∈ V20.survivors N) :
    cubicAt N p ≤ 0.99999 * (((countAt N p 0 - 1).choose 3):ℝ) := by
  have h := Article169.A80N18.size hp
  have ht := (Nat.cast_le (α:=ℝ)).mpr (tariff ⟨countAt N p 0,by omega⟩
    ⟨countAt N p 1,by omega⟩ ⟨countAt N p 2,by omega⟩ h).2.2.2
  dsimp only at ht
  push_cast at ht
  apply max_le _ (by positivity)
  unfold atRow ceilingAt Balance78.fee
  linarith only [ht]

theorem high_caps (N : ℕ) :
    fromFee N ≤ (500/89) * A80N18.fees N ∧
    fromCubic N ≤ (500/89) * (0.99999 * A79N18.correction N) := by
  unfold fromFee fromCubic A80N18.fees A79N18.correction
  simp only [mul_sum]
  refine ⟨sum_le_sum fun _ hp => fee_cap_row hp, sum_le_sum fun p hp => ?_⟩
  linarith only [cubic_cap_row hp]

theorem cheaper (N : ℕ) : fromSide N + fromFee N ≤ A80N18.draw N :=
  add_le_add (low_caps N).2 (high_caps N).1

private theorem row_equal (hp : p ∈ V20.survivors N) :
    0.157659 * ((countAt N p 1:ℝ) * ((countAt N p 0).choose 2:ℝ)) +
    0.115095 * ((countAt N p 2:ℝ) * ((countAt N p 0).choose 2:ℝ)) =
      (atRow low N p + atRow side N p) + (feeAt N p + cubicAt N p) := by
  have h := Article169.A80N18.size hp
  have ht := congrArg (fun n : ℕ => (n:ℝ)) (tariff ⟨countAt N p 0,by omega⟩
    ⟨countAt N p 1,by omega⟩ ⟨countAt N p 2,by omega⟩ h).2.2.1
  dsimp only [price] at ht
  push_cast at ht
  have he : feeAt N p + cubicAt N p = atRow residue N p := by
    unfold feeAt cubicAt
    rcases le_total (atRow residue N p) (ceilingAt N p) with h'|h'
    · rw [min_eq_left h',max_eq_right (sub_nonpos.mpr h'),add_zero]
    rw [min_eq_right h',max_eq_left (sub_nonneg.mpr h')]
    ring
  rw [he]
  unfold atRow
  linarith only [ht]

theorem moments (hn : threshold ≤ N) :
    0.157659 * Fine66.tri N 1 0 + 0.115095 * Fine66.tri N 2 0 ≤
      fromNew N + fromSide N + (fromFee N + fromCubic N) + 1210 * (H N / 10^150) := by
  have hh := Article169.Incidence75.kept hn
    (fun p => atRow low N p + atRow side N p) (by
      intro p hp
      have h := Article169.A80N18.size hp
      have h1 : (countAt N p 1:ℝ) ≤ 10 := by exact_mod_cast (show countAt N p 1 ≤ 10 by omega)
      have h2 : (countAt N p 2:ℝ) ≤ 10 := by exact_mod_cast (show countAt N p 2 ≤ 10 by omega)
      unfold atRow low side
      split_ifs <;> push_cast <;> linarith only [h1,h2]) (by
      intro p hp
      have h : countAt N p 0 = 1 := (mem_filter.mp hp).2
      norm_num [atRow,h,low,side])
  have ht := sum_congr (show V20.survivors N = V20.survivors N from rfl) (fun p hp => row_equal hp)
  simp only [sum_add_distrib,← mul_sum] at hh ht
  unfold Fine66.tri fromNew fromSide fromFee fromCubic
  linarith only [hh,ht]

#print axioms cheaper
#print axioms high_caps
#print axioms moments


def pricedError (N : ℕ) := 0.157659 * loss N 1 + 0.115095 * loss N 2
def used (N : ℕ) := fromSide N + fromFee N + fromCubic N + pricedError N
def keep (N : ℕ) := fresh N - fromNew N + singleBack N

theorem keep_nn (N : ℕ) : 0 ≤ keep N :=
  add_nonneg (sub_nonneg.mpr (low_caps N).1) (singleBack_nn N)

theorem saved_left (N : ℕ) :
    1.228141 * loss N 1 + 1.270705 * loss N 2 ≤ A78N16.saved N - pricedError N := by
  unfold pricedError
  linarith only [saved_floor N]

/-- A strict upgrade of the priced 001 and 002 bound. Both the old
side and old nonfree withdrawals shrink. The layer-three price uses
only the two selected errors. The entire rectangle is left untouched. -/
theorem with_cubic (hn : threshold ≤ N) (he : Even N) :
    0.002067152739329 * H N + 0.002067152739327 * (H N / log N) + keep N <
      fresh N + singleBack N + used N := by
  unfold used pricedError keep
  have hp := P13.hpos (above hn)
  linarith only [two_one hn he,two_two hn he,moments hn,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms with_cubic

/-! New, independent gain. The 011 lower test and 0011 upper test
can use the same global error allowance as the original 000 and 0000
estimates. Their marked prime sets are disjoint at each cardinality. -/
namespace Reserve
open private Article169.A76N15.root Article169.A76N15.support
  Article169.A76N15.eligible4 Article169.A76N15.level4 Article169.A76N15.lower_factor
  Article169.A76N15.scale_pos Article169.A76N15.scale Article169.A76N15.extend
  Article169.A76N15.asc Article169.A76N15.links Article169.A76N15.prime0
  Article169.A76N15.localCount Article169.A76N15.extra_eq from A76N15
open private Article169.A77N16.separated Article169.A77N16.separate0 Article169.A77N16.join
  Article169.A77N16.Good Article169.A77N16.good3 Article169.A77N16.early_good from A77N16
open private Article169.A79N16.card00i Article169.A79N16.beta_bound from A79N16
open private Article169.A76N13.valid from A76N13
open private Article169.R71A12.subset from R71A12
open private Article169.Dual69.early from Dual69
open private Article169.BQ14.apart from Route60.Q14
open A76N15 (triples mass3 raw actual extra low_sub)
open A79N18 (bucket bucket_nn fourthBudget)
variable {t : Finset ℕ} {S : Finset ℕ}
local notation "anchors" => J12a.band
local notation "newLoss" => Article169.A77N16.loss
local notation "support3" => Article169.A76N15.support
local notation "root3" => Article169.A76N15.root
local notation "smallX" => Article169.A76N15.scale
local notation "links" => Article169.A76N15.links
local notation "extend" => Article169.A76N15.extend
local notation "asc" => Article169.A76N15.asc
local notation "level4" => Article169.A76N15.level4

def third (N : ℕ) := newLoss N (triples N)
def spare (N : ℕ) := A79N16.fee N 4 - fourthBudget N

private theorem atMostOne (hn : threshold ≤ N) (ht : t ∈ triples N)
    {u : Finset ℕ} (ha : u ⊆ anchors N 0) (hu : u ⊆ t) : u.card ≤ 1 := by
  obtain ⟨q,_,_,h⟩ := root3 hn ht
  have hs : u ⊆ {q} := fun _ hx => mem_singleton.mpr (h _ (hu hx) (ha hx))
  exact (card_le_card hs).trans_eq (card_singleton _)

private theorem noPair (hn : threshold ≤ N) (s : Finset ℕ) :
    Disjoint ((rows s (anchors N 0)).image pack) (triples N) := by
  refine disjoint_left.mpr fun t ht h => ?_
  obtain ⟨⟨q,u⟩,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,he⟩ := mem_powersetCard.mp (mem_product.mp hu).2
  have hh := atMostOne hn h ha (subset_insert _ _)
  omega

private theorem noTriple (hn : threshold ≤ N) : Disjoint (Triple67.window N) (triples N) := by
  refine disjoint_left.mpr fun t ht h => ?_
  obtain ⟨ha,he⟩ := mem_powersetCard.mp ht
  have hh := atMostOne hn h ha (Subset.refl _)
  omega
theorem third_joint (hn : threshold ≤ N) (he : Even N) :
    Article169.A77N16.shared N + Article169.A77N16.loss N (Triple67.window N) + third N ≤ 1.00000000000001 * A79N16.fee N 3 := by
  have hd (i : ℕ) (hi : 3 ≤ i) : Disjoint (Article169.R71A12.family N)
      (Article169.A76N13.family N i) := by
    refine Article169.A77N16.separated (Article169.BQ14.apart N).symm ?_
    refine disjoint_left.mpr fun q h g => ?_
    have hx := (mem_filter.mp (mem_sdiff.mp h).1).2
    have hy := (mem_filter.mp g).2
    omega
  have hh (i j : ℕ) (hi : i ≠ 0) (h : i ≠ j) : Disjoint (Article169.A76N13.family N i)
      (Article169.A76N13.family N j) :=
    Article169.A77N16.separated (Article169.BQ13.bands_disjoint hi) (Article169.BQ13.bands_disjoint h)
  have hz (i : ℕ) (hi : i ≠ 0) : Disjoint (Article169.A76N13.family N i) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ13.bands_disjoint hi)
  have hz' : Disjoint (Article169.R71A12.family N) (Triple67.window N) :=
    Article169.A77N16.separate0 (Article169.BQ14.apart N).symm
  have d4 := disjoint_union_left.mpr ⟨hd 4 (by decide),hh 3 4 (by decide) (by decide)⟩
  have d5 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 5 (by decide),hh 3 5 (by decide) (by decide)⟩,hh 4 5 (by decide) (by decide)⟩
  have d0 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hz',hz 3 (by decide)⟩,hz 4 (by decide)⟩,hz 5 (by decide)⟩
  have h4 : Article169.A77N16.Good N (Article169.A76N13.family N 4) := Article169.A76N13.valid hn (Or.inl rfl)
  have h5 : Article169.A77N16.Good N (Article169.A76N13.family N 5) := Article169.A76N13.valid hn (Or.inr rfl)
  have h0 : Article169.A77N16.Good N (Triple67.window N) := Article169.A77N16.early_good hn (fun _ h => Article169.Dual69.early h)
  have h := Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.join (Article169.A77N16.early_good hn (Article169.R71A12.subset N)) (Article169.A77N16.good3 hn)) h4) h5) h0
  have hh' := Article169.A77N16.join h (Article169.A77N16.early_good hn (support3 hn))
  unfold third Article169.A77N16.shared Article169.A77N16.loss
  rw [← sum_union (hd 3 (by decide)),← sum_union d4,← sum_union d5,← sum_union d0]
  rw [← sum_union (show Disjoint (Article169.R71A12.family N ∪ Article169.A76N13.family N 3 ∪ Article169.A76N13.family N 4 ∪ Article169.A76N13.family N 5 ∪ Triple67.window N) (triples N) from disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨noPair hn (Base60.other N),noPair hn (J12a.band N 3)⟩,noPair hn (J12a.band N 4)⟩,
      noPair hn (J12a.band N 5)⟩,noTriple hn⟩)]
  refine A79N16.localized (D := BE07.radius N) hn he (by norm_num [ordinary]) le_rfl hh'.1 ?_ hh'.2 false
  intro t ht
  rcases mem_union.mp ht with ht | ht
  case inr => exact (mem_powersetCard.mp (support3 hn ht)).2
  rcases mem_union.mp ht with ht | ht
  · rcases mem_union.mp ht with ht | ht
    · rcases mem_union.mp ht with ht | ht
      · rcases mem_union.mp ht with ht | ht
        · exact (mem_powersetCard.mp (Article169.R71A12.subset N ht)).2
        · exact Article169.A79N16.card00i (by decide : 3 ≠ 0) ht
      · exact Article169.A79N16.card00i (by decide : 4 ≠ 0) ht
    · exact Article169.A79N16.card00i (by decide : 5 ≠ 0) ht
  · exact (mem_powersetCard.mp (Article169.Dual69.early ht)).2

private theorem narrow_lower (hn : threshold ≤ N) (he : Even N) :
    0.376 * smallX N * mass3 N - third N ≤ raw N := by
  have hl : 0.376 * smallX N * mass3 N ≤ ∑ t ∈ triples N, Dual69.lowerPrice N t := by
    rw [mass3,mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    have hc := mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus t).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le
    unfold Dual69.lowerPrice Ideal53.price Article169.A76N15.scale
    convert mul_le_mul_of_nonneg_left (Article169.A76N15.lower_factor hn ht) hc using 1 <;> ring
  unfold third Article169.A77N16.loss
  refine (sub_le_sub hl le_rfl).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _


private theorem bucket_bound {U : Finset (Finset ℕ)} (hc : ∀ t ∈ U, t.card = 4) :
    (∑ t ∈ U, bucket N t) ≤ A79N16.fee N 4 := by
  unfold bucket A79N16.fee
  rw [sum_fiberwise_eq_sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro m hm
  obtain ⟨h,hk⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,hc _ hk⟩

theorem spare_nn (N : ℕ) : 0 ≤ spare N :=
  sub_nonneg.mpr (bucket_bound (U:=Quartic70.window N) fun _ h => (mem_powersetCard.mp h).2)
theorem fourth_sharp (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.0018127252336441469372391 * H N + 1.00000000000001 * fourthBudget N := by
  rw [Quartic70.fourth,Quartic70.anchor_eq]
  refine le_trans ?_ (add_le_add (QuarticEnvelope74.price hn he) le_rfl)
  unfold fourthBudget
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have ho : (0:ℝ) < 0.079899 := by norm_num
  have hc : (0.079899:ℝ) ≤ ordinary := by norm_num [ordinary]
  have hne : 0 < t.card := by rw [(mem_powersetCard.mp ht).2]; decide
  have h := A79N18.test_bucket hn hne (Quartic70.eligible hn ht) ho hc (Quartic70.support hn ht)
    true (Article169.A79N16.beta_bound hn he le_rfl hc true (BE07.radius N t))
  refine (Cut70.monotone N _ hc).trans ((Test53.tests hn he ho _ (BE07.radius N t)).2.trans ?_)
  linarith only [(le_abs_self _).trans h]

#print axioms third_joint
#print axioms fourth_sharp
private theorem ordered (hn : threshold ≤ N) (he : Even N) (hS : S ⊆ anchors N 0)
    {U : Finset (Finset ℕ × ℕ)} (hU : U ⊆ links N S)
    (same : ∀ x ∈ U, ∀ y ∈ U, asc N x ↔ asc N y) :
    (∑ x ∈ U, A76N15.actual N (extend x)) ≤
      (∑ x ∈ U, BG17.main N (extend x)) + 1.00000000000001 * spare N := by
  have hi : Set.InjOn extend ↑U := by
    rintro ⟨t,r⟩ hx ⟨u,s⟩ hy e
    obtain ⟨ht,hro⟩ := mem_filter.mp (hU hx)
    obtain ⟨hu,hso⟩ := mem_filter.mp (hU hy)
    obtain ⟨ht,hr⟩ := mem_product.mp ht
    obtain ⟨hu,hs⟩ := mem_product.mp hu
    change insert r t = insert s u at e
    have he : r = s := by
      by_contra ne
      have rt : r ∈ u := (mem_insert.mp (e ▸ mem_insert_self r t : r ∈ insert s u)).resolve_left ne
      have st : s ∈ t := (mem_insert.mp (e.symm ▸ mem_insert_self s u : s ∈ insert r t)).resolve_left (Ne.symm ne)
      have eq := same _ hx _ hy
      by_cases a : asc N (t,r)
      · exact (a s st (hS hs)).asymm ((eq.mp a) r rt (hS hr))
      have b := mt eq.mpr a
      obtain ⟨q,_,_,hq⟩ := root3 hn ht
      obtain ⟨w,_,_,hw⟩ := root3 hn hu
      rcases lt_or_gt_of_ne ne with hl|hl
      · exact b fun j hj ha ↦ ((hw j hj ha).trans (hw r rt (hS hr)).symm).trans_lt hl
      · exact a fun j hj ha ↦ ((hq j hj ha).trans (hq s st (hS hs)).symm).trans_lt hl
    subst s
    have h1 : r ∉ t := hro
    have h2 : r ∉ u := hso
    have hu' := congrArg (fun w : Finset ℕ ↦ w.erase r) e
    simp only [erase_insert h1,erase_insert h2] at hu'
    exact Prod.ext hu' rfl
  have ht (t : Finset ℕ) (ht : t ∈ U.image extend) :
      t.card = 4 ∧ t ∉ Quartic70.window N ∧
      A76N15.actual N t ≤ BG17.main N t + 1.00000000000001 * bucket N t := by
    obtain ⟨⟨u,r⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨h,o⟩ := mem_filter.mp (hU hx)
    obtain ⟨hu,hr⟩ := mem_product.mp h
    have hc : u.card = 3 := (mem_powersetCard.mp (support3 hn hu)).2
    have hn' : r ∉ u := o
    have hc4 : (insert r u).card = 4 := by rw [card_insert_of_notMem hn',hc]
    refine ⟨hc4,fun ha => ?_,?_⟩
    · have sub : u ⊆ anchors N 0 :=
        (subset_insert r u).trans (mem_powersetCard.mp ha).1
      have hb := atMostOne hn hu sub (Subset.refl _)
      omega
    have h0 : 0 < ordinary := by norm_num [ordinary]
    have hb := A79N18.test_bucket hn (show 0 < (insert r u).card by omega)
      (Article169.A76N15.eligible4 hn hu (hS hr) hn') h0 le_rfl
      (level4 hn hu (hS hr) hn').1 true
      (Article169.A79N16.beta_bound hn he (by norm_num [ordinary]) le_rfl true (BE07.radius N (insert r u)))
    refine (Test53.tests hn he h0 (modulus (insert r u)) (BE07.radius N (insert r u))).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    have hbb := (le_abs_self _).trans hb
    rw [show (1:ℝ) + 0.00000000000001 = 1.00000000000001 by norm_num] at hbb
    exact hbb
  have hd : Disjoint (U.image extend) (Quartic70.window N) :=
    disjoint_left.mpr fun t hx => (ht t hx).2.1
  have hb : (∑ t ∈ U.image extend, bucket N t) ≤ spare N := by
    rw [spare,le_sub_iff_add_le,fourthBudget,← sum_union hd]
    refine bucket_bound fun t hx => ?_
    rcases mem_union.mp hx with h|h
    · exact (ht t h).1
    exact (mem_powersetCard.mp h).2
  rw [← sum_image hi,← sum_image hi]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num)))
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun t ht' => (ht t ht').2.2

theorem extra_upper (hn : threshold ≤ N) (he : Even N) (hS : S ⊆ anchors N 0) :
    extra N S ≤ 3.32 * smallX N * mass3 N * Z10.mass S + 2.00000000000002 * spare N := by
  have hh : extra N S ≤ (∑ x ∈ links N S, BG17.main N (extend x)) + 2.00000000000002 * spare N := by
    have h1 := ordered hn he hS (filter_subset (asc N) (links N S)) (fun _ h _ g ↦
      iff_of_true (mem_filter.mp h).2 (mem_filter.mp g).2)
    have h2 := ordered hn he hS (filter_subset (fun x ↦ ¬ asc N x) (links N S)) (fun _ h _ g ↦
      iff_of_false (mem_filter.mp h).2 (mem_filter.mp g).2)
    rw [extra,← sum_filter_add_sum_filter_not (links N S) (asc N),
      ← sum_filter_add_sum_filter_not (links N S) (asc N) (fun x ↦ BG17.main N (extend x))]
    linarith only [h1,h2]
  refine hh.trans (add_le_add ?_ le_rfl)
  rw [mass3,Z10.mass,Article169.A76N15.links,sum_filter,sum_product,mul_sum (a:=3.32 * smallX N),sum_mul]
  refine sum_le_sum fun t ht ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun r hr ↦ ?_
  have hpr := Article169.A76N15.prime0 (hS hr)
  have h0 : 0 ≤ (r:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hpr.one_le)
  have hx := Article169.A76N15.scale_pos hn he
  by_cases ho : r ∈ t
  · rw [ite_eq_right (not_not.mpr ho)]
    positivity
  rw [ite_eq_left ho]
  have hc : r.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    exact (Nat.coprime_primes hpr (BD05.early_prime N q
      ((mem_powersetCard.mp (support3 hn ht)).1 hq))).mpr (fun e ↦ ho (e.symm ▸ hq))
  have h := mul_le_mul_of_nonneg_left (level4 hn ht (hS hr) ho).2
    (mul_nonneg (div_nonneg (BL01.mass_nonneg N)
      (Nat.cast_nonneg (modulus (insert r t)).totient : (0:ℝ) ≤ _)) (positive_density he ordinary).le)
  change BG17.main N (insert r t) ≤ _
  unfold BG17.main Ideal53.price
  rw [← mul_assoc]
  refine h.trans_eq ?_
  rw [show modulus (insert r t) = r * modulus t from prod_insert ho,
    Nat.totient_mul hc,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_le,Nat.cast_one,Article169.A76N15.scale]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem narrow (hn : threshold ≤ N) (he : Even N) :
    0.00000015057660021 * H N ≤
    0.01374 * (3 * raw N - extra N (anchors N 0)) +
      0.04122 * third N + 0.0274800000000002748 * spare N := by
  have hm := A76N15.mass_lower hn
  have hs := mul_le_mul (BG08.base_lower hn he) hm (by norm_num)
    (Article169.A76N15.scale_pos hn he)
  change 12.9023388 * H N * 0.0000016823 ≤ smallX N * mass3 N at hs
  have ha : Z10.mass (anchors N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hk : 0 ≤ 3.32 * smallX N * mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he))
      (by linarith only [hm])
  linarith only [hs,narrow_lower hn he,extra_upper hn he (Subset.refl (anchors N 0)),
    mul_le_mul_of_nonneg_left ha hk,P13.hpos (above hn)]

#print axioms narrow

open private Article169.B76N15.lc_le from B76N15
local notation "lc" => Article169.A76N15.localCount

/-- Three copies of each 011 incidence less one for each *other*
anchor. At rank four and above this expression is nonpositive. -/
private def claim (N p : ℕ) :=
  0.01374 * (3 * (lc N p:ℝ) - ((countAt N p 0:ℝ) - 1) * (lc N p:ℝ))

private theorem claim_single (hp : p ∈ single N) : claim N p ≤ B76N15.addend N p := by
  have h : countAt N p 0 = 1 := (mem_filter.mp hp).2
  have h' : (start N p).card = 1 := h
  norm_num [claim,B76N15.addend,h,h',B76N15.taper]
  linarith only [Nat.cast_nonneg (α:=ℝ) (lc N p)]

private theorem claim_multi (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    claim N p ≤ liftAt N p - atRow low N p := by
  have hv := (mem_inter.mp (mem_sdiff.mp hp).1).1
  have hne : countAt N p 0 ≠ 1 := fun h => (mem_sdiff.mp hp).2
    (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  have hb := Article169.A80N18.size hv
  have h := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at h
  change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at h
  by_cases h2 : countAt N p 0 = 2
  · have hu : countAt N p 1 ≤ 7 := by omega
    have hc : ∀ v : Fin 8, v.val.choose 2 ≤ 3 * v.val := by decide +kernel
    have hx := (Nat.cast_le (α:=ℝ)).mpr (hc ⟨countAt N p 1,by omega⟩)
    dsimp only at hx
    push_cast at hx
    rw [h2] at h
    norm_num [claim,liftAt,atRow,low,liftRow,h2]
    push_cast at h
    linarith only [h,hx,Nat.cast_nonneg (α:=ℝ) (countAt N p 1),Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]
  by_cases ht3 : countAt N p 0 = 3
  · have hu : countAt N p 1 ≤ 7 := by omega
    have hc : ∀ v : Fin 8, v.val.choose 2 ≤ 3 * v.val := by decide +kernel
    have hx := (Nat.cast_le (α:=ℝ)).mpr (hc ⟨countAt N p 1,by omega⟩)
    dsimp only at hx
    push_cast at hx
    rw [ht3] at h
    norm_num [claim,liftAt,atRow,low,liftRow,ht3]
    push_cast at h
    linarith only [h,hx,Nat.cast_nonneg (α:=ℝ) (countAt N p 1),Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]
  have hh : claim N p ≤ 0 := by
    unfold claim
    by_cases h0 : countAt N p 0 = 0
    · rw [h0] at h ⊢
      push_cast at h ⊢
      linarith only [h]
    have h3 : (4:ℝ) ≤ countAt N p 0 := by exact_mod_cast (show 4 ≤ countAt N p 0 by omega)
    linarith only [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) (lc N p))]
  have hi := (tariff ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ hb).1
  have ht := (Nat.cast_le (α:=ℝ)).mpr hi
  dsimp only at ht
  push_cast at ht
  unfold liftAt atRow
  linarith only [ht,hh]

private theorem claim_small (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) : claim N p ≤ 605 := by
  have h := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at h
  have hb := Article169.A80N18.size hp
  have hc : (lc N p:ℝ) ≤ 605 := by
    refine h.trans ?_
    exact_mod_cast (show (start N p).card * (countAt N p 1).choose 2 ≤ 605 from
      Nat.mul_le_mul (show countAt N p 0 ≤ 11 by omega)
        (Nat.choose_le_choose 2 (show countAt N p 1 ≤ 11 by omega)))
  unfold claim
  linarith only [hc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (countAt N p 0))
    (Nat.cast_nonneg (α:=ℝ) (lc N p))]

theorem claim_le (hn : threshold ≤ N) :
    0.01374 * (3 * raw N - extra N (anchors N 0)) ≤ keep N + 1210 * (H N / 10^150) := by
  have eq : 0.01374 * (3 * raw N - extra N (anchors N 0)) =
      ∑ p ∈ V20.survivors N, claim N p := by
    have ha : raw N = ∑ p ∈ V20.survivors N, (lc N p:ℝ) := by
      simp only [A76N15.raw,A76N15.actual,← Prime55.count_eq,S14.count,Article169.A76N15.localCount,← sum_boole]
      rw [sum_comm]
    rw [ha,Article169.A76N15.extra_eq hn (low_sub hn) (Subset.refl _),mul_sum,← sum_sub_distrib,mul_sum]
    rfl
  have h1 : (∑ p ∈ single N, claim N p) ≤ singleBack N := sum_le_sum fun p hp => claim_single hp
  have h2 : (∑ p ∈ Base57.clean N \ single N, claim N p) ≤ fresh N - fromNew N := by
    rw [fresh,fromNew,← sum_sub_distrib]
    exact sum_le_sum fun p hp => claim_multi hn hp
  have h3 : (∑ p ∈ V20.survivors N \ Base57.clean N, claim N p) ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (605:ℝ) :=
    sum_le_sum fun p hp => claim_small hn (mem_sdiff.mp hp).1
  rw [sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at h2
  rw [sum_sdiff_eq_sub (show Base57.clean N ⊆ V20.survivors N from inter_subset_left),
    sum_const,nsmul_eq_mul] at h3
  rw [eq,keep]
  linarith only [h1,h2,h3,BN09.exceptional_card hn]

theorem floor (hn : threshold ≤ N) (he : Even N) :
    0.0000001505766002 * H N < keep N + 0.04122 * third N + 0.0274800000000002748 * spare N := by
  linarith only [narrow hn he,claim_le hn,P13.hpos (above hn)]
#print axioms floor


theorem third_nn (N : ℕ) : 0 ≤ third N := Article169.A77N16.loss_nn N _
end Reserve

open Reserve (third spare)
theorem raw_split (hn : threshold ≤ N) (he : Even N) :
    0.60745515064932234 * H N + 0.61495043238485576 * (H N / Real.log N) +
      3 * Base58.triples N - debit N -
      0.6142 * Article169.A77N16.shared N - Short76.cost N + A78N16.rebate N + orient N + released N + fresh N + singleBack N +
      4.00000000000004 * spare N <
      ((Band59.short N).card:ℝ) := by
  have ha := short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h3 := Article169.A77N13.third hn he
  have h4 := Article169.A77N13.fourth hn he
  have h5 := Article169.A77N13.fifth hn he
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 3) at h3
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + Article169.A77N16.loss N (Article169.A76N13.family N 5) at h5
  unfold debit Article169.A77N16.shared Reserve.spare
  linarith only [ha,aggregate hn,Article169.A78N16.mixed_exact hn he,h3,h4,h5,
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 3),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 4),
    Article169.A77N16.loss_nn N (Article169.A76N13.family N 5),lower011 hn he,
    Reserve.fourth_sharp hn he,priced hn he,P13.hpos (above hn),hq]


theorem fresh_bound (hn : threshold ≤ N) (he : Even N) :
    0.1993804375604887624 * H N + 6.18971045742329664 * (H N / log N) -
      4.00000000000005 * totalErr N - Window78.cost N + refunds N + A80N14.bonus N + fresh N + singleBack N +
      2 * third N + 4.00000000000004 * spare N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold refunds Window78.cost credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,raw_split hn he,
    Article169.A77N16.exact0 hn he,Reserve.third_joint hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,A80N19.off_diagonal hn he,hp,hh]

/-- These are genuinely unused layer contributions; the old refunds,
the old row cost, and the exclusion bonus are unchanged. -/
def leftover (N : ℕ) :=
  1.95878 * third N + 3.9725200000000397252 * spare N

theorem leftover_nn (N : ℕ) : 0 ≤ leftover N := by
  unfold leftover
  linarith only [Reserve.third_nn N,Reserve.spare_nn N]

theorem intact (hn : threshold ≤ N) (he : Even N) :
    0.1993805881370889624 * H N + 6.18971045742329664 * (H N / log N) -
      4.00000000000005 * totalErr N - Window78.cost N + refunds N + A80N14.bonus N +
      fromNew N + leftover N < (D b170 N:ℝ) := by
  have h := Reserve.floor hn he
  unfold keep at h
  unfold leftover
  linarith only [h,fresh_bound hn he]

def returned (N : ℕ) := refunds N - Window78.cost N + A80N18.bill N - used N + leftover N

theorem returned_ge (hn : threshold ≤ N) :
    (500/89) * A79N18.untouched N +
      1.228141 * loss N 1 + 1.270705 * loss N 2 +
      A78N03.credit N 0.222 + 2 * A78N17.plus00 N + A79N13.returned N +
      (500/89)*(0.00734375 * A80N18.hits N + 0.00001 * A79N18.correction N) +
      A80N13.uplift N + Window79.pairGain N + A80N19.offGain80 N + leftover N ≤ returned N := by
  unfold returned refunds used
  have hr := A80N18.reconcile N
  unfold A80N18.bank at hr
  linarith only [hr,A80N18.carry_ge N,cheaper N,(high_caps N).2,
    A80N18.extra_exact N,A80N18.other_ge hn,saved_left N]

theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.2014477408764179624 * H N + 6.19177761016262364 * (H N / log N) -
      4.00000000000005 * totalErr N - A80N18.bill N + returned N + A80N14.bonus N <
        (D b170 N:ℝ) := by
  unfold returned
  have h := with_cubic hn he
  unfold keep at h
  linarith only [h,intact hn he]

#print axioms fresh_bound
#print axioms intact
#print axioms returned_ge
#print axioms excluded

/-! A second use of the same incidence statistic, paid out of different
accounts. The short-row payment above came from excess revenue and
singletons. Here only the unspent nonfree fee is used. -/
namespace Reserve
open private Article169.A76N15.localCount Article169.A76N15.extra_eq from A76N15
open private Article169.B76N15.lc_le from B76N15
local notation "lc2" => Article169.A76N15.localCount

def hit (N : ℕ) := max (3 * A76N15.raw N - A76N15.extra N (J12a.band N 0)) 0

theorem bounded (hn : threshold ≤ N) : hit N ≤ A80N18.pool N := by
  have h : 3 * A76N15.raw N - A76N15.extra N (J12a.band N 0) ≤ A80N18.pool N := by
    have ha : A76N15.raw N = ∑ p ∈ V20.survivors N, (lc2 N p:ℝ) := by
      simp only [A76N15.raw,A76N15.actual,← Prime55.count_eq,S14.count,Article169.A76N15.localCount,← sum_boole]
      rw [sum_comm]
    rw [ha,Article169.A76N15.extra_eq hn (A76N15.low_sub hn) (Subset.refl _),
      mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun p _ => ?_
    change 3 * (lc2 N p:ℝ) - ((countAt N p 0:ℝ) - 1) * lc2 N p ≤ A80N18.poolAt N p
    have ht := Article169.B76N15.lc_le hn p
    rw [Article169.A76N16.pair11] at ht
    change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at ht
    have hk : 4 - (countAt N p 0:ℝ) ≤ ((4-countAt N p 0:ℕ):ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show 4 ≤ 4-countAt N p 0 + countAt N p 0 by omega)
    unfold A80N18.poolAt
    linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (lc2 N p)),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (4-countAt N p 0))]
  exact max_le h (sum_nonneg fun _ _ => by unfold A80N18.poolAt; positivity)

def drawFee (N : ℕ) := (500/89) * (0.01954 * hit N)

theorem fee_retained (hn : threshold ≤ N) :
    fromSide N + fromFee N + drawFee N + (500/89) * A79N18.untouched N ≤
    A78N16.rebate N + (500/89) * Balance78.rebate N := by
  unfold drawFee
  have h := cheaper N
  unfold A80N18.draw at h
  linarith only [h,A80N18.side_limit N,A80N18.pool_unspent N,bounded hn]

theorem fee_lower (hn : threshold ≤ N) (he : Even N) :
    0.0000012030268256 * H N < drawFee N + 0.33 * third N + 0.22 * spare N := by
  unfold drawFee hit
  linarith only [narrow hn he,third_nn N,spare_nn N,P13.hpos (above hn),
    le_max_left (3 * A76N15.raw N - A76N15.extra N (J12a.band N 0)) (0:ℝ)]
end Reserve

def bank (N : ℕ) := returned N - Reserve.drawFee N - 0.33 * third N - 0.22 * spare N

theorem bank_ge (hn : threshold ≤ N) :
    (500/89) * A79N18.untouched N +
      1.228141 * loss N 1 + 1.270705 * loss N 2 +
      A78N03.credit N 0.222 + 2 * A78N17.plus00 N + A79N13.returned N +
      (500/89)*(0.00734375 * A80N18.hits N + 0.00001 * A79N18.correction N) +
      A80N13.uplift N + Window79.pairGain N + A80N19.offGain80 N +
      1.62878 * third N + 3.7525200000000397252 * spare N ≤ bank N := by
  unfold bank returned refunds used leftover Window78.credit Window78.shortCredit
    Window78.cost A80N18.bill
  linarith only [Reserve.fee_retained hn,(high_caps N).2,
    A80N18.extra_exact N,A80N18.other_ge hn,saved_left N]

theorem combined (hn : threshold ≤ N) (he : Even N) :
    0.2014489439032435624 * H N + 6.19177761016262364 * (H N / log N) -
      4.00000000000005 * totalErr N - A80N18.bill N + bank N + A80N14.bonus N <
        (D b170 N:ℝ) := by
  unfold bank
  linarith only [excluded hn he,Reserve.fee_lower hn he]

theorem fromNew_nn (N : ℕ) : 0 ≤ fromNew N :=
  sum_nonneg fun _ _ => by unfold atRow; positivity

#print axioms Reserve.fee_retained
#print axioms Reserve.fee_lower
#print axioms bank_ge
#print axioms combined
end Article169.A81N18
