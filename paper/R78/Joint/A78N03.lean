import Pair77
import Strip77

/-! Recover the positive shortfall before summing over the two strips.
The ordered-quotient payment stays separate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.A78N03
open Finset Filter Real Sift Anchor57 Charge55 R70A01 Panel74 GoldbachBelowTwo.Sieve
open private Article169.BN15.param Article169.BN15.local_pos from Route58.N15
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
attribute [local irreducible] Mertens52.eps
variable {N r q : ℕ} {z : ℕ × ℕ} {t : ℝ}

def quoted (N : ℕ) (z : ℕ × ℕ) :=
  H N * (4 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) * Z13.a z.1 * Z13.a z.2
def gap (N : ℕ) (z : ℕ × ℕ) := max 0 (quoted N z - Anchor57.actual N z)
def refund (N : ℕ) (S : Finset (ℕ × ℕ)) :=
  ∑ z ∈ S, (R70A04.price N z + residue N z) * gap N z
def credit (N : ℕ) (t : ℝ) :=
  refund N (B76N08.strip N) + refund N (A77N08.strip N t)

theorem refund_nonneg (N : ℕ) (S : Finset (ℕ × ℕ)) : 0 ≤ refund N S := by
  refine sum_nonneg fun z _ ↦ mul_nonneg (add_nonneg ?_ (le_max_left _ _)) (le_max_left _ _)
  exact div_nonneg (le_max_left _ _) (add_nonneg (by norm_num)
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)))

theorem credit_nonneg (N : ℕ) (t : ℝ) : 0 ≤ credit N t :=
  add_nonneg (refund_nonneg _ _) (refund_nonneg _ _)

private theorem factor (hn : threshold ≤ N) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ G19.late N) (hc : 0.1953125 ≤ V04.size N q) (hd : V04.size N q < 0.22808) :
    BN15.actual N r q ≤ (0.999875706 * 0.310059879) / (0.499899 - (V04.size N r + V04.size N q)) := by
  let u := 0.499899 - (V04.size N r + V04.size N q)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := Real.log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn hq).1.pos
  obtain ⟨ha,hb⟩ := BM19.band_size hr
  unfold ordinary at ha
  have hu : ordinary ≤ u := by unfold u ordinary; linarith only [hb,hd]
  have hu0 : 0 < u := by unfold u; linarith only [hb,hd]
  have hu1 : u*11.49 ≤ 3 := by unfold u; linarith only [ha,hc]
  have hm : (N:ℝ)^u = (N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q) := by
    rw [show u = 0.499899 - (Real.log r/Real.log N + Real.log q/Real.log N) by rfl,
      Real.rpow_sub h0, Real.rpow_add h0, Real.rpow_def_of_pos h0 (Real.log r/Real.log N),
      Real.rpow_def_of_pos h0 (Real.log q/Real.log N),
      mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hl.ne',Real.exp_log hr0,Real.exp_log hq0]
  rw [BN15.actual,← hm,Article169.BN15.param hn hu,
    buchstabF_on_zero_three _ (by positivity) hu1]
  change _ ≤ (0.999875706 * 0.310059879) / u
  refine le_trans (add_le_add le_rfl Article169.BP08.eps_le) ?_
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity : 0 < u*11.49),sub_mul,
    ← mul_assoc,div_mul_cancel₀ _ hu0.ne']
  linarith only [BP15.constant_upper,hu1]

private theorem raised (hn : threshold ≤ N) (he : Even N) (hr : z.1 ∈ J12a.band N 0)
    (hq : z.2 ∈ G19.late N) (hc : 0.1953125 ≤ V04.size N z.2)
    (hd : V04.size N z.2 < 0.22808) (hne : z.1 ≠ z.2) (hq0 : 0 ≤ Z13.a z.2) :
    Anchor57.actual N z + gap N z ≤ (12.900735856423 * H N) *
      (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) *
      Z13.a z.1 * Z13.a z.2 + Article169.BM15.discrepancy N {z.1,z.2} := by
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have pq := (Prime55.facts hn hq).1
  have hlev : Kernel53.factor true N ordinary (BE07.radius N {z.1,z.2}) ≤
      BN15.actual N z.1 z.2 := by
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    exact le_rfl
  have ha : Anchor57.actual N z ≤
      Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N) +
        Article169.BM15.discrepancy N {z.1,z.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  have hp := Article169.R64A03.price_pair he pr pq hne (hlev.trans (factor hn hr hq hc hd))
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hr0 := Article169.BN15.local_pos hn hr
  have hu : 0 < 0.499899 - (V04.size N z.1 + V04.size N z.2) := by
    linarith only [(BM19.band_size hr).2,hd]
  unfold gap
  rcases max_choice (0:ℝ) (quoted N z - Anchor57.actual N z) with hx|hx
  · rw [hx,add_zero]
    refine (ha.trans (add_le_add hp le_rfl)).trans (add_le_add ?_ le_rfl)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hr0) hq0
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hu]
    linarith only [hb,P13.hpos (above hn)]
  rw [hx,show Anchor57.actual N z + (quoted N z - Anchor57.actual N z) = quoted N z by ring]
  refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
  unfold quoted
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hr0) hq0
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right hu]
  linarith only [P13.hpos (above hn)]

private theorem envelope (hn : threshold ≤ N) (he : Even N)
    {T S : Finset (ℕ × ℕ)} (sub : T ⊆ S) (w f : ℕ × ℕ → ℝ) {c : ℝ}
    (bounds : ∀ z ∈ S, z.1 ∈ J12a.band N 0 ∧ z.2 ∈ G19.late N ∧
      0.1953125 ≤ V04.size N z.2 ∧ V04.size N z.2 < 0.22808 ∧ 0 ≤ Z13.a z.2)
    (distinct : ∀ z ∈ T, z.1 ≠ z.2)
    (hw : ∀ z ∈ S, 0 ≤ w z)
    (major : ∀ z ∈ S, w z * (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) *
      Z13.a z.1 * Z13.a z.2 ≤ f z)
    (estimate : (∑ z ∈ S, f z) ≤ c) :
    (∑ z ∈ T, w z * (Anchor57.actual N z + gap N z)) ≤ (12.900735856423 * H N) * c +
      ∑ z ∈ T, w z * Article169.BM15.discrepancy N {z.1,z.2} := by
  have hp : 0 ≤ 12.900735856423 * H N := mul_nonneg (by norm_num) (P13.hpos (above hn)).le
  have e : (∑ z ∈ T, f z) ≤ c := by
    refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans estimate
    intro z hz _
    obtain ⟨hr,_,_,hd,hq0⟩ := bounds z hz
    refine le_trans ?_ (major z hz)
    refine mul_nonneg (mul_nonneg (mul_nonneg (hw z hz) (div_nonneg (by norm_num) ?_))
      (Article169.BN15.local_pos hn hr)) hq0
    linarith only [(BM19.band_size hr).2,hd]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left e hp) le_rfl)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z hz ↦ ?_
  obtain ⟨hr,hq,hc,hd,hq0⟩ := bounds z (sub hz)
  refine (mul_le_mul_of_nonneg_left (raised hn he hr hq hc hd (distinct z hz) hq0)
    (hw z (sub hz))).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (major z (sub hz)) hp)

#print axioms raised

open private Article169.B76N08.range_r Article169.B76N08.qpos
  Article169.B76N08.payment Article169.B76N08.num from B76N08
open private Article169.A77N03.Right.point Article169.A77N03.Right.both
  Article169.A77N03.Right.term Article169.A77N03.Right.estimate
  Article169.A77N03.Right.V Article169.A77N03.Right.widths Article169.A77N03.full_budget from A77N03

section Common
open B76N08 (strip rect strip_sub amount charge localError)

/-- The double charge with a fresh credit on the actual, un-ordered population. -/
theorem common (hn : threshold ≤ N) (he : Even N) :
    amount N false + amount N true + refund N (strip N) ≤
      (12.900735856423 * H N) * 0.019954429093444 + 409/566 * B76N08.error N := by
  have h : localError N false + localError N true ≤ 409/566 * B76N08.error N := by
    rw [localError,localError,← sum_add_distrib,B76N08.error,mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hm := strip_sub hn hz
    obtain ⟨hl,hu⟩ := Article169.B76N08.range_r (mem_product.mp hm).1
    have hv := (mem_filter.mp hz).2.2
    rw [(Article169.B76N08.payment false hm).1,(Article169.B76N08.payment true hm).1,← add_div,
      div_le_iff₀ (by linarith only [hl])]
    norm_num [Article169.B76N08.num]
    linarith only [hu,hv]
  have e : amount N false + amount N true + refund N (strip N) ≤
      (12.900735856423 * H N) * 0.019954429093444 + (localError N false + localError N true) := by
    have h' := envelope hn he (strip_sub hn) (fun z => charge false N z + charge true N z)
      (Article169.A77N03.Right.term N) (by
        intro z hz
        obtain ⟨hr,hq⟩ := mem_product.mp hz
        obtain ⟨h0,h1,h2⟩ := mem_filter.mp hq
        exact ⟨hr,h0,h1,by linarith only [h2],Article169.B76N08.qpos hn hq⟩)
      (fun _ hz => (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2)
      (fun _ hz => Article169.A77N03.Right.both hz) (by
        intro z hz
        obtain ⟨hr,hq⟩ := mem_product.mp hz
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Article169.A77N03.Right.point hz) (Article169.BN15.local_pos hn hr))
          (Article169.B76N08.qpos hn hq))
      (Article169.A77N03.Right.estimate hn)
    rw [amount,amount,refund,localError,localError,← sum_add_distrib,← sum_add_distrib,
      ← sum_add_distrib]
    refine le_trans (le_of_eq ?_) (h'.trans_eq ?_)
    · refine sum_congr rfl fun z _ => ?_
      norm_num [B76N08.charge]; ring
    · exact congrArg (_ + ·) (sum_congr rfl fun z _ => add_mul _ _ _)
  exact e.trans (add_le_add le_rfl h)

end Common

section Extension
open A77N08 (strip rect strip_sub amount charge localError error jointFee coefficient
  Valid cost rate remaining shared_error split_middle ordered_eq base)
open private Article169.A77N08.qpos Article169.A77N08.payment Article169.A77N08.term
  Article169.A77N08.point Article169.A77N08.range_r Article169.A77N08.num
  Article169.A77N08.estimate Article169.A77N08.rate_nonneg from A77N08

private theorem extendOne (hn : threshold ≤ N) (he : Even N) (ht : Valid t) (b : Bool) :
    (∑ z ∈ strip N t, charge b N z * (Anchor57.actual N z + gap N z)) ≤
      (12.900735856423 * H N) * coefficient t b + localError N t b := by
  refine envelope hn he (strip_sub hn ht) (charge b N) (Article169.A77N08.term N b)
    ?_ (fun _ hz => (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2)
    (fun _ hz => (Article169.A77N08.payment ht b hz).2.1.le) ?_
    (Article169.A77N08.estimate hn ht b)
  · intro z hz
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp hq
    exact ⟨hr,h0,by linarith only [h1],h2.trans_le ht.2,Article169.A77N08.qpos hn hq⟩
  · intro z hz
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Article169.A77N08.point ht b hz) (Article169.BN15.local_pos hn hr))
      (Article169.A77N08.qpos hn hq)

theorem extension (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    amount N t false + amount N t true + refund N (strip N t) ≤
      0.999874663 * cost t * H N + jointFee t * error N t := by
  have h : localError N t false + localError N t true ≤ jointFee t * error N t := by
    rw [localError,localError,← sum_add_distrib,A77N08.error,mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hm := strip_sub hn ht hz
    obtain ⟨hl,hu⟩ := Article169.A77N08.range_r (mem_product.mp hm).1
    have hv := (mem_filter.mp hz).2.2
    rw [(Article169.A77N08.payment ht false hm).1,(Article169.A77N08.payment ht true hm).1,← add_div,
      div_le_iff₀ (by linarith only [hl])]
    norm_num [Article169.A77N08.num,jointFee]
    have h' := mul_nonneg (sub_nonneg.mpr hu.le)
      (by linarith only [ht.2] : 0 ≤ 0.2945 - t)
    linarith only [hu,hv,h']
  have h' := add_le_add (extendOne hn he ht false) (extendOne hn he ht true)
  have hp := mul_nonneg (add_nonneg (Article169.A77N08.rate_nonneg hn ht false)
    (Article169.A77N08.rate_nonneg hn ht true)) (P13.hpos (above hn)).le
  rw [amount,amount,refund,← sum_add_distrib,← sum_add_distrib]
  rw [← sum_add_distrib] at h'
  refine le_trans (le_of_eq ?_) (h'.trans ?_)
  · refine sum_congr rfl fun z _ => ?_
    norm_num [A77N08.charge]; ring
  · unfold cost rate
    linarith only [h,hp]

theorem shared_middle (hn : threshold ≤ N) (he : Even N) (ht : Valid t) :
    Middle76.charge N + 409/566 * B76N08.error N + refund N (strip N t) ≤
      remaining N t + 0.999874663 * cost t * H N +
      (1.000000000001 * jointFee t) * totalErr N := by
  have h0 : 409/566 ≤ jointFee t := by
    rw [jointFee,le_div_iff₀ (by norm_num)]
    linarith only [ht.1]
  have hp : 0 ≤ B76N08.error N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h := mul_le_mul_of_nonneg_left (shared_error hn he ht)
    ((by norm_num : (0:ℝ) ≤ 409/566).trans h0)
  rw [split_middle hn ht,add_assoc (base N t),ordered_eq]
  change remaining N t + (amount N t false + amount N t true) + _ + refund N (strip N t) ≤ _
  linarith only [extension hn he ht,h,mul_le_mul_of_nonneg_right h0 hp]


end Extension
#print axioms common
#print axioms shared_middle

open private Article169.A76N03.previous Article169.A76N03.raw Article169.A76N03.err from A76N03
open Next75A18 (tailFrom)
open A77N03 (fifth_saving error)
theorem combined (hn : threshold ≤ N) (he : Even N) :
    R66A12.bill N (R70A04.price N) + tailFrom N 0.1345 + A76N11.missed N true +
      B76N03.missed N + B76N08.missed N + refund N (B76N08.strip N) +
        max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
    B76N08.outside N + 0.45177782992097 * H N +
      0.722614840991 * totalErr N + tailFrom N 0.216 := by
  have hb : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hp : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have benefit : max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
      0.370396 * B76N03.bandError N + 0.000000000000001 * H N := by
    refine max_le (add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) ?_
    linarith only [A77N03.Left.base_price hn he,hb,P13.hpos (above hn)]
  rw [Next75A18.split,A76N03.split,A76N11.split_tail,B76N03.split]
  linarith only [benefit,A77N03.Seventh.shared hn he,common hn he,hb,P13.hpos (above hn),Article169.A77N03.full_budget hn he,A76N11.full_shared hn he,
    B76N08.split_bill hn,B76N08.split_tail N,Article169.A76N03.previous hn he,
    Article169.A76N03.raw hn he,mul_le_mul_of_nonneg_left (fifth_saving hn) hp]

open Middle76 (charge region)
theorem reduce (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + refund N (B76N08.strip N) +
      max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
       Middle76.charge N + 0.46293004069097 * H N + A77N03.error * totalErr N := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge A77N03.error
  linarith only [h,hx,Next75A01.joint_saved hn he,combined hn he,B76N05.corner hn he]


#print axioms reduce

/-- Apply with either endpoint. The correction for the shared error is retained. -/
theorem both_strips (hn : threshold ≤ N) (he : Even N) (ht : A77N08.Valid t) :
    Short76.cost N + credit N t ≤
      A77N08.remaining N t - max 0 (A77N03.Left.base N - 0.076584186333421 * H N) -
      (409/566) * B76N08.error N + (0.46293004069097 + 0.999874663 * A77N08.cost t) * H N +
      (A77N03.error + 1.000000000001 * A77N08.jointFee t) * totalErr N := by
  unfold credit
  linarith only [reduce hn he,shared_middle hn he ht]

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + credit N 0.222 ≤
      Pair77.rest N + 0.54347465400531 * H N + 1.835 * totalErr N := by
  have h := both_strips hn he (show A77N08.Valid 0.222 by norm_num [A77N08.Valid])
  have hc := mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.1 (P13.hpos (above hn)).le
  unfold A77N08.jointFee A77N03.error at h
  unfold Pair77.rest
  linarith only [h,hc,P13.hpos (above hn),Band55.total_nonneg N]

theorem strip_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + credit N 0.22808 ≤
      Strip77.rest N + 0.62809243463708 * H N + 1.856 * totalErr N := by
  have h := both_strips hn he (show A77N08.Valid 0.22808 by norm_num [A77N08.Valid])
  have hc := mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.2.2.2 (P13.hpos (above hn)).le
  unfold A77N08.jointFee A77N03.error at h
  unfold Strip77.rest
  linarith only [h,hc,P13.hpos (above hn),Band55.total_nonneg N]

theorem pair_count (hn : threshold ≤ N) (he : Even N) :
    5.27559012267692676 * H N + 5.963748024437799 * (H N / Real.log N) -
      48.185 * totalErr N - Pair77.cost N - (OffDiagonal.count N:ℝ) +
        credit N 0.222 < (D b170 N:ℝ) := by
  have h := Surplus77.count hn he
  unfold Surplus77.cost at h
  unfold Pair77.cost
  linarith only [h,pair_price hn he,Pair77.separate hn,Pair77.upper hn he,
    Band55.total_nonneg N,P13.hpos (above hn)]

theorem strip_count (hn : threshold ≤ N) (he : Even N) :
    5.31688906280512254 * H N + 5.963748024437799 * (H N / Real.log N) -
      44.22 * totalErr N - Strip77.cost N - (OffDiagonal.count N:ℝ) +
        credit N 0.22808 < (D b170 N:ℝ) := by
  have h := Reduced77.count hn he
  unfold Reduced77.cost at h
  unfold Strip77.cost
  linarith only [h,strip_price hn he]

#print axioms pair_price
#print axioms strip_price
#print axioms pair_count
#print axioms strip_count

/-! Numerical lower bounds on the new credits, in terms of the actual base bills.
Only the positive shortfall from the un-ordered count enters these bounds. -/
open Base59
open private Article169.BP11.cut_iff from Route59.P11

private def block (N : ℕ) (a b : ℝ) :=
  (primes (Cut.z N b) \ primes (Cut.z N a)).filter (fun p => ¬ p ∣ N)

private def slab (N : ℕ) (a b : ℝ) :=
  (panel N).filter fun z => a ≤ V04.size N z.2 ∧ V04.size N z.2 < b

private theorem contains (hn : threshold ≤ N) {a b : ℝ}
    (ha : 0.1953125 ≤ a) (hb : b ≤ 0.22808) :
    J12a.band N 0 ×ˢ block N a b ⊆ slab N a b := by
  intro z hz
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨h,hnd⟩ := mem_filter.mp hq
  obtain ⟨hu,hl⟩ := mem_sdiff.mp h
  obtain ⟨hup,pr⟩ := mem_filter.mp hu
  have h1 : V04.size N z.2 < b := (Article169.BP11.cut_iff hn pr).mp (mem_range.mp hup)
  have h0 : a ≤ V04.size N z.2 := le_of_not_gt fun h' =>
    hl (mem_filter.mpr ⟨mem_range.mpr ((Article169.BP11.cut_iff hn pr).mpr h'),pr⟩)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hqN : z.2 < N := (mem_range.mp hup).trans_le (show Cut.z N b ≤ N from
    Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hN
      (show b ≤ 1 by linarith only [hb])).trans_eq (Real.rpow_one _)))
  have hu' := (BM19.band_size hr).2
  have hne : z.1 ≠ z.2 := by
    intro e
    rw [e] at hu'
    linarith only [hu',h0,ha]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hr,V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqN,pr⟩,hnd,?_,?_⟩⟩,hne⟩,?_⟩,h0,h1⟩
  · unfold shifted
    linarith only [h0,ha]
  · linarith only [h1,hb]
  · unfold R70A01.level
    linarith only [hu',h1,hb]

private theorem floor_bound (hn : threshold ≤ N) {a b k m w : ℝ}
    (ha : 0.1953125 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.22808)
    (hk : 0 ≤ k) (hm : 0 ≤ m) (hw : 0 ≤ w)
    (hlog : w + 2/10^12 ≤ Real.log (b/a))
    (hk' : k * (0.178 + 0.087032) * (0.499899 - (0.087032 + a)) ≤ (0.2945/3)*4)
    (hm' : m * (0.2945/3) ≤ (0.2945/3) + (0.087032+a-161/750)) :
    m * max 0 (k * (0.187682162 * w) * H N -
      ∑ z ∈ slab N a b, R70A04.price N z * Anchor57.actual N z) ≤
      refund N (slab N a b) := by
  have hW : 0.187682162 ≤ ∑ r ∈ J12a.band N 0, Z13.a r := BD11.band0 hn
  have hV : w ≤ ∑ q ∈ block N a b, Z13.a q :=
    le_trans (by linarith only [hlog] : w ≤ Real.log (b/a) - 2/10^12)
      (BD11.interval_lower hn (by linarith only [ha]) hab (by linarith only [hb]))
  have hp (z : ℕ × ℕ) (hz : z ∈ slab N a b) :
      0 ≤ R70A04.price N z ∧ m * R70A04.price N z ≤ R70A04.price N z + residue N z ∧
      k * H N * (Z13.a z.1 * Z13.a z.2) ≤ R70A04.price N z * quoted N z := by
    obtain ⟨hx,hl,hu⟩ := mem_filter.mp hz
    obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
    obtain ⟨hrl,hru⟩ := Article169.B76N08.range_r hr
    have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [hrl]
    have he : 0 < 0.499899 - (V04.size N z.1 + V04.size N z.2) := by linarith only [hru,hu,hb]
    have hq' : V04.size N z.2 ≤ 0.2945 := by linarith only [hu,hb]
    have eq : R70A04.price N z = (0.2945/3)/(0.178+V04.size N z.1) := by
      unfold R70A04.price R70A04.share R66A12.high
      rw [max_eq_left (sub_nonpos.mpr hq'),max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),sub_zero]
    refine ⟨by rw [eq]; positivity,?_,?_⟩
    · refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
      rw [add_sub_cancel,eq,R70A01.fee,← mul_div_assoc]
      unfold BN11.price Base57.pay Base57.y
      rw [max_eq_right (sub_nonneg.mpr hq'),div_le_div_iff_of_pos_right hd]
      linarith only [hl,hrl,hm']
    · have hq0 : 0 ≤ Z13.a z.2 := div_nonneg zero_le_one (sub_nonneg.mpr
        (by exact_mod_cast (mem_filter.mp (V04.mem_band.mp hq).1).2.one_le))
      have h0 : k ≤ R70A04.price N z * (4/(0.499899 - (V04.size N z.1 + V04.size N z.2))) := by
        rw [eq,div_mul_div_comm,le_div_iff₀ (mul_pos hd he),← mul_assoc]
        have hd' : (0.178 + V04.size N z.1) * (0.499899 - (V04.size N z.1 + V04.size N z.2)) ≤
            (0.178 + 0.087032) * (0.499899 - (0.087032+a)) := by
          have h1 := mul_nonneg (sub_nonneg.mpr hrl)
            (show 0 ≤ V04.size N z.1 + 0.087032 + a - 0.321899 by linarith only [hrl,ha])
          linarith only [h1,mul_nonneg hd.le (sub_nonneg.mpr hl)]
        linarith only [hk',mul_le_mul_of_nonneg_left hd' hk]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 (P13.hpos (above hn)).le)
        (mul_nonneg (Article169.BN15.local_pos hn hr) hq0)).trans_eq ?_
      unfold quoted
      ring
  have hQ : k * (0.187682162 * w) * H N ≤ ∑ z ∈ slab N a b, R70A04.price N z * quoted N z := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul hW hV hw ((by norm_num : (0:ℝ) ≤ 0.187682162).trans hW))
      (mul_nonneg hk (P13.hpos (above hn)).le)
    rw [sum_mul_sum,← sum_product',mul_sum] at h
    rw [mul_right_comm]
    refine h.trans (le_trans (sum_le_sum fun z hz => (hp z (contains hn ha hb hz)).2.2)
      (sum_le_sum_of_subset_of_nonneg (contains hn ha hb) ?_))
    intro z hz _
    obtain ⟨hx,_,hu⟩ := mem_filter.mp hz
    obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1
    refine mul_nonneg (hp z hz).1 (mul_nonneg (mul_nonneg (mul_nonneg (P13.hpos (above hn)).le
      (div_nonneg (by norm_num) ?_)) (Article169.BN15.local_pos hn hr))
      (div_nonneg zero_le_one (sub_nonneg.mpr ?_)))
    · linarith only [(BM19.band_size hr).2,hu,hb]
    · exact_mod_cast (mem_filter.mp (V04.mem_band.mp hq).1).2.one_le
  rw [mul_max_of_nonneg _ _ hm,mul_zero]
  refine max_le (refund_nonneg _ _) ((mul_le_mul_of_nonneg_left (sub_le_sub hQ (le_refl (∑ z ∈ slab N a b, R70A04.price N z * Anchor57.actual N z))) hm).trans ?_)
  rw [← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [← mul_sub,← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
    (mul_nonneg hm (hp z hz).1)) (mul_le_mul_of_nonneg_right (hp z hz).2.1 (le_max_left _ _))

#print axioms floor_bound

private def bill (N : ℕ) (a b : ℝ) :=
  ∑ z ∈ slab N a b, R70A04.price N z * Anchor57.actual N z

private def Earn (N : ℕ) (a b m e : ℝ) : Prop :=
  m * (e * H N - bill N a b) ≤ refund N (slab N a b)

private theorem splice {a b c m x y : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : Earn N a b m x) (g : Earn N b c m y) : Earn N a c m (x+y) := by
  have split (f : ℕ × ℕ → ℝ) :
      (∑ z ∈ slab N a c, f z) = (∑ z ∈ slab N a b, f z) + ∑ z ∈ slab N b c, f z := by
    rw [← sum_filter_add_sum_filter_not _ (fun z => V04.size N z.2 < b)]
    congr 1
    · refine sum_congr ?_ (fun _ _ => rfl)
      ext z
      simp only [slab,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h =>
        ⟨⟨h.1,h.2.1,h.2.2.trans_le hbc⟩,h.2.2⟩⟩
    · refine sum_congr ?_ (fun _ _ => rfl)
      ext z
      simp only [slab,mem_filter,not_lt]
      exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h =>
        ⟨⟨h.1,hab.trans h.2.1,h.2.2⟩,h.2.1⟩⟩
  unfold Earn bill refund at *
  rw [split,split]
  linarith only [h,g]

private theorem close_floor {a b m e x : ℝ} (hn : threshold ≤ N) (hm : 0 ≤ m)
    (hx : x ≤ e) (h : Earn N a b m e) :
    m * max 0 (x * H N - bill N a b) ≤ refund N (slab N a b) := by
  rw [mul_max_of_nonneg _ _ hm,mul_zero]
  exact max_le (refund_nonneg _ _) ((mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_right hx (P13.hpos (above hn)).le) le_rfl) hm).trans h)


private theorem piece1 (hn : threshold ≤ N) :
    Earn N 0.1953125 0.200484375 1.689417 (6.810165260945 * (0.187682162 * 0.026135473601)) := by
  have h := floor_bound hn (a := 0.1953125) (b := 0.200484375) (m := 1.689417) (k := 6.810165260945) (w := 0.026135473601)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      let u : ℝ := (0.200484375 - 0.1953125) / (0.200484375 + 0.1953125)
      have hl := sum_range_le_log_div (by norm_num [u] : 0 ≤ u) (by norm_num [u] : u < 1) 3
      rw [show (0.200484375:ℝ)/0.1953125 = (1+u)/(1-u) by norm_num [u]]
      norm_num [sum_range_succ,u] at hl ⊢
      linarith only [hl]) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num : (0:ℝ) ≤ 1.689417)).trans h

private theorem piece2 (hn : threshold ≤ N) :
    Earn N 0.200484375 0.20565625 1.689417 (6.976004267120 * (0.187682162 * 0.025469772118)) := by
  have h := floor_bound hn (a := 0.200484375) (b := 0.20565625) (m := 1.689417) (k := 6.976004267120) (w := 0.025469772118)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      let u : ℝ := (0.20565625 - 0.200484375) / (0.20565625 + 0.200484375)
      have hl := sum_range_le_log_div (by norm_num [u] : 0 ≤ u) (by norm_num [u] : u < 1) 3
      rw [show (0.20565625:ℝ)/0.200484375 = (1+u)/(1-u) by norm_num [u]]
      norm_num [sum_range_succ,u] at hl ⊢
      linarith only [hl]) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num : (0:ℝ) ≤ 1.689417)).trans h

private theorem piece3 (hn : threshold ≤ N) :
    Earn N 0.20565625 0.210828125 1.689417 (7.150121787901 * (0.187682162 * 0.024837142411)) := by
  have h := floor_bound hn (a := 0.20565625) (b := 0.210828125) (m := 1.689417) (k := 7.150121787901) (w := 0.024837142411)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      let u : ℝ := (0.210828125 - 0.20565625) / (0.210828125 + 0.20565625)
      have hl := sum_range_le_log_div (by norm_num [u] : 0 ≤ u) (by norm_num [u] : u < 1) 3
      rw [show (0.210828125:ℝ)/0.20565625 = (1+u)/(1-u) by norm_num [u]]
      norm_num [sum_range_succ,u] at hl ⊢
      linarith only [hl]) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num : (0:ℝ) ≤ 1.689417)).trans h

private theorem piece4 (hn : threshold ≤ N) :
    Earn N 0.210828125 0.216 1.689417 (7.333153573847 * (0.187682162 * 0.024235179610)) := by
  have h := floor_bound hn (a := 0.210828125) (b := 0.216) (m := 1.689417) (k := 7.333153573847) (w := 0.024235179610)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      let u : ℝ := (0.216 - 0.210828125) / (0.216 + 0.210828125)
      have hl := sum_range_le_log_div (by norm_num [u] : 0 ≤ u) (by norm_num [u] : u < 1) 3
      rw [show (0.216:ℝ)/0.210828125 = (1+u)/(1-u) by norm_num [u]]
      norm_num [sum_range_succ,u] at hl ⊢
      linarith only [hl]) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num : (0:ℝ) ≤ 1.689417)).trans h

private theorem piece5 (hn : threshold ≤ N) :
    Earn N 0.216 0.219 1.900156 (7.525802182500 * (0.187682162 * 0.013793322129)) := by
  have h := floor_bound hn (a := 0.216) (b := 0.219) (m := 1.900156) (k := 7.525802182500) (w := 0.013793322129)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      let u : ℝ := (0.219 - 0.216) / (0.219 + 0.216)
      have hl := sum_range_le_log_div (by norm_num [u] : 0 ≤ u) (by norm_num [u] : u < 1) 3
      rw [show (0.219:ℝ)/0.216 = (1+u)/(1-u) by norm_num [u]]
      norm_num [sum_range_succ,u] at hl ⊢
      linarith only [hl]) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num : (0:ℝ) ≤ 1.900156)).trans h

private theorem piece6 (hn : threshold ≤ N) :
    Earn N 0.219 0.222 1.900156 (7.642260406682 * (0.187682162 * 0.013605652052)) := by
  have h := floor_bound hn (a := 0.219) (b := 0.222) (m := 1.900156) (k := 7.642260406682) (w := 0.013605652052)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      let u : ℝ := (0.222 - 0.219) / (0.222 + 0.219)
      have hl := sum_range_le_log_div (by norm_num [u] : 0 ≤ u) (by norm_num [u] : u < 1) 3
      rw [show (0.222:ℝ)/0.219 = (1+u)/(1-u) by norm_num [u]]
      norm_num [sum_range_succ,u] at hl ⊢
      linarith only [hl]) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num : (0:ℝ) ≤ 1.900156)).trans h

private theorem piece7 (hn : threshold ≤ N) :
    Earn N 0.222 0.22504 1.900156 (7.762379553628 * (0.187682162 * 0.013600782306)) := by
  have h := floor_bound hn (a := 0.222) (b := 0.22504) (m := 1.900156) (k := 7.762379553628) (w := 0.013600782306)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      let u : ℝ := (0.22504 - 0.222) / (0.22504 + 0.222)
      have hl := sum_range_le_log_div (by norm_num [u] : 0 ≤ u) (by norm_num [u] : u < 1) 3
      rw [show (0.22504:ℝ)/0.222 = (1+u)/(1-u) by norm_num [u]]
      norm_num [sum_range_succ,u] at hl ⊢
      linarith only [hl]) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num : (0:ℝ) ≤ 1.900156)).trans h

private theorem piece8 (hn : threshold ≤ N) :
    Earn N 0.22504 0.22808 1.900156 (7.888014493455 * (0.187682162 * 0.013418280419)) := by
  have h := floor_bound hn (a := 0.22504) (b := 0.22808) (m := 1.900156) (k := 7.888014493455) (w := 0.013418280419)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      let u : ℝ := (0.22808 - 0.22504) / (0.22808 + 0.22504)
      have hl := sum_range_le_log_div (by norm_num [u] : 0 ≤ u) (by norm_num [u] : u < 1) 3
      rw [show (0.22808:ℝ)/0.22504 = (1+u)/(1-u) by norm_num [u]]
      norm_num [sum_range_succ,u] at hl ⊢
      linarith only [hl]) (by norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by norm_num : (0:ℝ) ≤ 1.900156)).trans h

theorem common_floor (hn : threshold ≤ N) :
    1.689417 * max 0 (0.133436953600 * H N - B76N08.amount N false) ≤ refund N (B76N08.strip N) := by
  have h := (splice (by norm_num) (by norm_num) (splice (by norm_num) (by norm_num) (piece1 hn) (piece2 hn)) (splice (by norm_num) (by norm_num) (piece3 hn) (piece4 hn)))
  exact close_floor (x := 0.133436953600) hn (by norm_num) (by norm_num) h

theorem pair_floor (hn : threshold ≤ N) :
    1.900156 * max 0 (0.038997303384 * H N - A77N08.base N 0.222) ≤ refund N (A77N08.strip N 0.222) := by
  have h := (splice (by norm_num) (by norm_num) (piece5 hn) (piece6 hn))
  exact close_floor (x := 0.038997303384) hn (by norm_num) (by norm_num) h

theorem strip_floor (hn : threshold ≤ N) :
    1.900156 * max 0 (0.078676695385 * H N - A77N08.base N 0.22808) ≤ refund N (A77N08.strip N 0.22808) := by
  have h := (splice (by norm_num) (by norm_num) (splice (by norm_num) (by norm_num) (piece5 hn) (piece6 hn)) (splice (by norm_num) (by norm_num) (piece7 hn) (piece8 hn)))
  exact close_floor (x := 0.078676695385) hn (by norm_num) (by norm_num) h

#print axioms common_floor
#print axioms pair_floor
#print axioms strip_floor
end Article169.A78N03
