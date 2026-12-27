import Close85
import A85N04
import A85N18

/-! One charge on each single-anchor fibre. A first polynomial bounds both
islands without any credit from Close85. The second uses the independent
collision and multi-anchor credits of the short estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A86N04
open Finset Real Sift Charge55 Base59 Anchor57
open A81N14 (rough edge residual)
open A85N18 (live relief saving)
open private Article169.A85N04.discount_eq Article169.A85N04.widened from A85N04
open private Article169.A85N18.live_single from A85N18
open private Article169.R70A15.budget from R70A15
variable {N p : ℕ}

def slot (k j : ℕ) : ℝ :=
  if k = 1 then (if j = 0 then 1 else if j = 1 then 0.370395243 else 0) else 0

def mass (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, slot (Base60.a N p) (Base60.b N p)

private theorem live_survivor (hp : p ∈ live N) : p ∈ V20.survivors N :=
  (mem_inter.mp (mem_filter.mp (Article169.A85N18.live_single N hp)).1).1

private theorem live_b (hp : p ∈ live N) : Base60.b N p ≤ 1 := by
  have hv := live_survivor hp
  have h : Base60.off N p ⊆ A81N14.small N p := fun q hq =>
    mem_filter.mpr ⟨BQ03.off_subset_rest hv hq,(BQ03.off_size hq).trans (by norm_num)⟩
  rw [BQ01.card hv]
  exact (card_le_card h).trans_eq (mem_filter.mp (mem_filter.mp hp).1).2.1

private theorem separate : Disjoint (rough N) (live N) := by
  refine disjoint_left.mpr fun p hp hl => ?_
  have ha := (mem_filter.mp hp).2
  have hb := (mem_filter.mp (mem_filter.mp hl).1).2.1
  omega

def slack (N p : ℕ) : ℝ :=
  slot (Base60.a N p) (Base60.b N p) - (if p ∈ rough N then 1 else 0) -
    (if p ∈ live N then 0.370395243 else 0)

theorem slack_nn (N p : ℕ) : 0 ≤ slack N p := by
  by_cases hp : p ∈ rough N
  · obtain ⟨_,ha,hb⟩ := mem_filter.mp (A85N04.rough_isolated N hp)
    have hl := disjoint_left.mp separate hp
    simp [slack,hp,hl,slot,Base60.a,ha,hb]
  by_cases hl : p ∈ live N
  · have ha := (mem_filter.mp (Article169.A85N18.live_single N hl)).2
    have hb := live_b hl
    rcases Nat.eq_zero_or_pos (Base60.b N p) with h|h
    · norm_num [slack,hp,hl,slot,Base60.a,ha,h]
    · norm_num [slack,hp,hl,slot,Base60.a,ha,show Base60.b N p = 1 by omega]
  simp only [slack,ite_eq_right hp,ite_eq_right hl,sub_zero,slot]
  split_ifs <;> norm_num

def unused (N : ℕ) := ∑ p ∈ V20.survivors N, slack N p

theorem occupancy (N : ℕ) :
    unused N + ((rough N).card:ℝ) + 0.370395243 * (live N).card = mass N := by
  have c (T : Finset ℕ) (ht : T ⊆ V20.survivors N) (x : ℝ) :
      (∑ p ∈ V20.survivors N, if p ∈ T then x else 0) = x * T.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht,sum_const,nsmul_eq_mul,mul_comm]
  have hr : rough N ⊆ V20.survivors N := fun _ hp => A85N04.rough_survivor hp
  have hl : live N ⊆ V20.survivors N := fun _ hp => live_survivor hp
  unfold unused slack mass
  rw [sum_sub_distrib,sum_sub_distrib,c _ hr,c _ hl,one_mul]
  ring

def release (N : ℕ) := unused N + (∑ p ∈ rough N, A85N04.discount N p) +
  relief N + saving N + 0.00000000062 * (live N).card

theorem release_nn (hn : threshold ≤ N) : 0 ≤ release N := by
  have hu : 0 ≤ unused N := sum_nonneg fun _ _ => slack_nn _ _
  have hd : 0 ≤ ∑ p ∈ rough N, A85N04.discount N p :=
    sum_nonneg fun p _ => le_min zero_le_one
      (div_nonneg (sum_nonneg fun q _ => BG01.pay_nonneg N q) (by
        unfold R66A11.cap
        exact add_nonneg (by norm_num) (sum_nonneg fun _ _ =>
          div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))))
  unfold release
  linarith only [hu,hd,A85N18.relief_nn N,A85N18.saving_nn hn,
    Nat.cast_nonneg (α := ℝ) (live N).card]

theorem support (hn : threshold ≤ N) (he : Even N) :
    residual N + release N ≤ mass N := by
  have h : (∑ p ∈ rough N, (max 0 (A81N14.row N p) + A85N04.discount N p)) =
      ∑ _p ∈ rough N, (1:ℝ) :=
    sum_congr rfl fun _ hp => Article169.A85N04.discount_eq hp
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  change (∑ p ∈ rough N, max 0 (A81N14.row N p)) + A85N18.edgeCost N + _ ≤ _
  unfold release
  linarith only [h,occupancy N,A85N18.quadratic hn he]

/-- The fourth-order credit is valid up to eleven distinct anchor labels. -/
private theorem test : ∀ k b : Fin 12,
    (if k.val = 1 then if b.val = 0 then 1000000000 else
      if b.val = 1 then 370395243 else 0 else 0) +
      2000000000 * k.val.choose 2 + 629604757*k.val*b.val +
      629604757*k.val*(k.val-2)*b.val + 1200000000*k.val.choose 4 ≤
      1000000000*k.val + 3000000000*k.val.choose 3 +
        1259209514*k.val.choose 2*b.val + 296271424*k.val*b.val.choose 2 := by
  decide +kernel

private theorem plain_row {k b : ℕ} (hb : 100*k + 120*b ≤ 1148) :
    slot k b + 2 * (k.choose 2:ℝ) + 0.629604757 * ((k:ℝ)*b) +
      0.629604757 * ((k:ℝ)*((k-2:ℕ):ℝ)*b) + 1.2*(k.choose 4:ℝ) ≤
    (k:ℝ) + 3*(k.choose 3:ℝ) + 1.259209514 * ((k.choose 2:ℝ)*b) +
      0.296271424 * ((k:ℝ)*(b.choose 2:ℝ)) := by
  have h := (Nat.cast_le (α := ℝ)).mpr (test ⟨k,by omega⟩ ⟨b,by omega⟩)
  dsimp only at h
  unfold slot
  split_ifs at h ⊢ <;> push_cast at h <;> linarith only [h]

theorem plain_moments (N : ℕ) :
    mass N + 2 * BQ16.diag N 0 + 0.629604757 * Base60.mixed N +
      0.629604757 * BQ14.correction N + 1.2 * Quartic70.fourth N ≤
    J12a.bandCount N 0 + 3 * Base58.triples N + 1.259209514 * Base60.missed N +
      0.296271424 * BQ14.sideTriples N := by
  rw [← BM13.count,show BQ16.diag N 0 =
    (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) by rfl]
  simp only [mass,Base60.mixed,Base58.triples,Base60.missed,BQ14.sideTriples,BQ14.correction,
    Quartic70.fourth,Base60.a,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ hp => plain_row (Article169.R70A15.budget hp)

section Sieve
open A80N17 (wideErr)
open Next75A17 (pairErr tripleErr pureErr)
open B76N17 (singleErr)
open private Article169.A79N03.first Article169.A79N03.mixed_upper
  Article169.A79N03.pair_loss Article169.A79N03.triple_loss from A79N03
open private Article169.A77N17.new01 Article169.A77N17.new02 from A77N17
open private Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.R70A16.loss from R70A16

def kept (N : ℕ) := 4 * A78N17.plus00 N + 2 * singleErr N + pairErr N +
    3 * (wideErr N - pairErr N) +
    0.1475872 * Article169.Next75A17.fee N 16 + 0.2117304 * Article169.Next75A17.fee N 17

theorem kept_nn (N : ℕ) : 0 ≤ kept N := by
  have ha : 0 ≤ singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hf (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  unfold kept
  linarith only [ha,hb,hf 16,hf 17,Article169.A85N04.widened N,A78N17.plus_nonneg N]

private theorem price (hn : threshold ≤ N) (he : Even N)
    {x c d : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 2) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h : x + 2 * BQ16.diag N 0 + 0.629604757 * Base60.mixed N ≤
       J12a.bandCount N 0 + 3 * Base58.triples N + c * Base60.missed N +
         d * BQ14.sideTriples N) :
    x + kept N + (0.629604757 * (0.28464320248783 + 0.25006780387123) / 12.9023388 +
      2 * 0.01651472386280223624 - 3 * 0.00160891918284432 - c * 0.007172039043021 -
      d * (0.0216419174290293/2)) * (T09.X N * Q11.density (small N ordinary)) ≤
        2.433631731680000006 * H N := by
  rw [BQ16.mixed_eq] at h
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have hf (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  have hl (P : ℕ → Prop) [DecidablePred P] : 0 ≤ Article169.R70A16.loss N P :=
    sum_nonneg fun _ _ => by unfold BG17.err; split_ifs <;> first | exact abs_nonneg _ | exact le_rfl
  have hm := mul_le_mul_of_nonneg_left (Article169.A79N03.mixed_upper hn he) hc
  have hs := mul_le_mul_of_nonneg_left (Article169.Side75A17.side_explicit_local hn he) hd
  have h1 := mul_le_mul_of_nonneg_right hc' (hl (fun k => 8 ≤ k ∧ k ≤ 9))
  have h2 := mul_le_mul_of_nonneg_right hd' (hl (fun k => 4 ≤ k ∧ k ≤ 6))
  unfold kept
  linarith only [Article169.Next75A17.base_id N,h,Article169.A79N03.first hn he,
    A78N17.price00 hn he,Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,
    ht,hf 1,hf 4,hf 16,hf 17,Article169.A79N03.pair_loss N,Article169.A79N03.triple_loss N,
    A85N04.error_budget hn he,hm,hs,h1,h2]

theorem direct (hn : threshold ≤ N) (he : Even N) :
    residual N + release N + kept N + 0.629604757 * BQ14.correction N +
      1.2 * Quartic70.fourth N + 0.542650818185 * (H N / log N) ≤
    1.890980913495 * H N := by
  have hp := P13.hpos (above hn)
  have h := price hn he
    (x := mass N + 0.629604757 * BQ14.correction N + 1.2 * Quartic70.fourth N)
    (c := 1.259209514) (d := 0.296271424)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [plain_moments N])
  linarith only [h,support hn he,hp,R71A08.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

end Sieve

section Refined
open private Article169.B76N16.sides Article169.B76N16.bounds Article169.B76N16.js from B76N16
open private Article169.B81N14.excess_row from B81N14

local notation "sides" => Article169.B76N16.sides

def multi (N p : ℕ) := R66A11.slack N p + B81N14.deposit N p + B81N14.anchor N p -
  B81N14.demand true (start N p).card (sides N p).card

/-- Signed polynomial after removing the mixed triples already paid by
the multi-anchor rows. -/
def polynomial (k b : ℕ) : ℝ :=
  slot k b + 2*(k.choose 2:ℝ) + 0.629604757*((k:ℝ)*b) +
    3*(k.choose 4:ℝ) - k - 3*(k.choose 3:ℝ) -
    0.3948*((k.choose 2:ℝ)*b) - 0.252691424*((k:ℝ)*(b.choose 2:ℝ))

private theorem many {k b j : ℕ} (hk : 2 ≤ k) (hb : b ≤ j) (hu : 100*k+120*j ≤ 1148) :
    polynomial k b ≤ (k:ℝ)*(k-2:ℝ) + 0.629604757*k*j +
      (((k-1).choose 3):ℝ) - B81N14.demand true k j := by
  have hl : k ≤ 11 := by omega
  have h0 := Nat.cast_nonneg (α := ℝ) b
  have h1 : (b:ℝ) ≤ j := by exact_mod_cast hb
  have h2 := Nat.cast_nonneg (α := ℝ) (b.choose 2)
  have h3 : 100*(k:ℝ) + 120*j ≤ 1148 := by exact_mod_cast hu
  have h4 : (j:ℝ) ≤ ((1148-100*k)/120:ℕ) := by exact_mod_cast (show j ≤ (1148-100*k)/120 by omega)
  unfold polynomial
  interval_cases k <;>
    norm_num [slot,B81N14.demand,B81N14.third,B81N14.side,B81N14.fourth,
      Nat.choose_zero_right] at h3 h4 ⊢ <;>
    norm_num [Nat.choose] <;> try linarith only [h0,h1,h2,h3]
  have hf : (j:ℝ) ≤ 5 := by exact_mod_cast h4
  linarith only [h0,h1,h2,hf]

private theorem single_poly {b : ℕ} (hb : b ≤ 9) :
    polynomial 1 b ≤ if 2 ≤ b then 0.13074 else 0 := by
  interval_cases b <;> norm_num [polynomial,slot,Nat.choose]

private theorem guarded {k b : ℕ} (hb : 100*k + 120*b ≤ 1148) :
    polynomial k b ≤ 2000 := by
  have hk : k ≤ 11 := by omega
  have h0 := Nat.cast_nonneg (α := ℝ) b
  have h1 : (b:ℝ) ≤ 9 := by exact_mod_cast (show b ≤ 9 by omega)
  have h2 := Nat.cast_nonneg (α := ℝ) (b.choose 2)
  by_cases h : k = 1
  · subst k
    have hx := single_poly (b := b) (by omega)
    split_ifs at hx <;> linarith only [hx]
  unfold polynomial slot
  rw [ite_eq_right h]
  interval_cases k <;> norm_num [Nat.choose] <;> linarith only [h0,h1,h2]

theorem grouped_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    polynomial (Base60.a N p) (Base60.b N p) ≤
      (if p ∈ B81N14.rows N then multi N p else 0) +
      (if p ∈ Side75A15.collisions N then 0.13074 else 0) +
      (if p ∉ Base57.clean N then 2000 else 0) := by
  have hv := Article169.R70A15.budget hp
  unfold Base60.a
  by_cases hc : p ∈ Base57.clean N
  · rw [ite_eq_right (not_not.mpr hc),add_zero]
    by_cases h : (start N p).card = 1
    · have hs : p ∈ single N := mem_filter.mpr ⟨hc,h⟩
      have hm : p ∉ B81N14.rows N := fun hm => (mem_sdiff.mp hm).2 hs
      rw [ite_eq_right hm,zero_add,h]
      simpa only [Side75A15.collisions,mem_filter,hs,true_and] using
        (single_poly (b := Base60.b N p) (by omega))
    have hm : p ∈ B81N14.rows N := mem_sdiff.mpr ⟨hc,fun e => h (mem_filter.mp e).2⟩
    rw [ite_eq_left hm]
    refine le_add_of_le_of_nonneg ?_ (by split <;> norm_num)
    by_cases hz : (start N p).card = 0
    · rw [hz]
      have hh : polynomial 0 (Base60.b N p) = 0 := by simp [polynomial,slot,Nat.choose]
      rw [hh]
      exact Article169.B81N14.excess_row true hn hm
    have hj : Base60.b N p ≤ (sides N p).card := by
      rw [Article169.B76N16.js hp]
      omega
    have h1 := many (by omega : 2 ≤ (start N p).card) hj (Article169.B76N16.bounds hn hp).1
    exact h1.trans (sub_le_sub (add_le_add (B81N14.revenue hm) le_rfl) le_rfl)
  · rw [ite_eq_left hc]
    exact le_add_of_nonneg_of_le
      (add_nonneg (by rw [ite_eq_right (show p ∉ B81N14.rows N from fun hm => hc (mem_sdiff.mp hm).1)])
        (by split <;> norm_num)) (guarded hv)

private theorem restrict (T : Finset ℕ) (hs : T ⊆ V20.survivors N) (f : ℕ → ℝ) :
    (∑ p ∈ V20.survivors N, if p ∈ T then f p else 0) = ∑ p ∈ T, f p := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]

theorem grouped (hn : threshold ≤ N) :
    mass N + 2 * BQ16.diag N 0 + 0.629604757 * Base60.mixed N + 3 * Quartic70.fourth N ≤
    J12a.bandCount N 0 + 3 * Base58.triples N + 0.3948 * Base60.missed N +
      0.252691424 * BQ14.sideTriples N + B81N14.excess true N +
      0.13074 * (Side75A15.collisions N).card + 4000 * (H N / 10^150) := by
  have hs : B81N14.rows N ⊆ V20.survivors N := sdiff_subset.trans inter_subset_left
  have hc : Side75A15.collisions N ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have h := sum_le_sum (s := V20.survivors N) fun _ hp => grouped_row hn hp
  rw [sum_add_distrib,sum_add_distrib,restrict _ hs (multi N),
    restrict _ hc (fun _ => 0.13074),← sum_filter,filter_notMem_eq_sdiff,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  rw [← BM13.count,show BQ16.diag N 0 =
    (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) by rfl]
  simp only [polynomial,Base60.a,sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  unfold mass Base60.mixed Base58.triples Base60.missed BQ14.sideTriples Quartic70.fourth
    Base60.a
  change _ ≤ _ + _ + _ + _ + (∑ p ∈ B81N14.rows N, multi N p) + _ + _
  linarith only [h,BN09.exceptional_card hn]

theorem mass_upper (hn : threshold ≤ N) (he : Even N) :
    mass N + kept N + 3 * Quartic70.fourth N +
      0.628724336084 * (H N / log N) ≤ 1.804907395596 * H N +
      B81N14.excess true N + 0.13074 * (Side75A15.collisions N).card := by
  have hp := P13.hpos (above hn)
  have h := price hn he
    (x := mass N + 3 * Quartic70.fourth N - B81N14.excess true N -
      0.13074 * (Side75A15.collisions N).card - 4000 * (H N / 10^150))
    (c := 0.3948) (d := 0.252691424)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [grouped hn])
  linarith only [h,hp,R71A08.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

theorem refined (hn : threshold ≤ N) (he : Even N) :
    residual N + release N + kept N + 3 * Quartic70.fourth N +
      0.628724336084 * (H N / log N) ≤ 1.804907395596 * H N +
      B81N14.excess true N + 0.13074 * (Side75A15.collisions N).card := by
  linarith only [mass_upper hn he,support hn he]

end Refined

section Late
open R66A13 (both)
open B81N14 (deposit)
open A81N14 (paidKeys paid incidence)
open private Article169.A81N14.paid_nn Article169.A81N14.row_exact
  Article169.A81N14.surv from A81N14
open private Article169.B81N14.member Article169.B81N14.realizes
  Article169.B81N14.combine Article169.B81N14.row_sub from B81N14
open private Article169.B76N16.sides Article169.B76N16.js Article169.B76N16.data Article169.B76N16.paid from B76N16
open private Article169.R66A11.spent from R66A11
open private Article169.Next75A18.limits from Next75A18
local notation "smallSides" => Article169.B76N16.sides

def middle (N p : ℕ) :=
  0.629604757 * (((smallSides N p).card:ℝ) - (Base60.b N p:ℝ))

def unusedRows (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ both N, slot (Base60.a N p) (Base60.b N p)) +
  ∑ p ∈ both N, middle N p

theorem unusedRows_nn (N : ℕ) : 0 ≤ unusedRows N := by
  refine add_nonneg (sum_nonneg fun p _ => ?_) (sum_nonneg fun p hp => ?_)
  · unfold slot
    split_ifs <;> norm_num
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr (by
      rw [Article169.B76N16.js (Article169.A81N14.surv hp)]
      omega)))

private theorem one (hn : threshold ≤ N) {j : ℕ} (hp : p ∈ active N j) :
    A81N14.row N p + incidence N p - deposit N p + middle N p ≤
      slot (Base60.a N p) (Base60.b N p) := by
  have hv : p ∈ V20.survivors N :=
    (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have he := (R66A11.normalized hn (R64A06.active_positive hp)).1
  rw [← Article169.A81N14.row_exact hn hp,← he]
  have h := sum_le_sum (s := start N p) fun r hr =>
    sub_le_sub_left (Article169.B76N16.paid hr) (1:ℝ)
  rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  have hc := sum_le_sum (s := start N p) fun r hr =>
    sum_le_sum (s := smallSides N p) fun q hq => Article169.B81N14.combine hr hq
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib] at hc
  have hk := (BP01.active_data hp).2.2
  have hb : (Base60.b N p : ℝ) ≤ (smallSides N p).card :=
    Nat.cast_le.mpr (by rw [Article169.B76N16.js hv]; omega)
  unfold slot Base60.a deposit middle
  rw [hk,Nat.cast_one] at h hc
  rw [hk,ite_eq_left rfl]
  split
  · rename_i hz
    rw [hz,Nat.cast_zero] at hb ⊢
    linarith only [h,hc,hb]
  rename_i hz
  split
  · rename_i hu
    rw [hu,Nat.cast_one] at hb ⊢
    linarith only [h,hc,hb]
  rename_i hu
  have h2 : (2:ℝ) ≤ Base60.b N p := by exact_mod_cast (show 2 ≤ Base60.b N p by omega)
  linarith only [h,hc,hb,h2]

def strip (N : ℕ) := (Ico 6 11).biUnion (Anchor57.pairs N)
def lateRow (N p : ℕ) :=
  ∑ x ∈ strip N, if modulus {x.1,x.2} ∣ N-p then paid N x else 0
def late (N : ℕ) := ∑ p ∈ V20.survivors N, lateRow N p

private theorem band_data {i : ℕ} {q : ℕ} (hn : threshold ≤ N) (hi : i ∈ Ico 6 11)
    (hq : q ∈ J12a.band N i) :
    Range52.edge i ≤ V04.size N q ∧ 0.16675 ≤ V04.size N q ∧ V04.size N q < 0.222 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  obtain ⟨ha,hb⟩ := Article169.Next75A18.limits hn (by omega : i < 16) hq
  refine ⟨ha,?_⟩
  interval_cases i <;> norm_num [Range52.edge,Tables.edges,List.getD] at ha hb <;>
    constructor <;> linarith only [ha,hb]

private theorem strip_sub (hn : threshold ≤ N) : strip N ⊆ paidKeys N := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  obtain ⟨hm,hne⟩ := mem_filter.mp hz
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  have h1 := (band_data hn hi hq).2
  have hf := F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hqN : z.2 < N := hf.2.2.trans_le (show Cut.z N 0.2945 ≤ N from
    Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hN
      (by norm_num : (0.2945:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨hr,V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqN,hf.1⟩,
      (mem_filter.mp (mem_filter.mp hq).1).2,?_,?_⟩⟩,hne⟩,?_⟩,h1.2⟩
  · unfold shifted
    linarith only [h1]
  · linarith only [h1]
  · unfold R70A01.level
    linarith only [(BM19.band_size hr).2,h1]

theorem disjoint_charge (hn : threshold ≤ N) (hv : p ∈ V20.survivors N) :
    lateRow N p + deposit N p ≤ incidence N p := by
  let S := start N p ×ˢ smallSides N p
  have hs : S ⊆ paidKeys N := by
    rintro ⟨r,q⟩ hx
    exact Article169.B81N14.member hv (mem_product.mp hx).1 (mem_product.mp hx).2
  have hd : Disjoint (strip N) S := by
    refine disjoint_left.mpr fun z hz hs2 => ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp (show z ∈ strip N from hz)
    have hq := (mem_product.mp (mem_filter.mp ht).1).2
    have he := (mem_filter.mp hq).2
    have hu := (Article169.B76N16.data (mem_product.mp (show z ∈ S from hs2)).2).2.2.2
    exact False.elim (hu.not_ge (he.symm ▸ (mem_Ico.mp hi).1))
  let f := fun x : ℕ × ℕ => if modulus {x.1,x.2} ∣ N-p then paid N x else 0
  have eq : deposit N p = ∑ x ∈ S, f x := by
    rw [deposit,show S = start N p ×ˢ smallSides N p from rfl,sum_product]
    exact sum_congr rfl fun r hr => sum_congr rfl fun q hq => Article169.B81N14.realizes hv hr hq
  rw [eq]
  change (∑ x ∈ strip N, f x) + _ ≤ ∑ x ∈ paidKeys N, f x
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg (union_subset (strip_sub hn) hs)
    (fun x hx _ => ite_nonneg (Article169.A81N14.paid_nn hx) le_rfl)

theorem late_bound (hn : threshold ≤ N) :
    residual N + late N + unusedRows N ≤ mass N + A81N14.returned N + B81N14.free N := by
  have hs : both N ⊆ V20.survivors N := fun _ hp => Article169.A81N14.surv hp
  have ha : A81N14.signed N + (∑ p ∈ both N, lateRow N p) + (∑ p ∈ both N, middle N p) ≤
      ∑ p ∈ both N, slot (Base60.a N p) (Base60.b N p) := by
    rw [A81N14.signed,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have h := disjoint_charge hn (hs hp)
    refine le_trans (by linarith only [h] :
      A81N14.row N p + lateRow N p + middle N p ≤
        A81N14.row N p + incidence N p - deposit N p + middle N p) ?_
    exact (mem_union.mp hp).elim (one hn) (one hn)
  have hb := sum_le_sum (s := V20.survivors N \ both N)
    fun _ hp => disjoint_charge hn (mem_sdiff.mp hp).1
  rw [sum_add_distrib] at hb
  have hd : (∑ p ∈ B81N14.rows N, deposit N p) ≤
      ∑ p ∈ V20.survivors N \ both N, deposit N p :=
    sum_le_sum_of_subset_of_nonneg (fun _ hp => Article169.B81N14.row_sub hp)
      (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_left _ _)
  rw [← A81N14.signed_eq,late,← sum_sdiff hs,B81N14.free,A81N14.unused,unusedRows,mass,← sum_sdiff hs (f := fun p => slot (Base60.a N p) (Base60.b N p))]
  linarith only [ha,hb,hd]

def rate (i : ℕ) : ℝ :=
  if i = 6 then 0.1475872 else if i = 7 then 0.2117304 else
    if i = 8 then 0.62575 else if i = 9 then 0.63683 else 0.64909

private theorem tariff {i : ℕ} {x : ℕ × ℕ} (hn : threshold ≤ N)
    (hi : i ∈ Ico 6 11) (hx : x ∈ Anchor57.pairs N i) :
    rate i ≤ paid N x := by
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  have hv := (BM19.band_size hr).1
  unfold ordinary at hv
  obtain ⟨hl,_,hu⟩ := band_data hn hi hq
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [hv]
  have hs : V04.size N x.2 ≤ 0.2945 := by linarith only [hu]
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  unfold A81N14.paid
  split
  · rename_i h
    refine le_trans ?_ (le_max_right _ _)
    unfold R70A01.fee R70A04.price R70A04.share R66A12.high BN11.price Base57.pay Base57.y
    rw [max_eq_left (sub_nonpos.mpr hs),max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),
      max_eq_right (sub_nonneg.mpr hs),← sub_div,le_div_iff₀ hd]
    interval_cases i <;> norm_num [rate,Range52.edge,Tables.edges,List.getD] at hl ⊢ <;>
      linarith only [hl,h,hv]
  · rename_i h
    have hf : R70A01.fee N x ≤ A79N08.weight N x := by
      unfold A79N08.weight Panel74.residue
      linarith only [le_max_right (0:ℝ) (R70A01.fee N x - R70A04.price N x)]
    refine le_trans ?_ hf
    rw [R70A01.fee,BN11.price,Base57.pay,Base57.y,max_eq_right (sub_nonneg.mpr hs),
      le_div_iff₀ hd]
    interval_cases i <;> norm_num [rate,Range52.edge,Tables.edges,List.getD] at hl ⊢ <;>
      linarith only [hl,h,hv]

theorem late_blocks (hn : threshold ≤ N) :
    (∑ i ∈ Ico 6 11, rate i * Anchor57.block N i) ≤ late N := by
  have hd : Set.PairwiseDisjoint (↑(Ico 6 11 : Finset ℕ)) (Anchor57.pairs N) := by
    intro i _ j _ h
    refine disjoint_left.mpr fun x hx hy => h ?_
    exact ((mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).2).symm.trans
      (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).2
  have h : late N = ∑ x ∈ strip N, paid N x * Anchor57.actual N x := by
    unfold late lateRow
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Anchor57.actual,← Prime55.count_eq,S14.count,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  rw [h,strip,sum_biUnion hd]
  refine sum_le_sum fun i hi => ?_
  rw [Anchor57.block,mul_sum]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (tariff hn hi hx) ?_
  rw [Anchor57.actual,← Prime55.count_eq]
  exact Nat.cast_nonneg _

end Late

section Settle
open A80N17 (wideErr)
open Next75A17 (pairErr)
open private Article169.A77N17.new06 Article169.A77N17.new07 from A77N17
open private Article169.A78N06.block_cross from A78N06
open private Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.A80N17.cellErr from A80N17
open private Article169.A81N17.cells_le Article169.A81N17.cell_nn
  Article169.A81N17.mix08 Article169.A81N17.mix09 Article169.A81N17.mix010 from A81N17
local notation "cellErr" => Article169.A80N17.cellErr

def stripFee (N : ℕ) :=
  0.1475872 * Article169.Next75A17.fee N 16 + 0.2117304 * Article169.Next75A17.fee N 17 +
  0.62575 * cellErr N 0 8 + 0.63683 * cellErr N 0 9 + 0.64909 * cellErr N 0 10

theorem fee_le (N : ℕ) :
    stripFee N + 4 * A78N17.plus00 N + 2 * B76N17.singleErr N +
      pairErr N + 2.35091 * (wideErr N - pairErr N) ≤ kept N := by
  have hc := Article169.A81N17.cell_nn N
  unfold stripFee kept
  linarith only [Article169.A81N17.cells_le N,hc 1 4,hc 1 5,hc 1 6,hc 2 4,hc 2 5,
    hc 1 7,hc 2 6,hc 0 8,hc 1 8,hc 1 3,hc 2 3,hc 0 9,hc 1 9,hc 0 10]

theorem late_lower (hn : threshold ≤ N) (he : Even N) :
    0.105492492908 * H N + 0.105492492908 * (H N / log N) ≤ late N + stripFee N := by
  have h := late_blocks hn
  rw [show Ico 6 11 = ({6,7,8,9,10} : Finset ℕ) by decide] at h
  norm_num [Finset.sum_insert,rate] at h
  rw [Article169.A78N06.block_cross (by decide : 8 ∈ Ico 3 12),
    Article169.A78N06.block_cross (by decide : 9 ∈ Ico 3 12),
    Article169.A78N06.block_cross (by decide : 10 ∈ Ico 3 12)] at h
  have hp := P13.hpos (above hn)
  unfold stripFee
  linarith only [h,Article169.A77N17.new06 hn he,Article169.A77N17.new07 hn he,
    Article169.A81N17.mix08 hn he,Article169.A81N17.mix09 hn he,Article169.A81N17.mix010 hn he,
    Article169.Next75A17.base_id N,R71A08.base_tight hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

def balance (N : ℕ) :=
  kept N - stripFee N + 3 * Quartic70.fourth N +
    B81N14.carry N + A78N03.credit N 0.222 + A79N08.choice N + A81N14.shortfall N +
    0.106 * Next75A15.singlePairs N + A85N12.sharedCredit N

theorem balance_nn (N : ℕ) : 0 ≤ balance N := by
  have hh : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Quartic70.fourth N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hs : 0 ≤ A81N14.shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have ha : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold balance B81N14.carry
  linarith only [fee_le N,hh,hp,ht,hs,hb,ha,Article169.A85N04.widened N,
    A78N17.plus_nonneg N,A79N16.orient_nn N,A79N08.early_nn N,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,A85N12.sharedCredit_nn N]

/-- Retain the observed surplus above the strip price, or the separate
row refund when that is larger. -/
def further (N : ℕ) :=
  max (late N + unusedRows N) (release N + A81N14.returned N + B81N14.free N) +
    stripFee N - (0.105492492908 * H N + 0.105492492908 * (H N / log N))

theorem further_ge (hn : threshold ≤ N) (he : Even N) :
    unusedRows N ≤ further N := by
  unfold further
  linarith only [late_lower hn he,le_max_left (late N + unusedRows N)
    (release N + A81N14.returned N + B81N14.free N)]

theorem short_gap (hn : threshold ≤ N) (he : Even N) :
    residual N - Close85.shortLimit N + balance N + further N +
      1.368488609905277 * (H N / log N) ≤ 1.61631614971446300745 * H N := by
  have h : max (late N + unusedRows N) (release N + A81N14.returned N + B81N14.free N) ≤
      mass N + A81N14.returned N + B81N14.free N - residual N :=
    max_le (by linarith only [late_bound hn]) (by linarith only [support hn he])
  unfold Close85.shortLimit Close83.islandLimit B81N14.singles balance further
  linarith only [mass_upper hn he,h]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hc : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    balance N + further N + 1.368488609905277 * (H N / log N) < 1.61631614971446300745 * H N := by
  have h : Close85.shortLimit N < residual N +
      ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := A85N12.margin hn he
  linarith only [short_gap hn he,h,hc]

end Settle
#print axioms direct
#print axioms refined
#print axioms late_bound
#print axioms late_lower
#print axioms balance_nn
#print axioms unusedRows_nn
#print axioms further_ge
#print axioms short_gap
#print axioms obstruction
end Article169.A86N04
