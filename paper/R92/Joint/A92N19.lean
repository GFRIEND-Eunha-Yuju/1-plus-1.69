import Best91
import B90N19
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A92N19
open Finset Real Anchor57 Sift
open Charge55 hiding excess
open A90N18 (Y marksAt M core wing)
open A90N08 (pairAt more pair_eq)
open BQ16 (countAt)
open Clip90 (saved)
open Tail90 (tailT)
open Anchor90 (excess)
open V04 (size)
open B89N19 (exception)
open A90N19 (returnedTwo)
open B90N19 (refund residual)
open private Article169.A78N17.part from A78N17
open private Article169.R70A16.tri01_local from R70A16
variable {N p : ℕ}

/-- The triple and pair charges share the corrected error budget. -/
theorem net (hn : threshold ≤ N) (he : Even N) :
    4 * A78N17.plus00 N - 0.721751861167831 * H N +
      (Fine66.tri N 0 1 - 0.034966124298198 * H N)/40 ≤
    A90N08.pairs N - J12a.bandCount N 0 := by
  have h1 : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := B90N06.first hn he
  unfold BE11.base at h
  linarith only [B90N06.Pair.pair_price hn he,h,B90N06.corrected hn he,Triples74.scale hn he,
    h1,h3,Article169.A78N17.part N 6,Article169.R70A16.tri01_local hn he,P13.hpos (above hn)]

theorem base (hn : threshold ≤ N) (he : Even N) :
    0.764447654169596233357 * H N + 2/3 * A78N17.plus00 N + refund N / 2 < (D12 N:ℝ) := by
  linarith only [B90N06.joint_lower hn he,B90N19.weighted hn,net hn he,
    Fine91.wing_cap hn he,Fine91.core_cap hn he,Best91.tail_bound hn he,
    (B89N19.moments hn he).2,P13.hpos (above hn)]

#print axioms net
#print axioms base

open private Article169.Anchor90.occupancy from Anchor90
open B90N08 (crossAt cross units)

/-- For three or four marks the only non-paying pattern has three
anchors and all other marks in the ten bands. -/
def credit (a b m : ℕ) : ℕ :=
  if a = 0 then 3 * (m-2)
  else if (m = 3 ∨ m = 4) ∧ (a ≠ 3 ∨ a+b < m) then
    (if a = 4 then 5 else 1)
  else 0

def pay (N p : ℕ) : ℝ := credit (start N p).card (more N p) (marksAt N p Y)
def pool (N : ℕ) := ∑ p ∈ V20.survivors N, pay N p

private theorem small : ∀ m ∈ ({3,4} : Finset ℕ), ∀ a ∈ range 5, ∀ b ∈ range 5,
    a+b ≤ m → 6*(2*a.choose 2 + a*b + credit a b m) + units a b ≤
      6*(a + 3*(m-2) + 7*a.choose 4) := by decide +kernel


/-- An 011 triple on one or two anchors cannot be charged to four anchors. -/
def liveAt (N p : ℕ) : ℝ :=
  if (start N p).card ≤ 2 then
    (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) else 0

def live (N : ℕ) := ∑ p ∈ V20.survivors N, liveAt N p

open private Article169.A81N18.Reserve.narrow_lower from A81N18
open private Article169.A76N15.scale_pos Article169.A76N15.scale
  Article169.A76N15.localCount Article169.A76N15.extra_eq from A76N15
open private Article169.B76N15.lc_le from B76N15
open private Article169.A76N16.pair11 from A76N16
open private Article169.A77N16.shared_nn Article169.A77N16.loss_nn from A77N16
local notation "smallX" => Article169.A76N15.scale
local notation "lc" => Article169.A76N15.localCount

theorem localize (hn : threshold ≤ N) :
    2 * A76N15.raw N - A76N15.extra N (J12a.band N 0) ≤ 2 * live N := by
  have ha : A76N15.raw N = ∑ p ∈ V20.survivors N, (lc N p:ℝ) := by
    simp only [A76N15.raw,A76N15.actual,← Prime55.count_eq,S14.count,
      Article169.A76N15.localCount,← sum_boole]
    rw [sum_comm]
  rw [ha,Article169.A76N15.extra_eq hn (A76N15.low_sub hn) (Subset.refl _),
    mul_sum,← sum_sub_distrib,live,mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  change 2 * (lc N p:ℝ) - ((countAt N p 0:ℝ)-1) * lc N p ≤ _
  have ht := Article169.B76N15.lc_le hn p
  rw [Article169.A76N16.pair11] at ht
  change _ ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) at ht
  change _ ≤ 2 * (if countAt N p 0 ≤ 2 then
    (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) else 0)
  have hpos := Nat.cast_nonneg (α:=ℝ) (lc N p)
  split
  · by_cases hz : countAt N p 0 = 0
    · rw [hz,Nat.cast_zero] at ht ⊢
      linarith only [ht]
    have h1 : (1:ℝ) ≤ countAt N p 0 := by exact_mod_cast Nat.pos_of_ne_zero hz
    linarith only [ht,mul_le_mul_of_nonneg_right h1 hpos]
  · have h3 : (3:ℝ) ≤ countAt N p 0 := by exact_mod_cast (show 3 ≤ countAt N p 0 by omega)
    linarith only [mul_le_mul_of_nonneg_right h3 hpos]

theorem live_lower (hn : threshold ≤ N) (he : Even N) :
    0.000001398832115 * H N ≤ live N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  have hs := mul_le_mul (R71A08.base_tight hn he) (A76N15.mass_lower hn) (by norm_num)
    (Article169.A76N15.scale_pos hn he)
  change 12.9023389317 * (H N + 0.999999999999 * (H N / log N)) * 0.0000016823 ≤
    smallX N * A76N15.mass3 N at hs
  have hq : Z10.mass (J12a.band N 0) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hk : 0 ≤ 3.32 * smallX N * A76N15.mass3 N :=
    mul_nonneg (mul_nonneg (by norm_num) (Article169.A76N15.scale_pos hn he))
      (by linarith only [A76N15.mass_lower hn])
  have hu := A86N14.extra_upper a hn he (Subset.refl (J12a.band N 0))
  unfold A86N14.pad at hu
  have ht := A85N12.lower_error a hn he
  unfold A85N12.fee at ht
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hs,Article169.A81N18.Reserve.narrow_lower hn he,hu,
    mul_le_mul_of_nonneg_left hq hk,hp,div_nonneg hp.le (log_natCast_nonneg N),
    localize hn,ht,Article169.A77N16.shared_nn N,
    Article169.A77N16.loss_nn N (Triple67.window N), A86N14.spare_le a,
    A85N12.split_net a,ha,hx 1,hx 2]

#print axioms localize
#print axioms live_lower

theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    pairAt N p + (if p ∈ wing N Y then (1:ℝ) else 0) + pay N p + crossAt N p / 6 + liveAt N p / 40 ≤
      ((start N p).card:ℝ) + 3 * excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) / 40 +
      (if p ∈ tailT N then (1:ℝ) else 0) := by
  have hz : 0 ≤ (countAt N p 0:ℝ) * ((countAt N p 1).choose 2:ℝ) := by positivity
  have hi : p ∈ tailT N ↔ p ∈ wing N Y ∧ (start N p).card = 0 := mem_filter
  by_cases ha : (start N p).card = 0
  · have h0 : countAt N p 0 = 0 := ha
    simp [liveAt,pay,credit,excess,ha,h0,hi,pairAt,crossAt,units,add_comm]
  by_cases hm : marksAt N p Y = 3 ∨ marksAt N p Y = 4
  · have hd := (Article169.Anchor90.occupancy hn hp).1
    have ht := small (marksAt N p Y) (by simp [hm]) (start N p).card
      (mem_range.mpr (by omega)) (more N p) (mem_range.mpr (by omega)) hd
    have hw : p ∉ wing N Y := fun h => by have := (mem_filter.mp h).2; omega
    rw [ite_eq_right hw,ite_eq_right (show p ∉ tailT N from fun h => hw (hi.mp h).1)]
    have hr := Nat.cast_le (α:=ℝ) |>.mpr ht
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hr
    unfold pairAt crossAt pay excess
    unfold liveAt
    split <;> linarith only [hr,hz]
  have hp0 : pay N p = 0 := by simp [pay,credit,ha,hm]
  rw [hp0,add_zero]
  by_cases h3 : 3 ≤ (start N p).card
  · have h0 : crossAt N p = 0 := by simp [crossAt,units,Nat.sub_eq_zero_of_le h3]
    have hf : p ∉ B90N19.block N := fun h => ha (mem_filter.mp (B90N19.block_sub hn h)).2
    rw [liveAt,ite_eq_right (by omega : ¬ (start N p).card ≤ 2),zero_div,add_zero]
    simpa only [h0,zero_div,add_zero,ite_eq_right hf,mul_zero] using B90N19.row_bound hn hp
  have hs := B90N08.row hn hp
  have hc : (start N p).card.choose 4 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hc,Nat.cast_zero] at hs ⊢
  rw [liveAt,ite_eq_left (by omega : (start N p).card ≤ 2)]
  linarith only [hs,hz]

theorem combined (hn : threshold ≤ N) :
    A90N08.pairs N + ((wing N Y).card:ℝ) + pool N + cross N / 6 + live N / 40 ≤
      J12a.bandCount N 0 + 3 * saved N Y + 7 * Quartic70.fourth N +
      Fine66.tri N 0 1 / 40 + ((tailT N).card:ℝ) := by
  have h := sum_le_sum fun p hp ↦ row hn hp
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← mul_sum,sum_boole,← sum_div,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',← pair_eq,BM13.count] at h
  exact h

theorem includes_refund (hn : threshold ≤ N) : 3 * refund N ≤ pool N := by
  have hb : B90N19.block N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (Support77.clean hn (B90N19.block_sub hn hp))).1
  unfold pool B90N19.refund
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hb
    (f:=pay N) fun _ _ _ => Nat.cast_nonneg _)
  refine sum_congr rfl fun p hp => ?_
  have ha : (start N p).card = 0 := (mem_filter.mp (B90N19.block_sub hn hp)).2
  simp [pay,credit,ha,excess]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.764447737710958656967 * H N + 2/3 * A78N17.plus00 N + pool N / 6 +
      3.3815567756723429 * (H N / log N) < (D12 N:ℝ) := by
  linarith only [B90N06.joint hn he,Clip90.chen_cut hn Y,Clip90.split N Y,combined hn,
    B90N08.cross_lower hn he,live_lower hn he,net hn he,Fine91.wing_cap hn he,Fine91.core_cap hn he,
    Best91.tail_bound hn he,(B89N19.moments hn he).2,P13.hpos (above hn)]

#print axioms row
#print axioms combined
#print axioms includes_refund
#print axioms signed

theorem pool_nn (N : ℕ) : 0 ≤ pool N := sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.764447737710958656967 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,A78N17.plus_nonneg N,pool_nn N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem log_cut :
    log ((1-0.476129276264284559)/0.476129276264284559) ≤ 0.095555537306619831 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.476129276264284559) (by norm_num) 11
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.000003439258 * H N + pool N / 6 + 2/3 * A78N17.plus00 N +
      A90N09.refund N 0.476129276264284559 / 2 < (D 0.90886788417763217 N:ℝ) := by
  have h := signed hn he
  rw [P01.split 0.90886788417763217,Nat.cast_add] at h
  have hb := A90N09.bad_with_refund hn he (b:=0.90886788417763217) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) log_cut
  have hp := P13.hpos (above hn)
  linarith only [h,hb,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.90886788417763217 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,pool_nn N,A78N17.plus_nonneg N,A90N09.refund_nn hn 0.476129276264284559]

theorem one_plus_1p90886788417763217 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.90886788417763217 N := by
  have h := explicit_count N he hn
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h] at h
  exact Chen89.standard hn (by norm_num) h

open A90N09.Coupled (pairWave)
theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.408709570252930647736 * H N + 16/3 * A78N17.plus00 N + 4/3 * pool N +
      27.0524542053787432 * (H N / log N) < pairWave N 4 := by
  have h := signed hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,hd,Ledger90.wave hn he]

theorem zero_occupancy (hn : threshold ≤ N) (h0 : pool N = 0)
    (hp : p ∈ V20.survivors N) :
    ((start N p).card = 0 → marksAt N p Y ≤ 2) ∧
    (marksAt N p Y = 3 ∨ marksAt N p Y = 4 →
      (start N p).card = 3 ∧ 3 + more N p = marksAt N p Y) := by
  have ht : pay N p ≤ pool N :=
    single_le_sum (f:=pay N) (fun _ _ => Nat.cast_nonneg _) hp
  rw [h0] at ht
  have hz : credit (start N p).card (more N p) (marksAt N p Y) = 0 :=
    Nat.cast_eq_zero (R:=ℝ) |>.mp (le_antisymm ht (Nat.cast_nonneg _))
  have h := (Article169.Anchor90.occupancy hn hp).1
  unfold credit at hz
  split_ifs at hz <;> omega

#print axioms chen
#print axioms count
#print axioms explicit_count
#print axioms one_plus_1p90886788417763217
#print axioms forced
#print axioms zero_occupancy

open A79N07 (others triples)
open Base60 (off)
open private Article169.A80N07.off_subset from A80N07
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.Next75A18.limits from Next75A18

theorem zero_block (hn : threshold ≤ N) (h0 : refund N = 0) (hp : p ∈ B90N19.block N) :
    (start N p).card = 0 ∧ more N p = 2 ∧ marksAt N p Y = 2 ∧
    C86N02.latePay N p = 0 ∧ ∀ q ∈ others N p, Y ≤ size N q := by
  have hk : (excess N p:ℝ) ≤ refund N :=
    single_le_sum (f:=fun r => (excess N r:ℝ)) (fun _ _ => Nat.cast_nonneg _) hp
  rw [h0] at hk
  have hx : excess N p = 0 := Nat.cast_eq_zero (R:=ℝ) |>.mp
    (le_antisymm hk (Nat.cast_nonneg _))
  obtain ⟨hf,hb,_⟩ := B90N19.block_shape hn hp
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hl := (Article169.Anchor90.occupancy hn hv).1
  have hm : 2 ≤ more N p := by
    rw [Article169.BQ16.side_eq hv] at hb
    rw [more,show 10 = (8+1)+1 by rfl,sum_range_succ',sum_range_succ']
    simp only [Nat.zero_add,show 1 + 1 = 2 by rfl]
    omega
  have he : marksAt N p Y ≤ 2 := by unfold excess at hx; omega
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · refine le_antisymm ?_ (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)
    by_contra! hh
    have := B90N19.extra_of_pay hn hp hh
    omega
  · intro q hq
    by_contra! hh
    rw [B90N19.residual_eq hn hp] at hx
    have ht : 0 < (residual N p).card := card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,hh⟩⟩
    omega

theorem zero_returned (hn : threshold ≤ N) (h0 : refund N = 0) :
    returnedTwo N = exception N ∩ triples N := by
  rw [← A90N19.intersection hn]
  apply (inter_eq_left.mpr ?_).symm
  intro p hp
  have h : p ∈ B90N19.block N := mem_union_right _ hp
  obtain ⟨hf,hb,hu⟩ := B90N19.block_shape hn h
  have ht := (mem_filter.mp (mem_filter.mp hp).1).2
  exact mem_filter.mpr ⟨hf,hb,hu,by omega,by rw [(zero_block hn h0 h).2.2.2.1]; norm_num⟩

private theorem side_low (hn : threshold ≤ N) {q : ℕ} (hq : q ∈ off N p) :
    0.105 ≤ size N q := by
  have h := (mem_filter.mp hq).1
  rw [Article169.BQ01.other_eq] at h
  rcases mem_union.mp h with h|h
  · have ht := Article169.Next75A18.limits hn (by decide : 1 < 16) h
    norm_num [Range52.edge,Tables.edges,List.getD] at ht
    linarith only [ht]
  have ht := Article169.Next75A18.limits hn (by decide : 2 < 16) h
  norm_num [Range52.edge,Tables.edges,List.getD] at ht
  linarith only [ht]

theorem four_window (hn : threshold ≤ N) (h0 : refund N = 0)
    (hp : p ∈ exception N \ triples N) :
    (others N p).card = 2 ∧
    (∀ q ∈ others N p, Y ≤ size N q ∧ size N q ≤ 0.79 - Y) ∧
    (∀ q ∈ others N p, ∀ r ∈ others N p, q ≠ r → size N q ≤ b170 * size N r →
      ∀ t ∈ off N p, size N t < 0.110838542828512) := by
  have he := (mem_sdiff.mp hp).1
  rw [(A90N19.split hn).2] at hp
  have h4 := (mem_filter.mp hp).2
  obtain ⟨hf,hb,_⟩ := mem_filter.mp he
  have hc := Support77.clean hn hf
  have hs := Article169.A80N07.off_subset hn hf
  have ho := (BQ01.card (mem_inter.mp hc).1).symm.trans hb
  have hk : (others N p).card = 2 := by
    rw [others,card_sdiff_of_subset hs,(BG19.clean_sizes hc).1,h4,ho]
  have hq := (zero_block hn h0 (mem_union_left _ he)).2.2.2.2
  have h := BG02.sum_size (above hn) (Nat.sub_le N p)
  rw [← sum_sdiff hs] at h
  change (∑ q ∈ others N p, size N q) + (∑ q ∈ off N p, size N q) ≤ 1 at h
  have rest (S : Finset ℕ) (k : S.card = 2) (c : ℝ) (hc : ∀ r ∈ S, c ≤ size N r)
      (t : ℕ) (ht : t ∈ S) : c + size N t ≤ ∑ r ∈ S, size N r := by
    have h1 := sum_le_sum (s:=S.erase t) (f:=fun _ => c) (g:=size N)
      fun r hr => hc r (mem_of_mem_erase hr)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem ht,k] at h1
    rw [← sum_erase_add _ _ ht]
    norm_num at h1
    exact add_le_add_left h1 _
  refine ⟨hk,?_,?_⟩
  · intro q hmem
    have hh := sum_le_sum (s:=off N p) fun r hr => side_low hn hr
    rw [sum_const,nsmul_eq_mul,ho] at hh
    norm_num at hh
    exact ⟨hq q hmem,by linarith only [hh,h,rest _ hk Y hq q hmem]⟩
  · intro q hm r hr hne hb' t ht
    have hu : size N q + size N r ≤ ∑ v ∈ others N p, size N v := by
      rw [← sum_erase_add _ _ hr]
      exact add_le_add_left (single_le_sum (f:=size N)
        (fun v _ => div_nonneg (log_natCast_nonneg v) (log_natCast_nonneg N))
        (mem_erase.mpr ⟨hne,hm⟩)) _
    have hl := rest _ ho 0.105 (fun _ hg => side_low hn hg) t ht
    have hy := hq q hm
    norm_num [Y,b170] at hy hb'
    linarith only [hu,h,hl,hy,hb']

#print axioms zero_block
#print axioms zero_returned
#print axioms four_window

/-- If few rows pay the extra credit, the cross incidence must be
carried by at least five marked divisors on one or two anchors. -/
def high (N : ℕ) := (V20.survivors N).filter fun p =>
  5 ≤ marksAt N p Y ∧ 0 < (start N p).card ∧ (start N p).card ≤ 2 ∧ 2 ≤ more N p

private theorem heavy : ∀ a ∈ range 12, ∀ b ∈ range 10, 100*a + 120*b ≤ 1148 →
    units a b ≤ 56 ∧ (0 < units a b → 0 < a ∧ a ≤ 2 ∧ 2 ≤ b) := by decide +kernel

private theorem light : ∀ m ∈ range 5, ∀ a ∈ range 5, ∀ b ∈ range 5, a+b ≤ m →
    units a b ≤ 6 * credit a b m := by decide +kernel

theorem pressure (hn : threshold ≤ N) (he : Even N) :
    0.00000279766423 * H N ≤ 6 * pool N + 56 * ((high N).card:ℝ) := by
  have h (p : ℕ) (hp : p ∈ V20.survivors N) :
      crossAt N p ≤ 6 * pay N p + 56 * (if 5 ≤ marksAt N p Y ∧ 0 < (start N p).card ∧
        (start N p).card ≤ 2 ∧ 2 ≤ more N p then (1:ℝ) else 0) := by
    have hb := B90N08.budget hp
    have ht := heavy (start N p).card (mem_range.mpr (by omega)) (more N p)
      (mem_range.mpr (by omega)) hb
    have hd := (Article169.Anchor90.occupancy hn hp).1
    have hpos : 0 ≤ pay N p := Nat.cast_nonneg _
    split
    · have hx : crossAt N p ≤ (56:ℝ) := by unfold crossAt; exact_mod_cast ht.1
      linarith only [hx,hpos]
    · rename_i hf
      by_cases hm : 5 ≤ marksAt N p Y
      · have hz : units (start N p).card (more N p) = 0 := by
          by_contra hne
          exact hf ⟨hm,ht.2 (Nat.pos_of_ne_zero hne)⟩
        rw [crossAt,hz,Nat.cast_zero]
        linarith only [hpos]
      have hh := light (marksAt N p Y) (mem_range.mpr (by omega))
        (start N p).card (mem_range.mpr (by omega)) (more N p) (mem_range.mpr (by omega)) hd
      rw [mul_zero,add_zero]
      unfold crossAt pay
      exact_mod_cast hh
  have ht := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_boole] at ht
  exact (B90N08.cross_lower hn he).trans ht

theorem zero_high (hn : threshold ≤ N) (he : Even N) (hz : pool N = 0) :
    0.00000004995828982 * H N < ((high N).card:ℝ) := by
  linarith only [pressure hn he,hz,P13.hpos (above hn)]

#print axioms pressure
#print axioms zero_high

/-- Away from the tiny complement, the remaining factor of a returned
triple is separated from both remaining factors in four_window. -/
theorem three_window (hn : threshold ≤ N) (hp : p ∈ returnedTwo N) :
    (others N p).card = 1 ∧
    (size N (N-p) < 0.999 ∨ ∀ q ∈ others N p, 0.73 ≤ size N q) := by
  obtain ⟨hf,hb,_⟩ := mem_filter.mp (A90N19.returned_sub hn hp)
  have hr := (mem_filter.mp (mem_filter.mp hp).1).2
  have hc := Support77.clean hn hf
  have hs := Article169.A80N07.off_subset hn hf
  have ho := (BQ01.card (mem_inter.mp hc).1).symm.trans hb
  obtain ⟨hk,hu⟩ := BG19.clean_sizes hc
  have h1 : (others N p).card = 1 := by
    rw [others,card_sdiff_of_subset hs,hk,hr,ho]
  refine ⟨h1,?_⟩
  obtain ⟨q,hq⟩ := card_eq_one.mp h1
  have ht := sum_le_sum (s:=off N p) fun r h => (A90N19.side_size hn h).le
  rw [sum_const,nsmul_eq_mul,ho] at ht
  norm_num at ht
  rw [← sum_sdiff hs] at hu
  change (∑ r ∈ others N p, size N r) + _ = _ at hu
  rw [hq,sum_singleton] at hu
  rw [hq]
  simp only [mem_singleton,forall_eq]
  by_cases hl : size N (N-p) < 0.999
  · exact Or.inl hl
  exact Or.inr (by linarith only [ht,hu,hl])

#print axioms three_window
end Article169.A92N19
