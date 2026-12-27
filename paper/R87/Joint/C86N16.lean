import Rank86
import B86N11
import B86N18
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
open scoped Classical
namespace Article169.C86N16
open Finset Real Sift Base57 Charge55 BQ16
open A81N07 (u)
open A85N11 (live adjusted)
open B86N11 (thin)
variable {N p q r : ℕ}
open V04 (size)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A79N07.off_pay from A79N07
open private Article169.A86N11.off_sub from A86N11
open private Article169.A81N07.side_cnt Article169.A81N07.mid_cnt Article169.A81N07.cnt
  Article169.A81N07.facts from A81N07
open private Article169.Next75A19.strip from Next75A19
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.A86N11.split_interval from A86N11
open A81N07 (left right)
open A79N07 (others)
variable {d a t : ℕ}

private lemma room (hn : threshold ≤ N) (hp : p ∈ thin N) :
    p ∈ Balance78.rows N := by
  obtain ⟨hl,h⟩ := mem_filter.mp hp
  rcases (A85N11.active hn (mem_filter.mp hl).1 (mem_filter.mp hl).2).1 with hr|⟨hb,hu,_⟩
  · exact hr
  omega

private lemma raw (hn : threshold ≤ N) (hp : p ∈ thin N) :
    adjusted N p + (∑ q ∈ others N p, pay N q) = 0.178 := by
  obtain ⟨hl,h⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp hl).1
  have hb := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  have h1 : (Base60.b N p).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h2 : (countAt N p 2).choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hx : A81N07.hits N p = 0 := by
    rcases (show Base60.b N p = 0 ∨ u N p = 0 by omega) with e|e <;> simp [A81N07.hits,e]
  rw [A85N11.adjusted_eq hf hn,hx,h1,h2,Exact78.raw,score,cost,
    Article169.A79N07.off_pay,others,sum_sdiff_eq_sub (Article169.A86N11.off_sub hn hl)]
  push_cast
  ring

private lemma off_eq (hn : threshold ≤ N) :
    Base60.off N p = (left N).filter (· ∣ N-p) := by
  rw [Base60.off,Article169.BQ01.other_eq,BD11.band_eq hn (by decide : 1 < 16),
    BD11.band_eq hn (by decide : 2 < 16),left,
    (Article169.A86N11.split_interval hn (by norm_num : (0.105:ℝ) ≤ 0.1195)
      (by norm_num : (0.1195:ℝ) ≤ 0.1345)).1]
  norm_num [Range52.edge,Tables.edges,List.getD,Article169.Next75A19.strip]

private lemma marked (hn : threshold ≤ N) (hp : p ∈ thin N)
    (hq : q ∈ others N p) :
    q ∈ primes N ∧ 0.1345 ≤ size N q ∧ (Base60.b N p = 1 → 0.16675 ≤ size N q) := by
  have hv := (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp hp).1).1)).1
  obtain ⟨hq,hno⟩ := mem_sdiff.mp hq
  obtain ⟨pq,hd,hq0⟩ := Nat.mem_primeFactors.mp hq
  have ht := mem_filter.mp (mem_filter.mp hv).1
  have hnq := F11.not_dvd_of_hit (mem_filter.mp hv).1 pq hd
  have hm : N-p < N := Nat.sub_lt (lt_trans (mem_filter.mp ht.1).2.pos
    (mem_range.mp (mem_filter.mp ht.1).1)) (mem_filter.mp ht.1).2.pos
  have hL := (Cover78.geometry hn (room hn hp)).2.2.2.2.1 q hq
  have mem {l v : ℝ} (hl : l ≤ size N q) (hu : size N q < v) :
      q ∈ Article169.Next75A19.strip N l v := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Article169.BP11.cut_iff hn pq).mpr hu),pq⟩,?_⟩,hnq⟩
    exact fun h => hl.not_gt ((Article169.BP11.cut_iff hn pq).mp (mem_range.mp (mem_filter.mp h).1))
  have hh : 0.1345 ≤ size N q := by
    by_contra! h
    rw [off_eq hn] at hno
    exact hno (mem_filter.mpr ⟨mem hL h,hd⟩)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hd).trans_lt hm),pq⟩,
    hh,fun hb => ?_⟩
  by_contra! hu
  have hq' : q ∈ (right N).filter (· ∣ N-p) := mem_filter.mpr ⟨mem hh hu,hd⟩
  have hc : 0 < u N p := (card_pos.mpr ⟨q,hq'⟩).trans_eq (Article169.A81N07.mid_cnt hn p)
  have := (mem_filter.mp hp).2
  omega

private lemma split_pair {s : Finset ℕ} (hc : s.card = 2) :
    ∃ q r, q < r ∧ s = {q,r} := by
  obtain ⟨q,r,h,rfl⟩ := card_eq_two.mp hc
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨q,r,h,rfl⟩
  exact ⟨r,q,h,pair_comm _ _⟩

private lemma split_three {s : Finset ℕ} (hc : s.card = 3) :
    ∃ d q r, d < q ∧ q < r ∧ s = {d,q,r} := by
  let d := s.min' (card_pos.mp (by omega))
  have hd : d ∈ s := min'_mem _ _
  obtain ⟨q,r,hqr,e⟩ := split_pair (show (s.erase d).card = 2 by rw [card_erase_of_mem hd,hc])
  have hq : q ∈ s.erase d := by rw [e]; simp
  obtain ⟨hne,hqs⟩ := mem_erase.mp hq
  exact ⟨d,q,r,lt_of_le_of_ne (min'_le _ _ hqs) hne.symm,hqr,by rw [←e,insert_erase hd]⟩


def toll (N d : ℕ) : ℝ := if d = 1 then 0 else pay N d

private lemma peel_side (hn : threshold ≤ N) (hp : p ∈ thin N) :
    ∃ a, (a = 1 ↔ Base60.b N p = 0) ∧
      (a = 1 ∨ a ∈ primes N ∧ 0.105 ≤ size N a ∧ size N a < 0.1345) ∧
      (∏ q ∈ Base60.off N p, q) = a ∧
      (∑ q ∈ Base60.off N p, size N q) = size N a := by
  have hl := (mem_filter.mp hp).1
  have hf := (mem_filter.mp hl).1
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hc := BQ01.card hs
  have hh := (mem_filter.mp hp).2
  by_cases hb : Base60.b N p = 0
  · have e := card_eq_zero.mp (hc.symm.trans hb)
    exact ⟨1,by simp [hb],Or.inl rfl,by simp [e],by simp [e,size]⟩
  obtain ⟨a,he⟩ := card_eq_one.mp (show (Base60.off N p).card = 1 by omega)
  have ha : a ∈ Base60.off N p := by rw [he];simp
  rw [off_eq hn] at ha
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  obtain ⟨pr,_,hl',hu⟩ := Article169.A81N07.facts hn ha
  have hlt := (mem_filter.mp hs).1
  have hpr := (mem_filter.mp (mem_filter.mp hlt).1).2
  have hN := mem_range.mp (mem_filter.mp (mem_filter.mp hlt).1).1
  have ha' : a ∈ primes N := mem_filter.mpr ⟨mem_range.mpr
    ((Nat.le_of_dvd (zero_lt_one.trans (mem_filter.mp hs).2.1) hd).trans_lt
      (Nat.sub_lt (hpr.pos.trans hN) hpr.pos)),pr⟩
  exact ⟨a,by simp [hb,pr.ne_one],.inr ⟨ha',hl',hu⟩,by simp [he],by simp [he]⟩

private lemma peel_core (hn : threshold ≤ N) (hp : p ∈ thin N) :
    ∃ d q r, (d = 1 ∧ Base60.b N p = 1 ∧ 0.16675 ≤ size N q ∨
        d ∈ primes N ∧ 0.1345 ≤ size N d ∧ (Base60.b N p = 1 → 0.16675 ≤ size N d)) ∧
      q ∈ primes N ∧ r ∈ primes N ∧ d < q ∧ q < r ∧
      (∏ t ∈ others N p, t) = d*q*r ∧
      (∑ t ∈ others N p, size N t) = size N d + size N q + size N r ∧
      (∑ t ∈ others N p, pay N t) = toll N d + pay N q + pay N r := by
  have hl := (mem_filter.mp hp).1
  have hc := Support77.clean hn (mem_filter.mp hl).1
  have hm := (mem_filter.mp hp).2
  have hi := BQ01.card (mem_inter.mp hc).1
  have ht := Cover78.geometry hn (room hn hp)
  have hk := ht.2.2.2.1
  have hu := ht.2.2.2.2.2.2.1
  have hs : (others N p).card + Base60.b N p = (N-p).primeFactorsList.length := by
    rw [others,card_sdiff_of_subset (Article169.A86N11.off_sub hn hl),
      (BG19.clean_sizes hc).1]
    omega
  rcases (show (others N p).card = 2 ∨ (others N p).card = 3 by omega) with h|h
  · obtain ⟨q,r,hqr,he⟩ := split_pair h
    have hb : Base60.b N p = 1 := by omega
    obtain ⟨hq,_,hq'⟩ := marked hn hp (q:=q) (by rw [he];simp)
    have hr := (marked hn hp (q:=r) (by rw [he];simp)).1
    refine ⟨1,q,r,.inl ⟨rfl,hb,hq' hb⟩,hq,hr,(mem_filter.mp hq).2.one_lt,hqr,?_,?_,?_⟩
    · simp [he,hqr.ne]
    · simp [he,hqr.ne,size]
    · simp [he,hqr.ne,toll]
  obtain ⟨d,q,r,hdq,hqr,he⟩ := split_three h
  have hd := marked hn hp (q:=d) (by rw [he];simp)
  have hq := (marked hn hp (q:=q) (by rw [he];simp)).1
  have hr := (marked hn hp (q:=r) (by rw [he];simp)).1
  refine ⟨d,q,r,.inr hd,hq,hr,hdq,hqr,?_,?_,?_⟩
  · simp [he,hdq.ne,hqr.ne,(hdq.trans hqr).ne,mul_assoc]
  · simp [he,hdq.ne,hqr.ne,(hdq.trans hqr).ne,add_assoc]
  · simp [he,hdq.ne,hqr.ne,(hdq.trans hqr).ne,add_assoc,toll,(mem_filter.mp hd.1).2.ne_one]


abbrev Key := ℕ × ℕ
abbrev Pt := Key × Key

def tags (N : ℕ) := ((insert 1 (primes N)) ×ˢ (insert 1 (primes N))).filter fun i =>
  (i.1 = 1 ∨ (0.105 ≤ size N i.1 ∧ size N i.1 < 0.1345)) ∧
  (if i.2 = 1 then i.1 ≠ 1 else
    0.1345 ≤ size N i.2 ∧ (i.1 ≠ 1 → 0.16675 ≤ size N i.2) ∧
    size N i.1 + 3 * size N i.2 < 1)

def coeff (i : Key) := i.1 * i.2
def value (N : ℕ) (i j : Key) := N - coeff i * j.1 * j.2
def pairs (N : ℕ) (i : Key) := (primes N ×ˢ primes N).filter fun j =>
  i.2 < j.1 ∧ j.1 < j.2 ∧ 0.16675 ≤ size N j.1 ∧
  coeff i * j.1 * j.2 < N ∧ (value N i j).Prime

def cells (N : ℕ) := (tags N).biUnion fun i => ({i} : Finset Key) ×ˢ pairs N i
def hit (N : ℕ) (x : Pt) := value N x.1 x.2
def price (N : ℕ) (i j : Key) :=
  0.178 - toll N i.2 - pay N j.1 - pay N j.2

lemma cell_mem {i j : Key} :
    (i,j) ∈ cells N ↔ i ∈ tags N ∧ j ∈ pairs N i := by
  simp [cells]

private lemma inc (hn : threshold ≤ N) (ha : 0 < a) (h : a < d) : size N a < size N d := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  exact div_lt_div_of_pos_right (log_lt_log (Nat.cast_pos.mpr ha) (Nat.cast_lt.mpr h)) hl

lemma tag_budget {i : Key} (hi : i ∈ tags N) :
    size N i.1 + size N i.2 < 0.423 ∧
    (i.1 = 1 → size N i.2 < 1/3) := by
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hi
  have h : size N 1 = 0 := by simp [size]
  have ha : size N i.1 < 0.1345 := by
    rcases h1 with he|he
    · rw [he,h]; norm_num
    exact he.2
  by_cases e : i.2 = 1
  · rw [e,h];constructor <;> intros <;> linarith only [ha]
  rw [ite_eq_right e] at h2
  exact ⟨by linarith only [ha,h2.2.2],fun h' => by rw [h',h] at h2; linarith only [h2.2.2]⟩

theorem represent (hn : threshold ≤ N) (hp : p ∈ thin N) :
    ∃ x ∈ cells N, hit N x = p ∧ price N x.1 x.2 = adjusted N p := by
  obtain ⟨a,hab,ha,hap,has⟩ := peel_side hn hp
  obtain ⟨d,q,r,hd,hq,hr,hdq,hqr,hdp,hds,hdt⟩ := peel_core hn hp
  have hl := (mem_filter.mp hp).1
  have hc := Support77.clean hn (mem_filter.mp hl).1
  obtain ⟨hpr,hsq,_⟩ := Cover78.geometry hn (room hn hp)
  obtain ⟨hpr1,hpr2⟩ := mem_filter.mp hpr
  have hpn := mem_range.mp hpr1
  have hm := Nat.sub_lt (hpr2.pos.trans hpn) hpr2.pos
  have hsub := Article169.A86N11.off_sub hn hl
  have heq : a * d * q * r = N-p := by
    have e := prod_sdiff (f := fun x : ℕ => x) hsub
    rw [Nat.prod_primeFactors_of_squarefree hsq,hap] at e
    rw [←e,show (∏ i ∈ (N-p).primeFactors \ Base60.off N p, i) = d*q*r from hdp]
    ring
  have hb : size N a + size N d + size N q + size N r < 1 := by
    have e := sum_sdiff (f := size N) hsub
    rw [(BG19.clean_sizes hc).2,has] at e
    have h : size N (N-p) < 1 := by
      rw [size,div_lt_one (show 0 < log N by linarith only [Grid80.tall hn])]
      exact log_lt_log (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hpn)) (Nat.cast_lt.mpr hm)
    change (∑ i ∈ others N p, size N i) + _ = _ at e
    linarith only [h,e,hds]
  have hi : (a,d) ∈ tags N := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_insert.mpr (ha.imp_right And.left),
      mem_insert.mpr (hd.imp And.left And.left)⟩,ha.imp_right And.right,?_⟩
    change if d = 1 then a ≠ 1 else _
    split
    · rename_i h
      rcases hd with h'|h'
      · exact fun e => by have := hab.mp e; omega
      exact False.elim ((mem_filter.mp h'.1).2.ne_one h)
    · rename_i h
      rcases hd with h'|h'
      · exact False.elim (h h'.1)
      have hthin := (mem_filter.mp hp).2
      have hu := inc hn (mem_filter.mp h'.1).2.pos hdq
      have hv := inc hn (mem_filter.mp hq).2.pos hqr
      exact ⟨h'.2.1,fun he => h'.2.2 (by have hh := mt hab.mpr he; omega),
        by dsimp; linarith only [hb,hu,hv]⟩
  have hq0 : 0.16675 ≤ size N q := by
    rcases hd with h|h
    · exact h.2.2
    have hx := inc hn (mem_filter.mp h.1).2.pos hdq
    have hw := raw hn hp
    rw [hdt,toll,ite_eq_right (mem_filter.mp h.1).2.ne_one] at hw
    have hpos := (mem_filter.mp hl).2
    linarith only [hw,hpos,hx,BG01.pay_nonneg N r,
      show 0.2945 - size N d ≤ pay N d from le_max_right _ _,
      show 0.2945 - size N q ≤ pay N q from le_max_right _ _]
  have hh : value N (a,d) (q,r) = p := by
    change N - a*d*q*r = p
    rw [heq,Nat.sub_sub_self hpn.le]
  have hj : (q,r) ∈ pairs N (a,d) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hq,hr⟩,hdq,hqr,hq0,heq.trans_lt hm,hh.symm ▸ hpr2⟩
  refine ⟨((a,d),(q,r)),cell_mem.mpr ⟨hi,hj⟩,hh,?_⟩
  change 0.178 - toll N d - pay N q - pay N r = adjusted N p
  linarith only [hdt,raw hn hp]


variable {i j : Key}

/-- Three linear prices in the exponents of the ordered last two primes. -/
theorem facets (hn : threshold ≤ N) (hj : j ∈ pairs N i) :
    price N i j = min (0.178 - toll N i.2)
      (min (size N j.1 - 0.1165 - toll N i.2)
           (size N j.1 + size N j.2 - 0.411 - toll N i.2)) := by
  have h := inc hn (mem_filter.mp (mem_product.mp (mem_filter.mp hj).1).1).2.pos
    (mem_filter.mp hj).2.2.1
  unfold price pay Base57.y
  by_cases h1 : 0.2945 ≤ size N j.1
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),
      min_eq_left (le_min (by linarith) (by linarith))]
    ring
  rw [max_eq_right (by linarith)]
  by_cases h2 : 0.2945 ≤ size N j.2
  · rw [max_eq_left (by linarith),min_eq_left (a := size N j.1 - _ - _) (by linarith),
        min_eq_right (by linarith)]
    ring
  rw [max_eq_right (by linarith),min_eq_right (a := size N j.1 - _ - _) (by linarith),
    min_eq_right (by linarith)]
  ring

def cap (N : ℕ) (i : Key) :=
  min 0.178 (0.589 - size N i.1 - size N i.2) - toll N i.2

lemma sum_lt (hn : threshold ≤ N) (hi : i ∈ tags N) (hj : j ∈ pairs N i) :
    size N i.1 + size N i.2 + size N j.1 + size N j.2 < 1 := by
  have hv (x : ℕ) (hx : x ∈ insert 1 (primes N)) : 0 < (x:ℝ) := by
    rcases mem_insert.mp hx with h|h
    · rw [h];norm_num
    exact Nat.cast_pos.mpr (mem_filter.mp h).2.pos
  obtain ⟨ha,hd⟩ := mem_product.mp (mem_filter.mp hi).1
  obtain ⟨hq,hr⟩ := mem_product.mp (mem_filter.mp hj).1
  have ha' := hv _ ha
  have hd' := hv _ hd
  have hq' := hv _ (mem_insert_of_mem hq)
  have hr' := hv _ (mem_insert_of_mem hr)
  have h := log_lt_log (show 0 < (i.1:ℝ) * i.2 * j.1 * j.2 by positivity)
    (show (i.1:ℝ) * i.2 * j.1 * j.2 < N by
      exact_mod_cast (show i.1 * i.2 * j.1 * j.2 < N from (mem_filter.mp hj).2.2.2.2.1))
  rw [log_mul (by positivity) hr'.ne',log_mul (by positivity) hq'.ne',log_mul ha'.ne' hd'.ne'] at h
  unfold size
  rw [←add_div,←add_div,←add_div,div_lt_one (by linarith only [Grid80.tall hn])]
  exact h

theorem cap_le (hn : threshold ≤ N) (hi : i ∈ tags N) (hj : j ∈ pairs N i) :
    price N i j ≤ cap N i := by
  have h := sum_lt hn hi hj
  rw [facets hn hj,cap,le_sub_iff_add_le]
  refine le_min ?_ ?_
  · linarith only [min_le_left (0.178 - toll N i.2)
      (min (size N j.1 - 0.1165 - toll N i.2) (size N j.1 + size N j.2 - 0.411 - toll N i.2))]
  linarith only [h,(min_le_right (0.178 - toll N i.2)
      (min (size N j.1 - 0.1165 - toll N i.2) (size N j.1 + size N j.2 - 0.411 - toll N i.2))).trans
      (min_le_right _ _)]

def layer (N : ℕ) (i : Key) (t : ℝ) := (pairs N i).filter fun j =>
  t + toll N i.2 < 0.178 ∧
  t + toll N i.2 + 0.1165 < size N j.1 ∧
  t + toll N i.2 + 0.411 < size N j.1 + size N j.2

theorem layer_iff (hn : threshold ≤ N) (hj : j ∈ pairs N i) (t : ℝ) :
    j ∈ layer N i t ↔ t < price N i j := by
  rw [layer,mem_filter,and_iff_right hj,facets hn hj,lt_min_iff,lt_min_iff]
  exact and_congr (by constructor <;> intro h <;> linarith only [h])
    (and_congr (by constructor <;> intro h <;> linarith only [h])
      (by constructor <;> intro h <;> linarith only [h]))

def positive (N : ℕ) (i : Key) :=
  ∑ j ∈ pairs N i, max 0 (price N i j)

lemma per_tag (N : ℕ) (f : Pt → ℝ) :
    ∑ x ∈ cells N, f x = ∑ i ∈ tags N, ∑ j ∈ pairs N i, f (i,j) := by
  rw [cells,sum_biUnion]
  · exact sum_congr rfl fun i _ => by rw [sum_product,sum_singleton]
  intro a _ b _ hab
  refine disjoint_left.mpr fun x ha hb => hab ?_
  exact (mem_singleton.mp (mem_product.mp ha).1).symm.trans
    (mem_singleton.mp (mem_product.mp hb).1)

theorem positive_bound (hn : threshold ≤ N) :
    B86N11.due N ≤ ∑ i ∈ tags N, positive N i := by
  choose! f hf he hw using fun p hp => represent hn (p:=p) hp
  have inj : Set.InjOn f ↑(thin N) := by
    intro p hp r hr h
    exact (he p hp).symm.trans ((congrArg (hit N) h).trans (he r hr))
  have sub : (thin N).image f ⊆ cells N := image_subset_iff.mpr hf
  let w := fun x : Pt => max 0 (price N x.1 x.2)
  have eq : B86N11.due N = ∑ x ∈ (thin N).image f, w x := by
    rw [sum_image inj]
    exact sum_congr rfl fun p hp => by
      dsimp [w]
      rw [hw p hp,max_eq_right (mem_filter.mp (mem_filter.mp hp).1).2.le]
  rw [eq]
  exact (sum_le_sum_of_subset_of_nonneg sub (f:=w) (fun _ _ _ => le_max_left _ _)).trans_eq
    (per_tag N w)


/-- One scalar for each prefix. The optimisation variables are the
counts in the nested cuts, with no dependence on live-row labels. -/
def step (N : ℕ) (i : Key) (m : ℕ) := max 0 (cap N i) / m

def quote (N : ℕ) (i : Key) (m : ℕ) :=
  step N i m * ∑ k ∈ range m, ((layer N i (step N i m * k)).card:ℝ)

private lemma strips {m : ℕ} {c x : ℝ} (hc : 0 ≤ c) (hx : x ≤ c * m) :
    let s := (range m).filter fun k : ℕ => c * (k:ℝ) < x
    max 0 x ≤ c * s.card ∧ c * s.card ≤ max 0 x + if 0 < x then c else 0 := by
  intro s
  have hsub : s ⊆ range m := filter_subset _ _
  have hm : s.card ≤ m := by simpa only [card_range] using card_le_card hsub
  constructor
  · refine max_le (mul_nonneg hc (Nat.cast_nonneg _)) ?_
    by_contra! h
    have hl : s.card < m := lt_of_le_of_ne hm (fun e => by rw [e] at h; exact h.not_ge hx)
    have h1 : range (s.card+1) ⊆ s := by
      intro k hk
      have hk' := mem_range.mp hk
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
        (show k ≤ s.card by omega)) hc) h
    have h2 := card_le_card h1
    rw [card_range] at h2
    omega
  · by_cases he : s = ∅
    · rw [he,card_empty,Nat.cast_zero,mul_zero]
      exact add_nonneg (le_max_left _ _) (by split <;> first | exact hc | exact le_rfl)
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    have hh : ∃ k ∈ s, s.card ≤ k+1 := by
      by_contra! hh
      have ht : s ⊆ range (s.card-1) := fun k hk => mem_range.mpr (by have := hh k hk; omega)
      have ht' := card_le_card ht
      rw [card_range] at ht'
      omega
    obtain ⟨k,hk,hc'⟩ := hh
    have hl := (mem_filter.mp hk).2
    have hp := lt_of_le_of_lt (mul_nonneg hc (Nat.cast_nonneg _)) hl
    rw [ite_eq_left hp,max_eq_right hp.le]
    have hu := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hc') hc
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one] at hu
    exact hu.trans (add_le_add hl.le le_rfl)

theorem quote_bounds (hn : threshold ≤ N) (hi : i ∈ tags N) {m : ℕ} (hm : 0 < m) :
    positive N i ≤ quote N i m ∧
    quote N i m ≤ positive N i + step N i m * (layer N i 0).card := by
  let c := step N i m
  have hc : 0 ≤ c := div_nonneg (le_max_left _ _) (Nat.cast_nonneg m)
  let S := fun j => (range m).filter fun k : ℕ => c * (k:ℝ) < price N i j
  have h (j) (hj : j ∈ pairs N i) :
      max 0 (price N i j) ≤ c * (S j).card ∧ c * (S j).card ≤ max 0 (price N i j) +
        if 0 < price N i j then c else 0 := by
    apply strips hc
    unfold c step
    rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr hm).ne']
    exact (cap_le hn hi hj).trans (le_max_right _ _)
  have eq : quote N i m = ∑ j ∈ pairs N i, c * (S j).card := by
    rw [quote,←mul_sum]
    refine congrArg (c * ·) ?_
    have e (t : ℝ) : layer N i t = (pairs N i).filter (fun j => t < price N i j) := by
      ext j
      by_cases hj : j ∈ pairs N i
      · rw [layer_iff hn hj,mem_filter,and_iff_right hj]
      simp [layer,hj]
    simp only [S,e,←sum_boole]
    exact sum_comm
  have eq' : c * (layer N i 0).card = ∑ j ∈ pairs N i, if 0 < price N i j then c else 0 := by
    have e : layer N i 0 = (pairs N i).filter (fun j => 0 < price N i j) := by
      ext j
      by_cases h : j ∈ pairs N i
      · rw [layer_iff hn h,mem_filter,and_iff_right h]
      simp [layer,h]
    rw [e,←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [eq]
  refine ⟨sum_le_sum fun j hj => (h j hj).1,?_⟩
  change _ ≤ _ + c * (layer N i 0).card
  rw [eq',positive,←sum_add_distrib]
  exact sum_le_sum fun j hj => (h j hj).2

def retained (N : ℕ) :=
  B86N11.refund N + 0.178 * (Rank86.kept N + A85N18.relief N +
    1.39099 * A86N18.unused N 0.001248 + A86N18.spare N + A86N18.refund N)

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  unfold retained
  linarith only [B86N11.refund_nn hn,Rank86.kept_nn hn he,A85N18.relief_nn N,
    A86N18.unused_nn N 0.001248,A86N18.spare_nn N,B86N18.refund_nn hn]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.01267420923605943 * H N + 0.178 * 6.189014563191332844 * (H N / log N) + retained N <
      (∑ i ∈ tags N, positive N i) + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Rank86.joint hn he
  unfold Rank86.openCost at h
  unfold retained
  linarith only [h,A86N18.residual_absolute hn he,B86N11.net_cap hn he,positive_bound hn]


private lemma atom {a : ℕ} (ha : a ∈ insert 1 (primes N)) :
    0 < a ∧ (a = 1 ∨ a.Prime) := by
  rcases mem_insert.mp ha with h|h
  · exact ⟨by omega,.inl h⟩
  exact ⟨(mem_filter.mp h).2.pos,.inr (mem_filter.mp h).2⟩

private lemma first_le {k l : Key}
    (hi : i ∈ tags N) (_hj : j ∈ pairs N i) (hk : k ∈ tags N) (hl : l ∈ pairs N k)
    (h : i.1 * i.2 * j.1 * j.2 = k.1 * k.2 * l.1 * l.2) (hn : threshold ≤ N) :
    i.1 ≤ k.1 := by
  have ha := atom (mem_product.mp (mem_filter.mp hi).1).1
  have hb := atom (mem_product.mp (mem_filter.mp hk).1).1
  have hd := atom (mem_product.mp (mem_filter.mp hk).1).2
  rcases ha.2 with e|pr
  · rw [e];exact hb.1
  have hu := ((mem_filter.mp hi).2.1.resolve_left pr.ne_one).2
  have hq := (mem_filter.mp hl).2.2.2.1
  have pq := (mem_filter.mp (mem_product.mp (mem_filter.mp hl).1).1).2
  have ps := (mem_filter.mp (mem_product.mp (mem_filter.mp hl).1).2).2
  have hr := inc hn pq.pos (mem_filter.mp hl).2.2.1
  have no {x : ℕ} (px : x.Prime) (hx : 0.1345 ≤ size N x) : ¬ i.1 ∣ x := by
    intro e
    have he := (Nat.prime_dvd_prime_iff_eq pr px).mp e
    rw [he] at hu
    exact hu.not_ge hx
  have hdiv : i.1 ∣ k.1 * k.2 * l.1 * l.2 := by
    rw [←h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right i.1 i.2) j.1) j.2
  have hd' : ¬ i.1 ∣ k.2 := by
    rcases hd.2 with e|e
    · rw [e];exact pr.not_dvd_one
    have hm := (mem_filter.mp hk).2.2
    rw [ite_eq_right e.ne_one] at hm
    exact no e hm.1
  have g1 := (pr.dvd_mul.mp hdiv).resolve_right (no ps (by linarith only [hr,hq]))
  have g2 := (pr.dvd_mul.mp g1).resolve_right (no pq (by linarith only [hq]))
  exact Nat.le_of_dvd hb.1 ((pr.dvd_mul.mp g2).resolve_right hd')

private lemma largest {d q r u v w : ℕ} (hr : r.Prime) (hu : 0 < u) (huv : u ≤ v) (hvw : v < w)
    (h : d*q*r = u*v*w) : r ≤ w := by
  have h' : r ∣ u*v*w := by rw [←h];exact dvd_mul_left _ _
  rcases hr.dvd_mul.mp h' with h1|h1
  · rcases hr.dvd_mul.mp h1 with h2|h2
    · exact (Nat.le_of_dvd hu h2).trans (huv.trans hvw.le)
    exact (Nat.le_of_dvd (hu.trans_le huv) h2).trans hvw.le
  exact Nat.le_of_dvd ((hu.trans_le huv).trans hvw) h1

/-- Across all prefix choices the prime being counted is unique. -/
theorem hit_inj (hn : threshold ≤ N) : Set.InjOn (hit N) ↑(cells N) := by
  rintro ⟨i,j⟩ hx ⟨k,l⟩ hy h
  obtain ⟨hi,hj⟩ := cell_mem.mp hx
  obtain ⟨hk,hl⟩ := cell_mem.mp hy
  have h1 : i.1*i.2*j.1*j.2 < N := (mem_filter.mp hj).2.2.2.2.1
  have h2 : k.1*k.2*l.1*l.2 < N := (mem_filter.mp hl).2.2.2.2.1
  change N-i.1*i.2*j.1*j.2 = N-k.1*k.2*l.1*l.2 at h
  have hh : i.1*i.2*j.1*j.2 = k.1*k.2*l.1*l.2 := by omega
  have he := le_antisymm (first_le hi hj hk hl hh hn) (first_le hk hl hi hj hh.symm hn)
  have hu := (atom (mem_product.mp (mem_filter.mp hi).1).1).1
  have hd := (atom (mem_product.mp (mem_filter.mp hi).1).2).1
  have hv := (atom (mem_product.mp (mem_filter.mp hk).1).2).1
  rw [he,mul_assoc k.1 i.2 j.1,mul_assoc k.1 (i.2*j.1) j.2,
    mul_assoc k.1 k.2 l.1,mul_assoc k.1 (k.2*l.1) l.2] at hh
  have e := Nat.mul_left_cancel (he ▸ hu : 0 < k.1) hh
  obtain ⟨hj',hf,hg,_⟩ := mem_filter.mp hj
  obtain ⟨hl',hb,hc,_⟩ := mem_filter.mp hl
  obtain ⟨hp,hq⟩ := mem_product.mp hj'
  obtain ⟨hr,hs⟩ := mem_product.mp hl'
  have ht := le_antisymm (largest (mem_filter.mp hq).2 hv hb.le hc e)
    (largest (mem_filter.mp hs).2 hd hf.le hg e.symm)
  rw [ht] at e
  have e' := Nat.eq_of_mul_eq_mul_right (mem_filter.mp hs).2.pos e
  have hg' : j.1 = l.1 := le_antisymm (largest (d:=1) (q:=i.2) (u:=1) (v:=k.2)
      (mem_filter.mp hp).2 (by decide) (by omega) hb (by simpa only [one_mul] using e'))
    (largest (d:=1) (q:=k.2) (u:=1) (v:=i.2)
      (mem_filter.mp hr).2 (by decide) (by omega) hf (by simpa only [one_mul] using e'.symm))
  rw [hg'] at e'
  exact Prod.ext (Prod.ext he (Nat.eq_of_mul_eq_mul_right (mem_filter.mp hr).2.pos e'))
    (Prod.ext hg' ht)


def spill (N : ℕ) :=
  ∑ x ∈ cells N with hit N x ∉ thin N, max 0 (price N x.1 x.2)

theorem exact_positive (hn : threshold ≤ N) :
    B86N11.due N + spill N = ∑ i ∈ tags N, positive N i := by
  let w := fun x : Pt => max 0 (price N x.1 x.2)
  have h : ∑ x ∈ cells N with hit N x ∈ thin N, w x = B86N11.due N := by
    refine sum_bij (fun x _ => hit N x) (fun _ h => (mem_filter.mp h).2)
      (fun x hx y hy e => hit_inj hn (mem_filter.mp hx).1 (mem_filter.mp hy).1 e) ?_ ?_
    · intro p hp
      obtain ⟨x,hx,he,_⟩ := represent hn hp
      exact ⟨x,mem_filter.mpr ⟨hx,by rw [he];exact hp⟩,he⟩
    · intro x hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      obtain ⟨y,hy,he,hw⟩ := represent hn hp
      have hxy : y = x := hit_inj hn hy hx he
      subst y
      change max 0 (price N x.1 x.2) = adjusted N (hit N x)
      rw [hw,max_eq_right (mem_filter.mp (mem_filter.mp hp).1).2.le]
  rw [←h]
  exact (sum_filter_add_sum_filter_not (cells N) (fun x => hit N x ∈ thin N) w).trans
    (per_tag N w)

def peak (N : ℕ) := (cells N).filter fun x =>
  (x.1.2 = 1 ∨ 0.2945 ≤ size N x.1.2) ∧ 0.2945 ≤ size N x.2.1

theorem peak_floor (hn : threshold ≤ N) :
    0.178 * (peak N).card ≤ ∑ i ∈ tags N, positive N i := by
  let w := fun x : Pt => max 0 (price N x.1 x.2)
  have he : ∀ x ∈ peak N, (0.178:ℝ) = w x := by
    intro x hx
    obtain ⟨hx,hd,hq⟩ := mem_filter.mp hx
    have hj := ((cell_mem (i:=x.1) (j:=x.2)).mp hx).2
    have hr := inc hn (mem_filter.mp (mem_product.mp (mem_filter.mp hj).1).1).2.pos
      (mem_filter.mp hj).2.2.1
    have h0 (u : ℕ) (hu : 0.2945 ≤ size N u) : pay N u = 0 :=
      max_eq_left (sub_nonpos.mpr hu)
    have ht : toll N x.1.2 = 0 := by
      rcases hd with h|h
      · simp [toll,h]
      simp [toll,h0 _ h]
    dsimp only [w,price]
    rw [ht,h0 _ hq,h0 _ (hq.trans hr.le)]
    norm_num
  rw [mul_comm,← nsmul_eq_mul,←sum_const]
  exact (sum_congr rfl he).le.trans ((sum_le_sum_of_subset_of_nonneg
    (f:=w) (show peak N ⊆ cells N from filter_subset _ _)
    (fun _ _ _ => le_max_left _ _)).trans_eq (per_tag N w))

def objective (N : ℕ) (m : Key → ℕ) := ∑ i ∈ tags N, quote N i (m i)

theorem mesh (hn : threshold ≤ N) {m : Key → ℕ} (hm : ∀ i ∈ tags N, 0 < m i) :
    B86N11.due N + spill N ≤ objective N m ∧
    objective N m ≤ B86N11.due N + spill N +
      ∑ i ∈ tags N, step N i (m i) * (layer N i 0).card := by
  rw [exact_positive hn,←sum_add_distrib]
  exact ⟨sum_le_sum fun i hi => (quote_bounds hn hi (hm i hi)).1,
    sum_le_sum fun i hi => (quote_bounds hn hi (hm i hi)).2⟩

theorem count (hn : threshold ≤ N) (he : Even N) {m : Key → ℕ}
    (hm : ∀ i ∈ tags N, 0 < m i) :
    0.01267420923605943 * H N + 0.178 * 6.189014563191332844 * (H N / log N) +
      retained N + spill N <
    objective N m + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Rank86.joint hn he
  unfold Rank86.openCost at h
  unfold retained
  linarith only [h,A86N18.residual_absolute hn he,B86N11.net_cap hn he,(mesh hn hm).1]


/-- A positive threshold cuts both high primes. A first mark strictly
above one forces an additional half of the threshold on the second mark. -/
theorem layer_cut (hn : threshold ≤ N) (hi : i ∈ tags N)
    {v : ℝ} (hj : j ∈ layer N i v) (hd : i.2 ≠ 1) :
    v + 0.1165 < size N i.2 ∧
    v + 0.411 < size N i.2 + size N j.1 ∧
    v / 2 + 0.2055 < size N j.1 ∧ size N j.1 < size N j.2 ∧
    size N i.1 + size N i.2 + v + toll N i.2 < 0.589 := by
  obtain ⟨hj,hu,h1,h2⟩ := mem_filter.mp hj
  have hdq := inc hn (atom (mem_product.mp (mem_filter.mp hi).1).2).1 (mem_filter.mp hj).2.1
  have hqr := inc hn (mem_filter.mp (mem_product.mp (mem_filter.mp hj).1).1).2.pos
    (mem_filter.mp hj).2.2.1
  have h0 : 0.2945 - size N i.2 ≤ toll N i.2 := by
    rw [toll,ite_eq_right hd]
    exact le_max_right _ _
  refine ⟨by linarith only [hu,h0],by linarith only [h1,h0],by linarith only [hdq,h1,h0],hqr,?_⟩
  linarith only [h2,sum_lt hn hi hj]

/-- Necessary price of the full-height tuples, before any credits. -/
theorem obstruction (hn : threshold ≤ N) {m : Key → ℕ} (hm : ∀ i ∈ tags N, 0 < m i) :
    (peak N).card * (0.178:ℝ) ≤ objective N m ∧
    objective N m - 0.01267420923605943 * H N ≥
      0.178 * ((peak N).card - 0.07120342267449118 * H N) := by
  have h := (mesh hn hm).1
  rw [exact_positive hn] at h
  have g := (peak_floor hn).trans h
  exact ⟨by rw [mul_comm];exact g,by linarith only [g,P13.hpos (above hn)]⟩

#print axioms represent
#print axioms facets
#print axioms tag_budget
#print axioms positive_bound
#print axioms quote_bounds
#print axioms joint
#print axioms hit_inj
#print axioms exact_positive
#print axioms peak_floor
#print axioms mesh
#print axioms count
#print axioms layer_cut
#print axioms obstruction
end Article169.C86N16
