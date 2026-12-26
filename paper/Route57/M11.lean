import Route57.Anchor57

/-! A three-factor complement with an anchor has a unique ordered pair
of remaining primes. Charge its smaller member in an actual progression. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
open scoped Classical
namespace Article169.BM11
open Real Finset Sift Anchor57 Base57 V04
variable {N p r s q : ℕ}

/-- A sieve pair includes the anchor and one distinct prime. -/
def region (N : ℕ) (a b : ℝ) :=
  (J12a.band N 0 ×ˢ V04.band N a b).filter fun x => x.1 ≠ x.2

private theorem source (h : p ∈ bad N 3) :
    p ∈ V20.survivors N ∧ p ∈ Exceptions.clean N ∧
    0 < Anchor57.weight N p ∧ (N-p).primeFactorsList.length = 3 := by
  obtain ⟨h,t⟩ := mem_filter.mp h
  obtain ⟨h,w⟩ := mem_filter.mp h
  exact ⟨(mem_inter.mp h).1,(mem_inter.mp h).2,w,t⟩

private theorem large (hn : threshold ≤ N) (h : p ∈ bad N 3) :
    0.9999999 < V04.size N (N-p) := by
  obtain ⟨hv,hc,_,_⟩ := source h
  have hr := (mem_filter.mp hv).2
  have ht := (Exceptions.conditions hc hr).2.2.2.1
  have hl := Sector.at_tower hn
  have h1 : 1 + log N ≤ (log N)^2 := by nlinarith only [hl]
  have he : (N:ℝ) / (log N)^24 ≤ Sector.tiny N := by
    unfold Sector.tiny
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by
      have := show 0 < log N by linarith
      positivity) ?_
    rw [show (24:ℕ) = 2*12 by decide, pow_mul]
    exact pow_le_pow_left₀ (by linarith) h1 _
  have ht' := he.trans ht.le
  rw [Nat.cast_sub (Exceptions.conditions hc hr).2.1.le] at ht'
  exact lt_trans (by norm_num) (Z18.log_lower hn (by decide : 24 ≤ 110) (by linarith only [ht']))

/-- The smaller side prime determines the entire side debit. -/
structure Split (N p r s q : ℕ) : Prop where
  anchor : r ∈ Anchor57.start N p
  label : Tables.level N r = 0
  pr : r.Prime
  ps : s.Prime
  pq : q.Prime
  rs : r ≠ s
  rq : r ≠ q
  order : s < q
  prod : N-p = r*s*q
  lower : 0.8949999 < V04.size N s + V04.size N q
  upper : V04.size N s < 0.45649
  large : 0.447 < V04.size N q
  side_eq : side N p r = Base57.pay N s
  mem : (r,s) ∈ region N ordinary 0.457
  hit : modulus {r,s} ∣ N-p

private theorem two_left (h : p ∈ bad N 3) (hr : r ∈ Anchor57.start N p) :
    ∃ s q : ℕ, s < q ∧ (N-p).primeFactors.erase r = {s,q} := by
  obtain ⟨hv,hc,_,ht⟩ := source h
  have hf := (mem_filter.mp hv).2
  have hsq := (Exceptions.conditions hc hf).2.2.2.2
  have hcard : (N-p).primeFactors.card = 3 :=
    (List.toFinset_card_of_nodup hsq.nodup_primeFactorsList).trans ht
  obtain ⟨ha,hd⟩ := mem_filter.mp hr
  have hpr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have hm := Nat.mem_primeFactors.mpr ⟨hpr,hd,(zero_lt_one.trans hf.1).ne'⟩
  have he : ((N-p).primeFactors.erase r).card = 2 := by rw [card_erase_of_mem hm,hcard]
  obtain ⟨s,q,hne,eq⟩ := card_eq_two.mp he
  rcases lt_or_gt_of_ne hne with hs|hs
  · exact ⟨s,q,hs,eq⟩
  · exact ⟨q,s,hs,eq.trans (pair_comm _ _)⟩

theorem split_at (hn : threshold ≤ N) (h : p ∈ bad N 3) (hr : r ∈ Anchor57.start N p) :
    ∃ s q : ℕ, Split N p r s q := by
  obtain ⟨s,q,hsq,eq⟩ := two_left h hr
  obtain ⟨hv,hc,_,_⟩ := source h
  obtain ⟨hpool,hf⟩ := mem_filter.mp hv
  obtain ⟨hp,hpN,_,_,hsf⟩ := Exceptions.conditions hc hf
  obtain ⟨ha,hd⟩ := mem_filter.mp hr
  have pr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have hm := Nat.mem_primeFactors.mpr ⟨pr,hd,(zero_lt_one.trans hf.1).ne'⟩
  obtain ⟨hsr,hs⟩ := mem_erase.mp (show s ∈ (N-p).primeFactors.erase r by simp [eq])
  obtain ⟨hqr,hq⟩ := mem_erase.mp (show q ∈ (N-p).primeFactors.erase r by simp [eq])
  have ps := Nat.prime_of_mem_primeFactors hs
  have pq := Nat.prime_of_mem_primeFactors hq
  have prod : N-p = r*s*q := by
    have e := Nat.prod_primeFactors_of_squarefree hsf
    rw [← prod_erase_mul _ _ hm,eq,prod_pair hsq.ne] at e
    exact e.symm.trans (by ring)
  have h0 : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos h0
  have r0 : (0:ℝ) < r := by exact_mod_cast pr.pos
  have s0 : (0:ℝ) < s := by exact_mod_cast ps.pos
  have q0 : (0:ℝ) < q := by exact_mod_cast pq.pos
  have sum : size N (N-p) = size N r + size N s + size N q := by
    unfold size
    rw [prod,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) q0.ne',
      log_mul r0.ne' s0.ne',add_div,add_div]
  have hlt : size N (N-p) < 1 := by
    rw [size,div_lt_one hl]
    exact log_lt_log (by exact_mod_cast zero_lt_one.trans hf.1)
      (by exact_mod_cast Nat.sub_lt (hp.pos.trans hpN) hp.pos)
  have hsr' : size N s < size N q :=
    div_lt_div_of_pos_right (log_lt_log s0 (by exact_mod_cast hsq)) hl
  have l := (mem_filter.mp ha).2
  have hru : size N r < 21/200 := (Q01.level_zero_iff N r).mp l
  have hrl : 100/1149 ≤ size N r := hf.2 r hm
  have hlow : 0.8949999 < size N s + size N q := by linarith only [sum,hru,large hn h]
  have hu : size N s < 0.45649 := by linarith only [hsr',sum,hlt,hrl]
  have hu' : 0.447 < size N q := by linarith only [hsr',hlow]
  refine ⟨s,q,hr,l,pr,ps,pq,hsr.symm,hqr.symm,hsq,prod,hlow,hu,hu',?_,?_,?_⟩
  · have he : Base57.pay N q = 0 := max_eq_left (by unfold y; linarith only [hu'])
    rw [side,eq,sum_pair hsq.ne,he,add_zero]
  · have hsN := (Nat.le_of_dvd (zero_lt_one.trans hf.1) (Nat.dvd_of_mem_primeFactors hs)).trans_lt
      (Nat.sub_lt (hp.pos.trans hpN) hp.pos)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,V04.mem_band.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hsN,ps⟩,F11.not_dvd_of_hit hpool ps
        (Nat.dvd_of_mem_primeFactors hs),hf.2 s hs,by linarith only [hu]⟩⟩,hsr.symm⟩
  · rw [modulus,prod_pair hsr.symm,prod]
    exact dvd_mul_right _ _

theorem decomposition (hn : threshold ≤ N) (h : p ∈ bad N 3) :
    ∃ r s q : ℕ, Split N p r s q := by
  have hw := (source h).2.2.1
  obtain ⟨r,hr⟩ := nonempty_of_sum_ne_zero hw.ne'
  exact ⟨r,split_at hn h hr⟩

/-- The desired lower endpoint is equivalent to a bound on the side debit. -/
theorem Split.cutoff (h : Split N p r s q) :
    0.1165 ≤ size N s ↔ side N p r ≤ 0.178 := by
  rw [h.side_eq,Base57.pay,max_le_iff,y]
  constructor
  · intro h'
    constructor <;> linarith
  · intro h'
    linarith only [h'.2]

/-- Below the endpoint only labels zero and one can occur. -/
theorem Split.low_pair (h : Split N p r s q) (hs : size N s < 0.1165) :
    (r,s) ∈ Anchor57.pairs N 0 ∨ (r,s) ∈ Anchor57.pairs N 1 := by
  have hu : Tables.level N s < 2 := by
    rw [← not_le,V18.le_level_iff (by decide) (by decide)]
    have e : (Tables.edges.getD 2 0:ℝ) = 0.1195 := by norm_num [Tables.edges,List.getD]
    rw [e]
    exact not_le.mpr (lt_trans hs (by norm_num))
  obtain ⟨hm,hn⟩ := mem_filter.mp h.mem
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  obtain ⟨hp,hd,hl,_⟩ := V04.mem_band.mp hb
  have hN : 1 < N := h.ps.one_lt.trans (mem_range.mp (mem_filter.mp hp).1)
  have hNr : (1:ℝ) < N := by exact_mod_cast hN
  have hlow : Cut.low N ≤ s := by
    rw [Cut.low,Cut.z,Nat.ceil_le,← log_le_log_iff
      (rpow_pos_of_pos (zero_lt_one.trans hNr) _) (by exact_mod_cast h.ps.pos),
      log_rpow (zero_lt_one.trans hNr),← le_div_iff₀ (log_pos hNr)]
    exact hl
  have he : s ∈ G19.late N := mem_filter.mpr ⟨F18.mem_late.mpr
    ⟨h.ps,hlow,(F18.low_iff hN h.ps).mp (by omega)⟩,hd⟩
  have hi (i : ℕ) (eq : Tables.level N s = i) : (r,s) ∈ Anchor57.pairs N i :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_filter.mpr ⟨he,eq⟩⟩,hn⟩
  rcases (show Tables.level N s = 0 ∨ Tables.level N s = 1 by omega) with e|e
  · exact Or.inl (hi _ e)
  · exact Or.inr (hi _ e)

/-- Either the smaller prime is in the proposed window or the explicit
two-band exception costs less than 0.087 and has a large final prime. -/
theorem Split.alternative (h : Split N p r s q) :
    (r,s) ∈ region N 0.1165 0.457 ∨
    (((r,s) ∈ Anchor57.pairs N 0 ∨ (r,s) ∈ Anchor57.pairs N 1) ∧
      0.265 - side N p r < 0.087 ∧ 0.7784999 < size N q) := by
  rcases le_or_gt 0.1165 (size N s) with hs|hs
  · obtain ⟨hm,hn⟩ := mem_filter.mp h.mem
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    obtain ⟨hp,hd,_,hu⟩ := V04.mem_band.mp hb
    exact Or.inl (mem_filter.mpr ⟨mem_product.mpr
      ⟨ha,V04.mem_band.mpr ⟨hp,hd,hs,hu⟩⟩,hn⟩)
  · have hc := mt h.cutoff.mpr hs.not_ge
    exact Or.inr ⟨h.low_pair hs,by linarith only [hc],by linarith only [hs,h.lower]⟩

/-- Charge each ordered anchor at most once for a given surviving prime. -/
theorem transfer (hn : threshold ≤ N) (f : ℕ → ℕ → ℝ) (g : ℕ × ℕ → ℝ)
    (hg : ∀ x ∈ region N ordinary 0.457, 0 ≤ g x)
    (hf : ∀ p ∈ bad N 3, ∀ r s q, Split N p r s q → f p r ≤ g (r,s)) :
    (∑ p ∈ bad N 3, ∑ r ∈ Anchor57.start N p, f p r) ≤
      ∑ x ∈ region N ordinary 0.457, g x * actual N x := by
  let S := region N ordinary 0.457
  let F (p : ℕ) (x : ℕ × ℕ) := if modulus {x.1,x.2} ∣ N-p then g x else 0
  have hnF (p : ℕ) (x : ℕ × ℕ) (hx : x ∈ S) : 0 ≤ F p x := by
    unfold F
    split
    · exact hg x hx
    · exact le_rfl
  calc
    _ ≤ ∑ p ∈ bad N 3, ∑ x ∈ S, F p x := by
      refine sum_le_sum fun p hp => ?_
      have h (r : ℕ) (hr : r ∈ Anchor57.start N p) :
          f p r ≤ ∑ x ∈ S, if x.1 = r then F p x else 0 := by
        obtain ⟨s,q,hs⟩ := split_at hn hp hr
        rw [← sum_filter]
        refine le_trans ?_ (single_le_sum (f:=F p) (fun x hx => hnF p x (mem_filter.mp hx).1)
          (mem_filter.mpr ⟨hs.mem,rfl⟩))
        simpa only [F,ite_eq_left hs.hit] using hf p hp r s q hs
      refine (sum_le_sum h).trans ?_
      rw [sum_comm]
      refine sum_le_sum fun x hx => ?_
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact hnF p x hx
    _ ≤ ∑ p ∈ V20.survivors N, ∑ x ∈ S, F p x :=
      sum_le_sum_of_subset_of_nonneg (fun _ hp => (source hp).1)
        (fun p _ _ => sum_nonneg (hnF p))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [actual,← Prime55.count_eq,S14.count,← sum_boole,mul_sum]
      simp only [F,mul_ite,mul_one,mul_zero]

set_option maxHeartbeats 320000

/-- Unweighted version on the whole allowed interval. -/
theorem bad_three (hn : threshold ≤ N) :
    ((bad N 3).card:ℝ) ≤ ∑ x ∈ region N ordinary 0.457, actual N x := by
  have ht := transfer hn (fun _ _ => 1) (fun _ => 1) (by intros; norm_num)
    (by intros; exact le_rfl)
  simp only [one_mul] at ht
  refine le_trans ?_ ht
  have e : ((bad N 3).card:ℝ) = ∑ _p ∈ bad N 3, (1:ℝ) := by simp
  rw [e]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨r,s,q,h⟩ := decomposition hn hp
  exact single_le_sum (f:=fun _ => (1:ℝ)) (fun _ _ => zero_le_one) h.anchor

private theorem nonneg (N : ℕ) (x : ℕ × ℕ) : 0 ≤ actual N x := by
  rw [actual,← Prime55.count_eq,S14.count]
  positivity

private def row (N : ℕ) (x : ℕ × ℕ) := 0.265 - Base57.pay N x.2

private theorem row_nonneg {x : ℕ × ℕ} (hx : x ∈ region N 0.1165 0.457) : 0 ≤ row N x := by
  have h := (V04.mem_band.mp (mem_product.mp (mem_filter.mp hx).1).2).2.2.1
  rw [row,Base57.pay,sub_nonneg,max_le_iff,y]
  constructor <;> linarith

private def portion (S : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ) (x : ℕ × ℕ) :=
  if x ∈ S then g x else 0

private theorem portion_le (S : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ)
    (hg : ∀ x ∈ S, 0 ≤ g x) :
    (∑ x ∈ region N ordinary 0.457, portion S g x * actual N x) ≤
      ∑ x ∈ S, g x * actual N x := by
  simp only [portion,ite_mul,zero_mul,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun x hx _ => mul_nonneg (hg x hx) (nonneg N x))

/-- The central interval retains the exact residual coefficient.
Only the two short exceptional bands use constant upper bounds. -/
theorem charge_three (hn : threshold ≤ N) :
    charge N 3 ≤
      (∑ x ∈ region N 0.1165 0.457, (0.265 - Base57.pay N x.2) * actual N x) +
        0.0755 * block N 0 + 0.087 * block N 1 := by
  let A := region N 0.1165 0.457
  let B := Anchor57.pairs N 0
  let C := Anchor57.pairs N 1
  let u := portion A (row N)
  let v := portion B (fun _ => 0.0755)
  let w := portion C (fun _ => 0.087)
  have hu (x : ℕ × ℕ) : 0 ≤ u x := by
    unfold u portion
    split
    · exact row_nonneg (by assumption)
    · exact le_rfl
  have hv (x : ℕ × ℕ) : 0 ≤ v x := by unfold v portion; split <;> norm_num
  have hw (x : ℕ × ℕ) : 0 ≤ w x := by unfold w portion; split <;> norm_num
  unfold charge Anchor57.weight
  refine le_trans (transfer hn (fun p r => 0.265 - side N p r)
    (fun x => u x + v x + w x) (fun x _ => add_nonneg (add_nonneg (hu x) (hv x)) (hw x)) ?_) ?_
  · intro p _ r s q h
    rcases h.alternative with ha|⟨hb,hs,_⟩
    · have e : u (r,s) = 0.265 - side N p r := by
        rw [h.side_eq]
        exact ite_eq_left ha
      linarith only [e,hv (r,s),hw (r,s)]
    · rcases hb with hb|hc
      · have he : v (r,s) = 0.0755 := ite_eq_left hb
        have hl : size N s < 21/200 := (Q01.level_zero_iff N s).mp
          (mem_filter.mp (mem_product.mp (mem_filter.mp hb).1).2).2
        rw [h.side_eq,Base57.pay,y]
        linarith only [hl,he,le_max_right (0:ℝ) (0.2945-size N s),hu (r,s),hw (r,s)]
      · have he : w (r,s) = 0.087 := ite_eq_left hc
        linarith only [hs,he,hu (r,s),hv (r,s)]
  · simp only [add_mul,sum_add_distrib,block,mul_sum]
    exact add_le_add (add_le_add (portion_le (N:=N) A (row N) (fun _ h => row_nonneg h))
      (portion_le (N:=N) B (fun _ => 0.0755) (by intros; norm_num)))
      (portion_le (N:=N) C (fun _ => 0.087) (by intros; norm_num))

end Article169.BM11
