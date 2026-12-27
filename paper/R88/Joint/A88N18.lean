import Close87
import C86N18
import C86N03

/-! A moving interval for the two smaller primes. The lower endpoint
for the first prime follows from the upper cutoff on the second.
Only the complement of this interval is charged for individual hits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A88N18
open Real Finset Sift Charge55
open C86N05 (strip W strip_mass mulPair)
open C86N10 (Good big partners region largeSurvivors switch_bound prime_eq dominates)
open A86N09 (weight z cutPrimes)
open Product85 (payment)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open V04 (size)
open A85N11 (adjusted)
open private Article169.C86N05.image_le from C86N05
variable {N p r s q m : ℕ} {a b c l u d v : ℝ}

private def cells (N : ℕ) (l u a b : ℝ) :=
  (strip N l u).sigma fun r => (strip N (a-size N r) (b-size N r)).filter
    fun s => size N r ≤ size N s ∧ r*s ≤ N

private def items (N : ℕ) (l u a b : ℝ) := (cells N l u a b).image mulPair

private theorem data {x : Σ _ : ℕ, ℕ} (hx : x ∈ cells N l u a b) :
    x.1.Prime ∧ x.2.Prime ∧ l ≤ size N x.1 ∧ l ≤ size N x.2 ∧
    a ≤ size N x.1 + size N x.2 ∧ size N x.1 + size N x.2 ≤ b ∧ x.1*x.2 ≤ N := by
  obtain ⟨hr,hs⟩ := mem_sigma.mp hx
  obtain ⟨hr,hrl,_⟩ := mem_filter.mp hr
  obtain ⟨hs,hlt,hN⟩ := mem_filter.mp hs
  obtain ⟨hs,hsl,hsh⟩ := mem_filter.mp hs
  exact ⟨(mem_filter.mp hr).2,(mem_filter.mp hs).2,hrl,hrl.trans hlt,
    by linarith only [hsl],by linarith only [hsh],hN⟩

private theorem eligible (hn : threshold ≤ N) (hl : 0.16935 ≤ l) :
    Good N (items N l u a b) := by
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨pr,ps,hr,hs,_,_,hu⟩ := data hx
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  obtain ⟨hw,hc⟩ := C86N10.eligible hn pr ((le_div_iff₀ hL).mp
    (show 0.166633 ≤ size N x.1 by linarith only [hr,hl]))
  have hd := (C86N10.eligible hn ps ((le_div_iff₀ hL).mp
    (show 0.166633 ≤ size N x.2 by linarith only [hs,hl]))).2
  exact ⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),hu,
    fun q hq => (hc q hq).mul_left (hd q hq)⟩

private def area (l u a b : ℝ) := (u-l+1/10^14)*(b-a+1/10^14)

private theorem mass (hn : threshold ≤ N) (hl : 0.16935 ≤ l) (hu : l ≤ u)
    (ha : u+0.1 ≤ a) (hab : a ≤ b) :
    l*(a-l) * (∑ m ∈ items N l u a b, (m:ℝ)⁻¹) ≤ area l u a b := by
  refine le_trans (mul_le_mul_of_nonneg_left (Article169.C86N05.image_le (cells N l u a b) mulPair)
    (mul_nonneg (by linarith) (by linarith))) ?_
  rw [mul_sum]
  refine le_trans (b := ∑ x ∈ cells N l u a b, W N x.1 * W N x.2) (sum_le_sum ?_) ?_
  · intro x hx
    obtain ⟨_,_,hr,hs,h,_,_⟩ := data hx
    have hh : l*(a-l) ≤ size N x.1 * size N x.2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs),
        mul_le_mul_of_nonneg_left h (show 0 ≤ l by linarith)]
    rw [mulPair,Nat.cast_mul,W,W,div_mul_div_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hh (by positivity)
  rw [cells,sum_sigma,area]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (strip_mass hn (by linarith : 0.10 ≤ l) hu)
    (by linarith : 0 ≤ b-a+1/10^14))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  simp only [← mul_sum]
  have hr' := (mem_filter.mp hr).2
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ W N r from
    div_nonneg (by linarith only [hl,hr'.1]) (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
    show 0 ≤ W N p from div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
      (Nat.cast_nonneg _))) ?_
  refine (strip_mass hn (by linarith only [hr'.2,ha] : 0.10 ≤ a-size N r)
    (by linarith : a-size N r ≤ b-size N r)).trans_eq ?_
  ring

private theorem outerCount (hn : threshold ≤ N) (hl : 0.16935 ≤ l) (hb : b ≤ 0.65)
    (hm : m ∈ items N l u a b) :
    ((partners N m).card:ℝ) ≤ (1.00002/(1-b)) * ((N:ℝ)/log N) * (m:ℝ)⁻¹ := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hm0 := (Nat.zero_le _).trans_lt (eligible hn hl _ hm).1
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm0
  have he : log m ≤ b * log N := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨pr,ps,_,_,_,h,_⟩ := data hx
    rw [mulPair,Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne']
    unfold size at h
    rw [← add_div] at h
    exact (div_le_iff₀ hL).mp h
  have ht : (1-b) * log N ≤ log ((N:ℝ)/m) := by
    rw [log_div hN.ne' hm'.ne']; linarith only [he]
  have hy : 10^38 ≤ log ((N:ℝ)/m) := by
    linarith only [K15.huge hn,ht,mul_le_mul_of_nonneg_right hb hL.le]
  have h2 : 2 ≤ (N:ℝ)/m := by
    linarith only [hy,log_le_sub_one_of_pos (div_pos hN hm')]
  have hp := A86N16.prime_count h2 hy (partners N m) (fun t ht => by
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    refine ⟨(mem_filter.mp (mem_filter.mp h).1).2,(le_div_iff₀ hm').mpr ?_⟩
    rw [mul_comm]; exact_mod_cast h')
  have hpos : 0 < 1-b := by linarith only [hb]
  rw [show (1.00002/(1-b)) * ((N:ℝ)/log N) * (m:ℝ)⁻¹ =
    ((1.00002/(1-b))*((N:ℝ)/m))/log N by ring,le_div_iff₀ hL,div_mul_eq_mul_div,le_div_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (partners N m).card),
    hp,div_pos hN hm']

private theorem count (hn : threshold ≤ N) (he : Even N)
    (hl : 0.16935 ≤ l) (hu : l ≤ u) (ha : u+0.1 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.615) :
    ((largeSurvivors N (items N l u a b)).card:ℝ) ≤
      8.002 * (area l u a b / ((1-b)*l*(a-l))) * H N + H N / 10^241 := by
  let S := items N l u a b
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hS : Good N S := eligible hn hl
  have eq : ((region N S).card:ℝ) = ∑ r ∈ S, ((partners N r).card:ℝ) := by
    rw [C86N10.region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have h := sum_le_sum (s:=S) fun _ hm => outerCount hn hl (show b ≤ 0.65 by linarith) hm
  rw [← mul_sum,← eq] at h
  have e : ((largeSurvivors N S).card:ℝ) =
      ∑ t ∈ largeSurvivors N S, payment N (weight N) t := by
    unfold C86N10.largeSurvivors
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun t ht =>
      prime_eq hn (mem_filter.mp ht).1 (mem_filter.mp ht).2)]
    simp
  change ((largeSurvivors N S).card:ℝ) ≤ _
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg
    (show largeSurvivors N S ⊆ region N S from fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1)
    (fun t ht _ => le_trans (by unfold siftInd; split <;> norm_num) (dominates hn ht))).trans
    ((switch_bound hn he hS).trans (add_le_add ?_ le_rfl))
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 8.001618 * CN N / log N by positivity)).trans ?_
  have hp : 0 < 1-b := by linarith
  have hm := mass hn hl hu ha hab
  have ha' : 0 < a-l := by linarith
  have hl' : 0 < l := by linarith
  have hh : 8.001618 * (1.00002 / (1-b)) * (∑ m ∈ S, (m:ℝ)⁻¹) ≤
      8.002 * (area l u a b / ((1-b)*l*(a-l))) := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
    change l*(a-l) * (∑ m ∈ S, (m:ℝ)⁻¹) ≤ _ at hm
    have hz : 0 ≤ ∑ m ∈ S, (m:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
    linarith only [mul_le_mul_of_nonneg_right hm hp.le,
      mul_nonneg hp.le (mul_nonneg (mul_nonneg hl'.le ha'.le) hz)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh (P13.hpos (above hn)).le)
  unfold H; ring

open Panel87 (remaining)
open Cut87 (bill)

theorem thin (hn : threshold ≤ N) (hp : p ∈ remaining N) : p ∈ B86N11.thin N := by
  obtain ⟨hl,hu,h⟩ := Panel87.shape hn hp
  refine mem_filter.mpr ⟨hl,?_⟩
  rcases h with h|h <;> omega

def window (N : ℕ) (c b : ℝ) := (remaining N).filter fun p =>
  Base60.b N p = 0 ∧ ∃ r s q : ℕ, r ∈ (N-p).primeFactors ∧ s ∈ (N-p).primeFactors ∧
    r ≠ s ∧ q.Prime ∧ r*s*q = N-p ∧ 0.16935 ≤ size N r ∧ size N r < 0.2945 ∧
    size N r ≤ size N s ∧ size N s ≤ c ∧ 0.44999 < size N r + size N s ∧
    size N r + size N s ≤ b ∧ 0.33333329 < size N q

private theorem mono (N : ℕ) (c : ℝ) (hab : a ≤ b) : window N c a ⊆ window N c b := by
  intro p hp
  obtain ⟨hp,hb,r,s,q,hr,hs,hn,hq,heq,hl,hu,hrs,hc,ht,hw,hz⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,hb,r,s,q,hr,hs,hn,hq,heq,hl,hu,hrs,hc,ht,hw.trans hab,hz⟩

private theorem empty (N : ℕ) (c : ℝ) : bill N (window N c 0.44999) = 0 := by
  have e : window N c 0.44999 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht,hw,_⟩ := mem_filter.mp hp
    exact ht.not_ge hw
  rw [Cut87.bill,e,sum_empty]

private theorem cover (hn : threshold ≤ N)
    (low : l ≤ 0.16935 ∨ l ≤ a-c) (high : 0.2945 ≤ u ∨ b/2 ≤ u) :
    window N c b \ window N c a ⊆ range (z N+1) ∪
      (largeSurvivors N (items N l u a b)).image (fun t => N-t.1*t.2) := by
  intro p hp
  obtain ⟨hw,ho⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hb,r,s,q,hr,hs,hnr,pq,heq,hl,hu,hrs,hc,ht,hw,hz⟩ := mem_filter.mp hw
  have hgt : a < size N r + size N s := lt_of_not_ge fun h =>
    ho (mem_filter.mpr ⟨hp,hb,r,s,q,hr,hs,hnr,pq,heq,hl,hu,hrs,hc,ht,h,hz⟩)
  by_cases h : p ≤ z N
  · exact mem_union_left _ (mem_range.mpr (by omega))
  have pr := Nat.prime_of_mem_primeFactors hr
  have ps := Nat.prime_of_mem_primeFactors hs
  obtain ⟨hp',pp⟩ := mem_filter.mp (Cover78.geometry hn (C86N18.eligible hn (thin hn hp))).1
  have hpN := mem_range.mp hp'
  have hlt : r*s*q < N := heq.trans_lt (Nat.sub_lt (pp.pos.trans hpN) pp.pos)
  have hm : r*s ≤ N := ((Nat.le_mul_of_pos_right _ pq.pos).trans hlt.le)
  have hq : q ∈ big N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pr.pos ps.pos)).trans_lt hlt),pq⟩,
    (lt_div_iff₀ (show 0 < log N by linarith only [Grid80.tall hn])).mp hz⟩
  have hm' : r*s ∈ items N l u a b := by
    refine mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_mul_of_pos_right _ ps.pos).trans_lt
        ((Nat.le_mul_of_pos_right _ pq.pos).trans_lt hlt)),pr⟩,?_,?_⟩,?_⟩,rfl⟩
    · rcases low with h|h <;> linarith
    · rcases high with h|h <;> linarith
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_mul_of_pos_left _ pr.pos).trans_lt
        ((Nat.le_mul_of_pos_right _ pq.pos).trans_lt hlt)),ps⟩,
      by dsimp; linarith only [hgt],by dsimp; linarith only [hw]⟩,hrs,hm⟩
  have eq : N-r*s*q = p := by omega
  refine mem_union_right _ (mem_image.mpr ⟨(r*s,q),?_,eq⟩)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hm',hq⟩,
    hlt.le⟩,show (N-r*s*q).Prime by rwa [eq]⟩,show z N < N-r*s*q by omega⟩

private theorem price (hn : threshold ≤ N) (hp : p ∈ window N c b)
    (hv : 0.178 ≤ v ∨ b-0.411 ≤ v) : adjusted N p ≤ v := by
  obtain ⟨hp,hb,r,s,q,hr,hs,hne,_,_,_,_,_,_,_,hw,_⟩ := mem_filter.mp hp
  have hf := (C86N18.zero_band hn (thin hn hp) hb).2
  have hsub : ({r,s}:Finset ℕ) ⊆ (N-p).primeFactors := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  have hcost : (∑ q ∈ ({r,s}:Finset ℕ), Base57.pay N q) ≤ Base57.cost N p :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [sum_pair hne] at hcost
  unfold Base57.score at hf
  unfold Base57.pay Base57.y at hcost
  rcases hv with h|h
  · linarith only [hf,h,hcost,le_max_left (0:ℝ) (0.2945-size N r),
      le_max_left (0:ℝ) (0.2945-size N s)]
  linarith only [hf,h,hcost,hw,le_max_right (0:ℝ) (0.2945-size N r),
    le_max_right (0:ℝ) (0.2945-size N s)]

private theorem step (hn : threshold ≤ N) (he : Even N)
    (hl : 0.16935 ≤ l) (hu : l ≤ u) (ha : u+0.1 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.615)
    (low : l ≤ 0.16935 ∨ l ≤ a-c) (high : 0.2945 ≤ u ∨ b/2 ≤ u)
    (hv : 0.178 ≤ v ∨ b-0.411 ≤ v) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hd : 8.002 * area l u a b * v + 1/10^80 ≤ d * ((1-b)*l*(a-l))) :
    bill N (window N c b) - bill N (window N c a) ≤ d * H N := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (cover hn low high)).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_range _).le card_image_le)))
  push_cast at hh
  have hp := (P13.hpos (above hn)).le
  let D := (1-b)*l*(a-l)
  have hd0 : 0 < D := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hd1 : D ≤ 1 := by
    refine (mul_le_of_le_one_left (by linarith : 0 ≤ a-l) ?_).trans (by linarith)
    exact (mul_le_of_le_one_left (by linarith : 0 ≤ l) (by linarith)).trans (by linarith)
  have h1 : ((window N c b \ window N c a).card:ℝ) ≤
      (8.002 * (area l u a b / D) + 1/10^90) * H N := by
    unfold D
    linarith only [hh,Product86.cutoff_small hn,count hn he hl hu ha hab hb,hp]
  have h2 : (8.002 * (area l u a b / D) + 1/10^90) * v ≤ d := by
    rw [← mul_div_assoc,div_add' _ _ _ hd0.ne',div_mul_eq_mul_div,div_le_iff₀ hd0]
    change 8.002 * area l u a b * v + 1/10^80 ≤ d * D at hd
    linarith only [hd,(mul_le_of_le_one_left hv0 hd1).trans hv1]
  rw [Cut87.bill,Cut87.bill,← sum_sdiff_eq_sub (mono N c hab)]
  refine (sum_le_sum fun p hp => price hn (mem_sdiff.mp hp).1 hv).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h1 hv0).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h2 hp]

private theorem sweep (g : ℝ → ℝ) (A L : ℝ) (n : ℕ) (f : ℝ → ℝ)
    (hlen : (n:ℝ)/10^5 = L)
    (hstep : ∀ x : ℝ, 0 ≤ x → x ≤ L →
      g (A+x+1/10^5) - g (A+x) ≤
      (f (x+1/10^5) - f x)*H N) :
    g (A+L) - g A ≤ (f L - f 0)*H N := by
  have h : ∀ i : ℕ, i ≤ n → g (A+i/10^5) - g A ≤
      (f (i/10^5) - f 0)*H N := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' := ih (by omega)
      have hix : (i:ℝ) / 10^5 ≤ L := by
        rw [← hlen]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (show i ≤ n by omega)) (by norm_num)
      have hs := hstep (i/10^5) (by positivity) hix
      rw [Nat.cast_succ,add_div,← add_assoc]
      linarith only [hs,hi']
  rw [← hlen]
  exact h n le_rfl

/-! The following polynomial certificates are checked coefficient-wise
in a nonnegative basis x^j (L-x)^(5-j). Each step covers 10^(-5). -/

private theorem part0_0 (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.2945 0.46385) - bill N (window N 0.2945 0.44999) ≤ 0.011410603 * H N := by
  let F := fun x : ℝ => 0.6642936884*x +10.922635686*x^2 +39.682361106*x^3 -10.7262264784*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.01386 →
      bill N (window N 0.2945 (0.44999+x+1/10^5)) - bill N (window N 0.2945 (0.44999+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine step (l:=0.16935) (u:=(0.44999+x+1/10^5)/2) (v:=0.44999+x+1/10^5-0.411) hn he
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inl le_rfl) (Or.inr le_rfl) (Or.inr le_rfl)
      (by linarith) (by linarith) ?_
    unfold area F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (window N 0.2945 b)) 0.44999 0.01386 1386 F (by norm_num) hs
  rw [show (0.44999:ℝ)+0.01386 = 0.46385 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

private theorem part0_1 (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.2945 0.52) - bill N (window N 0.2945 0.46385) ≤ 0.058011678 * H N := by
  let F := fun x : ℝ => 0.9910803312*x +3.3560980924*x^2 -51.6843003328*x^3 +93.6650631517*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.05615 →
      bill N (window N 0.2945 (0.46385+x+1/10^5)) - bill N (window N 0.2945 (0.46385+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine step (l:=0.46385+x-0.2945) (u:=(0.46385+x+1/10^5)/2) (v:=0.46385+x+1/10^5-0.411) hn he
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr le_rfl) (Or.inr le_rfl) (Or.inr le_rfl)
      (by linarith) (by linarith) ?_
    unfold area F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (window N 0.2945 b)) 0.46385 0.05615 5615 F (by norm_num) hs
  rw [show (0.46385:ℝ)+0.05615 = 0.52 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

private theorem part0_2 (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.2945 0.56) - bill N (window N 0.2945 0.52) ≤ 0.029938084 * H N := by
  let F := fun x : ℝ => 0.9443923599*x -3.6272425866*x^2 -32.5704773021*x^3 +19.721711112*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.04 →
      bill N (window N 0.2945 (0.52+x+1/10^5)) - bill N (window N 0.2945 (0.52+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine step (l:=0.52+x-0.2945) (u:=(0.52+x+1/10^5)/2) (v:=0.52+x+1/10^5-0.411) hn he
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr le_rfl) (Or.inr le_rfl) (Or.inr le_rfl)
      (by linarith) (by linarith) ?_
    unfold area F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (window N 0.2945 b)) 0.52 0.04 4000 F (by norm_num) hs
  rw [show (0.52:ℝ)+0.04 = 0.56 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

private theorem part0_3 (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.2945 0.589) - bill N (window N 0.2945 0.56) ≤ 0.007664726 * H N := by
  let F := fun x : ℝ => 0.5028312296*x -7.3549375549*x^2 -29.7576485117*x^3 -8.6501700085*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.029 →
      bill N (window N 0.2945 (0.56+x+1/10^5)) - bill N (window N 0.2945 (0.56+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine step (l:=0.56+x-0.2945) (u:=(0.56+x+1/10^5)/2) (v:=0.56+x+1/10^5-0.411) hn he
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr le_rfl) (Or.inr le_rfl) (Or.inr le_rfl)
      (by linarith) (by linarith) ?_
    unfold area F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (window N 0.2945 b)) 0.56 0.029 2900 F (by norm_num) hs
  rw [show (0.56:ℝ)+0.029 = 0.589 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

theorem double_peak (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.2945 0.589) ≤ 0.107025091 * H N := by
  linarith only [empty N 0.2945,part0_0 hn he,part0_1 hn he,part0_2 hn he,part0_3 hn he]

private theorem part1_0 (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.32 0.48935) - bill N (window N 0.32 0.44999) ≤ 0.045469768 * H N := by
  let F := fun x : ℝ => 0.6643524639*x +10.9275927253*x^2 +39.2576785977*x^3 -0.8698819857*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.03936 →
      bill N (window N 0.32 (0.44999+x+1/10^5)) - bill N (window N 0.32 (0.44999+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine step (l:=0.16935) (u:=(0.44999+x+1/10^5)/2) (v:=0.44999+x+1/10^5-0.411) hn he
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inl le_rfl) (Or.inr le_rfl) (Or.inr le_rfl)
      (by linarith) (by linarith) ?_
    unfold area F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (window N 0.32 b)) 0.44999 0.03936 3936 F (by norm_num) hs
  rw [show (0.44999:ℝ)+0.03936 = 0.48935 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

private theorem part1_1 (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.32 0.52) - bill N (window N 0.32 0.48935) ≤ 0.052839024 * H N := by
  let F := fun x : ℝ => 1.7070024756*x +1.8499517355*x^2 -45.3758599096*x^3 +99.7515134052*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.03065 →
      bill N (window N 0.32 (0.48935+x+1/10^5)) - bill N (window N 0.32 (0.48935+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine step (l:=0.48935+x-0.32) (u:=(0.48935+x+1/10^5)/2) (v:=0.48935+x+1/10^5-0.411) hn he
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr le_rfl) (Or.inr le_rfl) (Or.inr le_rfl)
      (by linarith) (by linarith) ?_
    unfold area F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (window N 0.32 b)) 0.48935 0.03065 3065 F (by norm_num) hs
  rw [show (0.48935:ℝ)+0.03065 = 0.52 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

private theorem part1_2 (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.32 0.56) - bill N (window N 0.32 0.52) ≤ 0.063287366 * H N := by
  let F := fun x : ℝ => 1.70405077*x -1.7774517039*x^2 -33.1643958188*x^3 +35.8510725848*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.04 →
      bill N (window N 0.32 (0.52+x+1/10^5)) - bill N (window N 0.32 (0.52+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine step (l:=0.52+x-0.32) (u:=(0.52+x+1/10^5)/2) (v:=0.52+x+1/10^5-0.411) hn he
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr le_rfl) (Or.inr le_rfl) (Or.inr le_rfl)
      (by linarith) (by linarith) ?_
    unfold area F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (window N 0.32 b)) 0.52 0.04 4000 F (by norm_num) hs
  rw [show (0.52:ℝ)+0.04 = 0.56 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

private theorem part1_3 (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.32 0.589) - bill N (window N 0.32 0.56) ≤ 0.035700209 * H N := by
  let F := fun x : ℝ => 1.4117200776*x -5.4234266684*x^2 -27.8879826669*x^3 +2.2456179391*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.029 →
      bill N (window N 0.32 (0.56+x+1/10^5)) - bill N (window N 0.32 (0.56+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine step (l:=0.56+x-0.32) (u:=(0.56+x+1/10^5)/2) (v:=0.56+x+1/10^5-0.411) hn he
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr le_rfl) (Or.inr le_rfl) (Or.inr le_rfl)
      (by linarith) (by linarith) ?_
    unfold area F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (window N 0.32 b)) 0.56 0.029 2900 F (by norm_num) hs
  rw [show (0.56:ℝ)+0.029 = 0.589 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

private theorem part1_4 (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.32 0.6145) - bill N (window N 0.32 0.589) ≤ 0.012967147 * H N := by
  let F := fun x : ℝ => 1.0268778515*x -20.7884615852*x^2 +20.6548572142*x^3 -101.7615170724*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.0255 →
      bill N (window N 0.32 (0.589+x+1/10^5)) - bill N (window N 0.32 (0.589+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine step (l:=0.589+x-0.32) (u:=0.2945) (v:=0.178) hn he
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (Or.inr le_rfl) (Or.inl le_rfl) (Or.inl le_rfl)
      (by linarith) (by linarith) ?_
    unfold area F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (window N 0.32 b)) 0.589 0.0255 2550 F (by norm_num) hs
  rw [show (0.589:ℝ)+0.0255 = 0.6145 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

theorem double_tip (hn : threshold ≤ N) (he : Even N) :
    bill N (window N 0.32 0.6145) ≤ 0.210263514 * H N := by
  linarith only [empty N 0.32,part1_0 hn he,part1_1 hn he,part1_2 hn he,part1_3 hn he,part1_4 hn he]
#print axioms double_peak
#print axioms double_tip

/-- The unpaid zero-side triples have exactly one prime factor below the cutoff.
In particular the double payment does not include any of the core already removed. -/
def outside (N : ℕ) (c : ℝ) := remaining N \ window N c (0.2945+c)

theorem support (hn : threshold ≤ N)
    (hp : p ∈ outside N c) :
    p ∈ B86N11.thin N ∧ A81N07.u N p = 0 ∧
    ((Base60.b N p = 0 ∧
       ∃ r s q : ℕ, r ∈ (N-p).primeFactors ∧ s ∈ (N-p).primeFactors ∧
       q ∈ (N-p).primeFactors ∧ r*s*q = N-p ∧ 0.16935 ≤ size N r ∧
       size N r < 0.2945 ∧ c < size N s ∧ size N s ≤ size N q ∧ size N q < 0.55 ∧
       0.33333329 < size N q ∧ size N r + size N s + size N q < 1 ∧
       adjusted N p ≤ size N r - 0.1165) ∨
    (Base60.b N p = 1 ∧ ((N-p).primeFactorsList.length = 3 ∨
       (N-p).primeFactorsList.length = 4 ∧ adjusted N p < 0.17615))) := by
  obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
  obtain ⟨_,hu,h⟩ := Panel87.shape hn hp
  have ht := thin hn hp
  refine ⟨ht,hu,?_⟩
  rcases h with ⟨hb,hlen,hm,⟨v,hv,hv'⟩,hz⟩ |h
  · have hcore : p ∈ C86N10.core N 0.16935 := by
      refine mem_filter.mpr ⟨ht,hb,fun t h => hm.trans ?_⟩
      obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp h
      exact div_le_div_of_nonneg_right (log_le_log
        (Nat.cast_pos.mpr (Nat.minFac_pos _))
        (Nat.cast_le.mpr (Nat.minFac_le_of_dvd pr.one_lt hd))) (log_natCast_nonneg N)
    obtain ⟨r,s,q,pr,ps,pq,hr,hrs,hsq,hl,hsum,heq,hmin,hrr,hss,hne⟩ :=
      C86N10.triple hn hcore
    have hqq : q ∈ (N-p).primeFactors := by
      rw [← heq]
      exact Nat.mem_primeFactors.mpr ⟨pq,dvd_mul_left _ _,
        (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pq.pos).ne'⟩
    have hr' := (hmin v hv).trans_lt hv'
    have hq := hz q hqq
    have hs : c < size N s := lt_of_not_ge fun h =>
      hout (mem_filter.mpr ⟨hp,hb,r,s,q,hrr,hss,hne,pq,heq,hr,hr',hrs,h,
        by linarith only [hl,hq],by linarith only [hr',h],by linarith only [hrs,hsq,hl]⟩)
    refine .inl ⟨hb,r,s,q,hrr,hss,hqq,heq,hr,hr',hs,hsq,hq,by linarith only [hrs,hsq,hl],hsum,?_⟩
    have hf := (C86N18.zero_band hn ht hb).2
    have hcost : Base57.pay N r ≤ Base57.cost N p :=
      single_le_sum (f:=Base57.pay N) (fun i _ => BG01.pay_nonneg N i) hrr
    unfold Base57.score at hf
    unfold Base57.pay Base57.y at hcost
    linarith only [hf,hcost,le_max_right (0:ℝ) (0.2945-size N r)]
  exact .inr h

open B76N01 (paid)
def pending (N : ℕ) (c a k : ℝ) :=
  (outside N c).filter fun p => paid N p a k < adjusted N p

def residual (N : ℕ) (c a k : ℝ) :=
  ∑ p ∈ pending N c a k, (adjusted N p - paid N p a k)

def unused (N : ℕ) (c a k : ℝ) :=
  (∑ p ∈ A78N01.broad N \ outside N c, paid N p a k) +
  ∑ p ∈ outside N c, max 0 (paid N p a k - adjusted N p)

theorem unused_nn (N : ℕ) (c a k : ℝ) : 0 ≤ unused N c a k :=
  add_nonneg (sum_nonneg fun _ _ => C86N18.paid_nn _ _ _ _)
    (sum_nonneg fun _ _ => le_max_left _ _)

theorem account (hn : threshold ≤ N) (c a k : ℝ) :
    bill N (remaining N) + unused N c a k =
      bill N (window N c (0.2945+c)) + residual N c a k + C86N18.charge N a k := by
  have hs : outside N c ⊆ A78N01.broad N := fun p hp =>
    C86N18.broad hn (thin hn (mem_sdiff.mp hp).1)
  have ht : bill N (outside N c) + unused N c a k =
      residual N c a k + C86N18.charge N a k := by
    rw [Cut87.bill,unused,C86N18.charge,← sum_sdiff hs,residual,pending,sum_filter]
    rw [← add_assoc,add_right_comm,add_comm (∑ _ ∈ _ \ _, _),← add_assoc]
    refine congrArg (· + _) ?_
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split
    · rename_i h; rw [max_eq_left (sub_nonpos.mpr h.le)]; ring
    rename_i h
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_gt h))]; ring
  have hu : bill N (outside N c) + bill N (window N c (0.2945+c)) =
      bill N (remaining N) := sum_sdiff (filter_subset _ _)
  linarith only [hu,ht]

theorem outside_tip (hn : threshold ≤ N) (he : Even N) :
    Close87.net N ≤ 0.210263514 * H N + bill N (outside N 0.32) - Panel87.credit N := by
  have h : bill N (outside N 0.32) + bill N (window N 0.32 0.6145) =
      bill N (remaining N) := by
    unfold outside
    rw [show (0.2945:ℝ)+0.32=0.6145 by norm_num]
    exact sum_sdiff (filter_subset _ _)
  unfold Close87.net
  linarith only [h,double_tip hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + unused N 0.2945 0.32 4.55 ≤ 0.219671093 * H N +
      residual N 0.2945 0.32 4.55 - Panel87.credit N := by
  have h := account hn 0.2945 0.32 4.55
  rw [show (0.2945:ℝ)+0.2945=0.589 by norm_num] at h
  unfold Close87.net
  linarith only [h,double_peak hn he,C86N18.tip hn he]

theorem paid_margin (hn : threshold ≤ N) (he : Even N) :
    0.001148666868324178 * H N + Panel87.credit N + unused N 0.2945 0.32 4.55 <
      residual N 0.2945 0.32 4.55 + 0.178 * Close86.gap N := by
  linarith only [joint hn he,Close87.budget hn he]

#print axioms support
#print axioms outside_tip
#print axioms joint
#print axioms paid_margin

/-! Complementary slice. Here both larger factors exceed 0.32.
Keep the denominator of the outer prime count coupled with the harmonic
weight of the middle prime: s (1-r-s) ≥ 0.32 (1-b-0.32). -/
private def wideBox (N : ℕ) (a b : ℝ) :=
  (strip N a b).sigma fun r => (strip N 0.32 ((1-a)/2)).filter
    fun s => size N r + 2 * size N s ≤ 1 ∧ r*s ≤ N

private def wideSet (N : ℕ) (a b : ℝ) := (wideBox N a b).image mulPair

private theorem pairMem (_ha : 0.16935 ≤ a) (hb : b ≤ 0.295)
    {x : Σ _ : ℕ, ℕ} (hx : x ∈ wideBox N a b) :
    mulPair x ∈ items N a b (size N x.1 + size N x.2) (size N x.1 + size N x.2) := by
  obtain ⟨hr,hs⟩ := mem_sigma.mp hx
  obtain ⟨hs,_,hN⟩ := mem_filter.mp hs
  obtain ⟨ps,hl,_⟩ := mem_filter.mp hs
  have hu := (mem_filter.mp hr).2.2
  exact mem_image.mpr ⟨x,mem_sigma.mpr ⟨hr,mem_filter.mpr ⟨mem_filter.mpr
    ⟨ps,by linarith,by linarith⟩,by linarith, hN⟩⟩,rfl⟩

private theorem wideGood (hn : threshold ≤ N) (ha : 0.16935 ≤ a) (hb : b ≤ 0.295) :
    Good N (wideSet N a b) := by
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  exact eligible hn ha _ (pairMem ha hb hx)

private def vol (a b : ℝ) := (b-a+1/10^14)*((1-a)/2-0.32+1/10^14)
private def den (a b : ℝ) := a*0.32*(1-b-0.32)

private theorem imageBound (S : Finset (Σ _ : ℕ, ℕ)) (F : ℕ → ℝ) (hf : ∀ m, 0 ≤ F m) :
    ∑ m ∈ S.image mulPair, F m ≤ ∑ x ∈ S, F (mulPair x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [image_insert,sum_insert hx]
    by_cases h : mulPair x ∈ S.image mulPair
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (hf _))
    rw [sum_insert h]
    exact add_le_add le_rfl ih

private theorem rowsize (hn : threshold ≤ N) (ha : 0.16935 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.295) :
    ((region N (wideSet N a b)).card:ℝ) ≤
      (1.00002 * ((N:ℝ)/log N) / den a b) * vol a b := by
  let F := fun m => ((partners N m).card:ℝ)
  have eq : ((region N (wideSet N a b)).card:ℝ) = ∑ r ∈ wideSet N a b, F r := by
    rw [C86N10.region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have hh : 0 ≤ (N:ℝ)/log N := div_nonneg (by positivity) (log_natCast_nonneg _)
  have hd : 0 < den a b := mul_pos (mul_pos (by linarith) (by norm_num)) (by linarith)
  rw [eq,wideSet]
  have him : ∑ m ∈ (wideBox N a b).image mulPair, F m ≤ ∑ x ∈ wideBox N a b, F (mulPair x) :=
    imageBound _ F (fun _ => Nat.cast_nonneg _)
  refine him.trans ?_
  refine le_trans (b := (1.00002 * ((N:ℝ)/log N) / den a b) *
    ∑ x ∈ wideBox N a b, W N x.1 * W N x.2) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hi := pairMem ha hb hx
    obtain ⟨hr,hs⟩ := mem_sigma.mp hx
    obtain ⟨hs,hord,_⟩ := mem_filter.mp hs
    obtain ⟨_,hl,hu⟩ := mem_filter.mp hr
    have hl' := (mem_filter.mp hs).2.1
    have hhi : size N x.1 + size N x.2 ≤ 0.65 := by linarith only [hord,hu,hb]
    have hpos : 0 < 1-(size N x.1+size N x.2) := by linarith
    have hD : den a b ≤ (size N x.1 * size N x.2)*(1-(size N x.1+size N x.2)) := by
      unfold den
      have hw : 0.32*(1-b-0.32) ≤ size N x.2*(1-(size N x.1+size N x.2)) := by
        linarith only [mul_nonneg (sub_nonneg.mpr hl')
          (show 0 ≤ 1-size N x.1-size N x.2-0.32 by linarith only [hord,hl']),hu]
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul hl hw (by have : 0 < 1-b-0.32 := by linarith
                                 positivity) (by linarith)
    refine (outerCount hn ha hhi hi).trans ?_
    rw [W,W,div_mul_div_comm,mulPair,Nat.cast_mul]
    have hcc := (div_le_div_iff₀ hpos hd).mpr (show (1:ℝ)*den a b ≤ size N x.1 * size N x.2 * (1-(size N x.1+size N x.2)) by linarith only [hD])
    have h1 := mul_le_mul_of_nonneg_left hcc (mul_nonneg
      (show (0:ℝ) ≤ 1.00002 by norm_num) hh)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((x.1:ℝ)*x.2)⁻¹)
    simp only [div_eq_mul_inv,mul_inv_rev] at h2 ⊢
    linarith only [h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [wideBox,sum_sigma,vol]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (strip_mass hn (by linarith : 0.10 ≤ a) hab)
    (by linarith : 0 ≤ (1-a)/2-0.32+1/10^14))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  simp only [← mul_sum]
  have hr' := (mem_filter.mp hr).2.1
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ W N r from
    div_nonneg (by linarith only [ha,hr']) (Nat.cast_nonneg _))
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
    show 0 ≤ W N p from div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
      (Nat.cast_nonneg _))).trans (strip_mass hn (by norm_num) (by linarith))

private theorem wideCount (hn : threshold ≤ N) (he : Even N)
    (ha : 0.16935 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.295) :
    ((largeSurvivors N (wideSet N a b)).card:ℝ) ≤
      8.002 * (vol a b / den a b) * H N + H N / 10^241 := by
  let S := wideSet N a b
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have e : ((largeSurvivors N S).card:ℝ) =
      ∑ t ∈ largeSurvivors N S, payment N (weight N) t := by
    unfold C86N10.largeSurvivors
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun t ht =>
      prime_eq hn (mem_filter.mp ht).1 (mem_filter.mp ht).2)]
    simp
  change ((largeSurvivors N S).card:ℝ) ≤ _
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg
    (show largeSurvivors N S ⊆ region N S from fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1)
    (fun t ht _ => le_trans (by unfold siftInd; split <;> norm_num) (dominates hn ht))).trans
    ((switch_bound hn he (wideGood hn ha hb)).trans (add_le_add ?_ le_rfl))
  refine (mul_le_mul_of_nonneg_left (rowsize hn ha hab hb)
    (show 0 ≤ 8.001618 * CN N / log N by positivity)).trans ?_
  have hd : 0 < den a b := mul_pos (mul_pos (by linarith) (by norm_num)) (by linarith)
  have hv : 0 ≤ vol a b := mul_nonneg (by linarith) (by linarith)
  refine le_trans (b:= (8.001618 * 1.00002) * (vol a b / den a b) * H N)
    (le_of_eq (by unfold H; ring)) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (by positivity)) (P13.hpos (above hn)).le

def fan (N : ℕ) (b : ℝ) := (outside N 0.32).filter fun p =>
  Base60.b N p = 0 ∧ ∃ r s q : ℕ, r.Prime ∧ s.Prime ∧ q.Prime ∧
    r*s*q = N-p ∧ 0.16935 ≤ size N r ∧ size N r < b ∧
    0.32 < size N s ∧ size N s ≤ size N q ∧ 0.33333329 < size N q ∧
    size N r + size N s + size N q < 1 ∧ adjusted N p ≤ size N r - 0.1165

private theorem fan_mono (N : ℕ) (hab : a ≤ b) : fan N a ⊆ fan N b := by
  intro p hp
  obtain ⟨hp,hb,r,s,q,pr,ps,pq,heq,hl,hr,hs,hsq,hq,hu,hv⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,hb,r,s,q,pr,ps,pq,heq,hl,hr.trans_le hab,hs,hsq,hq,hu,hv⟩

private theorem fan_cover (hn : threshold ≤ N) :
    fan N b \ fan N a ⊆ range (z N+1) ∪
      (largeSurvivors N (wideSet N a b)).image (fun t => N-t.1*t.2) := by
  intro p hp
  obtain ⟨hw,ho⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hb,r,s,q,pr,ps,pq,heq,hl,hr,hs,hsq,hz,hu,hv⟩ := mem_filter.mp hw
  have hgt : a ≤ size N r := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨hp,hb,r,s,q,pr,ps,pq,heq,hl,h,hs,hsq,hz,hu,hv⟩)
  by_cases h : p ≤ z N
  · exact mem_union_left _ (mem_range.mpr (by omega))
  have ht := thin hn (mem_sdiff.mp hp).1
  obtain ⟨hp',pp⟩ := mem_filter.mp (Cover78.geometry hn (C86N18.eligible hn ht)).1
  have hpN := mem_range.mp hp'
  have hlt : r*s*q < N := heq.trans_lt (Nat.sub_lt (pp.pos.trans hpN) pp.pos)
  have hm : r*s < N := (Nat.le_mul_of_pos_right _ pq.pos).trans_lt hlt
  have hq : q ∈ big N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pr.pos ps.pos)).trans_lt hlt),pq⟩,
    (lt_div_iff₀ (show 0 < log N by linarith only [Grid80.tall hn])).mp hz⟩
  have hm' : r*s ∈ wideSet N a b := by
    refine mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_mul_of_pos_right _ ps.pos).trans_lt hm),pr⟩,hgt,hr.le⟩,?_⟩,rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_mul_of_pos_left _ pr.pos).trans_lt hm),ps⟩,
      hs.le,by dsimp; linarith only [hgt,hu,hsq]⟩,by dsimp; linarith only [hu,hsq],hm.le⟩
  have eq : N-r*s*q = p := by omega
  refine mem_union_right _ (mem_image.mpr ⟨(r*s,q),?_,eq⟩)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hm',hq⟩,
    hlt.le⟩,show (N-r*s*q).Prime by rwa [eq]⟩,show z N < N-r*s*q by omega⟩

private theorem fan_step (hn : threshold ≤ N) (he : Even N)
    (ha : 0.16935 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.295)
    (hd : 8.002 * vol a b * (b-0.1165) + 1/10^80 ≤ d * den a b) :
    bill N (fan N b) - bill N (fan N a) ≤ d * H N := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (fan_cover (a:=a) (b:=b) hn)).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_range _).le card_image_le)))
  push_cast at hh
  have hp := (P13.hpos (above hn)).le
  have hd0 : 0 < den a b := mul_pos (mul_pos (by linarith) (by norm_num)) (by linarith)
  have hd1 : den a b ≤ 1 := by
    unfold den
    refine (mul_le_of_le_one_left (by linarith : 0 ≤ 1-b-0.32) ?_).trans (by linarith)
    linarith
  have h1 : ((fan N b \ fan N a).card:ℝ) ≤
      (8.002 * (vol a b / den a b) + 1/10^90) * H N := by
    linarith only [hh,Product86.cutoff_small hn,wideCount hn he ha hab hb,hp]
  have h2 : (8.002 * (vol a b / den a b) + 1/10^90) * (b-0.1165) ≤ d := by
    rw [← mul_div_assoc,div_add' _ _ _ hd0.ne',div_mul_eq_mul_div,div_le_iff₀ hd0]
    linarith only [hd,mul_le_of_le_one_left (by linarith : 0 ≤ b-0.1165) hd1,hb]
  rw [Cut87.bill,Cut87.bill,← sum_sdiff_eq_sub (fan_mono N hab)]
  refine (sum_le_sum (g:=fun _ => b-0.1165) ?_).trans ?_
  · intro p hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hr,_,_,_,_,hv⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    linarith only [hr,hv]
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ b-0.1165)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h2 hp]

private theorem fan_empty (N : ℕ) : bill N (fan N 0.16935) = 0 := by
  have h : fan N 0.16935 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,hl,hr,_⟩ := mem_filter.mp hp
    exact hr.not_ge hl
  rw [Cut87.bill,h,sum_empty]

private theorem part2_0 (hn : threshold ≤ N) (he : Even N) :
    bill N (fan N 0.2) - bill N (fan N 0.16935) ≤ 0.049725693 * H N := by
  let F := fun x : ℝ => 1.4571614986*x +7.0737514397*x^2 -59.6240553713*x^3 +153.2267043908*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.03065 →
      bill N (fan N (0.16935+x+1/10^5)) - bill N (fan N (0.16935+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine fan_step hn he (by linarith) (by linarith) (by linarith) ?_
    unfold vol den F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (fan N b)) 0.16935 0.03065 3065 F (by norm_num) hs
  rw [show (0.16935:ℝ)+0.03065 = 0.2 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

private theorem part2_1 (hn : threshold ≤ N) (he : Even N) :
    bill N (fan N 0.23) - bill N (fan N 0.2) ≤ 0.05334513 * H N := by
  let F := fun x : ℝ => 1.7403079174*x +2.4380553689*x^2 -41.3871584905*x^3 +72.9577241688*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.03 →
      bill N (fan N (0.2+x+1/10^5)) - bill N (fan N (0.2+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine fan_step hn he (by linarith) (by linarith) (by linarith) ?_
    unfold vol den F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (fan N b)) 0.2 0.03 3000 F (by norm_num) hs
  rw [show (0.2:ℝ)+0.03 = 0.23 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

private theorem part2_2 (hn : threshold ≤ N) (he : Even N) :
    bill N (fan N 0.26) - bill N (fan N 0.23) ≤ 0.051807951 * H N := by
  let F := fun x : ℝ => 1.7826965511*x -0.9014415444*x^2 -32.8292779731*x^3 +30.5456692283*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.03 →
      bill N (fan N (0.23+x+1/10^5)) - bill N (fan N (0.23+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine fan_step hn he (by linarith) (by linarith) (by linarith) ?_
    unfold vol den F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (fan N b)) 0.23 0.03 3000 F (by norm_num) hs
  rw [show (0.23:ℝ)+0.03 = 0.26 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

private theorem part2_3 (hn : threshold ≤ N) (he : Even N) :
    bill N (fan N 0.2945) - bill N (fan N 0.26) ≤ 0.051096444 * H N := by
  let F := fun x : ℝ => 1.6432796333*x -3.6979441361*x^2 -29.1479652661*x^3 +1.1967600966*x^4
  have hs : ∀ x : ℝ, 0 ≤ x → x ≤ 0.0345 →
      bill N (fan N (0.26+x+1/10^5)) - bill N (fan N (0.26+x)) ≤
      (F (x+1/10^5) - F x)*H N := by
    intro x hx h
    refine fan_step hn he (by linarith) (by linarith) (by linarith) ?_
    unfold vol den F
    have hy := sub_nonneg.mpr h
    linarith only [pow_nonneg hx 5, mul_nonneg (pow_nonneg hx 4) hy,
      mul_nonneg (pow_nonneg hx 3) (pow_nonneg hy 2),
      mul_nonneg (pow_nonneg hx 2) (pow_nonneg hy 3),
      mul_nonneg hx (pow_nonneg hy 4),pow_nonneg hy 5]
  have h := sweep (N:=N) (fun b => bill N (fan N b)) 0.26 0.0345 3450 F (by norm_num) hs
  rw [show (0.26:ℝ)+0.0345 = 0.2945 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [F]) (P13.hpos (above hn)).le)

theorem high_tip (hn : threshold ≤ N) (he : Even N) :
    bill N (fan N 0.2945) ≤ 0.205975218 * H N := by
  linarith only [fan_empty N,part2_0 hn he,part2_1 hn he,part2_2 hn he,part2_3 hn he]

def zero (N : ℕ) := (remaining N).filter fun p => Base60.b N p = 0
def single (N : ℕ) := (remaining N).filter fun p => Base60.b N p = 1

theorem complementary (hn : threshold ≤ N) :
    zero N \ window N 0.32 0.6145 = fan N 0.2945 := by
  ext p
  have hw : outside N 0.32 = remaining N \ window N 0.32 0.6145 := by
    rw [outside,show (0.2945:ℝ)+0.32=0.6145 by norm_num]
  constructor
  · intro hp
    obtain ⟨hz,ho⟩ := mem_sdiff.mp hp
    obtain ⟨hr,hb⟩ := mem_filter.mp hz
    have hp : p ∈ outside N 0.32 := by rw [hw]; exact mem_sdiff.mpr ⟨hr,ho⟩
    obtain ⟨_,_,h⟩ := support hn hp
    rcases h with ⟨_,r,s,q,pr,ps,pq,heq,hl,hu,hs,hsq,_,hq,ht,hv⟩|h
    · exact mem_filter.mpr ⟨hp,hb,r,s,q,Nat.prime_of_mem_primeFactors pr,
        Nat.prime_of_mem_primeFactors ps,Nat.prime_of_mem_primeFactors pq,
        heq,hl,hu,hs,hsq,hq,ht,hv⟩
    omega
  intro hp
  obtain ⟨hp,hb,_⟩ := mem_filter.mp hp
  rw [hw] at hp
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hb⟩,(mem_sdiff.mp hp).2⟩

theorem zero_bound (hn : threshold ≤ N) (he : Even N) :
    bill N (zero N) ≤ 0.416238732 * H N := by
  have hsub : window N 0.32 0.6145 ⊆ zero N := by
    intro p hp
    obtain ⟨hp,hb,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,hb⟩
  have h : bill N (zero N \ window N 0.32 0.6145) + bill N (window N 0.32 0.6145) =
      bill N (zero N) := sum_sdiff hsub
  rw [complementary hn] at h
  linarith only [h,high_tip hn he,double_tip hn he]

theorem exact_split (hn : threshold ≤ N) :
    Close87.net N + Panel87.credit N =
      bill N (zero N) + bill N (single N) := by
  have e : remaining N \ zero N = single N := by
    ext p
    by_cases hp : p ∈ remaining N
    · have h := (mem_filter.mp (thin hn hp)).2
      simp only [zero,single,mem_sdiff,mem_filter,hp,true_and]
      omega
    simp [single,hp]
  rw [Close87.net,sub_add_cancel,← e,add_comm]
  exact (sum_sdiff (filter_subset _ _)).symm

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Panel87.credit N ≤ 0.886156415 * H N := by
  have hs : single N ⊆ C86N03.single N := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨thin hn hp,hb⟩
  have hb : bill N (single N) ≤ C86N03.expense N (C86N03.single N) :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ hp _ =>
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.le)
  linarith only [hb,exact_split hn,zero_bound hn he,C86N03.single_bound hn he]

#print axioms high_tip
#print axioms complementary
#print axioms zero_bound
#print axioms exact_split
#print axioms absolute

/-! Project the cost above a common row cap. Only the per-strip
upper prices are used. The two families are disjoint by complementary. -/
def excess (N : ℕ) (S : Finset ℕ) (t : ℝ) :=
  ∑ p ∈ S, max 0 (adjusted N p - t)

private theorem excess_step {S T : Finset ℕ} {k t m : ℝ}
    (hs : S ⊆ T) (ht : 0 ≤ t) (hk : t ≤ k) (hpos : 0 < k)
    (hrow : ∀ p ∈ T, 0 ≤ adjusted N p ∧ adjusted N p ≤ k)
    (hb : bill N T - bill N S ≤ m * H N) :
    excess N T t - excess N S t ≤ (1-t/k) * (m * H N) := by
  have hd : 0 ≤ 1-t/k := sub_nonneg.mpr ((div_le_one hpos).mpr hk)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hd)
  rw [excess,excess,← sum_sdiff_eq_sub hs,Cut87.bill,Cut87.bill,← sum_sdiff_eq_sub hs,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h0,h1⟩ := hrow p (mem_sdiff.mp hp).1
  refine max_le (mul_nonneg hd h0) ?_
  rw [sub_mul,one_mul,sub_le_sub_iff_left,div_mul_eq_mul_div,div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left h1 ht

private theorem low_excess (hn : threshold ≤ N) {k t m : ℝ} (hab : a ≤ b)
    (ht : 0 ≤ t) (hk : t ≤ k) (hpos : 0 < k) (hv : 0.178 ≤ k ∨ b-0.411 ≤ k)
    (hb : bill N (window N 0.32 b) - bill N (window N 0.32 a) ≤ m * H N) :
    excess N (window N 0.32 b) t - excess N (window N 0.32 a) t ≤ (1-t/k) * (m * H N) := by
  refine excess_step (mono N _ hab) ht hk hpos (fun p hp => ⟨?_,price hn hp hv⟩) hb
  exact (mem_filter.mp (mem_filter.mp (thin hn (mem_filter.mp hp).1)).1).2.le

private theorem high_excess (hn : threshold ≤ N) {k t m : ℝ} (hab : a ≤ b)
    (ht : 0 ≤ t) (hk : t ≤ k) (hpos : 0 < k) (hv : b-0.1165 ≤ k)
    (hb : bill N (fan N b) - bill N (fan N a) ≤ m * H N) :
    excess N (fan N b) t - excess N (fan N a) t ≤ (1-t/k) * (m * H N) := by
  refine excess_step (fan_mono N hab) ht hk hpos ?_ hb
  intro p hp
  obtain ⟨hp,_,_,_,_,_,_,_,_,_,hr,_,_,_,_,hw⟩ := mem_filter.mp hp
  exact ⟨(mem_filter.mp (mem_filter.mp (support hn hp).1).1).2.le,by linarith only [hr,hw,hv]⟩

theorem projection (hn : threshold ≤ N) (he : Even N) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 0.07835) :
    excess N (zero N) t ≤ (0.416238732 - 3.47687*t) * H N := by
  have hsub : window N 0.32 0.6145 ⊆ zero N := by
    intro p hp
    obtain ⟨hp,hb,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,hb⟩
  have h : excess N (zero N \ window N 0.32 0.6145) t + excess N (window N 0.32 0.6145) t =
      excess N (zero N) t := sum_sdiff hsub
  rw [complementary hn] at h
  have hw : excess N (window N 0.32 0.44999) t = 0 := by
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,_⟩ := mem_filter.mp hp
    exact False.elim (h1.not_ge h2)
  have hf : excess N (fan N 0.16935) t = 0 := by
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨_,_,_,_,_,_,_,_,_,hl,hr,_⟩ := mem_filter.mp hp
    exact False.elim (hr.not_ge hl)
  have x0 := low_excess hn (k:=0.07835) (by norm_num) ht (by linarith only [hu]) (by norm_num)
    (Or.inr (by norm_num)) (part1_0 hn he)
  have x1 := low_excess hn (k:=0.109) (by norm_num) ht (by linarith only [hu]) (by norm_num)
    (Or.inr (by norm_num)) (part1_1 hn he)
  have x2 := low_excess hn (k:=0.149) (by norm_num) ht (by linarith only [hu]) (by norm_num)
    (Or.inr (by norm_num)) (part1_2 hn he)
  have x3 := low_excess hn (k:=0.178) (by norm_num) ht (by linarith only [hu]) (by norm_num)
    (Or.inl le_rfl) (part1_3 hn he)
  have x4 := low_excess hn (k:=0.178) (by norm_num) ht (by linarith only [hu]) (by norm_num)
    (Or.inl le_rfl) (part1_4 hn he)
  have x5 := high_excess hn (k:=0.0835) (by norm_num) ht (by linarith only [hu]) (by norm_num)
    (by norm_num) (part2_0 hn he)
  have x6 := high_excess hn (k:=0.1135) (by norm_num) ht (by linarith only [hu]) (by norm_num)
    (by norm_num) (part2_1 hn he)
  have x7 := high_excess hn (k:=0.1435) (by norm_num) ht (by linarith only [hu]) (by norm_num)
    (by norm_num) (part2_2 hn he)
  have x8 := high_excess hn (k:=0.178) (by norm_num) ht (by linarith only [hu]) (by norm_num)
    (by norm_num) (part2_3 hn he)
  norm_num [div_eq_mul_inv] at x0 x1 x2 x3 x4 x5 x6 x7 x8
  linarith only [h,hw,hf,x0,x1,x2,x3,x4,x5,x6,x7,x8,mul_nonneg ht (P13.hpos (above hn)).le]

def clipped (N : ℕ) (t : ℝ) := ∑ p ∈ zero N, min (adjusted N p) t

theorem clipped_bound (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Panel87.credit N ≤
      bill N (single N) + clipped N 0.06 + 0.207626532 * H N := by
  have e : bill N (zero N) = clipped N 0.06 + excess N (zero N) 0.06 := by
    rw [Cut87.bill,clipped,excess,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases le_total (adjusted N p) 0.06 with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),add_zero]
    rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h),add_sub_cancel]
  linarith only [exact_split hn,e,projection (t:=0.06) hn he (by norm_num) (by norm_num)]

theorem switched (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Panel87.credit N + C86N03.switched N (single N) +
      0.178 * (C86N03.unique N \ single N).card + 0.118667 * (C86N03.twice N).card ≤
      0.886156415 * H N := by
  have hs : single N ⊆ C86N03.single N := by
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨thin hn hp,hb⟩
  have h := C86N03.switched_bound hn he hs
  rw [show C86N03.expense N (single N) = bill N (single N) from rfl] at h
  linarith only [h,exact_split hn,zero_bound hn he]

#print axioms projection
#print axioms clipped_bound
#print axioms switched
#print axioms account
#print axioms unused_nn
#print axioms thin
end Article169.A88N18
