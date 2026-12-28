import Overlap93
/-! R94/08. Pair Rosser subsets by toggling the smallest sifted prime.
An even accepted prefix contributes a unit precisely when adjoining
the minimum triggers the next odd test.

The cancellation and pointwise theorems are exact. The unused_eq
identity separates the new two-prime prefixes from the longer ones.
The counted bound uses only four-factor comparisons and binomial
coefficients. The margin and forced theorems retain the R93 row gains. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A94N08
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09.Joint (payment weight radius cutPrimes)
open A93N08 (factors triples quads rebate)
open B90N03 (failed test unused)
open B90N09 (box rough mass)
open C86N05 (rem)
variable {N : ℕ} {x : ℕ × ℕ}

section Cancellation
variable {d : ℕ} {S T : Finset ℕ} {D : ℝ}

private lemma sorted_min (h : ∀ p ∈ T, d < p) :
    descPrimes (insert d T) = descPrimes T ++ [d] := by
  have hd : d ∉ T := fun hd ↦ (h d hd).false
  unfold descPrimes
  apply List.Perm.eq_of_pairwise (le:=fun a b : ℕ ↦ a ≥ b)
    (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁) (pairwise_sort _ _)
  · rw [List.pairwise_append]
    refine ⟨pairwise_sort _ _,by simp,?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst b
    exact (h a ((mem_sort _).mp ha)).le
  · rw [← Multiset.coe_eq_coe,sort_eq,← Multiset.coe_add,sort_eq]
    rw [add_comm]
    simp [hd]

private lemma last_test (L : List ℕ) (b : Bool) (z : ℝ) :
    riCond b D z (L ++ [d]) ↔ riCond b D z L ∧
      ((if b then Even L.length else ¬Even L.length) →
        z * (L.map (fun p : ℕ ↦ (p:ℝ))).prod * d^3 < D) := by
  induction L generalizing b z with
  | nil => cases b <;> simp [riCond]
  | cons a L ih =>
    cases b <;> simp [riCond,ih,Nat.even_add_one,mul_assoc,and_assoc]

lemma insert_iff (h : ∀ p ∈ T, d < p) :
    DPlus D (insert d T) ↔ DPlus D T ∧ (Even T.card → (∏ p ∈ T, (p:ℝ)) * d^3 < D) := by
  have hp : ((descPrimes T).map (fun p : ℕ ↦ (p:ℝ))).prod = ∏ p ∈ T, (p:ℝ) := by
    rw [prod_eq_multiset_prod,← sort_eq T (fun a b ↦ a ≥ b),Multiset.map_coe]
    rfl
  unfold DPlus
  rw [sorted_min h,last_test,hp,one_mul]
  simp [descPrimes]

def blocked (D : ℝ) (d : ℕ) (T : Finset ℕ) : Prop :=
  Even T.card ∧ DPlus D T ∧ D ≤ (∏ p ∈ T, (p:ℝ)) * d^3

def witnesses (D : ℝ) (S : Finset ℕ) (d : ℕ) :=
  (S.erase d).powerset.filter (blocked D d)

lemma cancel_pair (h : ∀ p ∈ T, d < p) :
    (if DPlus D T then (-1:ℝ)^T.card else 0) +
    (if DPlus D (insert d T) then (-1:ℝ)^(insert d T).card else 0) =
    if blocked D d T then (1:ℝ) else 0 := by
  have hd : d ∉ T := fun hd ↦ (h d hd).false
  rw [card_insert_of_notMem hd,pow_succ]
  simp only [insert_iff h,blocked]
  by_cases ha : DPlus D T
  · by_cases he : Even T.card
    · rcases lt_or_ge ((∏ p ∈ T, (p:ℝ)) * d^3) D with hlt|hle
      · simp [ha,he,hlt,hlt.not_ge]
      · simp [ha,he,hle,hle.not_gt,he.neg_one_pow]
    · simp [ha,he]
  · simp [ha]

theorem cancellation (hd : d ∈ S) (h : ∀ p ∈ S, d ≤ p) :
    (∑ T ∈ S.powerset with DPlus D T, (-1:ℝ)^T.card) = ((witnesses D S d).card:ℝ) := by
  unfold witnesses
  rw [sum_filter,← sum_boole]
  conv_lhs => arg 1; rw [← insert_erase hd]
  rw [sum_powerset_insert (notMem_erase d S),← sum_add_distrib]
  refine sum_congr rfl fun T hT ↦ cancel_pair fun p hp ↦ ?_
  obtain ⟨hne,hs⟩ := mem_erase.mp (mem_powerset.mp hT hp)
  exact lt_of_le_of_ne (h p hs) hne.symm

end Cancellation
#print axioms cancellation

/-- No tuple is counted if a presieve divisor is present or if the
remainder has no cut prime divisor. Otherwise the minimum is unique. -/
def tickets (N : ℕ) (x : ℕ × ℕ) : Finset (Finset ℕ) :=
  if h : (factors N x).Nonempty then
    if Mertens52.start ≤ (factors N x).min' h then
      witnesses (radius N) (factors N x) ((factors N x).min' h)
    else ∅
  else ∅

lemma factors_sub (N : ℕ) (x : ℕ × ℕ) : factors N x ⊆ cutPrimes N := by
  have hp : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  have h := Nat.primeFactors_mono (Nat.gcd_dvd_right (rem N x) (∏ p ∈ cutPrimes N, p))
    (Bridge.prodP_ne_zero hp)
  rw [Nat.primeFactors_prod hp] at h
  exact h

lemma payment_factors (hn : threshold ≤ N) (hx : x ∈ box N) :
    payment N (weight N) x = A90N09.Joint.payoff N (factors N x) := by
  let m := ∏ p ∈ cutPrimes N, p
  let g := Nat.gcd (rem N x) m
  have hP : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
  have hm : Squarefree m := by
    have h := Nat.squarefree_prod_primeFactors m
    rw [show m.primeFactors = cutPrimes N from Nat.primeFactors_prod hP] at h
    exact h
  have hg : g ∣ m := Nat.gcd_dvd_right _ _
  have hprod : Sift.modulus (factors N x) = g :=
    Nat.prod_primeFactors_of_squarefree (hm.squarefree_of_dvd hg)
  rw [A90N09.Joint.Flex.payment_eq _ _ hn hx,A90N09.Joint.payoff,hprod,
    Bridge.wSum_eq_sum_divisors_gcd hP,Bridge.wSum_eq_sum_divisors_gcd hP,
    Nat.gcd_eq_left hg]
  rfl

lemma sift_value (N : ℕ) (x : ℕ × ℕ) :
    test N x = if (factors N x).Nonempty then 0 else 1 := by
  unfold test siftInd
  split
  · rename_i h
    exact (ite_eq_right (fun ⟨p,hp⟩ ↦ h p (factors_sub N x hp)
      (dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_left _ _)))).symm
  · rename_i h
    push Not at h
    obtain ⟨p,hp,hpd⟩ := h
    have hP : ∀ p ∈ cutPrimes N, p.Prime := Sift.is_prime N _
    have hq : p ∣ ∏ q ∈ cutPrimes N, q := dvd_prod_of_mem (fun q ↦ q) hp
    exact (ite_eq_left (show (factors N x).Nonempty from ⟨p,Nat.mem_primeFactors.mpr
      ⟨hP p hp,Nat.dvd_gcd hpd hq,Nat.gcd_ne_zero_right (Bridge.prodP_ne_zero hP)⟩⟩)).symm

/-- Exact unsigned decomposition of the entire excess on every ordered pair. -/
theorem pointwise (hn : threshold ≤ N) (hx : x ∈ box N) :
    payment N (weight N) x - test N x = ((tickets N x).card:ℝ) := by
  rw [sift_value,tickets]
  by_cases h : (factors N x).Nonempty
  · rw [dite_eq_left h,ite_eq_left h,sub_zero]
    let d := (factors N x).min' h
    have hd : d ∈ factors N x := min'_mem _ h
    have hmin : ∀ p ∈ factors N x, d ≤ p := fun p hp ↦ min'_le _ _ hp
    by_cases hw : Mertens52.start ≤ d
    · rw [ite_eq_left hw,(A93N08.expanded hn hx (fun p hp ↦ hw.trans (hmin p hp)) h).1]
      exact cancellation hd hmin
    rw [ite_eq_right hw,payment_factors hn hx,
      A90N09.Joint.payoff_pre (mem_powerset.mpr (factors_sub N x)) hd (lt_of_not_ge hw)]
    simp
  rw [dite_eq_right h,ite_eq_right h,payment_factors hn hx,not_nonempty_iff_eq_empty.mp h,
    A90N09.Joint.payoff_empty]
  simp

#print axioms pointwise

/-- The level is exactly the cube of the cut. Singletons always pass. -/
lemma cube (hn : threshold ≤ N) {p : ℕ} (hp : p ∈ cutPrimes N) :
    (p:ℝ)^3 < radius N := by
  have h := S10.small_lt_z hn hp
  have he : radius N = (Core53.z N 0.16666666666666666666)^3 := by
    unfold radius Core53.z
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num
  rw [he]
  exact pow_lt_pow_left₀ h (Nat.cast_nonneg p) (by decide)

lemma pair_pass (hn : threshold ≤ N) {T : Finset ℕ} (hs : T ⊆ cutPrimes N)
    (hc : T.card = 2) : DPlus (radius N) T := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hc
  have hp := cube hn (hs (mem_insert_self ..))
  have hq := cube hn (hs (mem_insert_of_mem (mem_singleton_self b)))
  have pair {u v : ℕ} (h : v < u) (hu : (u:ℝ)^3 < radius N) :
      DPlus (radius N) {u,v} := by
    rw [DPlus,descPrimes,sort_insert _ (by simpa using h.le) (by simp [h.ne']),sort_singleton]
    simp [riCond,hu]
  rcases lt_or_gt_of_ne hab with h|h
  · rw [pair_comm]
    exact pair h hq
  exact pair h hp

/-- Short witnesses use two primes above the minimum. No Rosser predicate
is needed to evaluate these counts. -/
def short (N : ℕ) (x : ℕ × ℕ) : Finset (Finset ℕ) :=
  if h : (factors N x).Nonempty then
    let d := (factors N x).min' h
    if Mertens52.start ≤ d then
      ((factors N x).erase d).powersetCard 2 |>.filter
        (fun T ↦ radius N ≤ (∏ p ∈ T, (p:ℝ)) * d^3)
    else ∅
  else ∅

theorem short_eq (hn : threshold ≤ N) (x : ℕ × ℕ) :
    short N x = (tickets N x).filter (fun T ↦ T.card = 2) := by
  unfold short tickets
  split
  · rename_i h
    dsimp only
    split
    · ext T
      simp only [witnesses,mem_filter,mem_powersetCard,mem_powerset,blocked]
      refine ⟨fun ⟨⟨hs,hc⟩,hd⟩ ↦ ⟨⟨hs,?_,?_,hd⟩,hc⟩,fun ⟨⟨hs,_,_,hd⟩,hc⟩ ↦ ⟨⟨hs,hc⟩,hd⟩⟩
      · rw [hc]; decide
      · exact pair_pass hn (hs.trans ((erase_subset ..).trans (factors_sub N x))) hc
    · simp
  · simp

theorem ticket_size (hn : threshold ≤ N) {T : Finset ℕ} (hT : T ∈ tickets N x) :
    Even T.card ∧ 2 ≤ T.card ∧ T.card < (factors N x).card := by
  unfold tickets at hT
  split at hT
  · rename_i h
    split at hT
    · obtain ⟨hs,he,_,hd⟩ := mem_filter.mp hT
      have hmem := (factors N x).min'_mem h
      have hu := card_le_card (mem_powerset.mp hs)
      rw [card_erase_of_mem hmem] at hu
      have hv := card_pos.mpr h
      have hp : T.card ≠ 0 := by
        intro hz
        rw [card_eq_zero.mp hz,prod_empty,one_mul] at hd
        exact (cube hn (factors_sub N x hmem)).not_ge hd
      refine ⟨he,?_,by omega⟩
      rw [Nat.even_iff] at he
      omega
    · simp at hT
  · simp at hT

theorem complete_small (hn : threshold ≤ N) (hc : (factors N x).card ≤ 4) :
    tickets N x = short N x := by
  rw [short_eq hn]
  symm
  apply filter_true_of_mem
  intro T hT
  obtain ⟨he,hl,hu⟩ := ticket_size hn hT
  rw [Nat.even_iff] at he
  omega

theorem no_two (hn : threshold ≤ N) (hx : x ∈ box N) (hc : (factors N x).card ≤ 2) :
    payment N (weight N) x = test N x := by
  have ht : tickets N x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨_,hl,hu⟩ := ticket_size hn hT
    omega
  exact sub_eq_zero.mp (by simpa [ht] using pointwise hn hx)

#print axioms no_two
#print axioms complete_small

/-- For four factors, the three comparisons are independent of the largest
triple. They are ordered by ab ≥ ac ≥ bc. The last one was used in R93. -/
def hit (N a b d : ℕ) : ℝ := if radius N ≤ (a:ℝ) * b * d^3 then 1 else 0

theorem four (hn : threshold ≤ N) (hx : x ∈ box N) {a b c d : ℕ}
    (hf : factors N x = {a,b,c,d}) (hdc : d < c) (hcb : c < b) (hba : b < a)
    (hw : Mertens52.start ≤ d) :
    payment N (weight N) x - test N x = hit N a b d + hit N a c d + hit N b c d := by
  have hca := hcb.trans hba
  have hdb := hdc.trans hcb
  have hda := hdc.trans hca
  have hs : (factors N x).card = 4 :=
    card_eq_four.mpr ⟨a,b,c,d,hba.ne',hca.ne',hda.ne',hcb.ne',hdb.ne',hdc.ne',hf⟩
  have h : (factors N x).Nonempty := card_pos.mp (by omega)
  have hm : (factors N x).min' h = d := by
    apply le_antisymm
    · exact min'_le _ _ (by rw [hf]; simp)
    have hh := min'_mem _ h
    generalize (factors N x).min' h = p at hh ⊢
    rw [hf] at hh
    simp only [mem_insert,mem_singleton] at hh
    omega
  have he : (factors N x).erase d = {a,b,c} := by
    rw [hf]
    ext p
    simp only [mem_erase,mem_insert,mem_singleton]
    omega
  have hp : ({a,b,c} : Finset ℕ).powersetCard 2 = {{a,b},{a,c},{b,c}} := by
    symm
    apply eq_of_subset_of_card_le
    · simp only [insert_subset_iff,singleton_subset_iff,mem_powersetCard]
      simp [hba.ne',hca.ne',hcb.ne']
    · have h1 : ({a,b} : Finset ℕ) ≠ {a,c} := by
        intro e
        have hh : b ∈ ({a,c} : Finset ℕ) := e ▸ mem_insert_of_mem (mem_singleton_self b)
        simp [hba.ne,hcb.ne'] at hh
      have h2 : ({a,b} : Finset ℕ) ≠ {b,c} := by
        intro e
        have hh : a ∈ ({b,c} : Finset ℕ) := e ▸ mem_insert_self ..
        simp [hba.ne',hca.ne'] at hh
      have h3 : ({a,c} : Finset ℕ) ≠ {b,c} := by
        intro e
        have hh : a ∈ ({b,c} : Finset ℕ) := e ▸ mem_insert_self ..
        simp [hba.ne',hca.ne'] at hh
      rw [card_powersetCard,card_eq_three.mpr ⟨a,b,c,hba.ne',hca.ne',hcb.ne',rfl⟩,
        card_eq_three.mpr ⟨_,_,_,h1,h2,h3,rfl⟩]
      decide
  rw [pointwise hn hx,complete_small hn hs.le,short,dite_eq_left h]
  dsimp only
  rw [hm,ite_eq_left hw,he,hp,← sum_boole]
  have h1 : ({a,b} : Finset ℕ) ∉ ({{a,c},{b,c}} : Finset (Finset ℕ)) := by
    simp only [mem_insert,mem_singleton]
    rintro (e|e)
    · have hh : b ∈ ({a,c} : Finset ℕ) := e ▸ mem_insert_of_mem (mem_singleton_self b)
      simp [hba.ne,hcb.ne'] at hh
    · have hh : a ∈ ({b,c} : Finset ℕ) := e ▸ mem_insert_self ..
      simp [hba.ne',hca.ne'] at hh
  have h2 : ({a,c} : Finset ℕ) ∉ ({{b,c}} : Finset (Finset ℕ)) := by
    rw [mem_singleton]
    intro e
    have hh : a ∈ ({b,c} : Finset ℕ) := e ▸ mem_insert_self ..
    simp [hba.ne',hca.ne'] at hh
  rw [sum_insert h1,sum_insert h2,sum_singleton,prod_pair hba.ne',prod_pair hca.ne',
    prod_pair hcb.ne',← add_assoc]
  rfl

/-- The new short count explicitly excludes both old families. -/
def fresh (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  if x ∈ triples N ∨ x ∈ quads N then 0 else ((short N x).card:ℝ)

def deep (N : ℕ) (x : ℕ × ℕ) :=
  (tickets N x).filter (fun T ↦ 4 ≤ T.card)

lemma deep_size (hn : threshold ≤ N) {T : Finset ℕ} (h : T ∈ deep N x) :
    5 ≤ (factors N x).card := by
  obtain ⟨ht,hl⟩ := mem_filter.mp h
  exact hl.trans_lt (ticket_size hn ht).2.2

lemma old_three (h : x ∈ triples N) : (factors N x).card = 3 := by
  obtain ⟨_,a,b,c,hf,hcb,hba,_⟩ := mem_filter.mp h
  exact card_eq_three.mpr ⟨a,b,c,hba.ne',(hcb.trans hba).ne',hcb.ne',hf⟩

lemma old_four (h : x ∈ quads N) : (factors N x).card = 4 := by
  obtain ⟨_,a,b,c,d,hf,hdc,hcb,hba,_⟩ := mem_filter.mp h
  exact card_eq_four.mpr ⟨a,b,c,d,hba.ne',(hcb.trans hba).ne',
    ((hdc.trans hcb).trans hba).ne',hcb.ne',(hdc.trans hcb).ne',hdc.ne',hf⟩

theorem mark_exact (hn : threshold ≤ N) (hx : x ∈ failed N) :
    Overlap93.mark N x + fresh N x = ((short N x).card:ℝ) := by
  unfold Overlap93.mark fresh
  by_cases h : x ∈ triples N
  · have hk : x ∉ quads N := fun k ↦ by
      linarith only [A93N08.triple_pay hn h,A93N08.quad_pay hn k]
    have hc : (factors N x).card ≤ 4 := (old_three h).le.trans (by decide)
    rw [← complete_small hn hc,← pointwise hn (mem_sdiff.mp hx).1,A93N08.triple_pay hn h]
    simp [h,hk]
  by_cases k : x ∈ quads N
  · have hc : (factors N x).card ≤ 4 := (old_four k).le
    rw [← complete_small hn hc,← pointwise hn (mem_sdiff.mp hx).1,A93N08.quad_pay hn k]
    simp [h,k]
  simp [h,k]

theorem local_exact (hn : threshold ≤ N) (hx : x ∈ failed N) :
    Overlap93.mark N x + fresh N x + ((deep N x).card:ℝ) = payment N (weight N) x - test N x := by
  rw [mark_exact hn hx,pointwise hn (mem_sdiff.mp hx).1,short_eq hn,deep]
  have he : (tickets N x).filter (fun T ↦ 4 ≤ T.card) =
      (tickets N x).filter (fun T ↦ ¬ T.card = 2) := by
    apply filter_congr
    intro T ht
    obtain ⟨he,hl,_⟩ := ticket_size hn ht
    rw [Nat.even_iff] at he
    omega
  rw [he,← Nat.cast_add,card_filter_add_card_filter_not]

#print axioms four
#print axioms local_exact

def gain (N : ℕ) := ∑ x ∈ failed N, fresh N x
def higher (N : ℕ) : ℝ := ∑ x ∈ failed N, ((deep N x).card:ℝ)

lemma fresh_nn (N : ℕ) (x : ℕ × ℕ) : 0 ≤ fresh N x := by
  unfold fresh
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _

lemma gain_nn (N : ℕ) : 0 ≤ gain N := sum_nonneg fun x _ ↦ fresh_nn N x
lemma higher_nn (N : ℕ) : 0 ≤ higher N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- R93 plus disjoint new two-prime prefixes plus all longer prefixes.
This is an equality, with no distribution error. -/
theorem unused_eq (hn : threshold ≤ N) :
    rebate N + gain N + higher N = unused N := by
  rw [← Overlap93.sum_marks,gain,higher,← sum_add_distrib,← sum_add_distrib,
    B90N03.unused,B90N03.split_mass]
  change _ = (∑ x ∈ failed N, payment N (weight N) x) - _
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ hx ↦ local_exact hn hx

theorem unused_le (hn : threshold ≤ N) : rebate N + gain N ≤ unused N :=
  (le_add_of_nonneg_right (higher_nn N)).trans_eq (unused_eq hn)

theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    mass N + rebate N + gain N + higher N < 5.70684481737073859539304071532159 * H N := by
  linarith only [A93N08.mass_bound hn he,unused_eq hn]

#print axioms unused_eq
#print axioms unused_le
#print axioms mass_bound

section Rows
open A88N05 (region survivors)
open A92N03 (inside strip genuine)
open A93N19 (occupied localPay row)
open Overlap93 (localMark)
open A90N09.Coupled (pairWave)
open Close86 (gap)

/-- Only the short part is needed for the row calculation. -/
def localGain (N r : ℕ) :=
  ∑ x ∈ (inside N \ genuine N).filter (fun x ↦ x.1 = r), fresh N x

theorem local_eq {S : Finset ℕ} (hs : S ⊆ strip N) :
    ∑ r ∈ S, localGain N r =
      ∑ x ∈ region S (strip N) N \ survivors S (strip N) N, fresh N x := by
  rw [← A93N19.failed_filter hs]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=S)
    (fun _ hx ↦ (mem_filter.mp hx).2) (fresh N))
  refine sum_congr rfl fun r hr ↦ sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp only [mem_filter]
  exact ⟨fun h ↦ ⟨⟨h.1,h.2.symm ▸ hr⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩

theorem local_cap (hn : threshold ≤ N) {S : Finset ℕ} (hs : S ⊆ strip N) :
    localPay N S - (∑ r ∈ S, occupied N r) - (∑ r ∈ S, localMark N r) -
      (∑ r ∈ S, localGain N r) ≤ higher N := by
  rw [A93N19.occupied_sum hs,Overlap93.local_eq hs,local_eq hs,localPay,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  have hsub := Overlap93.subset hn hs
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun x ↦ ((deep N x).card:ℝ)) hsub (fun _ _ _ ↦ Nat.cast_nonneg _))
  exact sum_le_sum fun x hx ↦ by linarith only [local_exact hn (hsub hx)]

def rest (N : ℕ) :=
  ∑ r ∈ strip N, max 0 (row N r - occupied N r - localMark N r - localGain N r)

theorem rest_le (hn : threshold ≤ N) (he : Even N) :
    rest N ≤ higher N + H N / 10^99 := by
  let S := (strip N).filter (fun r ↦ 0 ≤ row N r - occupied N r - localMark N r - localGain N r)
  have hs : S ⊆ strip N := filter_subset _ _
  have h : rest N = ∑ r ∈ S, (row N r - occupied N r - localMark N r - localGain N r) := by
    unfold S rest
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  rw [h,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,A93N19.rows_eq hs]
  linarith only [A93N19.local_lower hn he hs,local_cap hn hs]

/-- Use one row transfer and remove both families before clipping. -/
theorem combine (hn : threshold ≤ N) (he : Even N) :
    rebate N + gain N + rest N ≤ unused N + H N / 10^99 := by
  linarith only [unused_eq hn,rest_le hn he]

theorem dominates (hn : threshold ≤ N) :
    Overlap93.rest N ≤ gain N + rest N := by
  have hu : ∑ r ∈ strip N, localGain N r ≤ gain N := by
    rw [local_eq (Subset.refl _)]
    exact sum_le_sum_of_subset_of_nonneg (Overlap93.subset hn (Subset.refl _))
      fun x _ _ ↦ fresh_nn N x
  apply le_trans _ (add_le_add_left hu (rest N))
  unfold Overlap93.rest rest
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ max_le ?_ ?_
  · exact add_nonneg (sum_nonneg fun _ _ ↦ fresh_nn _ _) (le_max_left _ _)
  · linarith only [le_max_right 0 (row N r - occupied N r - localMark N r - localGain N r)]

/-- One may take the larger of the counted higher prefixes and the row
estimate. Both fit in the rounding margin of the original coefficient. -/
def bonus (N : ℕ) := gain N + max (higher N) (rest N)

theorem bonus_ge (hn : threshold ≤ N) : Overlap93.rest N ≤ bonus N :=
  (dominates hn).trans (add_le_add le_rfl (le_max_right _ _))

theorem bonus_le (hn : threshold ≤ N) (he : Even N) :
    rebate N + bonus N ≤ unused N + H N / 10^99 := by
  unfold bonus
  rw [← add_assoc,add_max,max_le_iff]
  exact ⟨(unused_eq hn).le.trans (le_add_of_nonneg_right (by
    exact div_nonneg (P13.hpos (above hn)).le (by positivity))),combine hn he⟩

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close93.fourth N + bonus N < pairWave N 4 + 8 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Close93.fourth gap
  linarith only [hr,Best93.signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,bonus_le hn he,P13.hpos (above hn)]

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : pairWave N 4 ≤ Close93.fourth N + bonus N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  sub_pos.mp (show 0 < gap N by linarith only [wave hn he,h])

#print axioms local_cap
#print axioms combine
#print axioms dominates
#print axioms bonus_ge
#print axioms bonus_le
#print axioms wave
#print axioms sufficient
end Rows

section Layers
variable {D z A : ℝ} {m : ℕ} {L : List ℕ}

/-- A common upper bound on the prime sizes makes all tests up to the
last odd position of a prefix of length 2m automatic. -/
lemma accepts (m : ℕ) (hA : 1 ≤ A) (hL : L.length = 2*m)
    (hi : ∀ p ∈ L, (p:ℝ) ≤ A) (hz : 0 ≤ z) (hD : z * A^(2*m+1) < D) :
    riCond true D z L := by
  induction m generalizing L z with
  | zero =>
    have : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,riCond]
  | succ m ih =>
    obtain _ | ⟨a,(_ | ⟨b,L⟩)⟩ := L
    · simp at hL
    · simp only [List.length_cons,List.length_nil] at hL
      omega
    simp only [List.length_cons] at hL
    have ha := hi a (by simp)
    have hb := hi b (by simp)
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    simp only [riCond,ite_true,Bool.false_eq_true,ite_false]
    constructor
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hz) hD
      exact (pow_le_pow_left₀ (Nat.cast_nonneg a) ha 3).trans
        (pow_le_pow_right₀ hA (by omega))
    apply ih (by omega) (fun p hp ↦ hi p (by simp [hp])) (by positivity)
    refine lt_of_le_of_lt ?_ hD
    rw [show 2*m.succ+1 = 1+1+(2*m+1) by omega,pow_add _ (1+1),pow_add _ 1 1,pow_one,
      ← mul_assoc z,← mul_assoc z]
    gcongr

/-- A common lower bound forces failure as soon as the prefix contains
the next odd position. -/
lemma rejects (m : ℕ) {d : ℕ} (hL : 2*m+1 ≤ L.length)
    (lo : ∀ p ∈ L, d ≤ p) (hz : 0 ≤ z) (hD : D ≤ z * (d:ℝ)^(2*m+3)) :
    ¬ riCond true D z L := by
  induction m generalizing L z with
  | zero =>
    cases L with
    | nil => simp at hL
    | cons a L =>
      have ha := lo a (by simp)
      simp only [riCond,ite_true]
      exact fun h ↦ h.1.not_ge (hD.trans (by norm_num; gcongr))
  | succ m ih =>
    obtain _ | ⟨a,(_ | ⟨b,L⟩)⟩ := L
    · simp at hL
    · simp only [List.length_cons,List.length_nil] at hL
      omega
    simp only [List.length_cons] at hL
    have ha := lo a (by simp)
    have hb := lo b (by simp)
    simp only [riCond,ite_true,Bool.false_eq_true,ite_false]
    intro h
    refine ih (by omega) (fun p hp ↦ lo p (by simp [hp])) (by positivity) (hD.trans ?_) h.2
    rw [show 2*m.succ+3 = 1+1+(2*m+3) by omega,pow_add _ (1+1),pow_add _ 1 1,pow_one,
      ← mul_assoc z,← mul_assoc z]
    gcongr

private lemma sandwich_prod {T : Finset ℕ} {d : ℕ} (lo : ∀ p ∈ T, d ≤ p)
    (hi : ∀ p ∈ T, (p:ℝ) ≤ A) :
    (d:ℝ)^T.card ≤ ∏ p ∈ T, (p:ℝ) ∧ (∏ p ∈ T, (p:ℝ)) ≤ A^T.card := by
  constructor
  · rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg d) (fun p hp ↦ by exact_mod_cast lo p hp)
  · rw [← prod_const]
    exact prod_le_prod₀ (fun p _ ↦ Nat.cast_nonneg p) hi

/-- Uniform size bands determine a whole layer exactly, with no other
payments from the same ordered pair. -/
theorem layer {S : Finset ℕ} {d : ℕ} (hd : d ∈ S) (hA : 1 ≤ A)
    (lo : ∀ p ∈ S, d ≤ p) (hi : ∀ p ∈ S, (p:ℝ) ≤ A)
    (h₁ : A^(2*m+1) < D) (h₂ : D ≤ (d:ℝ)^(2*m+3)) :
    witnesses D S d = (S.erase d).powersetCard (2*m) := by
  ext T
  simp only [witnesses,mem_filter,mem_powerset,mem_powersetCard,blocked]
  refine and_congr_right fun hs ↦ ?_
  have ht : T ⊆ S := hs.trans (erase_subset ..)
  have hl : ∀ p ∈ descPrimes T, d ≤ p := fun p hp ↦ lo p (ht ((mem_sort _).mp hp))
  have hu : ∀ p ∈ descPrimes T, (p:ℝ) ≤ A := fun p hp ↦ hi p (ht ((mem_sort _).mp hp))
  have he : (descPrimes T).length = T.card := length_sort _
  have hd' := hi d hd
  have hA0 := zero_le_one.trans hA
  obtain ⟨hmin,hmax⟩ := sandwich_prod (fun p hp ↦ lo p (ht hp)) (fun p hp ↦ hi p (ht hp))
  constructor
  · rintro ⟨hev,hpass,hfail⟩
    have hupp : T.card ≤ 2*m := by
      by_contra! hlt
      exact rejects m (L:=descPrimes T) (z:=1) (by omega) hl zero_le_one
        (by simpa using h₂) hpass
    rw [Nat.even_iff] at hev
    by_contra hne
    have hs' : T.card + 3 ≤ 2*m+1 := by omega
    have ha := mul_le_mul hmax (pow_le_pow_left₀ (Nat.cast_nonneg d) hd' 3)
      (by positivity) (by positivity)
    rw [← pow_add] at ha
    exact h₁.not_ge (hfail.trans (ha.trans (pow_le_pow_right₀ hA hs')))
  · intro hc
    refine ⟨by rw [Nat.even_iff,hc]; omega,?_,?_⟩
    · exact accepts m hA (he.trans hc) hu zero_le_one (by simpa using h₁)
    · rw [hc] at hmin
      rw [pow_add] at h₂
      exact h₂.trans (mul_le_mul_of_nonneg_right hmin (by positivity))

#print axioms layer

/-- A band with at least five cut factors, disjoint from all R93 marks.
The lower boundary of the band is included and the upper is excluded. -/
def band (N m : ℕ) := (failed N).filter fun x ↦
  5 ≤ (factors N x).card ∧ ∀ p ∈ factors N x, Mertens52.start ≤ p ∧
    (p:ℝ)^(2*m+1) < radius N ∧ radius N ≤ (p:ℝ)^(2*m+3)

lemma band_disjoint {j k : ℕ} (hj : x ∈ band N j) (hk : x ∈ band N k) : j = k := by
  obtain ⟨_,hs,hj⟩ := mem_filter.mp hj
  obtain ⟨_,_,hk⟩ := mem_filter.mp hk
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (factors N x).card by omega)
  have h1 : (1:ℝ) ≤ p := by
    exact_mod_cast (Sift.is_prime N _ p (factors_sub N x hp)).one_lt.le
  obtain ⟨_,h₂,h₃⟩ := hj p hp
  obtain ⟨_,h₄,h₅⟩ := hk p hp
  rcases lt_trichotomy j k with h|h|h
  · exact False.elim (h₄.not_ge (h₃.trans (pow_le_pow_right₀ h1 (by omega))))
  · exact h
  · exact False.elim (h₂.not_ge (h₅.trans (pow_le_pow_right₀ h1 (by omega))))

theorem band_pay (hn : threshold ≤ N) (hx : x ∈ band N m) :
    payment N (weight N) x - test N x = (((factors N x).card-1).choose (2*m):ℝ) := by
  obtain ⟨hx,hc,hb⟩ := mem_filter.mp hx
  have h : (factors N x).Nonempty := card_pos.mp (by omega)
  let d := (factors N x).min' h
  let a := (factors N x).max' h
  have hd : d ∈ factors N x := min'_mem _ h
  have ha : a ∈ factors N x := max'_mem _ h
  have hu : (1:ℝ) ≤ a := by
    exact_mod_cast (Sift.is_prime N _ a (factors_sub N x ha)).one_lt.le
  have le : ∀ p ∈ factors N x, (p:ℝ) ≤ a :=
    fun p hp ↦ Nat.cast_le.mpr (le_max' _ p hp)
  rw [pointwise hn (mem_sdiff.mp hx).1,tickets,dite_eq_left h,ite_eq_left (hb d hd).1,
    layer hd hu (fun p hp ↦ min'_le _ _ hp) le (hb a ha).2.1 (hb d hd).2.2,
    card_powersetCard,card_erase_of_mem hd]

theorem five_outer (hn : threshold ≤ N) (hx : x ∈ band N 1)
    (hc : (factors N x).card = 5) : payment N (weight N) x - test N x = 6 := by
  rw [band_pay hn hx,hc]
  norm_num [Nat.choose]

theorem five_inner (hn : threshold ≤ N) (hx : x ∈ band N 2)
    (hc : (factors N x).card = 5) : payment N (weight N) x - test N x = 1 := by
  rw [band_pay hn hx,hc]
  norm_num [Nat.choose]

#print axioms band_pay
#print axioms band_disjoint
#print axioms five_outer
#print axioms five_inner
end Layers

section Explicit
/-- The partial four-prime payments missed by the all-three test. -/
def fourRows (N k : ℕ) := (failed N).filter fun x ↦
  (factors N x).card = 4 ∧ (short N x).card = k

theorem partial_pay (hn : threshold ≤ N) {k : ℕ} (hk : k < 3) (hx : x ∈ fourRows N k) :
    x ∉ triples N ∧ x ∉ quads N ∧ payment N (weight N) x - test N x = (k:ℝ) := by
  obtain ⟨hx,hc,ht⟩ := mem_filter.mp hx
  have h : payment N (weight N) x - test N x = (k:ℝ) := by
    rw [pointwise hn (mem_sdiff.mp hx).1,complete_small hn hc.le,ht]
  refine ⟨fun h₁ ↦ by have := old_three h₁; omega,fun h₂ ↦ ?_,h⟩
  have hlt : (k:ℝ) < 3 := by exact_mod_cast hk
  linarith only [h,hlt,A93N08.quad_pay hn h₂]

def bandSum (N m : ℕ) : ℝ :=
  ∑ x ∈ band N m, (((factors N x).card - 1).choose (2*m):ℝ)

def score (N : ℕ) (I : Finset ℕ) : ℝ :=
  (fourRows N 1).card + 2 * ((fourRows N 2).card:ℝ) + ∑ m ∈ I, bandSum N m

private def bval (N : ℕ) (x : ℕ × ℕ) (m : ℕ) : ℝ :=
  if x ∈ band N m then (((factors N x).card - 1).choose (2*m):ℝ) else 0

private def qval (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  (if x ∈ fourRows N 1 then 1 else 0) + 2 * (if x ∈ fourRows N 2 then 1 else 0)

private lemma score_eq (N : ℕ) (I : Finset ℕ) :
    score N I = ∑ x ∈ failed N, (qval N x + ∑ m ∈ I, bval N x m) := by
  have hq (k : ℕ) : fourRows N k ⊆ failed N := filter_subset _ _
  have hb (m : ℕ) : band N m ⊆ failed N := filter_subset _ _
  unfold qval bval score bandSum
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole,filter_mem_eq_inter,
    filter_mem_eq_inter,inter_eq_right.mpr (hq 1),inter_eq_right.mpr (hq 2),sum_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun m _ ↦ ?_)
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hb m)]

private lemma four_le (hn : threshold ≤ N) (x : ℕ × ℕ) : qval N x ≤ fresh N x := by
  unfold qval fresh
  by_cases h : x ∈ fourRows N 1
  · obtain ⟨ht,hq,_⟩ := partial_pay hn (by decide) h
    have h1 := (mem_filter.mp h).2.2
    have h2 : x ∉ fourRows N 2 := fun k ↦ by have := (mem_filter.mp k).2.2; omega
    simp [h,ht,hq,h1,h2]
  rw [ite_eq_right h,zero_add]
  by_cases k : x ∈ fourRows N 2
  · obtain ⟨ht,hq,_⟩ := partial_pay hn (by decide) k
    simp [k,ht,hq,(mem_filter.mp k).2.2]
  rw [ite_eq_right k,mul_zero]
  split <;> positivity

private lemma score_at (hn : threshold ≤ N) (I : Finset ℕ) (hx : x ∈ failed N) :
    qval N x + (∑ m ∈ I, bval N x m) ≤ fresh N x + ((deep N x).card:ℝ) := by
  by_cases h : ∃ m ∈ I, x ∈ band N m
  · obtain ⟨m,hm,hb⟩ := h
    have hc := (mem_filter.mp hb).2.1
    have hq (k : ℕ) : x ∉ fourRows N k := fun hk ↦ by
      have := (mem_filter.mp hk).2.1
      omega
    have ht : x ∉ triples N := fun ht ↦ by have := old_three ht; omega
    have hu : x ∉ quads N := fun hu ↦ by have := old_four hu; omega
    have hl := local_exact hn hx
    rw [band_pay hn hb] at hl
    simp only [Overlap93.mark,ite_eq_right ht,ite_eq_right hu,mul_zero,zero_add] at hl
    rw [sum_eq_single_of_mem (f:=bval N x) m hm (fun j _ hj ↦
      ite_eq_right (show x ∉ band N j from fun hk ↦ hj (band_disjoint hk hb)))]
    simp only [qval,ite_eq_right (hq 1),ite_eq_right (hq 2),mul_zero,zero_add,
      bval,ite_eq_left hb]
    exact hl.ge
  · have hz : ∑ m ∈ I, bval N x m = 0 := sum_eq_zero fun m hm ↦
      ite_eq_right (show x ∉ band N m from fun hb ↦ h ⟨m,hm,hb⟩)
    rw [hz,add_zero]
    exact (four_le hn x).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem score_le (hn : threshold ≤ N) (I : Finset ℕ) :
    score N I ≤ gain N + higher N := by
  rw [score_eq,gain,higher,← sum_add_distrib]
  exact sum_le_sum fun _ hx ↦ score_at hn I hx

/-- No wave or distribution hypothesis enters this finite counting inequality. -/
theorem counted (hn : threshold ≤ N) (I : Finset ℕ) :
    rebate N + (fourRows N 1).card + 2 * ((fourRows N 2).card:ℝ) +
      (∑ m ∈ I, bandSum N m) ≤ unused N := by
  have h := score_le hn I
  unfold score at h
  linarith only [h,unused_eq hn]

theorem counted_wave (hn : threshold ≤ N) (he : Even N) (I : Finset ℕ) :
    Close93.fourth N + score N I < A90N09.Coupled.pairWave N 4 + 8 * Close86.gap N := by
  have hl : score N I ≤ bonus N :=
    (score_le hn I).trans (add_le_add le_rfl (le_max_left _ _))
  exact lt_of_le_of_lt (add_le_add le_rfl hl) (wave hn he)

#print axioms partial_pay
#print axioms score_le
#print axioms counted
#print axioms counted_wave
end Explicit

/-- Explicit interfaces for the two four-factor regions outside R93. -/
theorem four_cases (hn : threshold ≤ N) (hx : x ∈ failed N) {a b c d : ℕ}
    (hf : factors N x = {a,b,c,d}) (hdc : d < c) (hcb : c < b) (hba : b < a)
    (hw : Mertens52.start ≤ d) :
    ((a:ℝ) * c * d^3 < radius N → radius N ≤ (a:ℝ) * b * d^3 → x ∈ fourRows N 1) ∧
    ((b:ℝ) * c * d^3 < radius N → radius N ≤ (a:ℝ) * c * d^3 → x ∈ fourRows N 2) := by
  have hs : (factors N x).card = 4 :=
    card_eq_four.mpr ⟨a,b,c,d,hba.ne',(hcb.trans hba).ne',
      ((hdc.trans hcb).trans hba).ne',hcb.ne',(hdc.trans hcb).ne',hdc.ne',hf⟩
  have ht := four hn (mem_sdiff.mp hx).1 hf hdc hcb hba hw
  rw [pointwise hn (mem_sdiff.mp hx).1,complete_small hn hs.le] at ht
  unfold hit at ht
  constructor
  · intro hac hab
    have hbc : (b:ℝ) * c * d^3 < radius N := lt_of_le_of_lt (by gcongr) hac
    refine mem_filter.mpr ⟨hx,hs,?_⟩
    rw [ite_eq_left hab,ite_eq_right hac.not_ge,ite_eq_right hbc.not_ge] at ht
    norm_num at ht
    exact_mod_cast ht
  · intro hbc hac
    have hab : radius N ≤ (a:ℝ) * b * d^3 := hac.trans (by gcongr)
    refine mem_filter.mpr ⟨hx,hs,?_⟩
    rw [ite_eq_left hab,ite_eq_left hac,ite_eq_right hbc.not_ge] at ht
    norm_num at ht
    exact_mod_cast ht

#print axioms four_cases

/-- The exact increment to the Overlap93 limit. It is nonnegative for
every N above threshold. The row estimate is maximized only against
counts of still-unmarked prefixes. -/
def increment (N : ℕ) := bonus N - Overlap93.rest N

theorem increment_nn (hn : threshold ≤ N) : 0 ≤ increment N := sub_nonneg.mpr (bonus_ge hn)

theorem bound (hn : threshold ≤ N) (he : Even N) :
    B90N09.primeMass N + Overlap93.recovered N + increment N ≤
      A90N09.Joint.mass N * (box N).card + (1/10^38 + 1/10^99) * H N := by
  have h : mass N = B90N03.negative N + B90N03.falsePlus N + B90N09.primeMass N :=
    B90N03.rough_eq N
  unfold Overlap93.recovered increment
  linarith only [h,bonus_le hn he,A93N08.unused_le hn,(abs_le.mp (A93N19.exact_total hn he)).2]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Overlap93.limit N + increment N - A90N09.Joint.mass N * (box N).card) / 2 <
      (D b170 N:ℝ) := by
  unfold Overlap93.limit
  linarith only [bound hn he,Best93.signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : A90N09.Joint.mass N * (box N).card ≤ Overlap93.limit N + increment N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [margin hn he,h]

/-- Each ceiling must fail at the same hypothetical counterexample. -/
theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Overlap93.limit N + increment N < A90N09.Joint.mass N * (box N).card ∧
    Close93.fourth N + Overlap93.rest N + increment N < A90N09.Coupled.pairWave N 4 := by
  refine ⟨lt_of_not_ge (fun h ↦ (point hn he h).not_ge hd),?_⟩
  unfold increment
  have h := wave hn he
  unfold Close86.gap at h
  linarith only [h,hd]

#print axioms increment_nn
#print axioms bound
#print axioms margin
#print axioms point
#print axioms forced

end Article169.A94N08
