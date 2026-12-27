import Nero74

/-! Retain the lower endpoint for the prime quotient before the ordered
projection. The discarded short complements need not satisfy the cut. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.Side75A03
open Finset Real Sift Base59 Charge55 R70A01
open private Article169.R70A01.primes from R70A01
open private Article169.Panel74.three from Panel74
open private Article169.R66A12.row Article169.R66A12.row_sum from R66A12
open private Article169.R70A04.four Article169.R70A04.top from R70A04
variable {N p : ℕ} {x : ℕ × ℕ}

def third (N : ℕ) (x : ℕ × ℕ) (p : ℕ) := (N-p) / (x.1*x.2)

/-- Exact logarithmic cutoff from Sector.tiny, retaining dependence on N. -/
def floorExp (N : ℕ) : ℝ := 1 - 12 * log (1 + log N) / log N

theorem floor_lt (hn : threshold ≤ N) (hc : p ∈ Base57.clean N) :
    floorExp N < V04.size N (N-p) := by
  have hpos : 0 < log N := by linarith only [Sector.at_tower hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  obtain ⟨hv,he⟩ := mem_inter.mp hc
  have ht := (Exceptions.conditions he (mem_filter.mp hv).2).2.2.2.1
  unfold Sector.tiny at ht
  have hl := log_lt_log (by positivity) ht
  rw [log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat] at hl
  rw [floorExp,V04.size,show (1:ℝ) - 12 * log (1 + log N) / log N = (log N - 12 * log (1 + log N)) / log N by rw [sub_div,div_self hpos.ne']]
  exact div_lt_div_of_pos_right hl hpos

/-- The tangent estimate of R64A07 applied to the endpoint itself. -/
theorem floor_gt (hn : threshold ≤ N) : 1 - 45 / 10^15 < floorExp N := by
  have hL := Sector.at_tower hn
  have hpos : 0 < log N := by linarith only [hL]
  have h := log_le_sub_one_of_pos
    (div_pos (show 0 < 1 + log N by positivity) (by norm_num : (0:ℝ) < 2^53))
  rw [log_div (by positivity) (by norm_num), log_pow, Nat.cast_ofNat] at h
  unfold floorExp
  exact sub_lt_sub_left ((div_lt_iff₀ hpos).mpr (by linarith only [h,hL,log_two_lt_d9])) 1

theorem geometry (hx : x ∈ panel N) (hp : p ∈ BP03.orderedHits N x) :
    V04.size N (N-p) = level N x + V04.size N (third N x p) ∧
    V04.size N x.2 < V04.size N (third N x p) := by
  obtain ⟨hr,hs,hu,hne⟩ := Article169.R70A01.primes (mem_filter.mp hx).1
  obtain ⟨ha,ho⟩ := mem_filter.mp hp
  have hd := (mem_filter.mp (mem_filter.mp ha).1).2
  rw [modulus,prod_pair hne] at hd
  have he : N-p = x.1*x.2*third N x p := (Nat.mul_div_cancel' hd).symm
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hs.one_lt.trans hu)
  have r0 : (0:ℝ) < x.1 := by exact_mod_cast hr.pos
  have s0 : (0:ℝ) < x.2 := by exact_mod_cast hs.pos
  change x.2 < third N x p at ho
  have sq : (x.2:ℝ) < third N x p := by exact_mod_cast ho
  constructor
  · unfold level V04.size
    rw [he,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (s0.trans sq).ne',
      log_mul r0.ne' s0.ne',add_div,add_div]
  · exact div_lt_div_of_pos_right (log_lt_log s0 sq) hl

/-- At fixed anchor the bound rises with distance from the balancing point. -/
theorem lower_of_mass (hx : x ∈ panel N) (hp : p ∈ BP03.orderedHits N x)
    {c : ℝ} (hc : c < V04.size N (N-p)) :
    c - V04.size N x.1 + |2 * level N x - V04.size N x.1 - c| <
      2 * V04.size N (third N x p) := by
  obtain ⟨he,ho⟩ := geometry hx hp
  unfold level at he ⊢
  rw [← lt_sub_iff_add_lt',abs_lt]
  constructor <;> linarith only [hc,he,ho]

theorem cut_order (hn : threshold ≤ N) (hx : x ∈ panel N)
    (hp : p ∈ BP03.orderedHits N x) (hc : p ∈ Base57.clean N) :
    1 - 1 / 18384000 - V04.size N x.1 +
      |2 * level N x - V04.size N x.1 - (1 - 1 / 18384000)| <
      2 * V04.size N (third N x p) :=
  lower_of_mass hx hp (Band59.cut hn hc)

def edge (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  max (V04.size N x.2) (floorExp N - level N x)

theorem edge_eq (N : ℕ) (x : ℕ × ℕ) :
    2 * edge N x = floorExp N - V04.size N x.1 +
      |2 * level N x - V04.size N x.1 - floorExp N| := by
  unfold edge level
  rcases le_total (V04.size N x.2) (floorExp N - (V04.size N x.1 + V04.size N x.2)) with h|h
  · rw [max_eq_right h,abs_of_nonpos (by linarith only [h])]
    ring
  · rw [max_eq_left h,abs_of_nonneg (by linarith only [h])]
    ring

theorem edge_lower (hn : threshold ≤ N) (hx : x ∈ panel N)
    (hp : p ∈ BP03.orderedHits N x) (hc : p ∈ Base57.clean N) :
    edge N x < V04.size N (third N x p) := by
  have h := lower_of_mass hx hp (floor_lt hn hc)
  rw [← edge_eq] at h
  linarith only [h]

theorem edge_gap (hn : threshold ≤ N) (x : ℕ × ℕ) :
    0.4474999999999775 + (0.105 - V04.size N x.1) / 2 +
      |2 * level N x - V04.size N x.1 - floorExp N| / 2 < edge N x := by
  linarith only [edge_eq N x,floor_gt hn]

def hits (N : ℕ) (x : ℕ × ℕ) :=
  (BP03.orderedHits N x).filter fun p ↦ edge N x < V04.size N (third N x p)

def actual (N : ℕ) (x : ℕ × ℕ) : ℝ := (hits N x).card

theorem actual_le (N : ℕ) (x : ℕ × ℕ) : actual N x ≤ BP03.orderedActual N x :=
  Nat.cast_le.mpr (card_le_card (filter_subset _ _))

def tail (N : ℕ) := ∑ x ∈ panel N with ¬ V04.size N x.2 < 0.1165,
  Panel74.residue N x * actual N x

theorem tail_le (N : ℕ) : tail N ≤ Panel74.tail N :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (actual_le N x) (le_max_left _ _)

/- The clean restriction must be used *before* passing from active rank
three to all ordered hits. Adapt Panel74.common at that inclusion. -/
open Panel74
theorem common (hn : threshold ≤ N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + surplus N + unused N ≤
      R66A12.bill N (R70A04.price N) + ∑ x ∈ panel N, residue N x * actual N x := by
  have h := sum_le_sum (s := active N 3) (fun _ hp ↦ Article169.Panel74.three hn hp)
  rw [sum_add_distrib,← R66A11.rankWeight,sum_comm (s := active N 3) (t := panel N)] at h
  have hw : (∑ x ∈ panel N, ∑ p ∈ active N 3,
      if p ∈ BP03.orderedHits N x then residue N x else 0) ≤
      ∑ x ∈ panel N, residue N x * actual N x := by
    refine sum_le_sum fun x hx ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (le_max_left _ _)
    intro p hp
    obtain ⟨ha,ho⟩ := mem_filter.mp hp
    have hc := (mem_filter.mp (mem_filter.mp (R64A06.active_positive ha)).1).1
    exact mem_filter.mpr ⟨ho,edge_lower hn hx ho hc⟩
  have hd := sum_le_sum (s := active N 4) (fun _ hp ↦ Article169.R70A04.four hp)
  rw [sum_add_distrib,← R66A11.rankWeight] at hd
  have hs : R66A13.both N ⊆ V20.survivors N := by
    intro p hp
    have ha : p ∈ BQ19.positive N := (mem_union.mp hp).elim
      R64A06.active_positive R64A06.active_positive
    exact (mem_inter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have ht : unused N = R66A12.bill N (R70A04.price N) -
      ∑ p ∈ R66A13.both N, Article169.R66A12.row N p (R70A04.price N) := by
    rw [unused,sum_sdiff_eq_sub hs,Article169.R66A12.row_sum]
  rw [R66A13.split_both] at ht
  unfold surplus
  linarith only [h,hw,hd,ht]

theorem priced (hn : threshold ≤ N) (he : Even N) :
    R66A11.rankWeight N 3 + R66A11.rankWeight N 4 + surplus N + unused N ≤
      R66A12.bill N (R70A04.price N) + 0.006386817154118 * H N +
      (41/566) * totalErr N + tail N := by
  have h := common hn
  rw [← sum_filter_add_sum_filter_not (panel N) (fun x => V04.size N x.2 < 0.1165)] at h
  have hl : (∑ x ∈ panel N with V04.size N x.2 < 0.1165,
      residue N x * actual N x) ≤
      (41/630) * (0.098138897734 * H N + (315/283) * totalErr N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (low_actual hn he) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul (small hn (mem_filter.mp hx).1 (mem_filter.mp hx).2)
      ((actual_le N x).trans ((BP03.orderedActual_le_primeActual N x).trans (BP03.primeActual_le_actual N x)))
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (fee_bounds (mem_filter.mp hx).1).1)
  unfold tail
  linarith only [hl,h,P13.hpos (above hn)]

def cost (N : ℕ) : ℝ := R66A12.bill N (R70A04.price N) + tail N

theorem cost_le (N : ℕ) : cost N ≤ Reduction74.cost N :=
  add_le_add le_rfl (tail_le N)

theorem price (hn : threshold ≤ N) (he : Even N) :
    Rank70.debit N ≤ cost N + 0.005440019503287 * H N +
      (41/566 + 589/2547) * totalErr N := by
  have hs : 0 ≤ Panel74.surplus N := sum_nonneg fun _ hp ↦ (R70A04.surplus_pos hp).le
  unfold cost
  linarith only [Rank70.debit_le hn, priced hn he, Refund74.analytic hn he, hs]

theorem lower (hn : threshold ≤ N) (he : Even N) {b : ℝ} (hb : Band59.index ≤ b) :
    0.618009938623125 * H N + 0.62664536575309 * (H N / Real.log N) -
      (34.7307399 + 41/566 + 589/2547) * totalErr N - cost N < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [Count74.short hn he, price hn he]

/-- An explicit pair of prime tests, with no survivor or clean predicate.
Primality of the natural difference forces r*s*q < N. -/
def qRows (N : ℕ) (x : ℕ × ℕ) : Finset ℕ :=
  (Article169.primes N).filter fun q ↦ ¬ q ∣ N ∧
    (N:ℝ) ^ edge N x < q ∧ (N - x.1*x.2*q).Prime

variable {q : ℕ}

theorem edge_iff (hx : x ∈ panel N) (hq : q.Prime) :
    (N:ℝ) ^ edge N x < q ↔ edge N x < V04.size N q := by
  obtain ⟨_,hs,hu,_⟩ := Article169.R70A01.primes (mem_filter.mp hx).1
  have hN : (1:ℝ) < N := by exact_mod_cast hs.one_lt.trans hu
  rw [V04.size,lt_div_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
    log_lt_log_iff (rpow_pos_of_pos (zero_lt_one.trans hN) _) (by exact_mod_cast hq.pos)]

private theorem forward (hx : x ∈ panel N) (hp : p ∈ hits N x) :
    third N x p ∈ qRows N x ∧ N - x.1*x.2*third N x p = p := by
  obtain ⟨ho,he⟩ := mem_filter.mp hp
  obtain ⟨ha,hq⟩ := mem_filter.mp (mem_filter.mp ho).1
  obtain ⟨hv,hd⟩ := mem_filter.mp ha
  have hpool := (mem_filter.mp hv).1
  obtain ⟨hpN,hpr⟩ := mem_filter.mp (mem_filter.mp hpool).1
  have hlt := mem_range.mp hpN
  rw [modulus,prod_pair (Article169.R70A01.primes (mem_filter.mp hx).1).2.2.2] at hd
  have eq : x.1*x.2*third N x p = N-p := Nat.mul_div_cancel' hd
  have hsub : N - x.1*x.2*third N x p = p := by rw [eq,Nat.sub_sub_self hlt.le]
  have hdq : third N x p ∣ N-p := eq ▸ dvd_mul_left _ _
  have hu := (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdq).trans_lt
    (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hu,hq⟩,
    F11.not_dvd_of_hit hpool hq hdq,(edge_iff hx hq).mpr he,hsub.symm ▸ hpr⟩,hsub⟩

private theorem backward (hx : x ∈ panel N) (hq : q ∈ qRows N x) :
    N - x.1*x.2*q ∈ hits N x ∧ third N x (N - x.1*x.2*q) = q := by
  obtain ⟨hq',hnq,he,hp⟩ := mem_filter.mp hq
  have pq := (mem_filter.mp hq').2
  have hm := (mem_filter.mp hx).1
  obtain ⟨pr,ps,hu,hne⟩ := Article169.R70A01.primes hm
  obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hm).1
  have hlt : x.1*x.2*q < N := by have := hp.pos; omega
  have eq := Nat.sub_sub_self hlt.le
  have ht : third N x (N - x.1*x.2*q) = q := by
    rw [third,eq,Nat.mul_div_cancel_left _ (Nat.mul_pos pr.pos ps.pos)]
  have hslo : shifted ≤ V04.size N x.2 := (V04.mem_band.mp hs).2.2.1
  have hqlo := (edge_iff hx pq).mp he
  have hslog : V04.size N x.2 < V04.size N q := (le_max_left _ _).trans_lt hqlo
  have hslt : x.2 < q := by
    have hl := log_pos (show (1:ℝ) < N by exact_mod_cast ps.one_lt.trans hu)
    have h := (div_lt_div_iff_of_pos_right hl).mp hslog
    exact_mod_cast (log_lt_log_iff (by exact_mod_cast ps.pos : (0:ℝ) < x.2)
      (by exact_mod_cast pq.pos : (0:ℝ) < q)).mp h
  have hc : 1 < N - (N - x.1*x.2*q) := by
    rw [eq]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le pr.one_lt ps.one_le) pq.one_le
  have classify (t : ℕ) (hpr : t.Prime) (hd : t ∣ x.1*x.2*q) :
      t = x.1 ∨ t = x.2 ∨ t = q := by
    rw [hpr.dvd_mul,hpr.dvd_mul,Nat.prime_dvd_prime_iff_eq hpr pr,
      Nat.prime_dvd_prime_iff_eq hpr ps,Nat.prime_dvd_prime_iff_eq hpr pq,or_assoc] at hd
    exact hd
  have hpool : N - x.1*x.2*q ∈ pool N := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.sub_lt
      ((Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pq.pos).trans hlt)
      (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pq.pos)),hp⟩,hc,?_⟩
    intro hd
    have hd' := Nat.dvd_sub hd (dvd_refl (N - x.1*x.2*q))
    rw [eq] at hd'
    rcases classify _ hp hd' with h|h|h
    · exact (mem_filter.mp (mem_filter.mp hr).1).2 (h ▸ hd)
    · exact (V04.mem_band.mp hs).2.1 (h ▸ hd)
    · exact hnq (h ▸ hd)
  have hv : N - x.1*x.2*q ∈ V20.survivors N := by
    refine mem_filter.mpr ⟨hpool,hc,fun t h ↦ ?_⟩
    rw [eq] at h
    rcases classify _ (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h) with
      rfl|rfl|rfl
    · exact (BM19.band_size hr).1
    · exact le_trans (by norm_num [shifted]) hslo
    · exact le_trans (by norm_num [shifted]) (hslo.trans hslog.le)
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,?_⟩,
    ?_⟩,?_⟩,?_⟩,ht⟩
  · rw [modulus,prod_pair hne,eq]
    exact dvd_mul_right _ _
  · rw [eq,Nat.mul_div_cancel_left _ (Nat.mul_pos pr.pos ps.pos)]; exact pq
  · rw [eq,Nat.mul_div_cancel_left _ (Nat.mul_pos pr.pos ps.pos)]; exact hslt
  · rw [ht]; exact hqlo

theorem switch (hx : x ∈ panel N) : actual N x = ((qRows N x).card : ℝ) := by
  unfold actual
  congr 1
  exact card_bij' (fun p _ ↦ third N x p) (fun q _ ↦ N - x.1*x.2*q)
    (fun _ hp ↦ (forward hx hp).1) (fun _ hq ↦ (backward hx hq).1)
    (fun _ hp ↦ (forward hx hp).2) (fun _ hq ↦ (backward hx hq).2)

/-- A proposed upper endpoint t for q imposes an open interval on the
modulus exponent and removes anchors of exponent at most floorExp - 2*t. -/
theorem confinement (hx : x ∈ panel N) (hq : q ∈ qRows N x)
    {t : ℝ} (ht : V04.size N q ≤ t) :
    floorExp N - t < level N x ∧ level N x < V04.size N x.1 + t ∧
      floorExp N - 2*t < V04.size N x.1 := by
  obtain ⟨hm,_,he,_⟩ := mem_filter.mp hq
  have h := ((edge_iff hx (mem_filter.mp hm).2).mp he).trans_le ht
  obtain ⟨ha,hb⟩ := max_lt_iff.mp h
  unfold level at hb ⊢
  exact ⟨by linarith only [hb],by linarith only [ha],by linarith only [ha,hb]⟩

/-- On the complement of the BV slice the residual is exactly one. -/
theorem high_switch (hx : x ∈ panel N) (hu : modulus {x.1,x.2} ∉ Wider51.slice N) :
    0.1165 ≤ V04.size N x.2 ∧
    residue N x * actual N x = ((qRows N x).card : ℝ) := by
  have hl : 0.4999 ≤ level N x := le_of_not_gt fun h ↦ hu (slice hx h)
  have h1 := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2
  have hf : R70A01.fee N x = 1 := (fee_bounds hx).2.eq_or_lt.resolve_right fun h ↦
    hl.not_gt (lt_trans ((modulus_iff hx _).mp (small_modulus hx h)) (by norm_num))
  unfold level at hl
  have hz : R70A04.price N x ≤ 0 := by
    by_contra! hp
    have hh := Article169.R70A04.top N x.1 x.2 hp
    linarith only [hh,h1,hl]
  have hd : 0 < 0.178 + V04.size N x.1 :=
    add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
  have he : R70A04.price N x = 0 := le_antisymm hz (div_nonneg (le_max_left _ _) hd.le)
  refine ⟨by linarith only [h1,hl],?_⟩
  rw [Panel74.residue,hf,he,sub_zero,max_eq_right zero_le_one,one_mul,switch hx]

/-- The high part is a sum over prime q with the explicit, strict lower
endpoint N^edge; the rank-four price no longer occurs in this part. -/
theorem tail_split (N : ℕ) :
    tail N =
      (∑ x ∈ panel N with modulus {x.1,x.2} ∈ Wider51.slice N ∧ ¬ V04.size N x.2 < 0.1165,
        residue N x * actual N x) +
      ∑ x ∈ panel N with modulus {x.1,x.2} ∉ Wider51.slice N, ((qRows N x).card : ℝ) := by
  unfold tail
  rw [← sum_filter_add_sum_filter_not _ (fun x => modulus {x.1,x.2} ∈ Wider51.slice N)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [filter_filter]
    simp only [and_comm]
  · refine sum_congr ?_ ?_
    · ext x
      simp only [mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,(high_switch h.1 h.2).1.not_gt⟩,h.2⟩⟩
    · intro x hx
      exact (high_switch (mem_filter.mp hx).1 (mem_filter.mp hx).2).2

#print axioms cut_order
#print axioms edge_lower
#print axioms edge_gap
#print axioms confinement
#print axioms switch
#print axioms high_switch
#print axioms tail_split
#print axioms cost_le
#print axioms lower

/-- The physical lower endpoint: for a prime q, the logarithmic test
is exactly the intersection of the order and the original tiny cut. -/
theorem edge_size_iff (hx : x ∈ panel N) (hq : q.Prime) :
    (N:ℝ) ^ edge N x < q ↔
      max (x.2:ℝ) (Sector.tiny N / ((x.1:ℝ)*x.2)) < q := by
  obtain ⟨hr,hs,hu,_⟩ := Article169.R70A01.primes (mem_filter.mp hx).1
  have hN : (1:ℝ) < N := by exact_mod_cast hs.one_lt.trans hu
  have hl := log_pos hN
  have hn := zero_lt_one.trans hN
  have ha : (0:ℝ) < x.1 := by exact_mod_cast hr.pos
  have hb : (0:ℝ) < x.2 := by exact_mod_cast hs.pos
  have hc : (0:ℝ) < q := by exact_mod_cast hq.pos
  have ht : 0 < Sector.tiny N := by unfold Sector.tiny; positivity
  rw [edge_iff hx hq,edge,max_lt_iff,max_lt_iff]
  refine and_congr ?_ ?_
  · rw [V04.size,V04.size,div_lt_div_iff_of_pos_right hl,log_lt_log_iff hb hc]
  · rw [← log_lt_log_iff (div_pos ht (mul_pos ha hb)) hc,
      log_div ht.ne' (mul_pos ha hb).ne',log_mul ha.ne' hb.ne',
      Sector.tiny,log_div hn.ne' (by positivity),log_pow,Nat.cast_ofNat,
      floorExp,level,V04.size,V04.size,V04.size]
    field_simp

theorem third_gap (hn : threshold ≤ N) (hx : x ∈ panel N) (hq : q ∈ qRows N x) :
    0.4474999999999775 + (0.105 - V04.size N x.1) / 2 +
      |2 * level N x - V04.size N x.1 - floorExp N| / 2 < V04.size N q := by
  obtain ⟨hm,_,he,_⟩ := mem_filter.mp hq
  exact (edge_gap hn x).trans ((edge_iff hx (mem_filter.mp hm).2).mp he)

#print axioms edge_size_iff
#print axioms third_gap
end Article169.Side75A03
