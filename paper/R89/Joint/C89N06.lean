import Close88
import A88N05

/-! R89. A bad complement supplies both orientations in the prime band.
Small complements and prime squares are charged separately. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
open scoped Classical
namespace Article169.C89N06
open Finset Real
open A88N05 (abovePrimes survivors)
variable {N : ℕ}

private lemma tiny_log (hn : threshold ≤ N) :
    0 < Sector.tiny N ∧
    (1 - 47647/1399996000) * log N ≤ log (Sector.tiny N) := by
  have hN := zero_lt_one.trans (show (1 : ℝ) < N by exact_mod_cast (above hn))
  have hL := Sector.at_tower hn
  have hpos : 0 < 1 + log N := by linarith only [hL]
  unfold Sector.tiny
  refine ⟨div_pos hN (pow_pos hpos _), ?_⟩
  rw [log_div hN.ne' (pow_pos hpos 12).ne', log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Sector.log_cut hL]

/-- Even the full prime-square diagonal fits inside the small-complement
budget in cardinality, since the square roots are at most N^(1/2). -/
theorem diagonal (hn : threshold ≤ N) :
    ((Q06.diagonal N).card : ℝ) ≤ H N / 10^150 := by
  obtain ⟨ht,hl⟩ := tiny_log hn
  have hN := zero_lt_one.trans (show (1 : ℝ) < N by exact_mod_cast (above hn))
  have hs : (N : ℝ) ≤ (Sector.tiny N)^2 := by
    rw [← log_le_log_iff hN (pow_pos ht _), log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [hl, log_natCast_nonneg N]
  have hr : (Nat.sqrt N : ℝ)^2 ≤ (N : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le N
  exact (Nat.cast_le.mpr (Q06.card_le_sqrt N)).trans
    (((sq_le_sq₀ (Nat.cast_nonneg _) ht.le).mp (hr.trans hs)).trans (Sector.tiny_bound hn))

/-- Strictness comes from the bad-pair inequality, even at equality
in the logarithmic comparison of the two exponents. -/
private lemma strict_cut (hn : threshold ≤ N) {a b : ℝ} (hb : 0 ≤ b)
    (hgap : (1+b) * a * log N ≤ b * log (Sector.tiny N))
    {r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hbad : (q : ℝ)^b < (r : ℝ)) (hbig : Sector.tiny N < (r : ℝ)*q) :
    (N : ℝ)^a < (r : ℝ) := by
  have hN := zero_lt_one.trans (show (1 : ℝ) < N by exact_mod_cast (above hn))
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hw := log_lt_log (rpow_pos_of_pos hq' _) hbad
  rw [log_rpow hq'] at hw
  have hm := log_lt_log (tiny_log hn).1 hbig
  rw [log_mul hr'.ne' hq'.ne'] at hm
  rw [← log_lt_log_iff (rpow_pos_of_pos hN _) hr', log_rpow hN]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1 + b by positivity)
  linarith only [hgap, mul_le_mul_of_nonneg_left hm.le hb, hw]

/-- Swapping coordinates injects the strictly increasing pairs into the
complementary half. No diagonal pair is counted twice. -/
theorem two_orientations (S : Finset ℕ) (N : ℕ) :
    2 * ((survivors S S N).filter fun x => x.1 < x.2).card ≤
      (survivors S S N).card := by
  let T := survivors S S N
  let f := fun x : ℕ × ℕ => x.1 < x.2
  have h : (T.filter f).card ≤ (T.filter fun x => ¬ f x).card := by
    apply card_le_card_of_injOn Prod.swap
    · rintro ⟨r,q⟩ hx
      obtain ⟨hx,hrq⟩ := mem_filter.mp hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      obtain ⟨hx,hprod⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      change r < q at hrq
      change r * q ≤ N at hprod
      change (N - r * q).Prime at hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hq,hr⟩,?_⟩,?_⟩, not_lt.mpr hrq.le⟩
      · change q * r ≤ N
        rwa [Nat.mul_comm]
      · change (N - q * r).Prime
        rwa [Nat.mul_comm]
    intro x _ y _ hxy
    simpa only [Prod.swap_swap] using congrArg Prod.swap hxy
  rw [two_mul]
  exact (Nat.add_le_add_left h _).trans_eq (card_filter_add_card_filter_not (s := T) f)

/-- Exact natural-number comparison before absorbing the two exceptions. -/
theorem count_nat (hn : threshold ≤ N) {a b : ℝ} (hb : 0 ≤ b)
    (hgap : (1+b) * a * log N ≤ b * log (Sector.tiny N)) :
    2 * Article169.B b N ≤
      (survivors (abovePrimes N a) (abovePrimes N a) N).card +
        2 * (Q18.u N).card + 2 * (Q06.diagonal N).card := by
  let S := abovePrimes N a
  let T := (survivors S S N).filter fun x => x.1 < x.2
  have sub : ((primes N).filter fun p => Bad b (N-p)) ⊆
      (T.image (C86N05.rem N) ∪ Q18.u N) ∪ Q06.diagonal N := by
    intro p hp
    obtain ⟨hp,r,q,hr,hq,hle,heq,hbad⟩ := mem_filter.mp hp
    by_cases hsmall : ((N-p : ℕ) : ℝ) ≤ Sector.tiny N
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hsmall⟩))
    rcases hle.eq_or_lt with h|h
    · subst q
      exact mem_union_right _ (mem_filter.mpr ⟨hp,r,hr,heq⟩)
    have hbig := lt_of_not_ge hsmall
    rw [heq, Nat.cast_mul] at hbig
    have hcut := strict_cut hn hb hgap hr hq hbad hbig
    have hprod : r * q ≤ N := heq.symm.trans_le (Nat.sub_le N p)
    have hqn : q ≤ N := (Nat.le_mul_of_pos_left q hr.pos).trans hprod
    have hrS : r ∈ S := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (hle.trans hqn)),hr,hcut⟩
    have hqS : q ∈ S := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),hq,hcut.trans_le (Nat.cast_le.mpr hle)⟩
    have hback : C86N05.rem N (r,q) = p := by
      change N - r * q = p
      rw [← heq, Nat.sub_sub_self (mem_range.mp (mem_filter.mp hp).1).le]
    have hpair : (r,q) ∈ T := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hrS,hqS⟩,hprod⟩,?_⟩,h⟩
      rw [hback]
      exact (mem_filter.mp hp).2
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(r,q),hpair,hback⟩))
  have hc : Article169.B b N ≤ T.card + (Q18.u N).card + (Q06.diagonal N).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)) le_rfl))
  have ht : 2 * T.card ≤ (survivors S S N).card := two_orientations S N
  have hc' := Nat.mul_le_mul_left 2 hc
  rw [Nat.mul_add, Nat.mul_add] at hc'
  exact hc'.trans (Nat.add_le_add (Nat.add_le_add ht le_rfl) le_rfl)

/-- The exact cutoff condition retains the dependence on N. -/
theorem bridge_log (hn : threshold ≤ N) {a b : ℝ} (hb : 0 ≤ b)
    (hgap : (1+b) * a * log N ≤ b * log (Sector.tiny N)) :
    2 * (Article169.B b N : ℝ) ≤
      ((survivors (abovePrimes N a) (abovePrimes N a) N).card : ℝ) + H N / 10^100 := by
  have hc := Nat.cast_le (α := ℝ) |>.mpr (count_nat hn hb hgap)
  push_cast at hc
  linarith only [hc, Q18.card_u_le hn, diagonal hn, P13.hpos (above hn)]

/-- A uniform numerical gap that suffices starting at the project threshold. -/
theorem bridge_scaled (hn : threshold ≤ N) {a b : ℝ} (hb : 0 ≤ b)
    (hgap : (1+b) * a ≤ b * (1 - 47647/1399996000)) :
    2 * (Article169.B b N : ℝ) ≤
      ((survivors (abovePrimes N a) (abovePrimes N a) N).card : ℝ) + H N / 10^100 := by
  apply bridge_log hn hb
  refine (mul_le_mul_of_nonneg_right hgap (log_natCast_nonneg N)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (tiny_log hn).2 hb

/-- The R89 bridge at the fixed exponents. The estimate also holds for odd N. -/
theorem bridge (hn : threshold ≤ N) (he : Even N) :
    2 * (Article169.B (962/1000) N : ℝ) ≤
      ((A88N05.survivors (A88N05.abovePrimes N (0.49 : ℝ))
        (A88N05.abovePrimes N (0.49 : ℝ)) N).card : ℝ) + H N / 10^100 := by
  have _ := he  -- Retain the common even-N interface for R89.
  exact bridge_scaled hn (by norm_num) (by norm_num)

#print axioms diagonal
#print axioms two_orientations
#print axioms count_nat
#print axioms bridge_log
#print axioms bridge_scaled
#print axioms bridge
end Article169.C89N06
