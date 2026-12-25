import Article169.Sector
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Article169.Sector

def high (m : ℕ) (N : ℕ) : Prop :=
  ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ m = r*q ∧ (q:ℝ)^b170 < (r:ℝ) ∧
    0.41175 * Real.log N < Real.log r

def highB (N : ℕ) : ℕ := ((primes N).filter (fun p => high (N-p) N)).card
def tiny (N : ℕ) : ℝ := N / (1 + Real.log N)^12

theorem cn (N : ℕ) : (65:ℝ)/100 < CN N := by
  apply lt_of_lt_of_le P13.c2
  have hp : 0 ≤ C2 := le_trans (by norm_num) P13.c2.le
  unfold CN
  apply le_mul_of_one_le_right hp
  suffices hx : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
      (1:ℝ) ≤ ∏ p ∈ s, ((p:ℝ)-1)/((p:ℝ)-2) from
    hx _ (fun _ h => (Finset.mem_filter.mp h).2)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hm ih =>
    intro hv
    rw [Finset.prod_insert hm]
    have h : (2:ℝ) < p := by exact_mod_cast hv p (Finset.mem_insert_self _ _)
    exact one_le_mul_of_one_le_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
      (ih fun r hr => hv r (Finset.mem_insert_of_mem hr))

theorem tiny_bound {N : ℕ} (hn : threshold ≤ N) :
    tiny N ≤ H N / 10^150 := by
  have h := at_tower hn
  have hp : 0 < Real.log N := by linarith
  have hpow : (10:ℝ)^160 ≤ (Real.log N)^10 := by
    exact le_trans (by norm_num : (10:ℝ)^160 ≤ (10^16:ℝ)^10)
      (pow_le_pow_left₀ (by norm_num) h 10)
  have h10 : (10:ℝ)^150 ≤ CN N * (Real.log N)^10 :=
    le_trans (by norm_num : (10:ℝ)^150 ≤ 65/100 * 10^160)
      (mul_le_mul (cn N).le hpow (by norm_num) (by linarith [cn N]))
  unfold tiny H
  rw [div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (N:ℝ) * (Real.log N)^2 * (10:ℝ)^150 := by ring
    _ ≤ (N:ℝ) * (Real.log N)^2 * (CN N * (Real.log N)^10) :=
      mul_le_mul_of_nonneg_left h10 (by positivity)
    _ = CN N * N * (Real.log N)^12 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (by linarith) _)
      (mul_nonneg (le_trans (by norm_num) (cn N).le) (Nat.cast_nonneg _))

theorem reduction {N : ℕ} (hn : threshold ≤ N) :
    (B b170 N:ℝ) ≤ (highB N:ℝ) + H N / 10^150 := by
  let s := (primes N).filter fun p => Bad b170 (N-p)
  let t := (primes N).filter fun p => high (N-p) N
  let u := s \ t
  have hsmall (p : ℕ) (hp : p ∈ u) : p < N ∧ ((N-p:ℕ):ℝ) ≤ tiny N := by
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hmem,r,q,hr,hq,hord,he,hb⟩ := Finset.mem_filter.mp hs
    have hle : Real.log r ≤ 0.41175 * Real.log N := by
      by_contra! h
      exact ht (Finset.mem_filter.mpr ⟨hmem,r,q,hr,hq,hord,he,hb,h⟩)
    refine ⟨(Finset.mem_range.mp (Finset.mem_filter.mp hmem).1), ?_⟩
    rw [he,Nat.cast_mul]
    exact (low hr hq hn hb hle).le
  have hcard : u.card ≤ (Finset.Icc 1 ⌊tiny N⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      obtain ⟨hl,hu⟩ := hsmall p hp
      exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt hl, Nat.le_floor hu⟩
    · intro p hp q hq he
      have hp' := (hsmall p hp).1
      have hq' := (hsmall q hq).1
      change N-p = N-q at he
      omega
  rw [Nat.card_Icc] at hcard
  have hcount : s.card ≤ t.card + ⌊tiny N⌋₊ := by
    have ha := Finset.card_le_card (show s ⊆ t ∪ u from by
      intro p hp
      by_cases ht : p ∈ t
      · exact Finset.mem_union_left _ ht
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp,ht⟩))
    have hb := Finset.card_union_le t u
    omega
  have hpos : 0 ≤ tiny N := by unfold tiny; positivity
  have h' : (s.card:ℝ) ≤ (t.card:ℝ) + (⌊tiny N⌋₊:ℝ) := by exact_mod_cast hcount
  exact le_trans h' (add_le_add le_rfl (le_trans (Nat.floor_le hpos) (tiny_bound hn)))

end Article169.Sector
