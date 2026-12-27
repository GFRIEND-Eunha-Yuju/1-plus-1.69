import Route60.Pool60
import Article169.V16
import Article169.Z18

/-! Sharp support bounds for the nineteen charged intervals.  The upper
bound counts prime summands, with separate multiplicities for overlaps.
The examples test the actual clean live set at unbounded even arguments. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 10001
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000
open scoped Classical
namespace Article169.R64A14
open Tables Pricing Angle Finset Real
open private Article169.V16.live_three from Article169.V16

private def exponent (i : ℕ) := cuts.getD i 0 / 183840 + 2

private theorem grid_margin : ∀ i : Fin 19,
    2600 ≤ exponent i.val ∧ exponent i.val ≤ 2800 ∧
    cuts.getD i.val 0 * 10001 ≤ exponent i.val * 1838400000 ∧
    (exponent i.val + 1) * 1838400000 < cuts.getD (i.val+1) 0 * 10000 ∧
    0 < penalties.getD i.val 0 := by decide +kernel

private theorem log_lower {T n q : ℕ} (hT : 0 < T) (h : T^n ≤ q) :
    (n : ℝ) * log T ≤ log q := by
  rw [← log_pow]
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  exact log_le_log (by positivity) (by exact_mod_cast h)

private theorem log_upper {T n q : ℕ} (hq : 0 < q) (h : q ≤ T^n) :
    log q ≤ (n : ℝ) * log T := by
  rw [← log_pow]
  exact log_le_log (by exact_mod_cast hq) (by exact_mod_cast h)

/-- Leave a full power of T for the constants in Bertrand's intervals. -/
private theorem in_slot {T N q i : ℕ} (hi : i < 19) (ht : 256 ≤ T)
    (hn : T^10000 ≤ N) (hu : N ≤ T^10001)
    (hl : T^(exponent i) ≤ q) (hr : q ≤ 8*T^(exponent i)) :
    (cuts.getD i 0 : ℝ) / 1838400000 ≤ log q / log N ∧
    log q / log N < (cuts.getD (i+1) 0 : ℝ) / 1838400000 := by
  obtain ⟨_,_,ha,hb,_⟩ := grid_margin ⟨i,hi⟩
  have ha' : (cuts.getD i 0 : ℝ) * 10001 ≤ (exponent i : ℝ) * 1838400000 := by
    exact_mod_cast ha
  have hb' : ((exponent i : ℝ) + 1) * 1838400000 < (cuts.getD (i+1) 0 : ℝ) * 10000 := by
    exact_mod_cast hb
  have ht' : 0 < T := by omega
  have hN := (Nat.le_self_pow (by decide : 10000 ≠ 0) T).trans hn
  have hp : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from lt_of_lt_of_le (by omega : 1 < T) hN))
  have htp : 0 < log T := log_pos (by exact_mod_cast (show 1 < T by omega))
  have hq : q ≤ T^(exponent i+1) := by
    rw [pow_succ']
    exact hr.trans (Nat.mul_le_mul_right _ (show 8 ≤ T from le_trans (by decide) ht))
  have hx := log_upper (show 0 < N by omega) hu
  have hy := log_lower ht' hn
  have hz := log_upper (lt_of_lt_of_le (pow_pos ht' _) hl) hq
  push_cast at hx hy hz
  constructor
  · apply (div_le_div_iff₀ (by norm_num) hp).mpr
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) (cuts.getD i 0)),
      mul_le_mul_of_nonneg_right ha' htp.le, log_lower ht' hl]
  · apply (div_lt_div_iff₀ hp (by norm_num)).mpr
    linarith only [mul_le_mul_of_nonneg_left hy
      (Nat.cast_nonneg (α := ℝ) (cuts.getD (i+1) 0)), mul_lt_mul_of_pos_right hb' htp, hz]

private theorem product_window {T k s a b c d : ℕ} (ht : 256 ≤ T)
    (he : s + (k + (k + k)) = 10000)
    (ld : T^s < d) (ud : d ≤ 2*T^s)
    (la : T^k < a) (ua : a ≤ 2*T^k)
    (lb : 2*T^k < b) (ub : b ≤ 2*(2*T^k))
    (lc : 4*T^k < c) (uc : c ≤ 2*(4*T^k)) :
    T^10000 ≤ d*(a*(b*c))+3 ∧ d*(a*(b*c))+3 ≤ T^10001 := by
  have h₁ : T^10000 ≤ d*(a*(b*c)) := by
    rw [← he, pow_add, pow_add, pow_add]
    exact Nat.mul_le_mul ld.le (Nat.mul_le_mul la.le (Nat.mul_le_mul (by omega) (by omega)))
  have h₂ : d*(a*(b*c)) ≤ 128*T^10000 := by
    refine (Nat.mul_le_mul ud (Nat.mul_le_mul ua (Nat.mul_le_mul ub uc))).trans ?_
    rw [← he, pow_add, pow_add, pow_add]
    exact le_of_eq (by ring)
  have h₃ := Nat.le_self_pow (by decide : 10000 ≠ 0) T
  have h₄ := Nat.mul_le_mul_right (T^10000) ht
  refine ⟨h₁.trans (Nat.le_add_right _ _), ?_⟩
  rw [pow_succ' T 10000]
  refine le_trans ?_ h₄
  exact le_trans (Nat.add_le_add h₂ ((show 3 ≤ T from le_trans (by decide) ht).trans h₃))
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by decide))

/-- Every active slot attains the full pointwise multiplicity three, even
after imposing the live restrictions and evenness, arbitrarily far out. -/
theorem sharp_examples (B : ℕ) {i : ℕ} (hi : i < 19) :
    ∃ N ≥ max threshold B, Even N ∧ 3 ∈ live N ∧
      (N-3).primeFactorsList.length = 4 ∧
      (U17.segment N (N-3) i).card = 3 ∧
      charge N i (N-3) = 3 * (penalties.getD i 0 : ℝ) / 10^7 := by
  suffices ∀ T ≥ max threshold B, 256 ≤ T →
      ∃ N ≥ max threshold B, Even N ∧ 3 ∈ live N ∧
        (N-3).primeFactorsList.length = 4 ∧
        (U17.segment N (N-3) i).card = 3 ∧
        charge N i (N-3) = 3 * (penalties.getD i 0 : ℝ) / 10^7 from
    this (max (max threshold B) 256) (le_max_left _ _) (le_max_right _ _)
  intro T hT ht
  let k := exponent i
  let s := 10000 - 3*k
  have hk : 2600 ≤ k ∧ k ≤ 2800 := ⟨(grid_margin ⟨i,hi⟩).1,(grid_margin ⟨i,hi⟩).2.1⟩
  have he : s + (k + (k + k)) = 10000 := by unfold s; omega
  have hs : 1600 ≤ s ∧ s+1 ≤ k := by unfold s; omega
  have ht' : 0 < T := by omega
  obtain ⟨d,hd,ld,ud⟩ := Nat.exists_prime_lt_and_le_two_mul (T^s) (by positivity)
  obtain ⟨a,ha,la,ua⟩ := Nat.exists_prime_lt_and_le_two_mul (T^k) (by positivity)
  obtain ⟨b,hb,lb,ub⟩ := Nat.exists_prime_lt_and_le_two_mul (2*T^k) (by positivity)
  obtain ⟨c,hc,lc,uc⟩ := Nat.exists_prime_lt_and_le_two_mul (4*T^k) (by positivity)
  have htd : T ≤ d := (Nat.le_self_pow (show s ≠ 0 by omega) T).trans ld.le
  have hda : d < a := by
    refine lt_of_le_of_lt (ud.trans ?_) la
    exact (Nat.mul_le_mul_right _ (show 2 ≤ T by omega)).trans
      ((pow_succ' T s).symm.le.trans (Nat.pow_le_pow_right ht' hs.2))
  have hab := ua.trans_lt lb
  have hbc : b < c := by omega
  let m := d*(a*(b*c))
  have htm : T ≤ m := htd.trans (Nat.le_mul_of_pos_right _
    (Nat.mul_pos ha.pos (Nat.mul_pos hb.pos hc.pos)))
  have hwin : T^10000 ≤ m+3 ∧ m+3 ≤ T^10001 :=
    product_window ht he ld ud la ua lb ub lc uc
  have hperm := Nat.primeFactorsList_unique (show [d,a,b,c].prod = m by simp [m])
    (by simp [hd,ha,hb,hc])
  have hf (q : ℕ) : q ∈ m.primeFactors ↔ q = d ∨ q = a ∨ q = b ∨ q = c := by
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, ← hperm.mem_iff]
    simp
  have hm : 3 < m := lt_of_lt_of_le (by omega : 3 < T) htm
  have hsq : Squarefree m :=
    (Nat.squarefree_iff_nodup_primeFactorsList (by omega : m ≠ 0)).mpr
      (hperm.nodup_iff.mp (by simp; omega))
  have hnd : ¬ 3 ∣ m := by
    intro h
    have := (hf 3).mp (Nat.prime_three.mem_primeFactors h (by omega))
    omega
  have hr : rough (m+3) m := by
    refine ⟨by omega, fun q hq => ?_⟩
    have hdq : d ≤ q := by have := (hf q).mp hq; omega
    have hh := log_lower ht' ((Nat.pow_le_pow_right ht' hs.1).trans (ld.le.trans hdq))
    have hl := log_upper (show 0 < m+3 by positivity) hwin.2
    have htl : 0 < log T := log_pos (by exact_mod_cast (show 1 < T by omega))
    have hml : 0 < log ((m+3:ℕ) : ℝ) :=
      log_pos (by exact_mod_cast (show 1 < m+3 by omega))
    push_cast at hh hl hml ⊢
    apply (le_div_iff₀ hml).mpr
    linarith only [hh,hl,htl]
  have hth := (le_max_left threshold B).trans (hT.trans htm)
  have hv := Article169.V16.live_three hth hr hsq (by rw [← hperm.length_eq]; simp) hnd
  have ho : Odd m := (hd.odd_of_ne_two (by omega)).mul ((ha.odd_of_ne_two (by omega)).mul
    ((hb.odd_of_ne_two (by omega)).mul (hc.odd_of_ne_two (by omega))))
  refine ⟨m+3,(hT.trans htm).trans (Nat.le_add_right _ _), ho.add_odd (by decide : Odd 3),hv,?_⟩
  rw [Nat.add_sub_cancel]
  have sub : ({a,b,c} : Finset ℕ) ⊆ U17.segment (m+3) m i := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    exact mem_filter.mpr ⟨(hf q).mpr (.inr hq),
      in_slot hi ht hwin.1 hwin.2 (show T^k ≤ q by omega) (show q ≤ 8*T^k by omega)⟩
  have card : (U17.segment (m+3) m i).card = 3 := by
    refine le_antisymm (U17.segment_card (by omega) (by omega)) ?_
    have hx : ({a,b,c} : Finset ℕ).card = 3 := by
      simp [hab.ne,hbc.ne,(hab.trans hbc).ne]
    exact hx.ge.trans (card_le_card sub)
  refine ⟨hperm.length_eq.symm,card,?_⟩
  change ((U17.segment (m+3) m i).card : ℝ) * _ / _ = _
  rw [card,Nat.cast_ofNat]

#print axioms sharp_examples

/-- The entire sum, in the normalization used by Top.Bands, is positive
on an unbounded set of even inputs for each of the nineteen indices. -/
theorem positive_slot (B : ℕ) {i : ℕ} (hi : i < 19) :
    ∃ N ≥ max threshold B, Even N ∧
      0 < 3 * (penalties.getD i 0 : ℝ) / 10^7 ∧
      3 * (penalties.getD i 0 : ℝ) / 10^7 ≤ Top.feeAP N i := by
  obtain ⟨N,hN,he,hp,_,_,hc⟩ := sharp_examples B hi
  have hpen : 0 < penalties.getD i 0 := (grid_margin ⟨i,hi⟩).2.2.2.2
  refine ⟨N,hN,he,by positivity,?_⟩
  rw [Top.feeAP, ← U20.charge_ap, ← hc]
  exact single_le_sum (f := fun p => charge N i (N-p)) (fun p _ => charge_nonneg _ _ _) hp

/-- Triple hits are possible only at rank four, or at rank five
strictly before cut ten.  Ranks eight and nine allow only single hits. -/
def rankCap (i r : ℕ) : ℕ :=
  if 10 ≤ r then 0 else if 8 ≤ r then 1 else
    if r = 4 ∨ r = 5 ∧ i < 10 then 3 else 2

private theorem slot_grid : ∀ j : Fin 19,
    483039600 ≤ cuts.getD j.val 0 ∧
    (10 ≤ j.val → 506752087 ≤ cuts.getD j.val 0) ∧
    cuts.getD (j.val+1) 0 ≤ 515872275 := by decide +kernel

theorem segment_cap {N p i : ℕ} (hn : threshold ≤ N) (hp : p ∈ live N) (hi : i < 19) :
    (U17.segment N (N-p) i).card ≤ rankCap i (N-p).primeFactorsList.length := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hp
  obtain ⟨hpp,hpN,_,_,hs⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hpp.pos.trans hpN) hpp.pos
  have hlog : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have nz : ∀ q ∈ (N-p).primeFactors, (q : ℝ) ≠ 0 :=
    fun _ h => by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  have total : (∑ q ∈ (N-p).primeFactors, log q / log N) = log (N-p : ℕ) / log N := by
    rw [← sum_div, ← log_prod nz, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  let S := U17.segment N (N-p) i
  let r := (N-p).primeFactorsList.length
  have hcard : (N-p).primeFactors.card = r :=
    List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  have hsub : S ⊆ (N-p).primeFactors := filter_subset _ _
  have hf : ((N-p).primeFactors.filter (· ∈ S)) = S := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr hsub]
  obtain ⟨ha,hb,hc'⟩ := slot_grid ⟨i,hi⟩
  have hu : S.card ≤ 3 := U17.segment_card hm (by omega)
  have hstrict : S.card < r := by
    by_contra! h
    have heq : S = (N-p).primeFactors := eq_of_subset_of_card_le hsub (hcard.le.trans h)
    have he : (∑ q ∈ (N-p).primeFactors, log q / log N) ≤
        ∑ _q ∈ (N-p).primeFactors, (0.29 : ℝ) := by
      refine sum_le_sum fun q hq => ?_
      have hmem : q ∈ U17.segment N (N-p) i := by change q ∈ S; rwa [heq]
      have hh : (cuts.getD (i+1) 0 : ℝ) ≤ 515872275 := by exact_mod_cast hc'
      exact (mem_filter.mp hmem).2.2.le.trans (by linarith only [hh])
    rw [total, sum_const, nsmul_eq_mul, hcard] at he
    have h3 : (r : ℝ) ≤ 3 := by exact_mod_cast h.trans hu
    linarith only [he,h3,Z18.live_log_lower hn hp]
  have budget (u : ℕ) (h : 160000000 + u ≤ cuts.getD i 0) :
      r * 160000000 + S.card * u < 1838400000 := by
    have h' : (160000000:ℝ) + u ≤ (cuts.getD i 0 : ℝ) := by exact_mod_cast h
    have hx : (∑ q ∈ (N-p).primeFactors,
        ((160000000 : ℝ) + (if q ∈ S then 1 else 0) * u)) < 1838400000 := by
      calc
        _ ≤ ∑ q ∈ (N-p).primeFactors, 1838400000 * (log q / log N) := by
          refine sum_le_sum fun q hq => ?_
          split
          · rename_i hq'
            have he : q ∈ U17.segment N (N-p) i := hq'
            rw [one_mul]
            linarith only [h',(mem_filter.mp he).2.1]
          · rw [zero_mul,add_zero]
            linarith only [hr.2 q hq]
        _ < _ := by
          rw [← mul_sum, total]
          have hlt := log_lt_log (show 0 < ((N-p:ℕ) : ℝ) by
            exact_mod_cast lt_trans Nat.zero_lt_one hr.1) (show ((N-p:ℕ):ℝ) < N by exact_mod_cast hm)
          linarith only [(div_lt_one hlog).mpr hlt]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, ← sum_mul, sum_boole, hf] at hx
    exact_mod_cast hx
  have h1 := budget 323039600 ha
  have h2 : 10 ≤ i → r * 160000000 + S.card * 346752087 < 1838400000 :=
    fun h => budget 346752087 (hb h)
  change S.card ≤ rankCap i r
  unfold rankCap
  split_ifs <;> omega

/-- Full slot bound in terms of its unweighted support and rank profile. -/
theorem slot_upper {N i : ℕ} (hn : threshold ≤ N) (hi : i < 19) :
    (∑ p ∈ live N, charge N i (N-p)) ≤
      (∑ p ∈ (live N).filter (fun p => (U17.segment N (N-p) i).Nonempty),
        (rankCap i (N-p).primeFactorsList.length : ℝ)) * (penalties.getD i 0 : ℝ) / 10^7 := by
  rw [sum_filter, sum_mul, sum_div]
  refine sum_le_sum fun p hp => ?_
  change ((U17.segment N (N-p) i).card : ℝ) * _ / _ ≤ _
  split
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (segment_cap hn hp hi)) (Nat.cast_nonneg _))
      (by norm_num)
  · rename_i h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]

#print axioms positive_slot
#print axioms segment_cap
#print axioms slot_upper

end Article169.R64A14
