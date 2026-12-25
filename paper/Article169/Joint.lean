import Article169.Pricing

/-! Pool the entire signed weight before applying the sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
open scoped Classical
namespace Article169.Joint
open Tables Sift Angle Bonferroni Pricing FiniteSieve

def combined (N p : ℕ) : ℝ := (units (marks N (N-p)):ℝ) / 10^7

theorem on_pool (N : ℕ) :
    sumAP N (small N ordinary) (combined N) = ∑ p ∈ pool N, W N (N-p) := by
  rw [expand _ _ _ (is_prime N ordinary)]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have h : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p :=
    root_iff hp ordinary
  simp only [W,indicator,← h,combined,ite_mul,one_mul,zero_mul]

theorem abs_weight {N p : ℕ} (hn : 4 ≤ N) (hp : p ∈ primes N) :
    |W N (N-p)| ≤ 10^7 := by
  have h : ∀ xs : List Row, (∀ r ∈ xs, r ∈ rows) →
      |account N (N-p) xs| ≤ 650 * ((xs.map Row.amp).sum:ℝ) := by
    intro xs
    induction xs with
    | nil => simp [account]
    | cons r rs ih =>
      intro hr
      have hx := Exceptions.bound_per_term hn r (hr r List.mem_cons_self) p hp
      have hk := ih (fun s hs => hr s (List.mem_cons_of_mem _ hs))
      have eq : account N (N-p) (r::rs) = (r.amp:ℝ)*term N (N-p) r +
          account N (N-p) rs := by simp [account]
      rw [eq,List.map_cons,List.sum_cons,Nat.cast_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.amp)]
      linarith only [hk,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) r.amp)]
  have m := h rows fun _ hr => hr
  have a : (rows.map Row.amp).sum = 7203093156 := by decide +kernel
  rw [a] at m
  rw [raw,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 10^7)]
  norm_num only [Nat.cast_ofNat] at m
  linarith only [m]

theorem joint_error {N : ℕ} (hn : threshold ≤ N) :
    |signed N (W N) - sumAP N (small N ordinary) (combined N)| ≤ H N / 10^100 := by
  rw [on_pool, signed, ← Finset.sum_sdiff_eq_sub
    (show pool N ⊆ primes N from Finset.filter_subset _ _)]
  let f := fun p : ℕ => W N (N-p)
  let s := ((primes N) \ pool N).filter fun p => p ∣ N
  have eq : (∑ p ∈ (primes N) \ pool N, f p) = ∑ p ∈ s, f p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨hm,hout⟩ := Finset.mem_sdiff.mp hp
    split
    · rfl
    · rename_i hd
      have he : ¬ rough N (N-p) := fun h => hout (Finset.mem_filter.mpr ⟨hm,h.1,hd⟩)
      simp [f,W,he]
  have hs : s ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨h,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,_⟩ := Finset.mem_sdiff.mp h
    have ha := above hn
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hm).2,hp',by omega⟩
  change |∑ p ∈ primes N \ pool N, f p| ≤ _
  rw [eq]
  have hu : (∑ p ∈ s, |f p|) ≤ ∑ _ ∈ s, (10:ℝ)^8 := by
    refine Finset.sum_le_sum (fun p hp => ?_)
    exact (abs_weight (le_trans tower_facts.2.1 hn)
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).trans (by norm_num)
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  exact (Finset.abs_sum_le_sum_abs _ _).trans (hu.trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hs))
      (by norm_num : (0:ℝ) ≤ 10^8)).trans (Q17.small hn)))

theorem full_lower (N : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    lower N c (small N c).card w = sumAP N (small N c) w := by
  unfold lower
  rw [saturation _ _ _ _ (by omega),saturation _ _ _ _ (by omega)]
  simp only [expand _ _ _ (is_prime N c),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← mul_sub]
  congr 1
  grind

def Pooled (N : ℕ) (er : ℝ) :=
  ∃ k : ℕ, (R-18*er)*H N ≤ lower N ordinary k (combined N)

theorem pooled_iff (N : ℕ) (er M : ℝ) :
    Pooled N er ↔ (R-18*er)*H N ≤
      M * Q11.density (small N ordinary) + remainder N (small N ordinary) (combined N) M := by
  rw [← euler]
  exact ⟨fun ⟨k,h⟩ => h.trans (lower_le _ _ _ _),
    fun h => ⟨(small N ordinary).card,by rwa [full_lower]⟩⟩

theorem from_rows {N : ℕ} (hn : threshold ≤ N) {skip : Bool} (h : RowsAt skip N) :
    Pooled N (Budget.reserve skip + 1/10^100) := by
  obtain ⟨d,hr,hd⟩ := pay_rows hn h
  have hp := P13.hpos (above hn)
  have hh := ledger_bound N hp d _ hr hd
  refine ⟨(small N ordinary).card, ?_⟩
  rw [full_lower]
  linarith only [hh,(abs_le.mp (joint_error hn)).2,hp]

theorem finite_joint {N : ℕ} (hn : threshold ≤ N) (k : ℕ) :
    (lower N ordinary k (combined N) - H N / 10^100 - loss N (W N)) / 18 -
      (OffDiagonal.count N:ℝ) - H N / 10^99 ≤ (D b170 N:ℝ) := by
  linarith only [signed_to_count N (W N) (cap N),(abs_le.mp (joint_error hn)).1,
    lower_le N ordinary k (combined N),(OffDiagonal.sandwich hn).2]

/-- Nine positive-rank groups and nineteen nonzero tariff slots.
Their allowances use 28 * 16/25 = 17.92 of the available 18. -/
def Groups (N : ℕ) (e : ℝ) : Prop :=
  (∀ i : ℕ, 3 ≤ i → i < 12 → reduced N (charge N) i ≤ (p i + 16/25*e) * H N) ∧
  (∀ i : ℕ, i < 19 → (∑ q ∈ live N, charge N i (N-q)) ≤ (a i + 16/25*e) * H N)

theorem zero_charge (N m : ℕ) : charge N 19 m = 0 := by
  have h : penalties.getD 19 0 = 0 := by decide +kernel
  simp only [charge,h,Nat.cast_zero,mul_zero,zero_div]

theorem group_loss {N : ℕ} (hn : threshold ≤ N) {e : ℝ} (he : 1/10^98 ≤ e)
    (h : Groups N e) : Tables.Angular N e := by
  have hp := P13.hpos (above hn)
  let u (i : ℕ) := if 3 ≤ i then (16:ℝ)/25 else 0
  let v (i : ℕ) := if i < 19 then (16:ℝ)/25 else 0
  have hu : ∑ i ∈ Finset.range 12, u i = 9 * (16:ℝ)/25 := by
    norm_num [u,Finset.sum_range_succ]
  have hv : ∑ i ∈ Finset.range 20, v i = 19 * (16:ℝ)/25 := by
    norm_num [v,Finset.sum_range_succ]
  have ha : ∀ i ∈ Finset.range 12, reduced N (charge N) i ≤ (p i + u i * e)*H N := by
    intro i hi
    by_cases h3 : 3 ≤ i
    · simpa only [u, ite_eq_left h3] using h.1 i h3 (Finset.mem_range.mp hi)
    have emp : (live N).filter (fun q => (N-q).primeFactorsList.length = i) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr ?_
      intro q hq
      obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hq
      exact h3 (hr ▸ (live_rank hn hl).1)
    simp only [reduced,emp,Finset.sum_empty,u,ite_eq_right h3,zero_mul,add_zero]
    exact mul_nonneg (by unfold p; positivity) hp.le
  have hb : ∀ i ∈ Finset.range 20,
      (∑ q ∈ live N, charge N i (N-q)) ≤ (a i + v i * e)*H N := by
    intro i hi
    by_cases h19 : i < 19
    · simpa only [v,ite_eq_left h19] using h.2 i h19
    have hi' := Finset.mem_range.mp hi
    have heq : i = 19 := by omega
    subst i
    simp only [zero_charge,Finset.sum_const_zero,v,ite_eq_right h19,zero_mul,add_zero]
    exact mul_nonneg (by unfold a; positivity) hp.le
  have h₁ := Finset.sum_le_sum ha
  have h₂ := Finset.sum_le_sum hb
  rw [← Finset.sum_mul,Finset.sum_add_distrib,p_sum,← Finset.sum_mul,hu] at h₁
  rw [← Finset.sum_mul,Finset.sum_add_distrib,a_sum,← Finset.sum_mul,hv] at h₂
  unfold Tables.Angular
  linarith only [h₁,h₂,Angle.split hn (charge N) (fun i _ m => charge_nonneg N i m),
    mul_le_mul_of_nonneg_right he hp.le,hp]

theorem from_groups {N : ℕ} (hn : threshold ≤ N) {er ea eb : ℝ}
    (hr : Pooled N er) (ha : Groups N ea) (hb : Upper N eb)
    (he : 1/10^98 ≤ ea) (hf : er+ea+eb+1/10^98 ≤ 1/25000) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  obtain ⟨k,hk⟩ := hr
  have h₁ := group_loss hn he ha
  unfold Tables.Angular at h₁
  have h₂ := to_upper hn hb
  have hp := P13.hpos (above hn)
  linarith only [hk,h₁,h₂,mul_le_mul_of_nonneg_right hf hp.le,
    mul_lt_mul_of_pos_right margin.1 hp,hp,finite_joint hn k]

theorem groups_of_prices {N : ℕ} {e : ℝ} (hn : threshold ≤ N) (he : 0 ≤ e)
    (ha : AngularBounds N e) : Groups N e := by
  have hp := P13.hpos (above hn)
  constructor
  · intro i hi h
    exact (ha.1 i hi h).trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)
  · intro i hi
    exact (ha.2 i (by omega)).trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)

end Article169.Joint
