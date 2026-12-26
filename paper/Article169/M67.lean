import Article169.M50

/-! Lower bounds for the signed pool from the low-label ledger. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
open scoped Classical
namespace Article169.M67
open Finset Tables Sift Joint V20

private def price (r : Row) : ℤ :=
  r.amp * (if r.key == [2001] then -r.sign else r.sign)

private def coeff (x : List ℕ) : ℤ :=
  (rows.map fun r => if x == r.key then price r else 0).sum

private theorem transpose (qs : List (List ℕ)) :
    (rows.map fun r => (r.amp:ℤ) * incidence qs r).sum = (qs.map coeff).sum := by
  induction qs with
  | nil => simp [incidence]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih, coeff, ← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    simp only [incidence, List.count_cons, price]
    split_ifs <;> push_cast <;> ring

private theorem lookup (x : List ℕ) :
    coeff x = 0 ∨ ∃ r ∈ rows, x = r.key ∧ coeff x = price r := by
  unfold coeff
  have h := shape.2.1
  generalize rows = rs at *
  induction rs with
  | nil => exact Or.inl rfl
  | cons r rs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons]
    by_cases hx : x = r.key
    · subst x
      right
      refine ⟨r,List.mem_cons_self,rfl,?_⟩
      have hz : (rs.map fun a => if r.key == a.key then price a else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
        exact ite_eq_right (fun e => hn (List.mem_map.mpr ⟨a,ha,(eq_of_beq e).symm⟩))
      rw [hz, add_zero, ite_eq_left (by simp)]
    · rw [ite_eq_right (by simpa using hx), zero_add]
      exact (ih hd).imp_right fun ⟨a,ha,e,he⟩ =>
        ⟨a,List.mem_cons_of_mem _ ha,e,he⟩

private def part (f : List ℕ → ℤ) (k : ℕ) (s : List ℕ) :=
  ((s.sublistsLen k).map f).sum

private theorem step (f : List ℕ → ℤ) (k a : ℕ) (s : List ℕ) :
    part f (k+1) (a::s) = part f (k+1) s + part (fun x => f (a::x)) k s := by
  simp only [part, List.sublistsLen_succ_cons, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]

/-- Each k-subsequence belongs to exactly length minus k larger subsequences. -/
private theorem double (f : List ℕ → ℤ) (k : ℕ) (s : List ℕ) :
    part (part f k) (k+1) s = ((s.length:ℤ)-k) * part f k s := by
  induction s generalizing k f with
  | nil => cases k <;> simp [part, List.sublistsLen_zero]
  | cons a s ih =>
    cases k with
    | zero =>
      simp [part, List.sublistsLen_zero, List.sublistsLen_one, List.map_map,
        Function.comp_def, List.map_const', List.sum_replicate]
      ring
    | succ k =>
      have hs : part (part f (k+1)) (k+1) s = part f (k+1) s := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro x hx
        have he : x.sublistsLen (k+1) = [x] := by
          rw [← List.length_of_sublistsLen hx, List.sublistsLen_length]
        simp [part, he]
      rw [step, ih, step f k]
      have he : part (fun x => part f (k+1) (a::x)) (k+1) s =
          part (part f (k+1)) (k+1) s + part (part (fun x => f (a::x)) k) (k+1) s := by
        simp only [part, List.sublistsLen_succ_cons, List.map_append, List.sum_append,
          List.map_map, Function.comp_def, List.sum_map_add]
        rfl
      rw [he, hs, ih, List.length_cons]
      push_cast
      ring

private theorem nonneg {x : List ℕ} (h : x.length = 2 ∨ x.length = 4) : 0 ≤ coeff x := by
  rcases lookup x with e | ⟨r,hr,rfl,e⟩
  · exact e.ge
  have tab : ∀ r ∈ rows, r.key.length = 2 ∨ r.key.length = 4 → 0 ≤ price r := by
    decide +kernel
  exact e.symm ▸ tab r hr h

private theorem local_bound (x : List ℕ) (hx : x.length = 3) :
    -281492179 ≤ 7 * coeff x + part coeff 2 x := by
  rcases lookup x with e | ⟨r,hr,rfl,e⟩
  · have hp : 0 ≤ part coeff 2 x := List.sum_nonneg fun _ h => by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact nonneg (Or.inl (List.length_of_sublistsLen hy))
    linarith
  have tab : ∀ r ∈ rows, r.key.length = 3 →
      -281492179 ≤ 7 * price r + part coeff 2 r.key := by decide +kernel
  rw [e]
  exact tab r hr hx

private theorem sub_nonneg' (s : List ℕ) {k : ℕ} (h : k = 2 ∨ k = 4) :
    0 ≤ part coeff k s := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  exact nonneg (by rw [List.length_of_sublistsLen hx]; exact h)

private theorem pair_triple (s : List ℕ) (hl : s.length ≤ 9) :
    -3377906148 ≤ part coeff 2 s + part coeff 3 s := by
  have h := List.sum_le_sum (l := s.sublistsLen 3)
    (f := fun _ => (-281492179 : ℤ))
    (g := fun x => 7 * coeff x + part coeff 2 x)
    (fun x hx => local_bound x (List.length_of_sublistsLen hx))
  rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
    List.length_sublistsLen, nsmul_eq_mul] at h
  change _ ≤ 7 * part coeff 3 s + part (part coeff 2) 3 s at h
  rw [double] at h
  norm_num only [Nat.cast_ofNat] at h
  have hc : (s.length.choose 3 : ℤ) ≤ 84 := by
    exact_mod_cast (Nat.choose_le_choose 3 hl).trans (by decide : Nat.choose 9 3 ≤ 84)
  have he : (s.length : ℤ) ≤ 9 := by exact_mod_cast hl
  linarith only [h,hc,mul_le_mul_of_nonneg_right he (sub_nonneg' s (Or.inl rfl))]

private theorem single (s : List ℕ) :
    -140377358 * (s.length:ℤ) + (if 0 ∈ s then 45283018 else 0) ≤ part coeff 1 s := by
  induction s with
  | nil => simp [part]
  | cons a s ih =>
    rw [step, List.length_cons]
    have he : part (fun x => coeff (a::x)) 0 s = coeff [a] := by
      simp [part, List.sublistsLen_zero]
    rw [he, show 0 + 1 = (1:ℕ) from rfl]
    by_cases ha : a = 0
    · subst a
      rw [show coeff [0] = -95094340 by decide +kernel]
      simp only [List.mem_cons_self, ite_true]
      split at ih <;> omega
    · have hb : -140377358 ≤ coeff [a] := by
        rcases lookup [a] with e | ⟨r,hr,_,e⟩
        · omega
        have tab : ∀ r ∈ rows, -140377358 ≤ price r := by decide +kernel
        rw [e]
        exact tab r hr
      simp only [List.mem_cons, or_iff_right (Ne.symm ha)]
      omega

theorem short_lower (s : List ℕ) (hl : s.length ≤ 9) (hs : ∀ i ∈ s, i < 16) :
    -4469226899 ≤ units s := by
  have he : s.filter (· < 16) = s := List.filter_eq_self.mpr fun i h => decide_eq_true (hs i h)
  have hh : (s.filter fun i => 16 ≤ i ∧ i < 24) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi h
    exact (hs i hi).not_ge (of_decide_eq_true h).1
  rw [units, transpose]
  simp only [queries, he, hh, List.flatMap_cons, List.flatMap_nil, List.map_append,
    List.sum_append, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, add_zero,
    show coeff [] = 180000000 by decide +kernel]
  have h0 : (List.map coeff (if 0 ∈ s then [[2001]] else [])).sum =
      if 0 ∈ s then -53207547 else 0 := by split <;> decide +kernel
  rw [h0]
  have ha := single s
  have hb := pair_triple s hl
  have hc := sub_nonneg' s (Or.inr rfl)
  have hd := sub_nonneg' (s.map coarse) (Or.inl rfl)
  unfold part at ha hb hc hd
  split_ifs at * <;> omega

private theorem ten : (X01.enum X08.pr 10 1149 0).all
    (fun s => decide (-4480270755 ≤ Pattern.score s)) = true := by decide +kernel

private theorem eleven : (X01.enum X08.pr 11 1149 0).all
    (fun s => decide (-4007547177 ≤ Pattern.score s)) = true := by decide +kernel

/-- The worst low-label word in the integer budget has ten entries. -/
theorem units_lower {N m : ℕ} (hm : m < N) (hr : rough N m) :
    -4480270755 ≤ units (marks N m) := by
  rw [units_low]
  let s := low N m
  have hlow : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  by_cases h : s.length ≤ 9
  · exact le_trans (by decide : (-4480270755:ℤ) ≤ -4469226899) (short_lower s h hlow)
  have hc : (s.map X08.pr).sum < 1149 := by
    have h₁ : s.Sublist (marks N m) := List.filter_sublist
    have h₂ := (List.dedup_sublist m.primeFactorsList).map (fun q => X08.pr (level N q))
    apply lt_of_le_of_lt ((h₁.map X08.pr).sum_le_sum fun _ _ => Nat.zero_le _)
    rw [marks, ((List.perm_insertionSort _ _).map X08.pr).sum_eq, List.map_map]
    exact (h₂.sum_le_sum fun _ _ => Nat.zero_le _).trans_lt (X08.rough_budget hm hr)
  have ho : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hl : s.length ≤ 11 := by
    have hh := List.length_nsmul_le_sum (s.map X08.pr) 100 (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact X08.pr_mono 0 i (Nat.zero_le _) ((hlow i hi).trans (by decide)))
    rw [List.length_map, smul_eq_mul] at hh
    omega
  have he := X01.mem_enum (lo := 0) ho rfl
    (fun i hi => ⟨Nat.zero_le i, (hlow i hi).trans (by decide)⟩) hc X08.pr_mono
  change -4480270755 ≤ units s
  rw [← Pattern.score_eq]
  rcases (show s.length = 10 ∨ s.length = 11 by omega) with hs | hs
  · rw [hs] at he
    exact of_decide_eq_true (List.all_eq_true.mp ten s he)
  · rw [hs] at he
    exact le_trans (by decide : (-4480270755:ℤ) ≤ -4007547177)
      (of_decide_eq_true (List.all_eq_true.mp eleven s he))

theorem combined_lower {N p : ℕ} (hp : p ∈ survivors N) :
    -448.0270755 ≤ combined N p := by
  obtain ⟨h, hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp h).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hu : (-4480270755:ℝ) ≤ units (marks N (N-p)) := by exact_mod_cast units_lower hm hr
  unfold combined
  linarith only [hu]

theorem score_by_labels (N : ℕ) :
    18 * Late.estimate N - singleCost N - Z20.pairCost N -
      466.0270755 * (Z20.rest3 N).card ≤ Net.score N := by
  have hsum : -(466.0270755 * ((Z20.rest3 N).card:ℝ)) =
      ∑ _ ∈ Z20.rest3 N, (-466.0270755:ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
  rw [Net.split, sub_eq_add_neg _ (466.0270755 * _), hsum]
  refine add_le_add le_rfl (sum_le_sum fun p hp => ?_)
  have h := combined_lower (mem_filter.mp hp).1
  rw [U04.combined_eq] at h
  linarith only [h]

theorem pooled_lower (N : ℕ) :
    -448.0270755 * (survivors N).card ≤ sumAP N (small N ordinary) (combined N) := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, expand _ _ _ (is_prime N ordinary)]
  refine (sum_le_sum (s := survivors N) (fun p hp => combined_lower hp)).trans_eq ?_
  rw [survivors, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h : rough N (N-p) ↔ ∀ q ∈ small N ordinary, ¬q ∣ N-p := root_iff hp ordinary
  simp only [indicator, ← h, ite_mul, one_mul, zero_mul]

theorem survivors_le (N : ℕ) : ((survivors N).card:ℝ) ≤ Early.total N := by
  rw [Early.total, expand _ _ _ (fun q h => is_prime N ordinary q (mem_filter.mp h).1),
    survivors, ← sum_boole]
  refine sum_le_sum fun p hp => ?_
  unfold indicator
  by_cases h : rough N (N-p)
  · have he := (root_iff hp ordinary).mp h
    rw [ite_eq_left h, ite_eq_left (fun q hq => he q (mem_filter.mp hq).1), one_mul]
  · rw [ite_eq_right h]
    split <;> norm_num

theorem score_lower {N : ℕ} (hn : threshold ≤ N) (he : Even N) :
    -(448.0270755 * 64001 + 1/10^106) * H N ≤ Net.score N := by
  linarith only [pooled_lower N, survivors_le N, Early.total_upper hn he,
    (abs_le.mp (Net.accuracy hn he)).2]

open Real Selberg
variable {N : ℕ}

/-- Use the prime moment with denominator p-1 to avoid a factor two. -/
theorem first_bound (N : ℕ) {z : ℕ} (hz : 2 ≤ z) :
    K13.L N z ≤ 2 * (log z + 4.78) := by
  have sub : primes z ⊆ z.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(mem_range.mp (mem_filter.mp hp).1).le, (mem_filter.mp hp).2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Window.bracket hz).2 (by norm_num : (0:ℝ) ≤ 2))
  rw [Window.B, mul_sum]
  refine (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => log p * Y15.a N p)
    sub (fun p hp _ => ?_)).trans (sum_le_sum fun p hp => ?_)
  · have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    exact mul_nonneg (log_nonneg h) (by unfold Y15.a; split <;> positivity)
  · have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have ha : Y15.a N p ≤ 2 / ((p:ℝ)-1) := by
      rw [Y15.a, div_le_div_iff₀ (by linarith) (by linarith)]
      split <;> linarith
    rw [← mul_div_assoc, mul_comm (2:ℝ), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ha (log_nonneg (by linarith))

private theorem rounded (hn : threshold ≤ N) {x : ℝ} (hx : 0.08 ≤ x) :
    3 ≤ ⌊(N:ℝ)^x⌋₊ ∧ x * log N - 1 ≤ log (⌊(N:ℝ)^x⌋₊ : ℝ) ∧
      log (⌊(N:ℝ)^x⌋₊ : ℝ) ≤ x * log N := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hL : 0 < log N := by linarith only [Sector.at_tower hn]
  have h3 : 3 ≤ ⌊(N:ℝ)^x⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, rpow_def_of_pos hN]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hx hL.le, Sector.at_tower hn])
      (add_one_le_exp _)
  have hh : (3:ℝ) ≤ ⌊(N:ℝ)^x⌋₊ := by exact_mod_cast h3
  have hb := log_le_log (rpow_pos_of_pos hN x)
    (show (N:ℝ)^x ≤ 2 * ⌊(N:ℝ)^x⌋₊ by linarith only [Nat.lt_floor_add_one ((N:ℝ)^x), hh])
  have hu := log_le_log (show (0:ℝ) < ⌊(N:ℝ)^x⌋₊ by linarith) (Nat.floor_le (by positivity))
  rw [log_rpow hN, log_mul (by norm_num) (by linarith)] at hb
  rw [log_rpow hN] at hu
  exact ⟨h3, by linarith only [hb,log_two_lt_d9], hu⟩

/-- The first-moment optimum is one third of the logarithmic level. -/
def cutoff (N : ℕ) := ⌊(N:ℝ)^(0.083:ℝ)⌋₊

theorem survivors_upper (hn : threshold ≤ N) (he : Even N) :
    ((survivors N).card : ℝ) ≤ 1742 * H N := by
  have hL := Sector.at_tower hn
  have h1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl : 0 < log N := log_pos h1
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hz : 3 ≤ cutoff N ∧ 0.083 * log N - 1 ≤ log (cutoff N) ∧
      log (cutoff N) ≤ 0.083 * log N := rounded hn (by norm_num)
  have hd : 3 ≤ Level.cap N ∧ 249/1000 * log N - 1 ≤ log (Level.cap N) ∧
      log (Level.cap N) ≤ 249/1000 * log N := rounded hn (by norm_num)
  have hd1 := Level.pos hn
  have sub : survivors N ⊆ K05.base N (cutoff N) := by
    intro p hp
    obtain ⟨ha,hr⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨ha, fun q hq hdiv => ?_⟩
    obtain ⟨hq', hpr⟩ := mem_filter.mp hq
    have hj := (le_div_iff₀ hl).mp (hr.2 q (hpr.mem_primeFactors hdiv
      (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hr.1))))
    have ht := log_lt_log (by exact_mod_cast hpr.pos : (0:ℝ)<q)
      (Nat.cast_lt.mpr (mem_range.mp hq'))
    linarith only [hj,ht,hz.2.2,hl]
  have hu : 0.333333 ≤ 1 - K13.L N (cutoff N) / log (Level.cap N) := by
    rw [le_sub_comm, div_le_iff₀ (by linarith only [hd.2.1,hL])]
    linarith only [first_bound N (show 2 ≤ cutoff N by omega),hz.2.2,hd.2.1,hL]
  have hx : log (cutoff N)^2 ≤ 4 * CN N * K13.A N (cutoff N) :=
    K09.product_lower (lt_of_lt_of_le (by decide) (above hn)) he hz.1
  have ha : 0 ≤ K13.A N (cutoff N) :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hx) (by positivity)
  have hg := (mul_le_mul_of_nonneg_left hu ha).trans
    (K13.G_lower he (show 2 ≤ Level.cap N by omega) _)
  have hm : log N ^ 2 ≤ 1741.99 * CN N * G N (cutoff N) (Level.cap N) := by
    have hlow : 0.08299999 * log N ≤ log (cutoff N) := by linarith only [hL,hz.2.1]
    linarith only [pow_le_pow_left₀ (by positivity) hlow 2,hx,
      mul_le_mul_of_nonneg_left hg hc.le, sq_nonneg (log N)]
  have main : (N:ℝ)/G N (cutoff N) (Level.cap N) ≤ 1741.99 * H N := by
    rw [H, ← mul_div_assoc, div_le_div_iff₀ (G_pos he hd1 _) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)]
  have hsmall : (cutoff N:ℝ) ≤ H N / 10^100 :=
    ((Nat.floor_le (by positivity : (0:ℝ) ≤ (N:ℝ)^(0.083:ℝ))).trans
      (rpow_le_rpow_of_exponent_le h1.le (by norm_num : (0.083:ℝ) ≤ 1/4))).trans (K14.quarter_le hn)
  have hnorm := pow_le_pow_left₀ (abs_nonneg _)
    (J05.norm_bound hn he hd1 (Level.cap_le N) (cutoff N)) 2
  rw [sq_abs, ← rpow_mul_natCast (Nat.cast_nonneg _)] at hnorm
  have hs : (N:ℝ)^(1/2:ℝ) ≤ (Nat.sqrt N:ℝ) + 1 := by
    rw [← sqrt_eq_rpow]
    exact (sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt' N).le⟩)
  have hns := hnorm.trans ((rpow_le_rpow_of_exponent_le h1.le (by norm_num)).trans hs)
  have hs' := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt N))
    (one_le_rpow h1.le (by norm_num : (0:ℝ) ≤ 1/4))).trans (X06.sqrt_mul_quarter hn)
  have hu' := (Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)
  refine hu'.trans ((K05.base_le N (cutoff N) (plan he hd1 (cutoff N))).trans
    ((add_le_add le_rfl (K06.test_le he hd1 (cutoff N))).trans ?_))
  linarith only [main,hsmall,hns,hs',K14.quarter_le hn,
    one_le_rpow h1.le (by norm_num : (0:ℝ) ≤ 1/4),P13.hpos (above hn)]

theorem score_bound (hn : threshold ≤ N) (he : Even N) :
    -(780463.165521 + 1/10^106) * H N ≤ Net.score N := by
  linarith only [pooled_lower N, survivors_upper hn he, (abs_le.mp (Net.accuracy hn he)).2]

end Article169.M67
