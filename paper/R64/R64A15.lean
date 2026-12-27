import Route60.Pool60

/-! Three overlapping coarse rows and the small positive rows that their
price differences can absorb. All row comparisons precede any sieve estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.R64A15
open Tables Sift Book52

def merged (r : Row) : Bool := decide (100 ≤ r.key.headD 0)

def free (six : Bool) (r : Row) : Bool :=
  [[8,8],[9,9],[8,9],[8,10],[0,0,0,1]].contains r.key || (six && r.key == [7,8])

def fine (r : Row) : List Row := marked.filter fun t ↦ t.key.map coarse == r.key

def basic (r : Row) : ℤ := r.price - 23100000000

def bid (r : Row) : ℤ :=
  if r.key == [100,101] then 46381855047665200
  else if r.key == [101,101] then 6232863178542000
  else 18915948789250100

def target (six : Bool) (r : Row) : ℤ :=
  if merged r then bid r else if free six r then 0 else basic r

def keep (six : Bool) (r : Row) : Bool := !(merged r || free six r)

theorem shape_cert : ∀ r ∈ marked,
    (free true r = true → r.sign = 1 ∧ merged r = false) ∧
    (merged r = true → r.sign = 1 ∧ r.key.length = 2 ∧
      (r.key = [100,101] ∨ r.key = [101,101] ∨ r.key = [101,102]) ∧
      ((fine r).map Row.key).Nodup ∧ ((fine r).map basic).sum = bid r ∧
      ∀ t ∈ fine r, t.key.length = 2 ∧ t.sign = 1 ∧ keep true t = true) := by
  decide +kernel

theorem ledger_cert :
    (marked.filter (keep false)).length = 181 ∧
    (marked.filter (keep true)).length = 180 ∧
    unitsAt (target false) marked = -88288065441976800620975930 ∧
    unitsAt (target true) marked = -88292597885533880084428630 := by
  decide +kernel

private theorem submap (s : List ℕ) (n : ℕ) :
    (s.map coarse).sublistsLen n = (s.sublistsLen n).map (List.map coarse) := by
  induction s generalizing n with
  | nil => cases n <;> simp
  | cons a s ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.map_cons, List.sublistsLen_succ_cons, ih, List.map_append,
        List.map_map, Function.comp_def]

private theorem hit (x : List ℕ) (ys : List (List ℕ)) (h : ys.Nodup) :
    (ys.map fun y ↦ if x == y then 1 else 0).sum = if x ∈ ys then 1 else 0 := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons,ih hd]
    by_cases ha : x = a
    · subst x
      simp [hn]
    · simp [ha]

private theorem count_le (k : List ℕ) (ys xs : List (List ℕ)) (hd : ys.Nodup)
    (hm : ∀ y ∈ ys, y.map coarse = k) :
    (ys.map fun y ↦ xs.count y).sum ≤ (xs.map (List.map coarse)).count k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.count_cons,List.sum_map_add,hit x ys hd]
    refine Nat.add_le_add ih ?_
    by_cases hx : x ∈ ys
    · simp [hx,hm x hx]
    · simp [hx]

variable {r t : Row}

private theorem fine_mem (ht : t ∈ fine r) : t ∈ marked :=
  (List.mem_filter.mp ht).1

/-- Each fine occurrence has its own pair of positions even if its labels coincide. -/
theorem query_cover (hr : r ∈ marked) (hm : merged r = true) (s : List ℕ) :
    ((fine r).map fun t ↦ (queries s).count t.key).sum ≤ (queries s).count r.key := by
  obtain ⟨_,hl,_,hd,_,hf⟩ := (shape_cert r hr).2 hm
  have hk := (of_decide_eq_true (List.mem_filter.mp hr).2).2.1
  rw [S04.coarse_key r (List.mem_filter.mp hr).1 hk (of_decide_eq_true hm),
    Pattern.freq_eq, hl, submap]
  let xs := (s.filter (· < 16)).sublistsLen 2
  refine le_trans (le_of_eq ?_) (count_le r.key ((fine r).map Row.key) xs hd ?_)
  · rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
    obtain ⟨htl,_,htk⟩ := hf t ht
    have ht0 : t.key.headD 0 < 100 := by
      by_contra! h
      have e : merged t = true := decide_eq_true h
      simp [keep,e] at htk
    obtain ⟨ha,hb⟩ := List.mem_filter.mp (fine_mem ht)
    rw [S03.plain t ha (by omega) (of_decide_eq_true hb).2.1 ht0,
      Pattern.freq_eq,htl]
    rfl
  · intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    exact eq_of_beq (List.mem_filter.mp ht).2

private theorem pos_term (hr : r ∈ marked) (hs : r.sign = 1) (N m : ℕ) :
    term N m r = if rough N m then ((queries (marks N m)).count r.key : ℝ) else 0 := by
  have hk := (of_decide_eq_true (List.mem_filter.mp hr).2).2.1
  simp [term,incidence,hk,hs]

theorem term_cover (hr : r ∈ marked) (hm : merged r = true) (N m : ℕ) :
    ((fine r).map (term N m)).sum ≤ term N m r := by
  obtain ⟨hs,_,_,_,_,hf⟩ := (shape_cert r hr).2 hm
  rw [pos_term hr hs, List.map_congr_left (l := fine r) (f := term N m)
    (g := fun t ↦ if rough N m then ((queries (marks N m)).count t.key : ℝ) else 0)
    (fun t ht ↦ pos_term (fine_mem ht) (hf t ht).2.1 N m)]
  by_cases h : rough N m
  · have he := Nat.cast_le (α := ℝ) |>.mpr (query_cover hr hm (marks N m))
    simpa only [h,ite_true,Nat.cast_list_sum,List.map_map,Function.comp_def] using he
  · simp [h]

private theorem transpose (N : ℕ) (xs : List Row) :
    (xs.map (obs N)).sum = ∑ p ∈ pool N, (xs.map (term N (N-p))).sum := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
    rw [obs,row_pool]

/-- A standalone comparison of the actual signed row sums. -/
theorem coarse_obs (hr : r ∈ marked) (hm : merged r = true) (N : ℕ) :
    ((fine r).map (obs N)).sum ≤ obs N r := by
  rw [transpose,obs,row_pool]
  exact Finset.sum_le_sum fun p _ ↦ term_cover hr hm N (N-p)

/-- Zero is a valid net price for the six indicated rows, on both prime pools. -/
theorem sign_rows (hr : r ∈ marked) (hf : free true r = true) (N : ℕ) :
    0 ≤ obs N r ∧ 0 ≤ rowSum N r := by
  have hp (p : ℕ) : 0 ≤ term N (N-p) r := by
    rw [pos_term hr ((shape_cert r hr).1 hf).1]
    split <;> simp
  rw [obs,row_pool,rowSum]
  exact ⟨Finset.sum_nonneg fun p _ ↦ hp p,Finset.sum_nonneg fun p _ ↦ hp p⟩

/-- Surplus over the original signed price with the 330-tick allowance. -/
def marginAt (N : ℕ) (r : Row) : ℝ :=
  obs N r - (basic r : ℝ) * (H N / Budget.den)

/-- The exact unscaled increment over the coarse row's own 330-tick target. -/
def gain (r : Row) : ℤ :=
  if r.key == [100,101] then 67125469741400
  else if r.key == [101,101] then 18713682696100
  else 95904873327200

theorem gain_cert : ∀ r ∈ marked, merged r = true →
    bid r - basic r = gain r := by decide +kernel

/-- The fine surpluses may have either sign. No analytic input is used. -/
theorem coarse_paid (hr : r ∈ marked) (hm : merged r = true) (N : ℕ) :
    ((fine r).map (marginAt N)).sum + (gain r : ℝ) * (H N / Budget.den) ≤
      marginAt N r := by
  have hb := ((shape_cert r hr).2 hm).2.2.2.2.1
  have he : ((fine r).map fun t ↦ (basic t : ℝ)).sum = (bid r : ℝ) := by
    rw [← hb,Int.cast_list_sum,List.map_map]
    rfl
  have heq : ((fine r).map (marginAt N)).sum +
      ((fine r).map fun t ↦ (basic t : ℝ) * (H N / Budget.den)).sum =
        ((fine r).map (obs N)).sum := by
    rw [← List.sum_map_add]
    simp [marginAt]
  rw [List.sum_map_mul_right,he] at heq
  rw [← gain_cert r hr hm,Int.cast_sub,marginAt]
  linarith only [coarse_obs hr hm N,heq]

def dropped (six : Bool) := marked.filter fun r ↦ !keep six r

def shift (r : Row) : ℤ := if merged r then gain r else -basic r

def carry (N : ℕ) (r : Row) : ℝ :=
  if merged r then ((fine r).map (marginAt N)).sum else 0

theorem shifted_margin (six : Bool) (hr : r ∈ dropped six) (N : ℕ) :
    carry N r + (shift r : ℝ) * (H N / Budget.den) ≤ marginAt N r := by
  obtain ⟨ha,hk⟩ := List.mem_filter.mp hr
  by_cases hm : merged r = true
  · simpa only [carry,shift,hm,ite_true] using coarse_paid ha hm N
  have hf : free true r = true := by
    cases six <;> simp [keep,hm,free] at hk ⊢ <;> aesop
  simp only [carry,shift,ite_eq_right hm,Int.cast_neg,marginAt]
  linarith only [(sign_rows ha hf N).1]

def credit : Bool → ℤ
  | false => 4210597840663499833100
  | true => -321845716415963619600

theorem shift_cert (six : Bool) : unitsAt shift (dropped six) = credit six := by
  cases six <;> decide +kernel

/-- The signed residual of the eight or nine deleted rows, after returning
their fine-row surpluses. The inequality holds for every N. -/
theorem block_paid (six : Bool) (N : ℕ) :
    total (carry N) (dropped six) + (credit six : ℝ) * (H N / Budget.den) ≤
      total (marginAt N) (dropped six) := by
  rw [← shift_cert,unitsAt,Int.cast_list_sum,List.map_map]
  simp only [Function.comp_def,Int.cast_mul,Int.cast_natCast]
  unfold Book52.total
  rw [← List.sum_map_mul_right,← List.sum_map_add]
  refine List.sum_le_sum fun r hr ↦ ?_
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (shifted_margin six hr N) (Nat.cast_nonneg r.amp)

/-- Eight entries can be deleted at a strictly positive net credit, even
when the signed fine-row surpluses are negative. -/
theorem eight_paid (N : ℕ) :
    total (carry N) (dropped false) / 10^7 +
      4210597840663499833100 / 700000000000000000000000 * H N ≤
      total (marginAt N) (dropped false) / 10^7 := by
  have h := block_paid false N
  norm_num [credit,Budget.den] at h
  linarith only [h]

/-- Exact row fee with the original 330-tick allowance on every remaining input. -/
def feeR : Bool → ℝ
  | false => -(5779193547279428333 / 18000000000000000000000)
  | true => 57977151664745669 / 1500000000000000000000

theorem budget (six : Bool) :
    R - 18 * feeR six =
      12.6792453 * (Budget.mainPrice - Budget.toll) +
      5.3207547 * (Budget.nextPrice - Budget.toll) +
      (unitsAt (target six) marked : ℝ) / Budget.den / 10^7 := by
  cases six
  · rw [ledger_cert.2.2.1]
    norm_num [R,feeR,Budget.mainPrice,Budget.nextPrice,Budget.toll,Budget.den]
  · rw [ledger_cert.2.2.2]
    norm_num [R,feeR,Budget.mainPrice,Budget.nextPrice,Budget.toll,Budget.den]

private theorem keep_mono (six : Bool) (h : keep true r = true) : keep six r = true := by
  cases six <;> simp [keep,free] at h ⊢ <;> aesop

/-- The two cutoffs and 181 or 180 remaining estimates are still hypotheses. -/
theorem pooled_of_kept (six : Bool) {N : ℕ} (hn : threshold ≤ N)
    (h₀ : (Budget.mainPrice - Budget.toll) * H N ≤ sift N ordinary)
    (h₁ : (Budget.nextPrice - Budget.toll) * H N ≤ sift N shifted)
    (h : ∀ t ∈ marked, keep six t = true →
      ((t.price : ℝ) / Budget.den - Budget.toll) * H N ≤ obs N t) :
    Joint.Pooled N (feeR six) := by
  have hnz (t : Row) (ht : t ∈ marked) (hk : keep six t = true) : 0 ≤ marginAt N t := by
    have hi := h t ht hk
    unfold marginAt basic
    rw [Int.cast_sub,Int.cast_ofNat]
    unfold Budget.toll at hi
    unfold Budget.den at hi ⊢
    linarith only [hi]
  refine Book52.pooled N (P13.hpos (above hn)) (target six) _ _ _ h₀ h₁ ?_ (budget six).le
  intro r hr
  rw [div_mul_eq_mul_div,mul_div_assoc]
  by_cases hm : merged r = true
  · have hm' : 0 ≤ ((fine r).map (marginAt N)).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      have he := ((shape_cert r hr).2 hm).2.2.2.2.2 t ht
      exact hnz t (fine_mem ht) (keep_mono six he.2.2)
    have hp := coarse_paid hr hm N
    rw [← gain_cert r hr hm,Int.cast_sub,marginAt] at hp
    simp only [target,hm,ite_true]
    linarith only [hp,hm']
  by_cases hf : free six r = true
  · have hf' : free true r = true := by
      cases six <;> simp [free] at hf ⊢ <;> aesop
    simpa only [target,ite_eq_right hm,hf,ite_true,Int.cast_zero,zero_mul]
      using (sign_rows hr hf' N).1
  simp only [target,ite_eq_right hm,ite_eq_right hf]
  exact sub_nonneg.mp (hnz r hr (by simp [keep,hm,hf]))

#print axioms sign_rows
#print axioms coarse_paid
#print axioms ledger_cert
#print axioms block_paid
#print axioms eight_paid
#print axioms budget
#print axioms pooled_of_kept
end Article169.R64A15
