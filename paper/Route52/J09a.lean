import Article169

/-! Adaptive Bonferroni bounds for a fixed pair of divisibility marks. -/
noncomputable section
set_option autoImplicit false

namespace Article169.J09a
open Finset Sift V04

variable {N a b d : ℕ} {lo hi c : ℝ} {w : ℕ → ℝ}

/-- A list without repetitions visits each subset up to depth k exactly once. -/
theorem alt_subsets (qs : List ℕ) (hn : qs.Nodup) (k : ℕ) (f : Finset ℕ → ℝ) :
    Bonferroni.alt qs k (fun ds => f ds.toFinset) =
      ∑ t ∈ qs.toFinset.powerset with t.card ≤ k, (-1 : ℝ)^t.card * f t := by
  induction qs generalizing k f with
  | nil => simp [Bonferroni.alt, sum_filter]
  | cons q qs ih =>
    obtain ⟨hq, ht⟩ := List.nodup_cons.mp hn
    cases k with
    | zero =>
      rw [Bonferroni.alt, sum_eq_single_of_mem ∅ (by simp)]
      · simp
      · intro t h hne
        exact (hne (card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp h).2))).elim
    | succ k =>
      have ho : q ∉ qs.toFinset := by simpa using hq
      rw [Bonferroni.alt, ih ht _ f]
      simp only [List.toFinset_cons]
      rw [ih ht k (fun t => f (insert q t)), sum_filter, sum_filter, sum_filter,
        sum_powerset_insert ho, sub_eq_add_neg, ← sum_neg_distrib]
      refine congrArg (_ + ·) (sum_congr rfl fun t h => ?_)
      have hqt : q ∉ t := fun e => ho (mem_powerset.mp h e)
      by_cases he : t.card ≤ k <;> simp [card_insert_of_notMem hqt, pow_succ, he]

/-- A direct progression formula, with d the product of the fixed marks. -/
def sectionAP (N : ℕ) (c : ℝ) (d k : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ t ∈ (small N c).powerset with t.card ≤ k, (-1 : ℝ)^t.card * F (d * modulus t)

theorem sectionAP_eq (hd : ∀ r ∈ small N c, Nat.Coprime d r) (k : ℕ) (w : ℕ → ℝ) :
    sectionAP N c d k (ap N w) = Z04.approxAP N (small N c) w d k := by
  rw [Z04.approxAP_moduli N w hd,
    alt_subsets _ (nodup_toList _) k (fun t => ap N w (d * modulus (t ∩ small N c))),
    toList_toFinset]
  refine sum_congr rfl fun t ht => ?_
  rw [inter_eq_left.mpr (mem_powerset.mp (mem_filter.mp ht).1)]

/-- Odd and even truncations can be chosen independently at every marked modulus. -/
theorem restricted_bounds_ap (hw : ∀ p ∈ pool N, 0 ≤ w p)
    (hd : ∀ r ∈ small N c, Nat.Coprime d r) (i j : ℕ) :
    sectionAP N c d (2*i+1) (ap N w) ≤ restricted N c w d ∧
    restricted N c w d ≤ sectionAP N c d (2*j) (ap N w) := by
  rw [sectionAP_eq hd, sectionAP_eq hd]
  exact ⟨(Z04.approxAP_bounds w hw (is_prime N c) d i).1,
    (Z04.approxAP_bounds w hw (is_prime N c) d j).2⟩

/-- The third mark determines its own cutoff before the fourth is chosen. -/
def pairForm (N : ℕ) (lo hi : ℝ) (d : ℕ) (u : ℕ → ℝ)
    (i : ℕ) (j : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (F : ℕ → ℝ) : ℝ :=
  sectionAP N lo d i F -
    (∑ q ∈ band N lo hi, sectionAP N (u q) (d*q) (j q) F) +
    ∑ q ∈ band N lo hi, ∑ r ∈ band N (u q) (V04.size N q),
      sectionAP N (V04.size N r) (d*q*r) (k q r) F

variable {u : ℕ → ℝ}

/-- Two, three and four marks contribute with signs plus, minus and plus. -/
theorem pair_bounds (hw : ∀ p ∈ pool N, 0 ≤ w p)
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ha' : hi ≤ V04.size N a) (hb' : hi ≤ V04.size N b)
    (h : lo ≤ hi) (hu : ∀ q ∈ band N lo hi, u q ≤ V04.size N q)
    (i : ℕ) (j : ℕ → ℕ) (k : ℕ → ℕ → ℕ) :
    pairForm N lo hi (a*b) u (2*i+1) (fun q => 2*j q) (fun q r => 2*k q r+1) (ap N w) ≤
      sumAP N (small N hi) (mark N b (mark N a w)) ∧
    sumAP N (small N hi) (mark N b (mark N a w)) ≤
      pairForm N lo hi (a*b) u (2*i) (fun q => 2*j q+1) (fun q r => 2*k q r) (ap N w) := by
  have hd : ∀ x ∈ small N hi, Nat.Coprime (a*b) x := fun x hx =>
    Nat.coprime_mul_iff_left.mpr ⟨coprime_small ha ha' x hx, coprime_small hb hb' x hx⟩
  have ht (q : ℕ) (hq : q ∈ band N lo hi) :
      ∀ x ∈ small N (V04.size N q), Nat.Coprime (a*b*q) x := by
    intro x hx
    have hq' := (mem_sdiff.mp hq).1
    exact Nat.coprime_mul_iff_left.mpr
      ⟨hd x (U09.small_mono N (mem_band.mp hq).2.2.2.le hx),
        coprime_small (is_prime N hi q hq') le_rfl x hx⟩
  have h₂ := restricted_bounds_ap hw (d := a*b) (c := lo)
    (fun x hx => hd x (U09.small_mono N h hx)) i i
  have h₃ (q : ℕ) (hq : q ∈ band N lo hi) :=
    restricted_bounds_ap hw (d := a*b*q) (c := u q)
      (fun x hx => ht q hq x (U09.small_mono N (hu q hq) hx)) (j q) (j q)
  have h₄ (q : ℕ) (hq : q ∈ band N lo hi) (r : ℕ) (hr : r ∈ band N (u q) (V04.size N q)) :=
    restricted_bounds_ap hw (d := a*b*q*r) (c := V04.size N r)
      (fun x hx => Nat.coprime_mul_iff_left.mpr
        ⟨ht q hq x (U09.small_mono N (mem_band.mp hr).2.2.2.le hx),
          coprime_small (is_prime N _ r (mem_sdiff.mp hr).1) le_rfl x hx⟩) (k q r) (k q r)
  rw [V04.two_marks w ha hb hab ha' hb' h u hu]
  exact ⟨add_le_add (sub_le_sub h₂.1 (sum_le_sum fun q hq => (h₃ q hq).2))
    (sum_le_sum fun q hq => sum_le_sum fun r hr => (h₄ q hq r hr).1),
    add_le_add (sub_le_sub h₂.2 (sum_le_sum fun q hq => (h₃ q hq).1))
    (sum_le_sum fun q hq => sum_le_sum fun r hr => (h₄ q hq r hr).2)⟩

/-- The signed coefficient of a single progression after all three ranks are combined. -/
def pairCoeff (N : ℕ) (lo hi : ℝ) (d : ℕ) (u : ℕ → ℝ)
    (i : ℕ) (j : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (m : ℕ) : ℝ :=
  pairForm N lo hi d u i j k (fun x => if x = m then 1 else 0)

private theorem section_collect (N : ℕ) (c : ℝ) (d i : ℕ) (w : ℕ → ℝ) :
    sectionAP N c d i (ap N w) =
      ∑ m ∈ Icc 1 (N-2), sectionAP N c d i (fun x => if x = m then 1 else 0) * ap N w m := by
  simp only [sectionAP, sum_mul]
  rw [sum_comm (s := Icc 1 (N-2))]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul, sum_ite_eq]
  by_cases hm : d * modulus t ∈ Icc 1 (N-2)
  · rw [ite_eq_left hm]
  rw [ite_eq_right hm]
  congr 1
  rw [V07.ap_eq_sum_dvd]
  refine sum_eq_zero fun p hp => ite_eq_right fun hd => hm ?_
  obtain ⟨hpr, hsub, _⟩ := mem_filter.mp hp
  have hp2 := (mem_filter.mp hpr).2.two_le
  exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (by omega),
    (Nat.le_of_dvd (by omega : 0 < N-p) hd).trans (Nat.sub_le_sub_left hp2 N)⟩

/-- The actual progression sum needs no moduli larger than the largest complement. -/
theorem pair_collect (N : ℕ) (lo hi : ℝ) (d : ℕ) (u : ℕ → ℝ)
    (i : ℕ) (j : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (w : ℕ → ℝ) :
    pairForm N lo hi d u i j k (ap N w) =
      ∑ m ∈ Icc 1 (N-2), pairCoeff N lo hi d u i j k m * ap N w m := by
  simp only [pairCoeff, pairForm, section_collect, add_mul, sub_mul, sum_mul,
    sum_add_distrib, sum_sub_distrib]
  refine congrArg₂ (· + ·) (congrArg (_ - ·) sum_comm) ?_
  rw [sum_comm (s := Icc 1 (N-2))]
  exact sum_congr rfl fun _ _ => sum_comm

/-- A product bound using the largest eligible prime at this cutoff. -/
def level (N : ℕ) (c : ℝ) (d k : ℕ) := d * (max 1 ((small N c).sup id))^k

private theorem section_zero {k m : ℕ} (hm : level N c d k < m) :
    sectionAP N c d k (fun x => if x = m then 1 else 0) = 0 := by
  refine sum_eq_zero fun t ht => ?_
  obtain ⟨hs, hk⟩ := mem_filter.mp ht
  let z := max 1 ((small N c).sup id)
  have hle : modulus t ≤ z^k := by
    calc
      _ ≤ ∏ _r ∈ t, z := prod_le_prod
        (fun _ hr => le_trans (le_sup (f := id) (mem_powerset.mp hs hr)) (le_max_right _ _))
      _ = z^t.card := prod_const _
      _ ≤ z^k := Nat.pow_le_pow_right (show 1 ≤ z from le_max_left _ _) hk
  have hne := (lt_of_le_of_lt (Nat.mul_le_mul_left d hle) hm).ne
  simp only [ite_eq_right hne, mul_zero]

/-- Check a common modulus cap using the local depth and cutoff on each branch. -/
theorem pair_collect_at {D i : ℕ} {j : ℕ → ℕ} {k : ℕ → ℕ → ℕ}
    (h₂ : level N lo d i ≤ D)
    (h₃ : ∀ q ∈ band N lo hi, level N (u q) (d*q) (j q) ≤ D)
    (h₄ : ∀ q ∈ band N lo hi, ∀ r ∈ band N (u q) (V04.size N q),
      level N (V04.size N r) (d*q*r) (k q r) ≤ D) (w : ℕ → ℝ) :
    pairForm N lo hi d u i j k (ap N w) =
      ∑ m ∈ Icc 1 D, pairCoeff N lo hi d u i j k m * ap N w m := by
  rw [pair_collect]
  rcases le_total (N-2) D with h | h
  · refine sum_subset (Icc_subset_Icc le_rfl h) fun m hm hout => ?_
    have hm' : N-2 < m := lt_of_not_ge fun e => hout (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, e⟩)
    have hz : ap N w m = 0 := sum_eq_zero fun p hp => ite_eq_right (U10.no_hit hm' p hp)
    rw [hz, mul_zero]
  symm
  refine sum_subset (Icc_subset_Icc le_rfl h) fun m hm hout => ?_
  have hm' : D < m := lt_of_not_ge fun e => hout (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, e⟩)
  rw [pairCoeff, pairForm, section_zero (h₂.trans_lt hm'),
    sum_eq_zero (fun q hq => section_zero ((h₃ q hq).trans_lt hm')),
    sum_eq_zero (fun q hq => sum_eq_zero fun r hr =>
      section_zero ((h₄ q hq r hr).trans_lt hm')), sub_zero, add_zero, zero_mul]

/-- Unsigned mass before truncation. -/
private def mass (s : Finset ℕ) (d : ℕ) (F : ℕ → ℝ) :=
  ∑ t ∈ s.powerset, F (d * modulus t)

/-- Partition nonempty subsets by the largest prime they contain. -/
private theorem mass_max (s : Finset ℕ) (d : ℕ) (F : ℕ → ℝ) :
    mass s d F = F d + ∑ q ∈ s, mass (s.filter (· < q)) (d*q) F := by
  induction s using Finset.induction_on_max with
  | empty => simp [mass, modulus]
  | @insert q s h ih =>
    have ho : q ∉ s := fun hq => (h q hq).false
    have he : mass (insert q s) d F = mass s d F + mass s (d*q) F := by
      unfold mass
      rw [sum_powerset_insert ho]
      refine congrArg (_ + ·) (sum_congr rfl fun t ht => ?_)
      have ht' : q ∉ t := fun e => ho (mem_powerset.mp ht e)
      rw [modulus, prod_insert ht', mul_assoc]
      rfl
    rw [he, ih, sum_insert ho, filter_insert, ite_eq_right (lt_irrefl q),
      filter_true_of_mem h, add_assoc, add_comm _ (mass s (d*q) F)]
    refine congrArg (_ + ·) (congrArg (_ + ·) (sum_congr rfl fun r hr => ?_))
    rw [filter_insert, ite_eq_right (h r hr).not_gt]

private theorem mass_band (N d : ℕ) (h : lo ≤ hi) (F : ℕ → ℝ) :
    mass (small N hi) d F = mass (small N lo) d F +
      ∑ q ∈ band N lo hi, mass (small N (V04.size N q)) (d*q) F := by
  have he (c : ℝ) : mass (small N c) d F = F d +
      ∑ q ∈ small N c, mass (small N (V04.size N q)) (d*q) F := by
    rw [mass_max]
    refine congrArg (_ + ·) (sum_congr rfl fun q hq => ?_)
    rw [before_eq hq]
  rw [he hi, he lo, band, sum_sdiff_eq_sub (U09.small_mono N h)]
  abel

private theorem section_abs (N : ℕ) (c : ℝ) (d k : ℕ) (F : ℕ → ℝ) :
    |sectionAP N c d k F| ≤ mass (small N c) d (fun x => |F x|) := by
  unfold sectionAP mass
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _

/-- Truncations at different depths cannot create multiple copies of a modulus. -/
theorem pairCoeff_le (h : lo ≤ hi) (hu : ∀ q ∈ band N lo hi, u q ≤ V04.size N q)
    (hd : 0 < d) (i : ℕ) (j : ℕ → ℕ) (k : ℕ → ℕ → ℕ) (m : ℕ) :
    |pairCoeff N lo hi d u i j k m| ≤ 1 := by
  let F := fun x : ℕ => if x = m then (1 : ℝ) else 0
  let G := fun x => |F x|
  have total : mass (small N hi) d G ≤ 1 := by
    have inj := V11.modulus_injOn (T := (small N hi).powerset)
      (fun t ht p hp => is_prime N hi p (mem_powerset.mp ht hp))
    by_cases ht : ∃ t ∈ (small N hi).powerset, d * modulus t = m
    · obtain ⟨t, ht, he⟩ := ht
      rw [mass, sum_eq_single_of_mem t ht]
      · simp [G, F, he]
      intro s hs hne
      have hz : d * modulus s ≠ m :=
        fun e => hne (inj hs ht (Nat.eq_of_mul_eq_mul_left hd (e.trans he.symm)))
      simp [G, F, hz]
    · push Not at ht
      rw [mass, sum_eq_zero (fun t h => by simp [G, F, ht t h])]
      exact zero_le_one
  refine le_trans ?_ total
  rw [mass_band N d h]
  unfold pairCoeff pairForm
  refine (abs_add_le _ _).trans (le_trans
    (add_le_add (abs_sub _ _) (abs_sum_le_sum_abs _ _)) ?_)
  rw [add_assoc]
  refine add_le_add (section_abs _ _ _ _ F) ?_
  refine le_trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl) ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [mass_band N (d*q) (hu q hq)]
  exact add_le_add (section_abs _ _ _ _ F)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => section_abs _ _ _ _ F))

/-- Exactness needs only the possible number of factors in the residual quotient. -/
theorem section_exact (hd : ∀ r ∈ small N c, Nat.Coprime d r) {k : ℕ}
    (hk : Nat.log 2 ((N-2) / d) ≤ k) (w : ℕ → ℝ) :
    sectionAP N c d k (ap N w) = restricted N c w d := by
  rw [← Z04.restrictedAP_small, Z04.restrictedAP_moduli N w (is_prime N c) hd]
  refine sum_subset (filter_subset _ _) ?_
  intro t ht hout
  have hp : ∀ r ∈ t, Nat.Prime r := fun r hr => is_prime N c r (mem_powerset.mp ht hr)
  have hz : ap N w (d * modulus t) = 0 := by
    rw [V07.ap_eq_sum_dvd]
    refine sum_eq_zero fun p hp' => ite_eq_right fun hdiv => hout ?_
    obtain ⟨hpr, hsub, _⟩ := mem_filter.mp hp'
    have hp2 := (mem_filter.mp hpr).2.two_le
    have hpos : 0 < N-p := by omega
    have hd' : 0 < d := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_dvd hdiv) hpos
    refine mem_filter.mpr ⟨ht, le_trans (Nat.le_log_of_pow_le (by decide) ?_) hk⟩
    refine le_trans (pow_card_le_prod t (fun r => r) 2 (fun r hr => (hp r hr).two_le)) ?_
    rw [Nat.le_div_iff_mul_le hd', mul_comm]
    exact (Nat.le_of_dvd hpos hdiv).trans (Nat.sub_le_sub_left hp2 N)
  rw [hz, mul_zero]

/-- A pair can choose a base cutoff, a cutoff per third prime and three depth schedules. -/
structure Plan where
  base : ℝ
  cut : ℕ → ℝ
  two : ℕ
  three : ℕ → ℕ
  four : ℕ → ℕ → ℕ

def Plan.Valid (P : Plan) (N : ℕ) (hi : ℝ) : Prop :=
  P.base ≤ hi ∧ ∀ q ∈ band N P.base hi, P.cut q ≤ V04.size N q

def Plan.lowerCoeff (P : Plan) (N : ℕ) (hi : ℝ) (d : ℕ) :=
  pairCoeff N P.base hi d P.cut (2*P.two+1) (fun q => 2*P.three q)
    (fun q r => 2*P.four q r+1)

def Plan.upperCoeff (P : Plan) (N : ℕ) (hi : ℝ) (d : ℕ) :=
  pairCoeff N P.base hi d P.cut (2*P.two) (fun q => 2*P.three q+1)
    (fun q r => 2*P.four q r)

variable {P : Plan}

/-- The two resulting coefficient sequences are bounded uniformly in the depths. -/
theorem coeff_bounds (hP : P.Valid N hi) (hd : 0 < d) (m : ℕ) :
    |P.lowerCoeff N hi d m| ≤ 1 ∧ |P.upperCoeff N hi d m| ≤ 1 :=
  ⟨pairCoeff_le hP.1 hP.2 hd _ _ _ m, pairCoeff_le hP.1 hP.2 hd _ _ _ m⟩

/-- Sandwich the actual double mark between two sums of unmarked progressions. -/
theorem pair_bounds_collected (hw : ∀ p ∈ pool N, 0 ≤ w p)
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ha' : hi ≤ V04.size N a) (hb' : hi ≤ V04.size N b) (hP : P.Valid N hi) :
    (∑ m ∈ Icc 1 (N-2), P.lowerCoeff N hi (a*b) m * ap N w m) ≤
      sumAP N (small N hi) (mark N b (mark N a w)) ∧
    sumAP N (small N hi) (mark N b (mark N a w)) ≤
      ∑ m ∈ Icc 1 (N-2), P.upperCoeff N hi (a*b) m * ap N w m := by
  have h := pair_bounds hw ha hb hab ha' hb' hP.1 hP.2 P.two P.three P.four
  rw [pair_collect, pair_collect] at h
  exact h

/-- Opposite parities are required for the two signs of the original weight. -/
def Plan.signedLower (P : Plan) (N : ℕ) (hi : ℝ) (d : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ m ∈ Icc 1 (N-2), P.lowerCoeff N hi d m * ap N (fun p => max (w p) 0) m) -
    ∑ m ∈ Icc 1 (N-2), P.upperCoeff N hi d m * ap N (fun p => max (-w p) 0) m

theorem signed_lower (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ha' : hi ≤ V04.size N a) (hb' : hi ≤ V04.size N b) (hP : P.Valid N hi) (w : ℕ → ℝ) :
    P.signedLower N hi (a*b) w ≤ sumAP N (small N hi) (mark N b (mark N a w)) := by
  have hp := (pair_bounds_collected (w := fun p => max (w p) 0)
    (fun _ _ => le_max_right _ _) ha hb hab ha' hb' hP).1
  have hm := (pair_bounds_collected (w := fun p => max (-w p) 0)
    (fun _ _ => le_max_right _ _) ha hb hab ha' hb' hP).2
  refine (sub_le_sub hp hm).trans_eq ?_
  simp only [expand _ _ _ (is_prime N hi), ← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun p _ => ?_
  unfold mark
  split_ifs <;> simp [max_zero_sub_max_neg_zero_eq_self]

/-- Only the double sum in the original pooled identity is truncated.
The plan may depend on the ordered pair, including both of its prime values. -/
theorem pooled_of_pairs (er : ℝ) (h : lo ≤ ordinary)
    (hu : ∀ a ∈ band N lo ordinary, u a ≤ V04.size N a) (v : ℕ → ℕ → Plan)
    (hv : ∀ a ∈ band N lo ordinary, ∀ b ∈ band N (u a) (V04.size N a),
      (v a b).Valid N (V04.size N b))
    (hbound : (R - 18*er)*H N ≤ sumAP N (small N lo) (Joint.combined N) -
      (∑ a ∈ band N lo ordinary, sumAP N (small N (u a)) (mark N a (Joint.combined N))) +
      ∑ a ∈ band N lo ordinary, ∑ b ∈ band N (u a) (V04.size N a),
        (v a b).signedLower N (V04.size N b) (a*b) (Joint.combined N)) :
    Joint.Pooled N er := by
  refine (V04.pooled_iff er h u hu).mpr (hbound.trans (add_le_add le_rfl ?_))
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  have hlt := (mem_band.mp hb).2.2.2
  have hne : a ≠ b := fun e => hlt.ne (congrArg (V04.size N) e.symm)
  exact signed_lower (is_prime N _ a (mem_sdiff.mp ha).1)
    (is_prime N _ b (mem_sdiff.mp hb).1) hne hlt.le le_rfl (hv a ha b hb) _

end Article169.J09a
