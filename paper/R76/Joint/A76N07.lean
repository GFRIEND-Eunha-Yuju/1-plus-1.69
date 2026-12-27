import Next75A20

/-! Eliminate the within-window odd tariff before projecting the remaining
ordered hits. Two types of side factors give a quadratic lower estimate
on every singleton, even those outside the unit sample. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
open scoped Classical

namespace Article169.A76N07
open Finset Sift Base59 Anchor57 Next75A20 Side75A07
open private Article169.Next75A20.cap_pos from Next75A20
open private Article169.BP03.shape Article169.BP03.recover from Route59.P03
open private Article169.R70A01.unique from R70A01
variable {N p q r : ℕ} {x : ℕ × ℕ}

def free (N : ℕ) := (single N).filter fun p => (window N p).card = 0
def farOdd (N : ℕ) := (Side75A07.full N).filter fun p => (window N p).card = 0
def highRows (N : ℕ) := (R70A01.panel N).filter fun x => 0.411 ≤ R70A01.level N x

private theorem low_anchor (hp : p ∈ single N) :
    0.178 + ordinary ≤ R66A11.cap N p ∧ R66A11.cap N p < 0.283 := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
  obtain ⟨hl,hu⟩ := BM19.start_size (show r ∈ start N p by simp [hr])
  rw [R66A11.cap,hr,sum_singleton]
  constructor <;> linarith only [hl,hu]

private theorem ltN (hp : p ∈ single N) : p < N := by
  obtain ⟨hv,hc⟩ := mem_inter.mp (mem_filter.mp hp).1
  exact (Exceptions.conditions hc (mem_filter.mp hv).2).2.1

/-- The missing cap is exactly the payment below .2945. -/
theorem deficit (hp : p ∈ single N) :
    BM19.boosted N p = R66A11.cap N p - ∑ q ∈ rest N p, Base57.pay N q := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (mem_filter.mp hp).2
  rw [BM19.boosted_eq (ltN hp),R66A11.cap,hr,sum_singleton,sum_singleton,
    Anchor57.side,rest,hr,sdiff_singleton_eq_erase]

theorem unit_iff (hp : p ∈ single N) :
    p ∈ unitRows N ↔ ∀ q ∈ rest N p, 0.2945 ≤ V04.size N q := by
  rw [unitRows,mem_filter,and_iff_right hp,deficit hp]
  constructor
  · intro h q hq
    have hq' : 0.2945 - V04.size N q ≤ ∑ t ∈ rest N p, Base57.pay N t :=
      (show 0.2945 - V04.size N q ≤ Base57.pay N q from le_max_right _ _).trans
        (single_le_sum (f := Base57.pay N) (fun t _ => BG01.pay_nonneg N t) hq)
    linarith only [h,hq']
  · intro h
    rw [sum_eq_zero (fun q hq => show Base57.pay N q = 0 from
      max_eq_left (sub_nonpos.mpr (h q hq))),sub_zero]

theorem free_unit : free N ⊆ unitRows N := by
  intro p hp
  obtain ⟨hs,hw⟩ := mem_filter.mp hp
  refine (unit_iff hs).mpr fun q hq => ?_
  by_contra! hl
  have h : q ∈ window N p := mem_filter.mpr ⟨hq,by linarith only [hl,(low_anchor hs).2]⟩
  exact (card_pos.mpr ⟨q,h⟩).ne' hw

theorem full_unit (hp : p ∈ Side75A07.full N) : p ∈ unitRows N := by
  obtain ⟨ha,h⟩ := mem_filter.mp hp
  have hs := (mem_filter.mp (R64A06.active_positive ha)).1
  exact mem_filter.mpr ⟨hs,(div_eq_one_iff_eq (Article169.Next75A20.cap_pos hs).ne').mp h⟩

/-- The larger side is always beyond the window. On the smaller side
the strict cut .411 gives exactly one hit or none. -/
theorem odd_window (hn : threshold ≤ N) (hp : p ∈ active N 3)
    (hx : x ∈ R70A01.panel N) (ho : p ∈ BP03.orderedHits N x) :
    (window N p).card = if R70A01.level N x < 0.411 then 1 else 0 := by
  obtain ⟨r,s,q,h,hr,_,hm,_⟩ := Single58.triple hn (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  have he : (N-p)/(r*s) = q := by
    rw [h.prod,Nat.mul_div_cancel_left _ (Nat.mul_pos h.pr.pos h.ps.pos)]
  have hit : p ∈ BP03.orderedHits N (r,s) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h.hit⟩,?_⟩,?_⟩
    · exact he.symm ▸ h.pq
    · exact he.symm ▸ h.order
  have eq := Article169.R70A01.unique hx ho (R70A01.ordered_support hm hit) hit
  subst x
  have hf := (Article169.BP03.shape hm hit).1
  change (N-p).primeFactorsList = [r,s,(N-p)/(r*s)] at hf
  rw [he] at hf
  have hd : rest N p = {s,q} := by
    ext t
    rw [rest,mem_sdiff,Nat.mem_primeFactors_iff_mem_primeFactorsList,hf,hr]
    simp only [mem_singleton,List.mem_cons,List.not_mem_nil,or_false,mem_insert]
    have := h.rs
    have := h.rq
    grind
  have hl := (BM19.start_size h.anchor).1
  unfold ordinary at hl
  have hq : ¬ 0.178 + V04.size N r + V04.size N q < 0.589 := by
    linarith only [hl,h.large]
  have hs : 0.178 + V04.size N r + V04.size N s < 0.589 ↔
      V04.size N r + V04.size N s < 0.411 := by constructor <;> intro h <;> linarith only [h]
  rw [window,hd,R66A11.cap,hr,sum_singleton]
  simp only [R70A01.level,filter_insert,filter_singleton,hq,hs]
  split <;> simp_all only [insert_empty_eq,card_singleton,card_empty,ite_false,ite_true]

#print axioms odd_window

theorem odd_split (hn : threshold ≤ N) :
    oddLoss N = 2 * ((Side75A07.full N).card : ℝ) + ((farOdd N).card : ℝ) := by
  rw [oddLoss,farOdd,← sum_boole,mul_comm,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have ha := (mem_filter.mp hp).1
  obtain ⟨x,hx,ho,_⟩ := R70A01.witness hn ha
  rw [odd_window hn ha hx ho]
  split <;> norm_num

private theorem unit_cases (hn : threshold ≤ N) (hp : p ∈ unitRows N) :
    p ∈ Band59.short N ∨ p ∈ Side75A07.full N ∨ (window N p).card = 3 := by
  obtain ⟨hs,hc⟩ := mem_filter.mp hp
  by_cases hl : (N-p).primeFactorsList.length < 3
  · exact Or.inl (mem_filter.mpr ⟨hs,hl⟩)
  have hd := Article169.Next75A20.cap_pos hs
  have hu : p ∈ Single58.once N := by
    rw [BP13.once_eq]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,le_of_not_gt hl⟩,hc.symm ▸ hd⟩
  right
  rcases Single58.ranks hn hu with h|h
  · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hu,h⟩,by rw [hc,div_self hd.ne']⟩)
  · exact Or.inr (four_window (mem_filter.mpr ⟨hu,h⟩) hc)

/-- An exact count using the low factors on every single-anchor row.
The only odd loss is the part outside the window. -/
theorem free_exact (hn : threshold ≤ N) :
    ((free N).card : ℝ) = ((Band59.short N).card : ℝ) + ((farOdd N).card : ℝ) := by
  have he : free N = Band59.short N ∪ farOdd N := by
    ext p
    rw [mem_union]
    constructor
    · intro hp
      have hw := (mem_filter.mp hp).2
      rcases unit_cases hn (free_unit hp) with hs|hf|h3
      · exact Or.inl hs
      · exact Or.inr (mem_filter.mpr ⟨hf,hw⟩)
      · omega
    · rintro (hp|hp)
      · exact mem_filter.mpr ⟨(mem_filter.mp hp).1,short_window hn hp⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp (full_unit (mem_filter.mp hp).1)).1,
          (mem_filter.mp hp).2⟩
  have hd : Disjoint (Band59.short N) (farOdd N) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (mem_filter.mp hp).2.ne (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
  rw [he,card_union_of_disjoint hd,Nat.cast_add]

theorem free_from_units (hn : threshold ≤ N) :
    3 * ((free N).card : ℝ) =
      3 * ((unitRows N).card : ℝ) - windowMass N - 2 * ((Side75A07.full N).card : ℝ)
        + 2 * ((farOdd N).card : ℝ) := by
  linarith only [free_exact hn,conditional_identity hn,odd_split hn]

private theorem far_witness (hn : threshold ≤ N) (hp : p ∈ farOdd N) :
    ∃ x ∈ highRows N, p ∈ BP03.orderedHits N x := by
  obtain ⟨hf,hw⟩ := mem_filter.mp hp
  have ha := (mem_filter.mp hf).1
  obtain ⟨x,hx,ho,_⟩ := R70A01.witness hn ha
  refine ⟨x,mem_filter.mpr ⟨hx,le_of_not_gt fun hl => ?_⟩,ho⟩
  rw [odd_window hn ha hx ho,ite_eq_left hl] at hw
  contradiction

theorem high_subset : highRows N ⊆ oddPanel N := by
  intro x hx
  obtain ⟨hm,hl⟩ := mem_filter.mp hx
  have ha := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).2
  unfold R70A01.level at hl
  exact mem_filter.mpr ⟨hm,by linarith only [hl,ha]⟩

theorem far_exact (hn : threshold ≤ N) :
    ((farOdd N).card : ℝ) = ∑ x ∈ highRows N,
      ((BP03.orderedHits N x ∩ Base57.clean N).card : ℝ) := by
  calc
    _ = ∑ p ∈ farOdd N, ∑ x ∈ highRows N,
        if p ∈ BP03.orderedHits N x then (1:ℝ) else 0 := by
      rw [show ((farOdd N).card:ℝ) = ∑ _p ∈ farOdd N, (1:ℝ) by simp]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨x,hx,ho⟩ := far_witness hn hp
      rw [sum_eq_single_of_mem x hx,ite_eq_left ho]
      exact fun y hy hne => ite_eq_right fun h => hne
        (Article169.R70A01.unique (mem_filter.mp hy).1 h (mem_filter.mp hx).1 ho)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_boole]
      have eq : (farOdd N).filter (fun p => p ∈ BP03.orderedHits N x) =
          BP03.orderedHits N x ∩ Base57.clean N := by
        ext p
        rw [mem_filter,mem_inter]
        constructor
        · rintro ⟨hp,ho⟩
          exact ⟨ho,(mem_filter.mp (mem_filter.mp (full_unit (mem_filter.mp hp).1)).1).1⟩
        rintro ⟨ho,hc⟩
        obtain ⟨hm,hl⟩ := mem_filter.mp hx
        have ha := Article169.BP03.recover hn (mem_filter.mp hm).1 ho hc
        obtain ⟨y,hy,hh,hw,_⟩ := R70A01.witness hn ha
        have he := Article169.R70A01.unique hy hh hm ho
        subst y
        have h1 := (cutoff hm).mpr (mem_filter.mp (high_subset hx)).2
        exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hw.trans h1⟩,
          by rw [odd_window hn ha hm ho,ite_eq_right (not_lt.mpr hl)]⟩,ho⟩
      rw [eq]

def highCost (N : ℕ) := ∑ x ∈ highRows N, BP03.orderedActual N x

theorem far_le (hn : threshold ≤ N) : ((farOdd N).card : ℝ) ≤ highCost N := by
  rw [far_exact hn]
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card inter_subset_left)

#print axioms odd_split
#print axioms free_exact
#print axioms far_exact

/-- Of the factors visible below .411, count those below the payment
threshold separately. All such factors are necessarily visible. -/
def paid (N p : ℕ) := (window N p).filter fun q => V04.size N q < 0.2945
def band (N p : ℕ) := (window N p).filter fun q => ¬ V04.size N q < 0.2945
def a (N p : ℕ) := (paid N p).card
def b (N p : ℕ) := (band N p).card

theorem partition (N p : ℕ) : a N p + b N p = (window N p).card :=
  card_filter_add_card_filter_not (s := window N p) (fun q => V04.size N q < 0.2945)

theorem unit_zero (hp : p ∈ single N) : p ∈ unitRows N ↔ a N p = 0 := by
  rw [unit_iff hp,a,card_eq_zero]
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun q hq => ?_
    exact (mem_filter.mp hq).2.not_ge (h q (mem_filter.mp (mem_filter.mp hq).1).1)
  · intro h q hq
    by_contra! hl
    have he : q ∈ paid N p :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hq,by linarith only [hl,(low_anchor hp).2]⟩,hl⟩
    rw [h] at he
    exact notMem_empty _ he

private theorem size_lower (hp : p ∈ single N) (hq : q ∈ rest N p) :
    0.105 ≤ V04.size N q := by
  obtain ⟨hpool,hr⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1
  obtain ⟨hm,ha⟩ := mem_sdiff.mp hq
  have he : start N p = (N-p).primeFactors.filter fun t => Tables.level N t = 0 :=
    (J12a.band_hits (by decide) hpool hr).symm
  have h : shifted ≤ V04.size N q := by
    refine le_of_not_gt fun hl => ha ?_
    rw [he]
    exact mem_filter.mpr ⟨hm,(Q01.level_zero_iff N q).mpr hl⟩
  unfold shifted at h
  linarith only [h]

def Eligible (N p : ℕ) (T : Finset ℕ) : Prop :=
  ∀ q ∈ T, q ∈ rest N p ∧ 0.2945 ≤ V04.size N q

theorem band_ok (N p : ℕ) : Eligible N p (band N p) := fun _ hq =>
  ⟨(mem_filter.mp (mem_filter.mp hq).1).1,le_of_not_gt (mem_filter.mp hq).2⟩

theorem capacity_sum (hp : p ∈ single N) {T : Finset ℕ} (hT : Eligible N p T) :
    R66A11.cap N p + 0.105 * (a N p : ℝ) + (∑ q ∈ T, V04.size N q) < 1.178 := by
  have h1 : 0.105 * (a N p : ℝ) ≤ ∑ q ∈ paid N p, V04.size N q := by
    rw [a,mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hq => size_lower hp (mem_filter.mp (mem_filter.mp hq).1).1
  have hd : Disjoint (paid N p) T := by
    exact disjoint_left.mpr fun q hq ht => (mem_filter.mp hq).2.not_ge (hT q ht).2
  have hu : paid N p ∪ T ⊆ rest N p := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · exact (mem_filter.mp (mem_filter.mp h).1).1
    · exact (hT q h).1
  have hw : (∑ q ∈ paid N p ∪ T, V04.size N q) ≤ ∑ q ∈ rest N p, V04.size N q :=
    sum_le_sum_of_subset_of_nonneg hu fun t _ _ =>
      div_nonneg (Real.log_natCast_nonneg t) (Real.log_natCast_nonneg N)
  rw [sum_union hd] at hw
  have hr : (∑ q ∈ rest N p, V04.size N q) =
      V04.size N (N-p) - ∑ q ∈ start N p, V04.size N q := by
    rw [rest,sum_sdiff_eq_sub (BM19.start_subset (ltN hp)),(BG19.clean_sizes (mem_filter.mp hp).1).2]
  unfold R66A11.cap
  linarith only [h1,hw,hr,BP19.size_lt_one hp]

theorem capacity_for (hp : p ∈ single N) {T : Finset ℕ} (hT : Eligible N p T) :
    R66A11.cap N p + 0.105 * (a N p : ℝ) + 0.2945 * (T.card : ℝ) < 1.178 := by
  have h2 : 0.2945 * (T.card : ℝ) ≤ ∑ q ∈ T, V04.size N q := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hq => (hT _ hq).2
  linarith only [capacity_sum hp hT,h2]

/-- The corner with three paid and two window-band factors vanishes
as soon as the anchor exceeds or equals .096. -/
theorem limits_for (hp : p ∈ single N) {T : Finset ℕ} (hT : Eligible N p T) :
    210 * a N p + 589 * T.card ≤ 1825 ∧
    (0.274 ≤ R66A11.cap N p → 210 * a N p + 589 * T.card ≤ 1807) := by
  have hl := (low_anchor hp).1
  unfold ordinary at hl
  have hc := capacity_for hp hT
  constructor
  · have h : 210 * (a N p : ℝ) + 589 * (T.card : ℝ) < 1826 := by linarith only [hc,hl]
    exact Nat.le_of_lt_succ (by exact_mod_cast h)
  · intro hd
    have h : 210 * (a N p : ℝ) + 589 * (T.card : ℝ) < 1808 := by linarith only [hc,hd]
    exact Nat.le_of_lt_succ (by exact_mod_cast h)

def quad (i j : ℕ) (c d e : ℝ) : ℝ :=
  1 - (i : ℝ) - (j : ℝ) + c * (i.choose 2 : ℝ) +
    d * (i : ℝ) * (j : ℝ) + e * (j.choose 2 : ℝ)

def rate (N p : ℕ) : ℝ := if 0.274 ≤ R66A11.cap N p then 1/2 else 31/72
def score (N p : ℕ) := quad (a N p) (b N p) (1/4) (rate N p) (2/3)

private theorem grid (i j d : ℕ) (hi : 1 ≤ i) (h : 210*i + 589*j ≤ 1825)
    (hd : d = 31 ∨ d = 36 ∧ 210*i + 589*j ≤ 1807) :
    72 + 18 * i.choose 2 + d*i*j + 48 * j.choose 2 ≤ 72*i + 72*j := by
  have hj : j ≤ 3 := by omega
  have hu : i ≤ 8 := by omega
  interval_cases j <;> interval_cases i <;> norm_num [Nat.choose] at * <;> omega

theorem outside_for (hp : p ∈ single N) (hu : p ∉ unitRows N)
    {T : Finset ℕ} (hT : Eligible N p T) :
    quad (a N p) T.card (1/4) (rate N p) (2/3) ≤ 0 := by
  have hi : 1 ≤ a N p := Nat.one_le_iff_ne_zero.mpr (mt (unit_zero hp).mpr hu)
  obtain ⟨h,h'⟩ := limits_for hp hT
  have aux (d : ℕ) (hd : d = 31 ∨ d = 36 ∧ 210*a N p + 589*T.card ≤ 1807) :
      72 + 18 * ((a N p).choose 2 : ℝ) + (d:ℝ)*a N p*T.card +
        48 * ((T.card).choose 2 : ℝ) ≤ 72*(a N p:ℝ) + 72*(T.card:ℝ) := by
    exact_mod_cast grid _ _ _ hi h hd
  unfold quad rate
  split
  · have hh := aux 36 (Or.inr ⟨rfl,h' ‹_›⟩)
    push_cast at hh
    linarith only [hh]
  · have hh := aux 31 (Or.inl rfl)
    push_cast at hh
    linarith only [hh]

theorem outside (hp : p ∈ single N) (hu : p ∉ unitRows N) : score N p ≤ 0 :=
  outside_for hp hu (band_ok N p)

#print axioms capacity_for
#print axioms outside

/-- Sharpness among quadratics with the indicated linear terms. The two
mixed bounds fix the two pure coefficients at their maximal values. -/
theorem pure_caps {c d e : ℝ} (hi : quad 8 0 c d e ≤ 0) (hj : quad 0 3 c d e ≤ 0) :
    c ≤ 1/4 ∧ e ≤ 2/3 := by
  norm_num [quad,Nat.choose] at hi hj
  constructor <;> linarith only [hi,hj]

theorem mixed_caps {d : ℝ} :
    (quad 3 2 (1/4) d (2/3) ≤ 0 ↔ d ≤ 31/72) ∧
    (quad 5 1 (1/4) d (2/3) ≤ 0 ↔ d ≤ 1/2) := by
  norm_num [quad,Nat.choose]
  constructor <;> constructor <;> intro h <;> linarith only [h]

/-- A unit row has exactly zero, one or three visible side factors.
The quadratic interpolates the zero-hit indicator at all three nodes. -/
theorem unit_score (hn : threshold ≤ N) (hu : p ∈ unitRows N) :
    score N p = if (window N p).card = 0 then 1 else 0 := by
  have ha := (unit_zero (mem_filter.mp hu).1).mp hu
  have hb := partition N p
  rw [ha,zero_add] at hb
  rw [score,ha,hb]
  rcases unit_cases hn hu with hs|hf|h3
  · norm_num [short_window hn hs,quad,Nat.choose]
  · have hp := (mem_filter.mp hf).1
    obtain ⟨x,hx,ho,_⟩ := R70A01.witness hn hp
    rw [odd_window hn hp hx ho]
    split <;> norm_num [quad,Nat.choose]
  · norm_num [h3,quad,Nat.choose]

theorem free_point (hn : threshold ≤ N) (hp : p ∈ single N) :
    score N p ≤ if (window N p).card = 0 then 1 else 0 := by
  by_cases hu : p ∈ unitRows N
  · exact (unit_score hn hu).le
  exact (outside hp hu).trans (ite_nonneg zero_le_one le_rfl)

def lower (N : ℕ) := ∑ p ∈ single N, score N p

theorem free_lower (hn : threshold ≤ N) : lower N ≤ ((free N).card : ℝ) := by
  rw [free,← sum_boole]
  exact sum_le_sum fun _ hp => free_point hn hp

/-- The loss relative to the zero-window count is supported entirely on
nonunit rows. -/
theorem free_gap (hn : threshold ≤ N) :
    ((free N).card : ℝ) - lower N =
      ∑ p ∈ single N \ unitRows N, -score N p := by
  have hs : unitRows N ⊆ single N := filter_subset _ _
  have hw : (unitRows N).filter (fun p => (window N p).card = 0) = free N := by
    ext p
    exact ⟨fun h => mem_filter.mpr ⟨hs (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨free_unit h,(mem_filter.mp h).2⟩⟩
  rw [sum_neg_distrib,sum_sdiff_eq_sub hs,sum_congr rfl (fun _ hp => unit_score hn hp),
    sum_boole,hw,lower,neg_sub]

theorem short_floor (hn : threshold ≤ N) :
    lower N - highCost N ≤ ((Band59.short N).card : ℝ) := by
  linarith only [free_lower hn,free_exact hn,far_le hn]

/-- Optional extension of the same window. Its boundary is r + 2s = 1
in exponent coordinates, so the anchor-side modulus stays below .5525. -/
def wide (N p : ℕ) := (rest N p).filter fun q =>
  0.2945 ≤ V04.size N q ∧ R66A11.cap N p + 2 * V04.size N q < 1.178

theorem wide_ok (N p : ℕ) : Eligible N p (wide N p) := fun _ hq =>
  ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1⟩

theorem band_subset (hp : p ∈ single N) : band N p ⊆ wide N p := by
  intro q hq
  obtain ⟨hw,hl⟩ := mem_filter.mp hq
  obtain ⟨hr,he⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hr,le_of_not_gt hl,by linarith only [he,Article169.Next75A20.cap_pos hp]⟩

theorem wide_level (hp : p ∈ single N) (hr : start N p = {r}) (hq : q ∈ wide N p) :
    R70A01.level N (r,q) < 0.5525 := by
  have hl := (mem_filter.mp hq).2.2
  have ha := (low_anchor hp).2
  rw [R66A11.cap,hr,sum_singleton] at ha hl
  change V04.size N r + V04.size N q < _
  linarith only [ha,hl]

theorem odd_seen (hn : threshold ≤ N) (hf : p ∈ Side75A07.full N) :
    (wide N p).Nonempty := by
  have ha := (mem_filter.mp hf).1
  obtain ⟨x,hx,ho,hw,_⟩ := R70A01.witness hn ha
  obtain ⟨hlist,hr⟩ := Article169.BP03.shape (mem_filter.mp hx).1 ho
  have hne : x.1 ≠ x.2 := (mem_filter.mp (mem_filter.mp hx).1).2
  have hs : x.2 ∈ rest N p := by
    rw [rest,mem_sdiff,hr,mem_singleton,Nat.mem_primeFactors_iff_mem_primeFactorsList,hlist]
    exact ⟨by simp,hne.symm⟩
  refine ⟨x.2,mem_filter.mpr ⟨hs,(cutoff hx).mp (hw.symm.trans (mem_filter.mp hf).2),?_⟩⟩
  have hl := (mem_filter.mp hx).2
  unfold R70A01.level at hl
  rw [R66A11.cap,hr,sum_singleton]
  linarith only [hl]

def wideScore (N p : ℕ) := quad (a N p) (wide N p).card (1/4) (rate N p) (2/3)
def wideLower (N : ℕ) := ∑ p ∈ single N, wideScore N p

theorem wide_point (hn : threshold ≤ N) (hp : p ∈ single N) :
    wideScore N p ≤ if (N-p).primeFactorsList.length < 3 then 1 else 0 := by
  by_cases hu : p ∈ unitRows N
  · have ha := (unit_zero hp).mp hu
    have ht := (limits_for hp (wide_ok N p)).1
    have hb : (wide N p).card ≤ 3 := by omega
    have hw : ¬ (N-p).primeFactorsList.length < 3 → 1 ≤ (wide N p).card := by
      intro h
      rcases unit_cases hn hu with hs|hf|h3
      · exact False.elim (h (mem_filter.mp hs).2)
      · exact card_pos.mpr (odd_seen hn hf)
      · have hle : b N p ≤ (wide N p).card := card_le_card (band_subset hp)
        have hsum := partition N p
        omega
    rw [wideScore,ha]
    split
    · interval_cases (wide N p).card <;> norm_num [quad,Nat.choose]
    · have h1 := hw ‹_›
      interval_cases (wide N p).card <;> norm_num [quad,Nat.choose]
  exact (outside_for hp hu (wide_ok N p)).trans (ite_nonneg zero_le_one le_rfl)

theorem wide_floor (hn : threshold ≤ N) :
    wideLower N ≤ ((Band59.short N).card : ℝ) := by
  rw [Band59.short,← sum_boole]
  exact sum_le_sum fun _ hp => wide_point hn hp

theorem final_floor (hn : threshold ≤ N) {β : ℝ} (hb : Band59.index ≤ β) :
    max (lower N - highCost N) (wideLower N) ≤ (D β N : ℝ) :=
  (max_le (short_floor hn) (wide_floor hn)).trans (Nat.cast_le.mpr (Band59.lower_count hn hb))

#print axioms mixed_caps
#print axioms free_gap
#print axioms wide_point
#print axioms final_floor

/-- Use the actual position of one band factor. A mixed incidence with
level at least .3905 excludes (3,2), .475 excludes (5,1), and .4955
excludes (2,2). The coefficients below have common denominator 144. -/
def ticks (N p q : ℕ) : ℕ :=
  let z := R66A11.cap N p + V04.size N q
  if 0.6735 ≤ z then 90 else if 0.653 ≤ z then 75 else if 0.5685 ≤ z then 72 else 62

private theorem marked_bound (hp : p ∈ single N) {T : Finset ℕ} (hT : Eligible N p T)
    (hq : q ∈ T) :
    (210:ℝ) * a N p + 589 * T.card + 2000 * (R66A11.cap N p + V04.size N q) < 2945 := by
  have ht : 0.2945 * ((T.erase q).card : ℝ) ≤ ∑ t ∈ T.erase q, V04.size N t := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ ht => (hT _ (mem_erase.mp ht).2).2
  rw [card_erase_of_mem hq,Nat.cast_sub (card_pos.mpr ⟨q,hq⟩),Nat.cast_one] at ht
  have hw := capacity_sum hp hT
  rw [← add_sum_erase T (V04.size N) hq] at hw
  linarith only [ht,hw]

private theorem marked_grid (i j d : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : 210*i + 589*j ≤ 1825)
    (hd : d = 62 ∨ d = 72 ∧ 210*i + 589*j ≤ 1807 ∨
      d = 75 ∧ 210*i + 589*j ≤ 1638 ∨ d = 90 ∧ 210*i + 589*j ≤ 1597) :
    144 + 36 * i.choose 2 + d*i*j + 96 * j.choose 2 ≤ 144*i + 144*j := by
  have hu : j ≤ 3 := by omega
  have hv : i ≤ 5 := by omega
  interval_cases j <;> interval_cases i <;> norm_num [Nat.choose] at * <;> omega

private theorem marked_point (hp : p ∈ single N) (hu : p ∉ unitRows N)
    {T : Finset ℕ} (hT : Eligible N p T) (hq : q ∈ T) :
    quad (a N p) T.card (1/4) ((ticks N p q:ℝ)/144) (2/3) ≤ 0 := by
  have hi : 1 ≤ a N p := Nat.one_le_iff_ne_zero.mpr (mt (unit_zero hp).mpr hu)
  have hj := card_pos.mpr (show T.Nonempty from ⟨q,hq⟩)
  have hb := marked_bound hp hT hq
  have h : 144 + 36 * (a N p).choose 2 + ticks N p q * a N p * T.card +
      96 * T.card.choose 2 ≤ 144 * a N p + 144 * T.card := by
    apply marked_grid _ _ _ hi hj (limits_for hp hT).1
    unfold ticks
    dsimp only
    split
    next hs =>
      have hh : (210:ℝ)*a N p + 589*T.card < 1598 := by linarith only [hb,hs]
      exact Or.inr (Or.inr (Or.inr ⟨rfl,Nat.le_of_lt_succ (by exact_mod_cast hh)⟩))
    split
    next hs =>
      have hh : (210:ℝ)*a N p + 589*T.card < 1639 := by linarith only [hb,hs]
      exact Or.inr (Or.inr (Or.inl ⟨rfl,Nat.le_of_lt_succ (by exact_mod_cast hh)⟩))
    split
    next hs =>
      have hh : (210:ℝ)*a N p + 589*T.card < 1808 := by linarith only [hb,hs]
      exact Or.inr (Or.inl ⟨rfl,Nat.le_of_lt_succ (by exact_mod_cast hh)⟩)
    exact Or.inl rfl
  have he : 144 + 36 * ((a N p).choose 2 : ℝ) + (ticks N p q:ℝ) * a N p * T.card +
      96 * (T.card.choose 2 : ℝ) ≤ 144 * (a N p:ℝ) + 144 * (T.card:ℝ) := by exact_mod_cast h
  unfold quad
  linarith only [he]

def refined (N p : ℕ) (T : Finset ℕ) : ℝ :=
  quad (a N p) T.card (1/4) 0 (2/3) +
    (a N p:ℝ) * ∑ q ∈ T, ((ticks N p q:ℝ)/144)

theorem refined_outside (hp : p ∈ single N) (hu : p ∉ unitRows N)
    {T : Finset ℕ} (hT : Eligible N p T) : refined N p T ≤ 0 := by
  rcases T.eq_empty_or_nonempty with ht|ht
  · have h := outside_for hp hu hT
    simpa [refined,ht,quad] using h
  obtain ⟨q,hq,hm⟩ := exists_max_image T (fun q => (ticks N p q:ℝ)/144) ht
  have hs := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul] at hs
  have hd := marked_point hp hu hT hq
  unfold refined quad
  unfold quad at hd
  linarith only [hd,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (a N p) : (0:ℝ) ≤ _)]

#print axioms refined_outside

theorem marked_caps {d : ℝ} :
    (quad 2 2 (1/4) d (2/3) ≤ 0 ↔ d ≤ 25/48) ∧
    (quad 4 1 (1/4) d (2/3) ≤ 0 ↔ d ≤ 5/8) := by
  norm_num [quad,Nat.choose]
  constructor <;> constructor <;> intro h <;> linarith only [h]

theorem ticks_lower (hq : 0.2945 ≤ V04.size N q) :
    rate N p ≤ (ticks N p q:ℝ)/144 := by
  unfold rate ticks
  dsimp only
  split_ifs <;> norm_num
  linarith

theorem dominates {T : Finset ℕ} (hT : Eligible N p T) :
    quad (a N p) T.card (1/4) (rate N p) (2/3) ≤ refined N p T := by
  have h := sum_le_sum (s := T) (fun q hq => ticks_lower (p := p) (hT q hq).2)
  rw [sum_const,nsmul_eq_mul] at h
  unfold refined quad
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (a N p) : (0:ℝ) ≤ _)]

theorem refined_unit (hu : p ∈ unitRows N) (T : Finset ℕ) :
    refined N p T = quad (a N p) T.card (1/4) (rate N p) (2/3) := by
  simp only [refined,quad,(unit_zero (mem_filter.mp hu).1).mp hu,Nat.cast_zero,
    mul_zero,zero_mul,add_zero]

def moment (N : ℕ) (T : ℕ → Finset ℕ) := ∑ p ∈ single N, refined N p (T p)

theorem refined_free (hn : threshold ≤ N) :
    moment N (band N) ≤ ((free N).card : ℝ) := by
  rw [free,← sum_boole]
  refine sum_le_sum fun p hp => ?_
  by_cases hu : p ∈ unitRows N
  · rw [refined_unit hu]
    exact (unit_score hn hu).le
  exact (refined_outside hp hu (band_ok N p)).trans (ite_nonneg zero_le_one le_rfl)

theorem refined_wide (hn : threshold ≤ N) :
    moment N (wide N) ≤ ((Band59.short N).card : ℝ) := by
  rw [Band59.short,← sum_boole]
  refine sum_le_sum fun p hp => ?_
  by_cases hu : p ∈ unitRows N
  · rw [refined_unit hu]
    exact wide_point hn hp
  exact (refined_outside hp hu (wide_ok N p)).trans (ite_nonneg zero_le_one le_rfl)

def certificate (N : ℕ) := max (moment N (band N) - highCost N) (moment N (wide N))

theorem improved (N : ℕ) :
    max (lower N - highCost N) (wideLower N) ≤ certificate N :=
  max_le_max (sub_le_sub (sum_le_sum fun p _ => dominates (band_ok N p)) le_rfl)
    (sum_le_sum fun p _ => dominates (wide_ok N p))

theorem certificate_short (hn : threshold ≤ N) :
    certificate N ≤ ((Band59.short N).card : ℝ) := by
  refine max_le ?_ (refined_wide hn)
  linarith only [refined_free hn,free_exact hn,far_le hn]

theorem certificate_count (hn : threshold ≤ N) {β : ℝ} (hb : Band59.index ≤ β) :
    certificate N ≤ (D β N : ℝ) :=
  (certificate_short hn).trans (Nat.cast_le.mpr (Band59.lower_count hn hb))

/-- The missing inequality is for two explicit finite moments. -/
theorem obstruction (h : ¬ Statement312) :
    ∃ N : ℕ, Even N ∧ threshold ≤ N ∧
      moment N (band N) - highCost N ≤ (3439258:ℝ)/10^12 * H N ∧
      moment N (wide N) ≤ (3439258:ℝ)/10^12 * H N := by
  unfold Statement312 at h
  push Not at h
  obtain ⟨N,he,hn,hd⟩ := h
  have hc := certificate_count (N := N) hn (β := b170) (by norm_num [Band59.index,b170])
  exact ⟨N,he,hn,max_le_iff.mp (hc.trans hd)⟩

#print axioms marked_caps
#print axioms improved
#print axioms refined_free
#print axioms refined_wide
#print axioms certificate_count
#print axioms obstruction

/-- The old two-level tariff is exact on clean ordered hits. Improving it
requires changing the observable or compensating elsewhere. -/
theorem tariff_exact (hn : threshold ≤ N) :
    oddLoss N = ∑ x ∈ oddPanel N, tariff N x *
      ((BP03.orderedHits N x ∩ Base57.clean N).card : ℝ) := by
  have he : highRows N = (oddPanel N).filter (fun x => 0.411 ≤ R70A01.level N x) := by
    ext x
    exact ⟨fun hx => mem_filter.mpr ⟨high_subset hx,(mem_filter.mp hx).2⟩,
      fun hx => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩⟩
  have hf : ((Side75A07.full N).card : ℝ) = ∑ x ∈ oddPanel N,
      ((BP03.orderedHits N x ∩ Base57.clean N).card : ℝ) := exact_count hn
  rw [odd_split hn,hf,far_exact hn,he,mul_sum,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases lt_or_ge (R70A01.level N x) 0.411 with h|h
  · rw [tariff,ite_eq_left h,ite_eq_right (not_le.mpr h),add_zero]
  · rw [tariff,ite_eq_right (not_lt.mpr h),ite_eq_left h]
    ring

#print axioms tariff_exact
end Article169.A76N07
