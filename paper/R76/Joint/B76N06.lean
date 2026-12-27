import A76N06

/-! Price mixed pairs between levels 0..2 and 3..11 with a separate
distribution radius on each rectangle. The high-rank test keeps the
original level budget and the positive rank-five refund. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
open scoped Classical
namespace Article169.B76N06
open Filter Finset Real Sift Thin Tables Angle Pricing Charge55 GoldbachBelowTwo.Sieve BQ16
open private Article169.BM06.facts from Route57.M06
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.acts from Route60.Q16
variable {N i j p q : ℕ} {t : Finset ℕ}

private def strip (N : ℕ) := (G19.late N).filter fun q ↦ 0 ≤ Tables.level N q ∧ Tables.level N q < 12
private def pairs (N : ℕ) := (strip N).powersetCard 2
private theorem prime (hq : q ∈ strip N) : q.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1

private theorem fits (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    ∃ k, t ∈ Scheme53.eligible N k := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  let k := Core53.labels (level N) t
  have hl : ∀ i ∈ k, i < 12 := by
    intro i hi
    simp only [k,Core53.labels,List.mem_insertionSort,List.mem_map,mem_toList] at hi
    obtain ⟨r,hr,rfl⟩ := hi
    exact (mem_filter.mp (hs hr)).2.2
  have hh : k.headD 0 < 100 := by
    cases h : k with
    | nil => decide
    | cons a l =>
      rw [h] at hl
      exact (hl a List.mem_cons_self).trans (by decide)
  have he : Core53.tag N k = level N := by funext r; exact ite_eq_right hh.not_ge
  have hf (r : ℕ) (hr : r ∈ t) := Article169.BM06.facts hn (mem_filter.mp (hs hr)).1
  refine ⟨k,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩,?_⟩⟩
  · exact fun r hr ↦ mem_filter.mpr ⟨(hf r hr).1, (mem_filter.mp (hs hr)).2.2.trans (by decide)⟩
  · rw [he]
  · exact fun r hr ↦ (hf r hr).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun r hr ↦ (hf r hr).2.2


private theorem pr (hi : i < 12) (hp : p ∈ J12a.band N i) : p.Prime :=
  prime (N := N) (mem_filter.mpr ⟨(mem_filter.mp hp).1,Nat.zero_le _,(mem_filter.mp hp).2 ▸ hi⟩)

private theorem cross_eq (hi : i < 12) (hj : j < 12) (hne : i ≠ j) (N : ℕ) :
    cross N i j = ∑ t ∈ Article169.BQ16.keys N i j, Article169.BQ16.acts N t := by
  rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
  simp only [Article169.BQ16.acts,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := J12a.band N i ×ˢ J12a.band N j)]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold countAt
  rw [sum_boole,← Nat.cast_mul,← card_product]
  congr 2
  ext ⟨r,s⟩
  simp only [mem_product,mem_filter]
  by_cases h : r ∈ J12a.band N i ∧ s ∈ J12a.band N j
  · have hpr : ∀ q ∈ ({r,s} : Finset ℕ), q.Prime := by
      simp [pr hi h.1,pr hj h.2]
    rw [modulus,← Q10.forall_dvd_iff_prod_dvd _ _ hpr]
    simp [h.1,h.2]
  · tauto

private def edge (i : ℕ) : ℚ := Tables.edges.getD (i+1) 0
private def expo (i j : ℕ) : ℚ := 0.499899 - edge i - edge j
private def argQ (i j : ℕ) : ℚ := expo i j * 11.49
private def capQ (i j : ℕ) : ℚ := 3.562588 / argQ i j + 1/10^6
private def bound (i j : ℕ) : ℚ := 12.902353 * capQ i j * (BL09.width i * BL09.width j)
private def rad (N i j : ℕ) := (N:ℝ) ^ (expo i j:ℝ)

private theorem data : ∀ i ∈ range 3, ∀ j ∈ Ico 3 12,
    100/1149 ≤ expo i j ∧ 0 < argQ i j ∧ argQ i j ≤ 3 := by decide +kernel

private theorem param (hi : i ∈ range 3) (hj : j ∈ Ico 3 12) :
    ordinary ≤ (expo i j:ℝ) ∧ 0 < (argQ i j:ℝ) ∧ (argQ i j:ℝ) ≤ 3 := by
  unfold ordinary
  obtain ⟨ha,hb,hc⟩ := data i hi j hj
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  push_cast at ha'
  exact ⟨ha',by exact_mod_cast hb,by exact_mod_cast hc⟩

private theorem fac (hn : threshold ≤ N) (hi : i ∈ range 3) (hj : j ∈ Ico 3 12) :
    Kernel53.factor true N ordinary (rad N i j) ≤ (capQ i j:ℝ) := by
  obtain ⟨_,hl,hu⟩ := param hi hj
  unfold capQ
  push_cast
  refine BL07.ordinary_le (a := (expo i j:ℝ)) hn le_rfl hl ?_ ?_
  · unfold argQ ordinary
    push_cast
    exact le_of_eq (by ring)
  · rw [buchstabF_on_zero_three _ hl hu]
    exact div_le_div_of_nonneg_right BD07.constant_upper hl.le

private theorem edge_le (hn : threshold ≤ N) (hi : i < 12) (hp : p ∈ J12a.band N i) :
    (p:ℝ) ≤ (N:ℝ) ^ (edge i:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [← log_le_log_iff (by exact_mod_cast (pr hi hp).pos)
    (rpow_pos_of_pos (zero_lt_one.trans hN) _),log_rpow (zero_lt_one.trans hN),
    ← div_le_iff₀ (log_pos hN)]
  have hl := (mem_filter.mp hp).2
  exact (lt_of_not_ge fun h ↦ (show ¬ i+1 ≤ Tables.level N p by omega)
    ((V18.le_level_iff (by omega : 1 ≤ i+1) (by omega)).mpr h)).le

private theorem hd (hi : i ∈ range 3) (hj : j ∈ Ico 3 12) :
    i < 12 ∧ j < 12 ∧ i ≠ j := by
  simp only [mem_range,mem_Ico] at hi hj
  omega

private theorem support (hn : threshold ≤ N) (hi : i ∈ range 3) (hj : j ∈ Ico 3 12)
    (ht : t ∈ Article169.BQ16.keys N i j) :
    t ∈ pairs N ∧ (modulus t:ℝ) * Kernel53.level N ordinary (rad N i j) ≤
      (N:ℝ) ^ (0.499899:ℝ) := by
  obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  obtain ⟨h1,h2,hne⟩ := hd hi hj
  have hab := Article169.BQ16.apart hne ha hb
  change {a,b} ∈ pairs N ∧ (modulus {a,b}:ℝ) * _ ≤ _
  constructor
  · refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr ⟨a,b,hab,rfl⟩⟩
    have hmem {u v : ℕ} (hu : u < 12) (hv : v ∈ J12a.band N u) : v ∈ strip N :=
      mem_filter.mpr ⟨(mem_filter.mp hv).1,Nat.zero_le _,(mem_filter.mp hv).2.trans_lt hu⟩
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact hmem h1 ha
    · exact hmem h2 hb
  · have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    rw [modulus,prod_pair hab,Nat.cast_mul,Kernel53.level,
      max_eq_right (show Core53.z N ordinary ≤ rad N i j from
        rpow_le_rpow_of_exponent_le hN.le (param hi hj).1),rad]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (edge_le hn h1 ha) (edge_le hn h2 hb)
      (Nat.cast_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
    rw [← rpow_add h0,← rpow_add h0,expo]
    push_cast
    congr 1
    ring

private theorem recips (hn : threshold ≤ N) (hi : i ∈ range 3) (hj : j ∈ Ico 3 12) :
    (∑ t ∈ Article169.BQ16.keys N i j, 1 / ((modulus t).totient:ℝ)) ≤
      ((BL09.width i * BL09.width j:ℚ):ℝ) := by
  obtain ⟨h1,h2,hne⟩ := hd hi hj
  rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N),Rat.cast_mul]
  have hz (k : ℕ) (hk : k < 12) :
      0 ≤ ∑ q ∈ J12a.band N k, 1 / ((q:ℝ)-1) :=
    sum_nonneg fun q hq ↦ div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast (pr hk hq).one_le))
  refine le_trans (le_of_eq ?_) (mul_le_mul (BL09.band_numeric hn (show i < 16 by omega))
    (BL09.band_numeric hn (show j < 16 by omega)) (hz j h2)
    ((hz i h1).trans (BL09.band_numeric hn (by omega))))
  rw [sum_product,sum_mul]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  have hpr : ∀ q ∈ ({a,b} : Finset ℕ), q.Prime := by
    simp [pr h1 ha,pr h2 hb]
  change 1 / ((modulus {a,b}).totient:ℝ) = _
  rw [← Z13.rho_eq hpr,Y05.rho,prod_pair (Article169.BQ16.apart hne ha hb)]
  rfl

theorem cross_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ range 3)
    (hj : j ∈ Ico 3 12) :
    cross N i j ≤ (bound i j:ℝ) * H N + 3 * totalErr N := by
  obtain ⟨h1,h2,hne⟩ := hd hi hj
  let S := Article169.BQ16.keys N i j
  have herr := BM17.mixed_abs_sum (s := S) (D := fun _ ↦ rad N i j) hn
    (fun _ h ↦ fits hn (support hn hi hj h).1)
    (fun _ h ↦ (support hn hi hj h).2) true (by norm_num : (0:ℝ) ≤ 2)
    (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  have hc : 0 ≤ (capQ i j:ℝ) := by
    have hh := (param hi hj).2.1
    unfold capQ
    push_cast
    positivity
  have hmain : (∑ t ∈ S, Ideal53.price true N (modulus t) ordinary (rad N i j) (T09.X N))
      ≤ (bound i j:ℝ) * H N := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul
      (mul_le_mul_of_nonneg_left (fac hn hi hj) (mul_nonneg (BL01.mass_nonneg N)
        (positive_density he ordinary).le)) (recips hn hi hj)
      (sum_nonneg fun _ _ ↦ by positivity) (mul_nonneg (mul_nonneg
        (BL01.mass_nonneg N) (positive_density he ordinary).le) hc)).trans ?_)
    · rw [mul_sum]
      exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
    · have hw : 0 ≤ ((BL09.width i * BL09.width j:ℚ):ℝ) :=
        le_trans (sum_nonneg fun _ _ ↦ by positivity) (recips hn hi hj)
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Integrated56.product hn he) hc) hw
      unfold bound
      push_cast at h ⊢
      convert h using 1
      ring
  rw [cross_eq h1 h2 hne,show (3:ℝ) = 1+2 by norm_num]
  refine le_trans ?_ (add_le_add hmain herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (Test53.tests hn he
    (by norm_num [ordinary] : 0 < ordinary) (modulus t) (rad N i j)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

open private Article169.BQ12.counts from Route60.Q12
private def tax (i : ℕ) := [0,0,0,26436559,21494144,11751768,10163717,19815046,9783599,7956720].getD i (0:ℕ)
private def mulFee (s : List ℕ) := Duo55.hits s * (s.map tax).sum
private def coeff (j : ℕ) : ℚ := tax (BG12.bin j) / (10^7:ℚ)

private theorem labelSum (s : List ℕ) :
    ((s.map (tax ∘ BG12.bin)).sum:ℝ) =
      ∑ j ∈ Ico 3 12, (tax (BG12.bin j):ℝ) * (s.count j : ℝ) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Function.comp_apply,List.count_cons,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero,beq_iff_eq,mul_add,sum_add_distrib,ih]
    have h : ∑ j ∈ Ico 3 12, (tax (BG12.bin j):ℝ) * (if a = j then 1 else 0) =
        (tax (BG12.bin a):ℝ) := by
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
      split
      · rfl
      · rename_i ha
        rw [mem_Ico] at ha
        rcases (show a < 3 ∨ 12 ≤ a by omega) with h|h
        · interval_cases a <;> norm_num [BG12.bin,tax]
        · unfold BG12.bin
          split_ifs <;> first | omega | norm_num [tax,List.getD]
    rw [h,add_comm]

private theorem hitsSum (s : List ℕ) :
    (Duo55.hits s:ℝ) = ∑ i ∈ range 3, (s.count i:ℝ) := by
  induction s with
  | nil => simp [Duo55.hits]
  | cons a s ih =>
    unfold Duo55.hits at *
    simp only [List.filter_cons,List.count_cons,beq_iff_eq,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,sum_add_distrib,Finset.sum_ite_eq,mem_range]
    by_cases h : a < 3 <;> simp [h,ih]

private theorem mixed_eq (N : ℕ) :
    (∑ p ∈ V20.survivors N, (mulFee (R66A20.word N p):ℝ) / 10^7) =
      ∑ i ∈ range 3, ∑ j ∈ Ico 3 12, (coeff j:ℝ) * cross N i j := by
  simp only [cross,mul_sum]
  rw [sum_comm (s := range 3)]
  simp_rw [sum_comm (s := range 3) (t := V20.survivors N)]
  rw [sum_comm (s := Ico 3 12)]
  refine sum_congr rfl fun p hp ↦ ?_
  have hh : Duo55.hits (R66A20.word N p) = Duo55.hits (V20.low N (N-p)) :=
    (Article169.BQ12.counts _).1
  rw [mulFee,hh,R66A20.word,List.map_map,Nat.cast_mul,hitsSum,labelSum,mul_sum,sum_div]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_mul,sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [mem_range,mem_Ico] at hi hj
  rw [countAt,countAt,BN01.band_card hp (by omega : i < 16),BN01.band_card hp (by omega : j < 16),coeff]
  push_cast
  ring

private theorem mixed (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, (mulFee (R66A20.word N p):ℝ) / 10^7) ≤
      6.473669 * H N + 112.6276848 * totalErr N := by
  have h : (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, coeff j * bound i j) ≤ 6.473669 ∧
      (∑ _i ∈ range 3, ∑ j ∈ Ico 3 12, coeff j * 3) = 112.6276848 := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).mpr h.1
  have h2 := congrArg (fun r : ℚ ↦ (r:ℝ)) h.2
  push_cast at h1 h2
  rw [mixed_eq]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h1 (P13.hpos (above hn)).le)
    (congrArg (fun x : ℝ ↦ x * totalErr N) h2).le)
  simp only [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
  have hh := mul_le_mul_of_nonneg_left (cross_bound hn he hi hj)
    (show 0 ≤ (coeff j:ℝ) by unfold coeff; positivity)
  linarith only [hh]

open private Article169.R66A20.code Article169.R66A20.cost Article169.R66A20.rough_budget
  Article169.R66A20.stripCode Article169.R66A20.diag_upper Article169.R66A20.cross_upper from R66A20
open private Article169.BP12.envelope from Route59.P12
open private Article169.BG12.fast from Route57.G12
open private Article169.BQ12.single Article169.BQ12.cost Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
open R66A20
variable {k : ℕ}


open private Article169.R66A20.label from R66A20

open private Article169.Next75A10.encode from Next75A10

private def prices : Rates :=
  ⟨50519545,0,37493065,27435480,15291065,7899341,
    28604310,19275865,14150078,26873825,19295210,12662970⟩

private def fee (i : ℕ) : ℕ := if i = 10 then 2264149 else 0

private def unitsDue (s : List ℕ) :=
  amount prices s + (s.map fee).sum +
    11462040 * (Duo55.hits s).choose 2 +
    3396227 * (Duo55.hits s - s.count 0).choose 2 + mulFee s

private def test (t : List ℕ) : Bool :=
  let s := t.filter (· < 14)
  let v := Article169.BG12.fast s
  decide (v + (if t.length = 5 ∧ 0 < v then 15849054 else 0) ≤ (unitsDue s : ℤ))

local notation "cost₀" => Article169.R66A20.cost

private def Checked (k : ℕ) := (X01.enum cost₀ k 1000000 0).all test = true

set_option maxHeartbeats 1200000000 in
private theorem check5 : Checked 5 := by unfold Checked; decide +kernel
set_option maxHeartbeats 1200000000 in
private theorem check6 : Checked 6 := by unfold Checked; decide +kernel
set_option maxHeartbeats 1200000000 in
private theorem check7 : Checked 7 := by unfold Checked; decide +kernel
abbrev rows := Next75A10.rows

def bonus (N p : ℕ) : ℝ :=
  if (N-p).primeFactorsList.length = 5 ∧ 0 < W N (N-p) then 1.5849054 else 0

def due (N p : ℕ) := (unitsDue (word N p) : ℝ) / 10^7

private theorem point (h : p ∈ rows N) :
    V17.positive N (N-p) + bonus N p ≤ due N p := by
  obtain ⟨hp,hk⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have hc : Checked (N-p).primeFactorsList.length := by
    rcases (show (N-p).primeFactorsList.length = 5 ∨ (N-p).primeFactorsList.length = 6 ∨
      (N-p).primeFactorsList.length = 7 by omega) with e|e|e
    · rw [e]; exact check5
    · rw [e]; exact check6
    · rw [e]; exact check7
  have ht := List.all_eq_true.mp hc _ (Article169.Next75A10.encode hp rfl)
  simp only [test,Article169.R66A20.stripCode,List.length_map,(X08.budget hp).1,
    decide_eq_true_eq] at ht
  let s := V20.low N (N-p)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hw : W N (N-p) ≤ (Article169.BG12.fast (word N p) : ℝ) / 10^7 := by
    rw [W,ite_eq_left (mem_filter.mp hp).2.1,V20.units_low]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Article169.BP12.envelope hs hb)
      (by norm_num)
  unfold V17.positive bonus due
  by_cases hv : 0 < W N (N-p)
  · have hz : 0 < Article169.BG12.fast (word N p) := by
      exact_mod_cast (show (0:ℝ) < Article169.BG12.fast (word N p) by linarith only [hv,hw])
    rw [max_eq_left hv.le]
    change Article169.BG12.fast (word N p) +
      (if (N-p).primeFactorsList.length = 5 ∧ 0 < Article169.BG12.fast (word N p)
        then 15849054 else 0) ≤ (unitsDue (word N p) : ℤ) at ht
    by_cases he : (N-p).primeFactorsList.length = 5 <;>
      simp only [he,hz,hv,and_self,false_and,ite_true,ite_false] at ht ⊢ <;>
      have ha := (Int.cast_le (R := ℝ)).mpr ht <;> push_cast at ha <;> linarith only [ha,hw]
  · rw [max_eq_right (le_of_not_gt hv),ite_eq_right (fun h ↦ hv h.2),zero_add]
    positivity


private def scaled (i : ℕ) := 40 * fee (BG12.bin i)

private theorem scale_eq (s : List ℕ) :
    Article169.BQ12.single scaled s = 40 * Article169.BQ12.single (fee ∘ BG12.bin) s := by
  have h : (s.map scaled).sum = 40 * (s.map (fee ∘ BG12.bin)).sum := by
    induction s with
    | nil => simp
    | cons a s ih => simp only [List.map_cons,List.sum_cons,ih,mul_add,scaled,Function.comp_apply]
  rw [Article169.BQ12.single,Article169.BQ12.single,h,Nat.cast_mul,Nat.cast_ofNat]
  ring

private theorem single_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, Article169.BQ12.single (fee ∘ BG12.bin) (Article169.BQ12.labels N p))
      ≤ 12.902353 * H N * 0.012988371 + 18 * totalErr N := by
  have ha : ∀ j : Fin 16, scaled j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, (scaled i : ℚ) / 10^7 * BE15.budget i) ≤
      51953484 / 10^8 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  have h := Article169.BQ12.cost hn he scaled (by norm_num : (0:ℝ) ≤ 0.51953484)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))
  simp only [scale_eq,← mul_sum] at h
  linarith only [h]

theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) ≤
      12.047277 * H N + 235.2227916 * totalErr N := by
  have eq : (∑ p ∈ V20.survivors N, due N p) = tariff prices (10^7) N +
      (∑ p ∈ V20.survivors N, Article169.BQ12.single (fee ∘ BG12.bin) (Article169.BQ12.labels N p)) +
        1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N +
        (∑ p ∈ V20.survivors N, (mulFee (word N p):ℝ) / 10^7) := by
    rw [← sum_price,Duo55.moments,Base60.sidePairs,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hh : Duo55.hits (word N p) = Base60.h N p := (Article169.BQ12.counts _).1
    have ha : (word N p).count 0 = Base60.a N p :=
      Article169.R66A20.label hp (by decide : 0 < 8)
    rw [due,unitsDue,hh,ha]
    simp only [Base60.b,Base60.h,word,Article169.BQ12.single,Article169.BQ12.labels,
      List.map_map,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [eq]
  have hs := BQ05.explicit hn he
  rw [← BQ01.pairs] at hs
  have h33 := Article169.R66A20.diag_upper hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441765) (by decide +kernel)
  have h34 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516964) (by decide +kernel)
  have h35 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112170260) (by decide +kernel)
  have h36 := Article169.R66A20.cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244716388) (by decide +kernel)
  have h44 := Article169.R66A20.diag_upper hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364167218) (by decide +kernel)
  have h45 := Article169.R66A20.cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193396319) (by decide +kernel)
  have h46 := Article169.R66A20.cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340895512) (by decide +kernel)
  have h55 := Article169.R66A20.diag_upper hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981722493) (by decide +kernel)
  have h56 := Article169.R66A20.cross_upper hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220105652) (by decide +kernel)
  have h66 := Article169.R66A20.diag_upper hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267596899) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  norm_num [tariff,prices]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,hs, BE07.explicit_error hn he,
    R71A11.explicit_all_refined hn he, mixed hn he, single_bound hn he, P13.hpos (above hn)]

def refund (N : ℕ) := ∑ p ∈ rows N,
  (min (V17.positive N (N-p)) (pay (charge N) (N-p)) + bonus N p)

def unused (N : ℕ) := ∑ p ∈ V20.survivors N \ rows N, due N p

theorem nonneg (N : ℕ) : 0 ≤ refund N ∧ 0 ≤ unused N := by
  refine ⟨sum_nonneg fun p _ ↦ add_nonneg (le_min (le_max_right _ _)
    (sum_nonneg fun i _ ↦ charge_nonneg N i _)) ?_,
    sum_nonneg fun _ _ ↦ by unfold due; positivity⟩
  unfold bonus
  split <;> norm_num

/-- All three ranks draw on the same moments, once per surviving prime. -/
theorem ranks (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 5 8, reduced N (charge N) i) + refund N + unused N ≤
      12.047277 * H N + 235.2227916 * totalErr N := by
  have hs : rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  refine le_trans ?_ (budget hn he)
  rw [← sum_sdiff hs,add_comm (∑ p ∈ V20.survivors N \ rows N, due N p)]
  refine add_le_add ?_ le_rfl
  unfold reduced
  rw [sum_fiberwise_eq_sum_filter (live N) (Ico 5 8) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
  change (∑ p ∈ rows N, U20.residual N (N-p)) + refund N ≤ _
  rw [refund,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← add_assoc,V17.residual_add_min]
  exact point hp

abbrev low := Next75A10.low

def credits (N : ℕ) := refund N + unused N + R70A11.refund N

theorem credits_nonneg (N : ℕ) : 0 ≤ credits N :=
  add_nonneg (add_nonneg (nonneg N).1 (nonneg N).2) (R70A11.refund_nonneg N)

theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + credits N ≤
      13.39427546677 * H N + 239.9775084 * totalErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low Next75A10.low credits
  linarith only [ranks hn he,R70A11.all_fees hn he]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + credits N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
      J07a.credit N - V17.saving N + 13.39427546677 * H N + 239.9775084 * totalErr N := by
  unfold Sharp54.bill
  linarith only [high hn he]

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    51.65120203022149 * H N + credits N + J07a.credit N + V17.saving N -
      low N - 18 * (OffDiagonal.count N : ℝ) < 18 * (D b170 N : ℝ) := by
  filter_upwards [Sieve74.eventual_floor,Prefix54.eventual,eventually_ge_atTop threshold]
    with N h hb hn he
  linarith only [(h he).2,bill hn he,Band55.small_error hn hb,P13.hpos (above hn)]


#print axioms ranks
#print axioms high
#print axioms bill
#print axioms eventual_count
end Article169.B76N06
