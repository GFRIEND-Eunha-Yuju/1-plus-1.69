import Route53.S14
import Route53.S03
import Route52.J12a

/-! Compression of all negative triple rows into four nonnegative singleton
charges. Frequencies count positions, so equal labels keep their multiplicity. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.BL16
open Finset Tables Book52 Sift V20 Thin Real

variable {N m p i : ℕ} {r : Row}

/-- All ordinary rows with three marks. -/
def triples := marked.filter fun r => r.key.length == 3

theorem shape_triples : triples.length = 86 ∧
    ∀ r ∈ triples, r.sign = -1 ∧ r.key.headD 0 < 100 := by decide +kernel

/-- Positive integer cost before division by ten million. -/
def cost (s : List ℕ) : ℤ :=
  (triples.map fun r => (r.amp : ℤ) * Pattern.freq s r.key).sum

theorem cost_nonneg (s : List ℕ) : 0 ≤ cost s := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-- A singleton charge table in integer units. -/
def bill (i : ℕ) : ℤ := [834000000,828000000,519000000,119000000].getD i 0

/-- The original singleton amplitudes, excluding the switch row. -/
def single (i : ℕ) : ℤ := if i = 0 then 95094340 else debits.getD i 0

/-- Local overlap for at most nine marks and the two longer budget checks. -/
structure Cover (d : ℤ) (w : ℕ → ℤ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  local_bound : ∀ r ∈ triples, 28 * d * r.amp ≤ (r.key.map w).sum
  ten : (X01.enum X08.pr 10 1149 0).all (fun s => decide (d * cost s ≤ (s.map w).sum)) = true
  eleven : (X01.enum X08.pr 11 1149 0).all (fun s => decide (d * cost s ≤ (s.map w).sum)) = true

theorem bill_cover : Cover 1 bill := by
  constructor
  · intro i
    by_cases h : i < 4
    · interval_cases i <;> decide
    · rw [bill, List.getD_eq_default _ _ (show 4 ≤ i by omega)]
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem single_cover : Cover 1000 (fun i => 7766 * single i) := by
  constructor
  · intro i
    unfold single
    split <;> positivity
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def fee (x : List ℕ) : ℤ :=
  (triples.map fun r => if x == r.key then (r.amp : ℤ) else 0).sum

private theorem transpose (qs : List (List ℕ)) :
    (triples.map fun r => (r.amp : ℤ) * qs.count r.key).sum = (qs.map fee).sum := by
  induction qs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih, fee, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [List.count_cons]
    split <;> push_cast <;> ring

private theorem cost_eq (s : List ℕ) : cost s = ((s.sublistsLen 3).map fee).sum := by
  rw [← transpose]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  rw [Pattern.freq_eq, show r.key.length = 3 from eq_of_beq (List.mem_filter.mp hr).2]

private theorem lookup (x : List ℕ) :
    fee x = 0 ∨ ∃ r ∈ triples, x = r.key ∧ fee x = r.amp := by
  have hd : (triples.map Row.key).Nodup :=
    shape.2.1.sublist ((List.filter_sublist.trans List.filter_sublist).map Row.key)
  unfold fee
  generalize triples = rs at *
  induction rs with
  | nil => exact Or.inl rfl
  | cons r rs ih =>
    obtain ⟨hn,h⟩ := List.nodup_cons.mp hd
    rw [List.map_cons,List.sum_cons]
    by_cases he : x = r.key
    · subst x
      refine Or.inr ⟨r,List.mem_cons_self,rfl,?_⟩
      have hz : (rs.map fun a => if r.key == a.key then (a.amp : ℤ) else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
        exact ite_eq_right fun e => hn (List.mem_map.mpr ⟨b,hb,(eq_of_beq e).symm⟩)
      rw [hz, add_zero, ite_eq_left (by simp)]
    · rw [ite_eq_right (by simpa using he), zero_add]
      exact (ih h).imp_right fun ⟨a,ha,e,hv⟩ => ⟨a,List.mem_cons_of_mem _ ha,e,hv⟩

/-- Total singleton charge on subsequences of a fixed length. -/
def incidenceSum (w : ℕ → ℤ) (k : ℕ) (s : List ℕ) :=
  ((s.sublistsLen k).map fun x => (x.map w).sum).sum

private theorem step (w : ℕ → ℤ) (k a : ℕ) (s : List ℕ) :
    incidenceSum w (k+1) (a::s) = incidenceSum w (k+1) s +
      ((s.length.choose k : ℤ) * w a + incidenceSum w k s) := by
  simp only [incidenceSum, List.sublistsLen_succ_cons, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, List.map_cons, List.sum_cons, List.sum_map_add,
    List.map_const', List.sum_replicate, nsmul_eq_mul, List.length_sublistsLen]

private theorem twice (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * (n - 1 : ℤ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

/-- Each marked position occurs in exactly the pairs of other positions. -/
theorem overlap (w : ℕ → ℤ) (s : List ℕ) :
    2 * incidenceSum w 3 s =
      ((s.length:ℤ)-1) * ((s.length:ℤ)-2) * (s.map w).sum := by
  have pair (l : List ℕ) : incidenceSum w 2 l = ((l.length:ℤ)-1) * (l.map w).sum := by
    induction l with
    | nil => simp [incidenceSum]
    | cons a l ih =>
      have h : incidenceSum w 1 l = (l.map w).sum := by
        simp [incidenceSum,List.sublistsLen_one,Function.comp_def]
      rw [step, ih, h, Nat.choose_one_right, List.length_cons, List.map_cons, List.sum_cons]
      push_cast
      ring
  induction s with
  | nil => simp [incidenceSum]
  | cons a s ih =>
    rw [step, pair, List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    linarith only [ih, congrArg (· * w a) (twice s.length)]

private theorem sum_nonnegative {w : ℕ → ℤ} (hw : ∀ i, 0 ≤ w i) (s : List ℕ) :
    0 ≤ (s.map w).sum := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact hw i

variable {d : ℤ} {w : ℕ → ℤ}

theorem short (h : Cover d w) (s : List ℕ) (hl : s.length ≤ 9) :
    d * cost s ≤ (s.map w).sum := by
  have hb (x : List ℕ) : 28 * d * fee x ≤ (x.map w).sum := by
    rcases lookup x with e | ⟨r,hr,rfl,e⟩
    · rw [e,mul_zero]
      exact sum_nonnegative h.nonneg x
    rw [e]
    exact h.local_bound r hr
  have ht : 28 * d * cost s ≤ incidenceSum w 3 s := by
    rw [cost_eq, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun x _ => hb x
  have hc : ((s.length:ℤ)-1) * ((s.length:ℤ)-2) ≤ 56 := by
    have hh : (s.length:ℤ) ≤ 9 := by exact_mod_cast hl
    nlinarith only [hh, Int.natCast_nonneg s.length]
  linarith only [ht, overlap w s, mul_le_mul_of_nonneg_right hc (sum_nonnegative h.nonneg s)]

/-- The strict logarithmic budget reduces lengths ten and eleven to a finite test. -/
theorem covered (h : Cover d w) (hm : m < N) (hr : rough N m) :
    d * cost (low N m) ≤ ((low N m).map w).sum := by
  let s := low N m
  by_cases hs : s.length ≤ 9
  · exact short h s hs
  have hi : ∀ i ∈ s, i < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hp : (s.map X08.pr).sum < 1149 := by
    have ha : s.Sublist (marks N m) := List.filter_sublist
    have hb := (List.dedup_sublist m.primeFactorsList).map (fun q => X08.pr (level N q))
    apply lt_of_le_of_lt ((ha.map X08.pr).sum_le_sum fun _ _ => Nat.zero_le _)
    rw [marks, ((List.perm_insertionSort _ _).map X08.pr).sum_eq, List.map_map]
    exact (hb.sum_le_sum fun _ _ => Nat.zero_le _).trans_lt (X08.rough_budget hm hr)
  have ht : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hh := List.length_nsmul_le_sum (s.map X08.pr) 100 (by
    intro x hx
    obtain ⟨i,him,rfl⟩ := List.mem_map.mp hx
    exact X08.pr_mono 0 i (Nat.zero_le _) ((hi i him).trans (by decide)))
  rw [List.length_map, smul_eq_mul] at hh
  have he := X01.mem_enum (lo := 0) ht rfl
    (fun i hx => ⟨Nat.zero_le i, (hi i hx).trans (by decide)⟩) hp X08.pr_mono
  rcases (show s.length = 10 ∨ s.length = 11 by omega) with hl | hl
  · rw [hl] at he
    exact of_decide_eq_true (List.all_eq_true.mp h.ten s he)
  · rw [hl] at he
    exact of_decide_eq_true (List.all_eq_true.mp h.eleven s he)

/-- Normalized mass of the negative triple incidences at one complement. -/
def mass (N p : ℕ) := (cost (low N (N-p)) : ℝ) / 10^7

def singles (N p : ℕ) (w : ℕ → ℤ) :=
  ∑ i ∈ range 16, (w i : ℝ) / 10^7 * ((marks N (N-p)).count i : ℝ)

theorem mass_nonneg (N p : ℕ) : 0 ≤ mass N p :=
  div_nonneg (by exact_mod_cast cost_nonneg (low N (N-p))) (by norm_num)

private theorem histogram (s : List ℕ) (w : ℕ → ℤ) :
    ((s.filter (· < 16)).map w).sum = ∑ i ∈ range 16, w i * (s.count i : ℤ) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.count_cons, Nat.cast_add, mul_add, sum_add_distrib, ← ih,
      List.filter_cons, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero,
      mul_ite, mul_one, mul_zero, beq_iff_eq, sum_ite_eq, mem_range]
    by_cases h : a < 16 <;> simp [h, add_comm]

theorem singles_eq (N p : ℕ) (w : ℕ → ℤ) :
    singles N p w = (((low N (N-p)).map w).sum : ℝ) / 10^7 := by
  rw [low, histogram, Int.cast_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, Int.cast_natCast, div_mul_eq_mul_div]

theorem pointwise (hp : p ∈ survivors N) (h : Cover d w) :
    (d : ℝ) * mass N p ≤ singles N p w := by
  obtain ⟨ha,hr⟩ := mem_filter.mp hp
  obtain ⟨hb,hc⟩ := mem_filter.mp (mem_filter.mp ha).1
  have hm := Nat.sub_lt (hc.pos.trans (mem_range.mp hb)) hc.pos
  rw [singles_eq, mass, ← mul_div_assoc, ← Int.cast_mul]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (covered h hm hr)) (by norm_num)

/-- The four nonzero charges suffice even on repeated labels. -/
theorem four_singletons (hp : p ∈ survivors N) : mass N p ≤ singles N p bill := by
  simpa only [Int.cast_one, one_mul] using pointwise hp bill_cover

/-- Comparison with the original singleton amplitudes, without the switch. -/
theorem original_singletons (hp : p ∈ survivors N) :
    mass N p ≤ 7.766 * singles N p single := by
  have h := pointwise hp single_cover
  rw [singles_eq, List.sum_map_mul_left, Int.cast_mul] at h
  rw [singles_eq]
  norm_num only [Int.cast_ofNat] at h
  linarith only [h]

/-- Exact singleton transposition onto eligible primes in one band. -/
theorem hits (N : ℕ) (hi : i < 16) :
    (∑ p ∈ survivors N, ((marks N (N-p)).count i : ℝ)) =
      ∑ q ∈ J12a.band N i, S14.count N q := by
  have eq (p : ℕ) (hp : p ∈ survivors N) :
      ((marks N (N-p)).count i : ℝ) =
        ∑ q ∈ J12a.band N i, if q ∣ N-p then (1 : ℝ) else 0 := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    rw [Q04.count_marks, J12a.band_hits hi ha hb, sum_boole]
  rw [sum_congr rfl eq, sum_comm]
  exact sum_congr rfl fun _ _ => by rw [sum_boole, S14.count]

def bandMass (N i : ℕ) := ∑ q ∈ J12a.band N i, S14.count N q

theorem singleton_total (N : ℕ) (w : ℕ → ℤ) :
    (∑ p ∈ survivors N, singles N p w) =
      ∑ i ∈ range 16, (w i : ℝ) / 10^7 * bandMass N i := by
  unfold singles
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by rw [← mul_sum, hits N (mem_range.mp hi), bandMass]

private theorem obs_eq (N : ℕ) (hr : r ∈ triples) :
    obs N r = -∑ p ∈ survivors N, (Pattern.freq (low N (N-p)) r.key : ℝ) := by
  obtain ⟨hs,hlo⟩ := shape_triples.2 r hr
  obtain ⟨hm,h3⟩ := List.mem_filter.mp hr
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hm
  have hn := (of_decide_eq_true hb).2.1
  have hl : 1 ≤ r.key.length := by rw [eq_of_beq h3]; decide
  rw [obs, row_pool, survivors, sum_filter, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [Tables.term, incidence, beq_iff_eq, ite_eq_right hn, hs,
    S03.plain r ha hl hn hlo, low, neg_one_mul, Int.cast_neg, Int.cast_natCast,
    neg_ite, neg_zero]

private theorem transpose_obs (N : ℕ) (rs : List Row) (h : ∀ r ∈ rs, r ∈ triples) :
    -Book52.total (obs N) rs =
      ∑ p ∈ survivors N, ((rs.map fun r =>
        (r.amp : ℤ) * Pattern.freq (low N (N-p)) r.key).sum : ℝ) := by
  induction rs with
  | nil => simp [Book52.total]
  | cons r rs ih =>
    have he : Book52.total (obs N) (r::rs) = r.amp * obs N r + Book52.total (obs N) rs := rfl
    rw [he, neg_add, ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),
      obs_eq N (h r List.mem_cons_self), mul_neg, neg_neg, mul_sum, ← sum_add_distrib]
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]

/-- No disjointness or independent-hit approximation enters the triple total. -/
theorem total_eq (N : ℕ) :
    -Book52.total (obs N) triples / 10^7 = ∑ p ∈ survivors N, mass N p := by
  rw [transpose_obs N triples (fun _ h => h), sum_div]
  rfl

theorem four_bands (N : ℕ) :
    -Book52.total (obs N) triples / 10^7 ≤
      83.4 * bandMass N 0 + 82.8 * bandMass N 1 +
      51.9 * bandMass N 2 + 11.9 * bandMass N 3 := by
  rw [total_eq]
  refine (sum_le_sum fun _ hp => four_singletons hp).trans_eq ?_
  rw [singleton_total]
  norm_num [sum_range_succ, bill, List.getD]

/-- Reciprocal weight of a single eligible band. -/
def reciprocal (N i : ℕ) := ∑ q ∈ J12a.band N i, 1 / ((q:ℝ)-1)

theorem band_le (hn : threshold ≤ N) (he : Even N) (i : ℕ) :
    bandMass N i ≤ S14.price i * reciprocal N i * H N := by
  rw [reciprocal, mul_sum, sum_mul]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨h,hl⟩ := mem_filter.mp hq
  refine (S14.row_upper hn he (mem_filter.mp h).1).trans_eq ?_
  rw [hl]
  ring

private theorem prefix_lt (hn : threshold ≤ N) (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ 24)
    (b C : ℝ) (hb : (edges.getD i 0 : ℝ) = b) (ho : ordinary ≤ b) (hc : 0 ≤ C)
    (hx : b < 0.0870322 * ∑ j ∈ range 10, C^j / (j.factorial : ℝ)) :
    (∑ j ∈ range i, reciprocal N j) < C := by
  have ht : (∑ j ∈ range i, reciprocal N j) =
      ∑ q ∈ G19.late N with level N q < i, 1 / ((q:ℝ)-1) := by
    simp only [reciprocal, J12a.band, sum_filter]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_range]
  rw [ht]
  refine lt_of_le_of_lt ?_ (G10.prefix_lt hn ho
    (hx.trans_le (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hc 10) (by norm_num))))
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro q hq
    obtain ⟨h,hl⟩ := mem_filter.mp hq
    have hp := (F18.mem_late.mp (mem_filter.mp h).1).1
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hp⟩,
      (mem_sdiff.mp (mem_filter.mp h).1).2⟩
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h₀ := zero_lt_one.trans hN
    rw [Cut.z, Nat.lt_ceil, ← log_lt_log_iff (by exact_mod_cast hp.pos : (0:ℝ) < q)
      (rpow_pos_of_pos h₀ _), log_rpow h₀, ← div_lt_iff₀ (log_pos hN), ← hb]
    exact lt_of_not_ge fun hge => hl.not_ge ((V18.le_level_iff hi hu).mpr hge)
  · intro q hq _
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by
      exact_mod_cast (mem_filter.mp (mem_sdiff.mp hq).1).2.one_le))

/-- Sum the four decreasing products of charges and sieve prices by prefixes. -/
theorem reciprocal_lt (hn : threshold ≤ N) :
    8338.332 * reciprocal N 0 + 8320.572 * reciprocal N 1 +
      5282.382 * reciprocal N 2 + 1211.182 * reciprocal N 3 < 3338.12 := by
  have h₁ := prefix_lt hn 1 (by decide) (by decide) 0.105 0.18769
    (by norm_num [edges,List.getD]) (by norm_num [ordinary]) (by norm_num)
    (by norm_num [sum_range_succ,Nat.factorial])
  have h₂ := prefix_lt hn 2 (by decide) (by decide) 0.1195 0.31705
    (by norm_num [edges,List.getD]) (by norm_num [ordinary]) (by norm_num)
    (by norm_num [sum_range_succ,Nat.factorial])
  have h₃ := prefix_lt hn 3 (by decide) (by decide) 0.1345 0.4353
    (by norm_num [edges,List.getD]) (by norm_num [ordinary]) (by norm_num)
    (by norm_num [sum_range_succ,Nat.factorial])
  have h₄ := prefix_lt hn 4 (by decide) (by decide) 0.14275 0.49483
    (by norm_num [edges,List.getD]) (by norm_num [ordinary]) (by norm_num)
    (by norm_num [sum_range_succ,Nat.factorial])
  simp only [sum_range_succ, sum_range_zero, zero_add] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

/-- Absolute size of the negative contribution of the 86 triple rows. -/
theorem triple_bound (hn : threshold ≤ N) (he : Even N) :
    0 ≤ -Book52.total (obs N) triples / 10^7 ∧
      -Book52.total (obs N) triples / 10^7 < 3338.12 * H N := by
  constructor
  · rw [total_eq]
    exact sum_nonneg fun p _ => mass_nonneg N p
  refine lt_of_le_of_lt (four_bands N) ?_
  have h₀ := band_le hn he 0
  have h₁ := band_le hn he 1
  have h₂ := band_le hn he 2
  have h₃ := band_le hn he 3
  norm_num [S14.price] at h₀ h₁ h₂ h₃
  linarith only [h₀,h₁,h₂,h₃,mul_lt_mul_of_pos_right (reciprocal_lt hn) (P13.hpos (above hn))]

end Article169.BL16
