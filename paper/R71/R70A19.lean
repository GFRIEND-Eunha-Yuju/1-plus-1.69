import Route52.J15a
import Article169.AllEven
import Article169.G18
import Article169.Truncation


/-! Exclusion estimates for bAll. The common interval sieve keeps the angular
endpoint and the triangular first moment. For log N at least 10^7 the
unweighted upper bound is numerical. No lower bound on freeSum is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open scoped Classical
namespace Article169.R70A19
open Finset Real Quadratic

variable {N r q p k D : ℕ}

def cut (N : ℕ) := ⌊exp (0.245 * log N)⌋₊
def short (N : ℕ) := exp (0.245 * (1 + 1 / bAll) * log N)
def slice (N k : ℕ) := (primes N).filter fun p => wedge bAll (N-p) ∧ k < N-p
def bulk (N k : ℕ) := (slice N k).filter fun p => cut N < p ∧ short N < (N-p:ℕ)

theorem small (N k : ℕ) :
    ((slice N k).card : ℝ) ≤ ((bulk N k).card : ℝ) + exp (0.245 * log N) + short N := by
  let a := (slice N k).filter fun p => p ≤ cut N
  let b := (slice N k).filter fun p => ((N-p:ℕ):ℝ) ≤ short N
  have ha : a ⊆ Icc 1 (cut N) := by
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).2.one_le,hl⟩
  have hb : b.card ≤ (Icc 1 ⌊short N⌋₊).card := by
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      obtain ⟨hm,hl⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (mem_range.mp (mem_filter.mp
        (mem_filter.mp hm).1).1),Nat.le_floor hl⟩
    · intro p hp q hq he
      have h1 := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      have h2 := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
      change N-p = N-q at he
      omega
  have hs : slice N k ⊆ bulk N k ∪ a ∪ b := by
    intro p hp
    by_cases h : p ≤ cut N
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩))
    by_cases t : ((N-p:ℕ):ℝ) ≤ short N
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,t⟩)
    exact mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨hp,lt_of_not_ge h,lt_of_not_ge t⟩))
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have hd := card_le_card ha
  rw [Nat.card_Icc] at hd hb
  have h : (slice N k).card ≤ (bulk N k).card + cut N + ⌊short N⌋₊ := by omega
  refine le_trans (by exact_mod_cast h :
      ((slice N k).card:ℝ) ≤ ((bulk N k).card:ℝ) + (cut N:ℝ) + (⌊short N⌋₊:ℝ)) ?_
  exact add_le_add (add_le_add le_rfl (Nat.floor_le (exp_pos _).le))
    (Nat.floor_le (exp_pos _).le)

theorem large_factor (hr : r.Prime) (hq : q.Prime) (h : (q:ℝ)^bAll < r)
    (hl : short N < (r:ℝ) * q) : cut N < r := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have ha := log_lt_log (rpow_pos_of_pos hq0 _) h
  have hb := log_lt_log (exp_pos _) hl
  rw [log_rpow hq0,bAll] at ha
  rw [log_exp,log_mul hr0.ne' hq0.ne',bAll] at hb
  apply Nat.floor_lt (exp_pos _).le |>.mpr
  apply (lt_log_iff_exp_lt hr0).mp
  linarith only [ha,hb]

/-- The two strict upper endpoints preserve the angular inequality even at integers. -/
def right (N r : ℕ) :=
  min ((N - (cut N + 1)) / r) (⌈(r:ℝ) ^ (1 / bAll)⌉₊ - 1)
def left (k r : ℕ) := max r (k/r)
def rows (N : ℕ) := (primes N).filter fun r => cut N < r ∧ r*r < N
def row (N k r : ℕ) := (Ioc (left k r) (right N r)).filter
  fun q => q.Prime ∧ (N-r*q).Prime ∧ cut N < N-r*q

theorem cover (N k : ℕ) :
    (bulk N k).card ≤ ∑ r ∈ rows N, (row N k r).card := by
  have hs : bulk N k ⊆ (rows N).biUnion fun r =>
      (row N k r).image (fun q => N-r*q) := by
    intro p hp
    obtain ⟨hm,hp0,hu⟩ := mem_filter.mp hp
    obtain ⟨hpm,⟨r,q,hr,hq,hlt,heq,hb⟩,hk⟩ := mem_filter.mp hm
    obtain ⟨hpN,hp'⟩ := mem_filter.mp hpm
    have hN := mem_range.mp hpN
    have he : N-r*q = p := by omega
    have hrq : r*q < N := by omega
    have hrr := (Nat.mul_lt_mul_of_pos_left hlt hr.pos).trans hrq
    rw [heq, Nat.cast_mul] at hu
    have hrow : r ∈ rows N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        ((Nat.le_mul_of_pos_right r hq.pos).trans_lt hrq),hr⟩,large_factor hr hq hb hu,hrr⟩
    refine mem_biUnion.mpr ⟨r,hrow,mem_image.mpr ⟨q,mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨?_,?_⟩,hq,he.symm ▸ hp',by omega⟩,he⟩⟩
    · rw [left,max_lt_iff,Nat.div_lt_iff_lt_mul hr.pos,mul_comm q r]
      exact ⟨hlt,by omega⟩
    · have hc := Nat.lt_ceil.mpr ((P18.wedge_iff hr.pos hq.pos).mp hb)
      rw [right,le_min_iff,Nat.le_div_iff_mul_le hr.pos,mul_comm q r]
      exact ⟨by omega,by omega⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le))

theorem test_eq (hr : r ∈ rows N) (hq : q ∈ row N k r)
    (v : Plan (cut N + 1)) : test N r q v.family v.weight = 1 := by
  obtain ⟨_,hr',_⟩ := mem_filter.mp hr
  obtain ⟨hm,hqp,hp,hp'⟩ := mem_filter.mp hq
  have hrq := (le_max_left r (k/r)).trans_lt (mem_Ioc.mp hm).1
  rw [test,sum_eq_single_of_mem ∅ v.empty]
  · simp [hit,v.unit]
  intro t ht hne
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨ha',hap⟩ := mem_filter.mp (v.allowed t ht ha)
  have hal := mem_range.mp ha'
  apply ite_eq_right
  intro h
  rcases h a ha with hd | he
  · exact (show a < q by omega).ne ((Nat.prime_dvd_prime_iff_eq hap hqp).mp hd)
  · exact (show a < N-r*q by omega).ne ((Nat.prime_dvd_prime_iff_eq hap hp).mp
      ((Q10.dvd_sub_iff_modEq (show r*q ≤ N by omega)).mpr he))

def width (N k r : ℕ) := ((right N r - left k r : ℕ) : ℝ)
def area (N k : ℕ) := ∑ r ∈ rows N, width N k r
def mass (N D : ℕ) := Selberg.G N (cut N + 1) D
def error (N D : ℕ) := ((rows N).card : ℝ) * Selberg.norm N D (cut N + 1) ^ 2

theorem row_bound (he : Even N) (hd : 1 ≤ D) (hr : r ∈ rows N) (k : ℕ) :
    ((row N k r).card : ℝ) ≤ width N k r / mass N D +
      Selberg.norm N D (cut N + 1) ^ 2 := by
  have hx : ∀ a ∈ primes (cut N + 1), ¬ a ∣ r := by
    intro a ha h
    obtain ⟨hl,hap⟩ := mem_filter.mp ha
    have hrp := (mem_filter.mp (mem_filter.mp hr).1).2
    have har := mem_range.mp hl
    have hu := (mem_filter.mp hr).2.1
    exact (show a < r by omega).ne ((Nat.prime_dvd_prime_iff_eq hap hrp).mp h)
  have ht := G18.test_Ioc_error r he hd _ (left k r) (right N r) hx
  refine le_trans ?_ (sub_le_iff_le_add'.mp (le_of_abs_le ht))
  rw [row,← sum_boole]
  refine sum_le_sum fun q hm => ?_
  split
  · rename_i h
    have hq : q ∈ row N k r := mem_filter.mpr ⟨hm,h⟩
    have h1 := test_eq hr hq (Selberg.plan he hd (cut N + 1))
    change test N r q (Y15.family _ D) (Selberg.weight N _ D) = 1 at h1
    rw [h1,one_pow]
  · exact sq_nonneg _

theorem sieve (he : Even N) (hd : 1 ≤ D) (k : ℕ) :
    ((bulk N k).card : ℝ) ≤ area N k / mass N D + error N D := by
  have h := sum_le_sum (s := rows N) fun r hr => row_bound he hd hr k
  rw [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul] at h
  have h' := Nat.cast_le (α := ℝ) |>.mpr (cover N k)
  rw [Nat.cast_sum] at h'
  exact h'.trans h

/-- A level chosen to keep all endpoint errors inside the exponential term of P16.
The same level works simultaneously on every slice. -/
def radius (L : ℝ) := 40 * exp (0.245 * L - 2.5 * log L)
def level (N : ℕ) := ⌊radius (log N)⌋₊

private theorem log_range {L : ℝ} (hl : 980 ≤ L) : 5 ≤ log L ∧ log L ≤ 0.008 * L := by
  have hp : 0 < L := by linarith
  have hu := Real.log_le_sub_one_of_pos (show 0 < L / 2^10 by positivity)
  rw [log_div hp.ne' (by norm_num),log_pow] at hu
  have hd := Real.log_le_log (by norm_num : (0:ℝ) < 2^9) (show (2:ℝ)^9 ≤ L by linarith)
  rw [log_pow] at hd
  norm_num only [Nat.cast_ofNat] at hd hu
  constructor
  · linarith only [hd,Real.log_two_gt_d9]
  · linarith only [hu,Real.log_two_lt_d9,hl]

theorem level_bounds (hl : 980 ≤ log N) :
    1 ≤ level N ∧ level N < cut N + 1 ∧ 0.225 * log N ≤ log (level N) := by
  obtain ⟨ha,hb⟩ := log_range hl
  have lo : exp (0.225 * log N) ≤ exp (0.245 * log N - 2.5 * log (log N)) :=
    exp_le_exp.mpr (by linarith only [hb])
  have h1 : 1 ≤ exp (0.225 * log N) := one_le_exp_iff.mpr (by linarith)
  have h2 : exp (0.225 * log N) ≤ (level N:ℝ) := by
    have h := Nat.lt_floor_add_one (radius (log N))
    unfold level
    unfold radius at *
    linarith only [h,h1,lo]
  have h3 : radius (log N) ≤ exp (0.245 * log N) := by
    have h4 : (40:ℝ) ≤ exp (2.5 * log (log N)) := by
      have h5 := exp_le_exp.mpr (show (6:ℕ) * (1:ℝ) ≤ 2.5 * log (log N) by
        norm_num; linarith)
      rw [exp_nat_mul] at h5
      exact (le_trans (by norm_num : (40:ℝ) ≤ (2:ℝ)^6)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9] : 2 ≤ exp 1) 6)).trans h5
    unfold radius
    rw [exp_sub,mul_div_assoc', div_le_iff₀ (exp_pos _),mul_comm]
    exact mul_le_mul_of_nonneg_left h4 (exp_pos _).le
  refine ⟨by exact_mod_cast h1.trans h2,Nat.lt_succ_of_le (Nat.floor_mono h3),?_⟩
  exact (le_log_iff_exp_le ((exp_pos _).trans_le h2)).mpr h2

private theorem rows_bound (hn : 4 ≤ N) :
    ((rows N).card:ℝ) ≤ exp (0.5 * log N) := by
  have hsub : rows N ⊆ Icc 1 (Nat.sqrt N) := by
    intro r hr
    obtain ⟨hp,_,h⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.one_le,Nat.le_sqrt.mpr (by simpa [sq] using h.le)⟩
  have hcard : (rows N).card ≤ Nat.sqrt N := by simpa using card_le_card hsub
  refine (Nat.cast_le.mpr hcard).trans ((sq_le_sq₀ (Nat.cast_nonneg _) (exp_pos _).le).mp ?_)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [sq,sq,← exp_add,show (0.5:ℝ)*log N + 0.5*log N = log N by ring,exp_log hp]
  exact_mod_cast Nat.sqrt_le N

theorem endpoint (he : Even N) (hn : 4 ≤ N) (hl : 980 ≤ log N) :
    error N (level N) ≤ 100 * exp (-log N / 100) * N / (log N)^3 := by
  obtain ⟨hd,hd',_⟩ := level_bounds hl
  have h0 : 0 < log N := by linarith
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd0 : (1:ℝ) ≤ level N := by exact_mod_cast hd
  have hh : (level N:ℝ) ≤ exp (0.245 * log N) :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ hd')).trans (Nat.floor_le (exp_pos _).le)
  have hx : 1 + log (level N) ≤ 0.25 * log N := by
    have h := log_le_log (zero_lt_one.trans_le hd0) hh
    rw [log_exp] at h
    linarith
  have ho := Y09.endpoint_le (D:=level N) (Selberg.plan he hd (cut N+1))
    (by norm_num : (0:ℝ) ≤ 1) (fun _ hs => Selberg.weight_le he hs)
    (fun _ hs => (Y15.mem_family.mp hs).2)
  rw [one_mul] at ho
  have hw : Selberg.norm N (level N) (cut N+1) ^ 2 ≤ (radius (log N) * (0.25 * log N))^2 :=
    ho.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg zero_le_one (log_nonneg hd0))) (mul_le_mul
      (Nat.floor_le (by unfold radius; positivity)) hx (add_nonneg zero_le_one (log_nonneg hd0))
      (by unfold radius; positivity)) 2)
  refine (mul_le_mul (rows_bound hn) hw (sq_nonneg _) (exp_pos _).le).trans_eq ?_
  unfold radius
  rw [mul_pow,mul_pow,← exp_nat_mul]
  have h : exp (0.5 * log N) * exp ((2:ℕ) * (0.245 * log N - 2.5 * log (log N))) =
      exp (-log N / 100) * N / (log N)^5 := by
    rw [← exp_add,show 0.5 * log N + (2:ℕ) * (0.245 * log N - 2.5 * log (log N)) =
      (-log N / 100 + log N) - (5:ℕ) * log (log N) by push_cast; ring,
      exp_sub,exp_add,exp_nat_mul,exp_log h0,exp_log hN]
  calc
    _ = (exp (0.5 * log N) * exp ((2:ℕ) * (0.245 * log N - 2.5 * log (log N)))) *
          (40^2 * (0.25 * log N)^2) := by ring
    _ = _ := by rw [h]; field_simp; ring

/-- All terms independent of the area coefficient d fit in the original price. -/
theorem errors_paid (he : Even N) (hn : 4 ≤ N) (hl : 980 ≤ log N) :
    error N (level N) + exp (0.245 * log N) + short N ≤ P16.price 0 (log N) * H N := by
  have h0 : 0 < log N := by linarith
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha : exp (0.245 * log N) = exp (-0.755 * log N) * N := by
    rw [show 0.245 * log N = -0.755 * log N + log N by ring,exp_add,exp_log hN]
  have hb : short N = exp (-(1-0.245*(1+1/bAll))*log N) * N := by
    unfold short
    rw [show 0.245 * (1+1/bAll) * log N = -(1-0.245*(1+1/bAll))*log N + log N by ring,
      exp_add,exp_log hN]
  have hc : 0.65 ≤ CN N := by linarith only [Sector.cn N]
  have hp : 0 ≤ P16.price 0 (log N) := by
    unfold P16.price
    rw [zero_mul,zero_div,zero_add]
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hN.le) (sq_nonneg (log N))) hp)
  refine (add_le_add (add_le_add (endpoint he hn hl) ha.le) hb.le).trans ?_
  unfold P16.price
  rw [zero_mul,zero_div,zero_add]
  field_simp
  linarith only [(exp_pos (-(log N / 100))).le]

theorem slice_bound (he : Even N) (hn : 4 ≤ N) (hl : 980 ≤ log N) (k : ℕ) :
    ((slice N k).card:ℝ) ≤ area N k / mass N (level N) + P16.price 0 (log N) * H N := by
  linarith only [small N k,sieve he (level_bounds hl).1 k,errors_paid he hn hl]

/-- Constant weight. The unsieved row lengths carry no primality tests on q or p. -/
theorem tail_wedge (he : Even N) (hn : 4 ≤ N) (hl : 980 ≤ log N) :
    wedgeSum bAll N (fun _ => 1) ≤
      area N 0 / mass N (level N) + P16.price 0 (log N) * H N := by
  have h : (primes N).filter (fun p => wedge bAll (N-p)) = slice N 0 := by
    ext p
    simp only [slice,mem_filter]
    exact ⟨fun ⟨hp,hw⟩ => ⟨hp,hw,Nat.sub_pos_of_lt (mem_range.mp (mem_filter.mp hp).1)⟩,
      fun ⟨hp,hw,_⟩ => ⟨hp,hw⟩⟩
  rw [wedgeSum,h,sum_const,nsmul_eq_mul,mul_one]
  exact slice_bound he hn hl 0

/-- Discrete layer decomposition. Each p occurs in exactly N-p slices. -/
theorem layers (N : ℕ) :
    ∑ k ∈ range N, ((slice N k).card:ℝ) =
      ∑ p ∈ (primes N).filter (fun p => wedge bAll (N-p)), ((N-p:ℕ):ℝ) := by
  have hs (k : ℕ) : slice N k =
      ((primes N).filter fun p => wedge bAll (N-p)).filter (fun p => k < N-p) := by
    rw [filter_filter]; rfl
  simp_rw [hs,← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have h : (range N).filter (fun k => k < N-p) = range (N-p) := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [sum_boole,h,card_range]

def triangle (N : ℕ) := (∑ k ∈ range N, area N k) / N

/-- Triangular weight. Averaging the short intervals incurs just one endpoint budget. -/
theorem bridge_wedge (he : Even N) (hn : 4 ≤ N) (hl : 980 ≤ log N) :
    wedgeSum bAll N (P19.triW N) ≤ log N *
      (triangle N / mass N (level N) + P16.price 0 (log N) * H N) := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h0 : 0 < log N := by linarith
  have hs := sum_le_sum (s := range N) fun k _ => slice_bound he hn hl k
  rw [sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul,card_range,layers] at hs
  calc
    _ ≤ log N / N * ∑ p ∈ (primes N).filter (fun p => wedge bAll (N-p)),
        ((N-p:ℕ):ℝ) := by
      rw [wedgeSum,mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hm,hp'⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hpN := (mem_range.mp hm).le
      have hpl := log_le_log (show (0:ℝ) < p by exact_mod_cast hp'.pos)
        (show (p:ℝ) ≤ N by exact_mod_cast hpN)
      rw [P19.triW,← Nat.cast_sub hpN,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpl (Nat.cast_nonneg _)) hN.le
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (div_nonneg h0.le hN.le)).trans_eq (by
      unfold triangle
      rw [mul_add, mul_add (log N) (_ / _) (_ * _)]
      congr 1
      · ring
      · field_simp)

/-- The exact first moment of the admissible interval before the two primality tests. -/
def moment (N r : ℕ) : ℝ :=
  if r ≤ right N r then
    (r:ℝ) * ((right N r:ℝ) * (right N r + (1:ℝ)) - (r:ℝ) * (r + (1:ℝ))) / 2
  else 0

theorem width_sum (hr : r ∈ rows N) :
    ∑ k ∈ range N, width N k r = moment N r := by
  have hr0 := (mem_filter.mp (mem_filter.mp hr).1).2.pos
  let I := Ico (r+1) (right N r + 1)
  have h1 (k : ℕ) : width N k r =
      ∑ q ∈ I, if k < q*r then (1:ℝ) else 0 := by
    have he : I.filter (fun q => k < q*r) = Ioc (left k r) (right N r) := by
      ext q
      simp only [I,mem_filter,mem_Ico,mem_Ioc,left,max_lt_iff,Nat.div_lt_iff_lt_mul hr0]
      omega
    rw [sum_boole,he,Nat.card_Ioc,width]
  simp_rw [h1]
  rw [sum_comm]
  have h2 (q : ℕ) (hq : q ∈ I) :
      (∑ k ∈ range N, if k < q*r then (1:ℝ) else 0) = (r:ℝ) * q := by
    have hu : q ≤ right N r := Nat.le_of_lt_succ (mem_Ico.mp hq).2
    have ht := (Nat.le_div_iff_mul_le hr0).mp (hu.trans (min_le_left _ _ :
      right N r ≤ (N-(cut N+1))/r))
    have he : (range N).filter (fun k => k < q*r) = range (q*r) := by
      ext k
      simp only [mem_filter,mem_range]
      omega
    rw [sum_boole,he,card_range,Nat.cast_mul,mul_comm]
  rw [sum_congr rfl h2,moment]
  split
  · rename_i h
    let f (n : ℕ) := (r:ℝ) * n * ((n:ℝ)-1) / 2
    calc
      _ = ∑ q ∈ I, (f (q+1) - f q) := by
        refine sum_congr rfl fun q _ => ?_
        unfold f
        push_cast
        ring
      _ = f (right N r + 1) - f (r+1) := Finset.sum_Ico_sub f (Nat.succ_le_succ h)
      _ = _ := by unfold f; push_cast; ring
  · rename_i h
    have hI : I = ∅ := by
      ext q
      simp only [I,mem_Ico,notMem_empty,iff_false]
      omega
    rw [hI,sum_empty]

theorem triangle_eq (N : ℕ) :
    triangle N = (∑ r ∈ rows N, moment N r) / N := by
  unfold triangle area
  rw [sum_comm]
  exact congrArg (fun x : ℝ => x / N) (sum_congr rfl fun _ hr => width_sum hr)

open private Article169.J15a.frontPrimes Article169.J15a.prefix_spec
  Article169.J15a.prefix_value from Route52.J15a
open Sift

private theorem log_large {L : ℝ} (hl : 10000000 ≤ L) : log L ≤ 0.000001625 * L := by
  have hp : 0 < L := by linarith only [hl]
  have hu := log_le_sub_one_of_pos (show 0 < L / 2^24 by positivity)
  rw [log_div hp.ne' (by norm_num),log_pow] at hu
  norm_num only [Nat.cast_ofNat] at hu
  linarith only [hu,Real.log_two_lt_d9,hl]

theorem mass_large (he : Even N) (hn : 4 ≤ N) (hl : 10000000 ≤ log N) :
    0.014936 * (log N)^2 ≤ CN N * mass N (level N) := by
  let d := ⌈exp (0.244985 * log N)⌉₊
  have hpos : 0 < (d:ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
  have hd1 : 0.244985 * log N ≤ log d :=
    (le_log_iff_exp_le hpos).mpr (Nat.le_ceil _)
  have hd2 : log d ≤ 0.244985 * log N + 1 := by
    apply (log_le_iff_le_exp hpos).mpr
    rw [exp_add]
    have h := Nat.ceil_lt_add_one (exp_pos (0.244985 * log N)).le
    have h1 : 1 ≤ exp (0.244985 * log N) := one_le_exp_iff.mpr (by linarith only [hl])
    exact h.le.trans (by nlinarith only [h1,exp_one_gt_d9])
  have hs : ∀ p ∈ Article169.J15a.frontPrimes, p.Prime ∧ 2 < p :=
    fun p hp => ⟨(Article169.J15a.prefix_spec p hp).1,(Article169.J15a.prefix_spec p hp).2.1⟩
  have hm : 0 < modulus Article169.J15a.frontPrimes ∧ modulus Article169.J15a.frontPrimes ≤ 2^140 := by
    norm_num [modulus,Article169.J15a.frontPrimes]
  have hm0 : 0 < (modulus Article169.J15a.frontPrimes:ℝ) := by exact_mod_cast hm.1
  have hm1 := log_le_log hm0 (show (modulus Article169.J15a.frontPrimes:ℝ) ≤ 2^140 by exact_mod_cast hm.2)
  rw [log_pow] at hm1
  norm_num only [Nat.cast_ofNat] at hm1
  have hd : modulus Article169.J15a.frontPrimes * d ≤ level N := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 40))
    rw [← log_le_iff_le_exp (mul_pos hm0 hpos),log_mul hm0.ne' hpos.ne']
    linarith only [hl,log_large hl,hm1,log_two_lt_d9,hd2]
  have ht : 980 ≤ log N := by linarith only [hl]
  have hdr := (Nat.le_mul_of_pos_left d hm.1).trans (hd.trans (Nat.le_of_lt_succ
    (level_bounds ht).2.1))
  have hsub : Article169.J15a.frontPrimes ⊆ primes (cut N+1) := by
    intro p hp
    have hp' := (Article169.J15a.prefix_spec p hp).2.2
    have hd' : (71:ℝ) ≤ d := by linarith only [log_le_sub_one_of_pos hpos,hd1,hl]
    have : 71 ≤ d := by exact_mod_cast hd'
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(hs p hp).1⟩
  have hx := Article169.J15a.mass_prefix (show N ≠ 0 by omega) he (Nat.lt_succ_of_le hdr) hs hsub hd
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hu := hx.trans (mul_le_mul_of_nonneg_left Article169.J15a.prefix_value
    (mul_nonneg hc (Selberg.G_pos he (level_bounds ht).1 (cut N+1)).le))
  unfold mass
  linarith only [hu,pow_le_pow_left₀ (by linarith only [hl]) hd1 2,sq_nonneg (log N)]

def boundary (N : ℕ) := ⌊exp (0.99999555 * log N)⌋₊
def band (N : ℕ) := (rows N).filter fun r => left (boundary N) r < right N r

theorem in_band (hr : r ∈ band N) (hl : 10000000 ≤ log N) :
    0.49989775 * log N < log r ∧ log r < 0.5 * log N := by
  obtain ⟨hm,hlt⟩ := mem_filter.mp hr
  obtain ⟨hp,_,hsq⟩ := mem_filter.mp hm
  have hr0 := (mem_filter.mp hp).2.pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr0
  have hs : (r:ℝ)^2 < N := by rw [sq]; exact_mod_cast hsq
  have h := log_lt_log (by positivity) hs
  rw [log_pow,Nat.cast_ofNat] at h
  let q := right N r
  have hq : r < q := (le_max_left _ _).trans_lt hlt
  have hq' : (0:ℝ) < q := by exact_mod_cast hr0.trans hq
  have hk : boundary N < q*r :=
    (Nat.div_lt_iff_lt_mul hr0).mp ((le_max_right _ _).trans_lt hlt)
  have hqr : (q:ℝ) < (r:ℝ) ^ (1/bAll) := by
    apply Nat.lt_ceil.mp
    have hu : q ≤ ⌈(r:ℝ) ^ (1/bAll)⌉₊ - 1 := min_le_right _ _
    omega
  have ha := log_lt_log hq' hqr
  rw [log_rpow hr',bAll] at ha
  have hb := log_lt_log (exp_pos _) ((Nat.floor_lt (exp_pos _).le).mp hk)
  rw [log_exp,Nat.cast_mul,log_mul hq'.ne' hr'.ne'] at hb
  constructor <;> linarith only [hl,h,ha,hb]

theorem band_sum (hl : 10000000 ≤ log N) :
    ∑ r ∈ band N, 1 / (r:ℝ) ≤ 0.00020571 := by
  let f (x : ℝ) := (⌊exp (x * log N)⌋₊).primesLE
  have h0 : 0 < log N := by linarith
  have sub : band N ⊆ f 0.5 \ f 0.49989775 := by
    intro r hr
    obtain ⟨ha,hb⟩ := in_band hr hl
    have hp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).2
    have hp' : (0:ℝ) < r := by exact_mod_cast hp.pos
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor
      ((log_le_iff_le_exp hp').mp hb.le),hp⟩,fun he => ha.not_ge ?_⟩
    exact (log_le_iff_le_exp hp').mpr ((Nat.le_floor_iff (exp_pos _).le).mp
      (Nat.le_of_mem_primesLE he))
  apply le_of_mul_le_mul_left _ (show 0 < 0.49989775 * log N by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ r ∈ band N, log r / (r:ℝ) := by
      refine sum_le_sum fun r hr => ?_
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (in_band hr hl).1.le (Nat.cast_nonneg _)
    _ ≤ ∑ r ∈ band N, log r / ((r:ℝ)-1) := by
      refine sum_le_sum fun r hr => ?_
      have hp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hr).1).1).2
      exact div_le_div_of_nonneg_left (log_natCast_nonneg r)
        (sub_pos.mpr (by exact_mod_cast hp.one_lt)) (sub_le_self _ zero_le_one)
    _ ≤ ∑ r ∈ f 0.5 \ f 0.49989775, log r / ((r:ℝ)-1) := by
      refine sum_le_sum_of_subset_of_nonneg sub fun r hr _ => ?_
      have hp := Nat.prime_of_mem_primesLE (mem_sdiff.mp hr).1
      exact div_nonneg (log_natCast_nonneg r) (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
    _ ≤ _ := by
      let a := ⌊exp (0.49989775 * log N)⌋₊
      let b := ⌊exp (0.5 * log N)⌋₊
      have hab : a ≤ b := Nat.floor_mono (exp_le_exp.mpr (by linarith))
      have hm : f 0.49989775 ⊆ f 0.5 := Nat.primesLE_mono hab
      rw [sum_sdiff_eq_sub hm]
      change Window.B b - Window.B a ≤ _
      have hf : exp (0.49989775 * log N) < (a:ℝ) + 1 := Nat.lt_floor_add_one _
      have ha : 100 ≤ (a:ℝ) := by
        linarith only [hf,hl,add_one_le_exp (0.49989775 * log N)]
      have ha0 : 0 < (a:ℝ) := by linarith only [ha]
      have h2 : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith only [ha])
      have hb0 : 0 < (b:ℝ) := ha0.trans_le (Nat.cast_le.mpr hab)
      have hu : log b ≤ 0.5 * log N := (log_le_iff_le_exp hb0).mpr (Nat.floor_le (exp_pos _).le)
      have hd := log_le_log (exp_pos _) (show exp (0.49989775 * log N) ≤ 1.01 * (a:ℝ) by
        linarith only [hf,ha])
      rw [log_exp,log_mul (by norm_num) ha0.ne'] at hd
      linarith only [hl,hu,hd,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.01),
        (Window.bracket h2).1,(Window.bracket (h2.trans hab)).2]

theorem area_large (hl : 10000000 ≤ log N) :
    area N (boundary N) ≤ 0.00020571 * N := by
  have heq : area N (boundary N) = ∑ r ∈ band N, width N (boundary N) r := by
    rw [band,sum_filter,area]
    refine sum_congr rfl fun r _ => ?_
    split
    · rfl
    · rename_i h
      simp only [width,Nat.sub_eq_zero_of_le (le_of_not_gt h),Nat.cast_zero]
  rw [heq,mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (band_sum hl) (Nat.cast_nonneg N))
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [← mul_div_assoc,mul_one]
  unfold width right
  exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans ((min_le_left _ _).trans
    (Nat.div_le_div_right (Nat.sub_le _ _))))).trans Nat.cast_div_le

theorem boundary_small (hn : 4 ≤ N) (hl : 10000000 ≤ log N) :
    (boundary N:ℝ) ≤ 0.000015 * H N := by
  have h0 : 0 < log N := by linarith
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha : exp (-12) ≤ 0.000015 * CN N := by
    have hu : (2.7:ℝ)^12 ≤ exp 12 := by
      rw [show (12:ℝ) = (12:ℕ) * (1:ℝ) by norm_num,exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) 12
    rw [exp_neg,← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) hu).trans (by linarith only [Sector.cn N])
  rw [H,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ exp (0.99999555 * log N) * log N ^ 2 :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos _).le) (sq_nonneg _)
    _ = exp (0.99999555 * log N + (2:ℕ) * log (log N)) := by
      rw [exp_add,exp_nat_mul,exp_log h0]
    _ ≤ exp (-12 + log N) := exp_le_exp.mpr (by
      norm_num only [Nat.cast_ofNat]
      linarith only [log_large hl,hl])
    _ ≤ _ := by
      rw [exp_add,exp_log hN,← mul_assoc]
      exact mul_le_mul_of_nonneg_right ha hN.le

theorem remove_boundary (N k : ℕ) :
    ((slice N 0).card:ℝ) ≤ ((slice N k).card:ℝ) + k := by
  let u := slice N 0 \ slice N k
  have hu : u.card ≤ (Icc 1 k).card := by
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      obtain ⟨h,h'⟩ := mem_sdiff.mp hp
      obtain ⟨hm,hw,hl⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨hl,le_of_not_gt fun hk => h' (mem_filter.mpr ⟨hm,hw,hk⟩)⟩
    · intro p hp q hq e
      have h1 := (mem_filter.mp (mem_sdiff.mp hp).1).2.2
      have h2 := (mem_filter.mp (mem_sdiff.mp hq).1).2.2
      change N-p = N-q at e
      omega
  have hsub : slice N 0 ⊆ slice N k ∪ u := by
    intro p hp
    by_cases hm : p ∈ slice N k
    · exact mem_union_left _ hm
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,hm⟩)
  have hx := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Icc] at hu
  exact_mod_cast (show (slice N 0).card ≤ (slice N k).card + k by omega)

/-- A numerical bound on the entire unweighted exclusion count for the large tail. -/
theorem tail_numeric (he : Even N) (hn : 4 ≤ N) (hl : 10000000 ≤ log N) :
    wedgeSum bAll N (fun _ => 1) ≤ (0.01379 + P16.price 0 (log N)) * H N := by
  have ht : 980 ≤ log N := by linarith
  have h0 : 0 < log N := by linarith
  have hg : 0 < mass N (level N) := Selberg.G_pos he (level_bounds ht).1 _
  have hm : area N (boundary N) / mass N (level N) ≤ 0.013775 * H N := by
    refine (div_le_div_of_nonneg_right (area_large hl) hg.le).trans ?_
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (mass_large he hn hl) (Nat.cast_nonneg (α:=ℝ) N),
      mul_nonneg (sq_nonneg (log N)) (Nat.cast_nonneg (α:=ℝ) N),mass_large he hn hl,sq_nonneg (log N)]
  have h : (primes N).filter (fun p => wedge bAll (N-p)) = slice N 0 := by
    ext p
    simp only [slice,mem_filter]
    exact ⟨fun ⟨hp,hw⟩ => ⟨hp,hw,Nat.sub_pos_of_lt (mem_range.mp (mem_filter.mp hp).1)⟩,
      fun ⟨hp,hw,_⟩ => ⟨hp,hw⟩⟩
  rw [wedgeSum,h,sum_const,nsmul_eq_mul,mul_one]
  linarith only [remove_boundary N (boundary N),slice_bound he hn ht (boundary N),
    hm,boundary_small hn hl]

/-- Exactly the upper inequality in AllEven.TailEstimates on this unbounded subrange. -/
theorem tail_upper (he : Even N) (hn : 4 ≤ N) (hl : 10000000 ≤ log N) :
    wedgeSum bAll N (fun _ => 1) ≤ P16.price 0.501 (log N) * (1 * H N) := by
  rw [one_mul]
  refine (tail_numeric he hn hl).trans (mul_le_mul_of_nonneg_right ?_ (P13.hpos (by omega)).le)
  rw [← le_sub_iff_add_le,P16.price,P16.price,add_sub_add_right_eq_sub,← sub_div,
    add_sub_add_right_eq_sub]
  norm_num [bAll]

#print axioms triangle_eq
#print axioms sieve
#print axioms errors_paid
#print axioms bridge_wedge
#print axioms tail_wedge
#print axioms mass_large
#print axioms band_sum
#print axioms tail_numeric
#print axioms tail_upper
end Article169.R70A19
