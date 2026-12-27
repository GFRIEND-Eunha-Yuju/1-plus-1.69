import Close84
import B81N19

/-! Independent residue deletion in the switched rows.
Use the whole open power cone but only the coprime residue classes.
The complementary primality test is absent from the new sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A85N05
open Finset Real U15
open A76N09 (main)
open A81N10 (switchedMass)
open A81N19 (extra survivors)
open B81N19 (mixed)
open private Article169.A76N09.sub from A76N09
open private Article169.B81N19.row Article169.B81N19.restored
  Article169.B81N19.omitted_small Article169.B81N19.units_upper from B81N19
open private Article169.A79N19.overhead Article169.A79N19.overhead_sum from A79N19
variable {N r q : ℕ}

/-- The prime in the outer row is fixed. Delete the upper tail at
q^b = r before testing the classes modulo the primes through r. -/
def cone (N r : ℕ) : Finset ℕ :=
  (Ioc r ((N-r-1)/r)).filter fun q =>
    q.Prime ∧ (q:ℝ)^b170 < r ∧ ¬ r ∣ N ∧ ¬ q ∣ N

def sifted (N r : ℕ) : Finset ℕ :=
  (cone N r).filter fun q =>
    ∀ a ∈ r.primesLE, ¬ Nat.ModEq a N (r*q)

private lemma row_facts (hq : q ∈ Q16.Q N r) :
    q.Prime ∧ r < q ∧ r*q < N ∧ (N-r*q).Prime ∧ (q:ℝ)^b170 < r := by
  obtain ⟨h,hh⟩ := mem_filter.mp hq
  exact ⟨(mem_filter.mp h).2,hh⟩

/-- The common-factor exceptions are pinned down to one row endpoint
and at most one fixed point q = N-rq. -/
theorem reduce (hr : r ∈ rows N) :
    Q16.Q N r ⊆ sifted N r ∪ {(N-1)/r,N/(r+1)} := by
  have pr := row_prime hr
  intro q hq
  obtain ⟨pq,hlt,hu,pp,hb⟩ := row_facts hq
  by_cases h : N-r*q ≤ r
  · have he : (N-1)/r = q := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm]; omega
      · rw [mul_comm, mul_add,mul_one]; omega
    exact mem_union_right _ (mem_insert.mpr (.inl he.symm))
  have hp : r < N-r*q := lt_of_not_ge h
  have hrn : ¬r ∣ N := fun hv =>
    hp.ne ((Nat.prime_dvd_prime_iff_eq pr pp).mp
      (Nat.dvd_sub hv (dvd_mul_right r q)))
  by_cases hqn : q ∣ N
  · have he := (Nat.prime_dvd_prime_iff_eq pq pp).mp
      (Nat.dvd_sub hqn (dvd_mul_left q r))
    have he' : N/(r+1) = q := by
      have hN : N = (r+1)*q := by rw [add_mul,one_mul]; omega
      rw [hN,mul_comm,Nat.mul_div_cancel _ (Nat.succ_pos _)]
    exact mem_union_right _ (mem_insert_of_mem (mem_singleton.mpr he'.symm))
  refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt,?_⟩,
    pq,hb,hrn,hqn⟩,?_⟩)
  · rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]
    omega
  intro a ha he
  obtain ⟨hle,hpa⟩ := Nat.mem_primesLE.mp ha
  have hv := (Nat.modEq_iff_dvd' hu.le).mp he.symm
  exact (hle.trans_lt hp).ne ((Nat.prime_dvd_prime_iff_eq hpa pp).mp hv)

theorem residue_row (hr : r ∈ rows N) :
    (Q16.Q N r).card ≤ (sifted N r).card + 2 := by
  refine (card_le_card (reduce hr)).trans ((card_union_le _ _).trans ?_)
  exact Nat.add_le_add_left (card_le_two) _

/-- Direct finite bound, including rows below the truncation point. -/
theorem residue_count (hn : threshold ≤ N) :
    (OffDiagonal.count N:ℝ) ≤
      (∑ r ∈ main N, ((sifted N r).card:ℝ)) + H N / 10^99 := by
  have h := sum_le_sum (s:=main N) fun r hr =>
    Nat.cast_le (α:=ℝ) |>.mpr (residue_row (Article169.A76N09.sub hr))
  simp only [Nat.cast_add,Nat.cast_ofNat,sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have hcard : ((main N).card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card Article169.A76N09.sub)).trans (Quadratic.rows_card hn)
  have hc := A76N09.covered hn
  unfold A76N09.pairs at hc
  linarith only [h,hcard,hc,P13.hpos (above hn)]

#print axioms residue_row
#print axioms residue_count

/-- Subtract the other cofactor use in that same row, before rounding
or changing the sieve. -/
def quoteRow (N r : ℕ) :=
  mixed N r 64 0 N - switchedMass N r - (extra N 0 N r).card

def pick (N r : ℕ) : ℕ :=
  min ⌊quoteRow N r⌋₊ ((sifted N r).card + 2)

theorem row_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    (Q16.Q N r).card ≤ pick N r ∧ (pick N r:ℝ) ≤ quoteRow N r := by
  have h : ((Q16.Q N r).card:ℝ) ≤ quoteRow N r := by
    unfold quoteRow
    linarith only [Article169.B81N19.row hn he hr]
  exact ⟨le_min (Nat.le_floor h) (residue_row hr),
    (Nat.cast_le.mpr (min_le_left _ _)).trans
      (Nat.floor_le ((Nat.cast_nonneg _).trans h))⟩

def returned (N : ℕ) :=
  ∑ r ∈ main N, (quoteRow N r - (pick N r:ℝ))

theorem returned_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ returned N :=
  sum_nonneg fun _ hr => sub_nonneg.mpr (row_bound hn he (Article169.A76N09.sub hr)).2

/-- These entire rows can contribute at most one point, since
the prime remainder is a multiple of the row prime. -/
theorem forced (hr : r ∈ rows N) (hd : r ∣ N) : (Q16.Q N r).card ≤ 1 := by
  have h : Q16.Q N r ⊆ {(N-1)/r} := by
    intro q hq
    have hq' := row_facts hq
    have he := (Nat.prime_dvd_prime_iff_eq (row_prime hr) hq'.2.2.2.1).mp
      (Nat.dvd_sub hd (dvd_mul_right r q))
    apply mem_singleton.mpr
    symm
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; omega
    · rw [mul_comm,mul_add,mul_one]; omega
  exact (card_le_card h).trans (card_singleton _).le

/-- If a discarded common divisor is present we also dispense with the
second endpoint in the residue bound. -/
def invoice (N r : ℕ) : ℕ :=
  if r ∣ N then min ⌊quoteRow N r⌋₊ 1 else pick N r

theorem invoice_bounds (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    (Q16.Q N r).card ≤ invoice N r ∧ invoice N r ≤ pick N r := by
  have h := row_bound hn he hr
  unfold invoice
  split_ifs with hd
  · exact ⟨le_min (h.1.trans (min_le_left _ _)) (forced hr hd),
      min_le_min le_rfl (by omega)⟩
  exact ⟨h.1,le_rfl⟩

def harvest (N : ℕ) := ∑ r ∈ main N, (quoteRow N r - (invoice N r:ℝ))

theorem harvest_le (hn : threshold ≤ N) (he : Even N) : returned N ≤ harvest N :=
  sum_le_sum fun _ hr => sub_le_sub_left
    (Nat.cast_le.mpr (invoice_bounds hn he (Article169.A76N09.sub hr)).2) _

theorem harvest_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ harvest N :=
  (returned_nonneg hn he).trans (harvest_le hn he)

theorem row_sum (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + harvest N ≤
      (∑ r ∈ main N, quoteRow N r) + 2 * (H N / 10^150) := by
  have h := sum_le_sum (s:=main N) fun r hr =>
    Nat.cast_le (α:=ℝ) |>.mpr (invoice_bounds hn he (Article169.A76N09.sub hr)).1
  have hc := A76N09.covered hn
  unfold A76N09.pairs at hc
  rw [harvest,sum_sub_distrib]
  linarith only [hc,h]

#print axioms forced
#print axioms harvest_nonneg
#print axioms row_sum

open A76N09 (start)
open A78N09 (unitCost)
open private Article169.A76N09.F Article169.A76N09.lower Article169.A76N09.upper from A76N09
open private Article169.BG06.large from Route57.G06

/-- Keep precision through the final multiplication by the linear sieve price. -/
def integral : ℝ := 0.656679801085671162197397839420316279624
def price : ℝ := 5.25343840868536929757918271536253025932

private theorem endpoint :
    1.3433201989143288378026021605796837203761 ≤ Article169.A76N09.F start := by
  have hlog : log (500000/349999) ≤ 0.35667780108567116219739783942031627962285 := by
    have h := Real.sum_range_sub_log_div_le (x := 150001/849999) (by norm_num) 30
    norm_num [sum_range_succ] at h
    linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have t := log_le_sub_one_of_pos
    (show 0 < (1-start)/start / (500000/349999) by norm_num [start,b170])
  rw [log_div (by norm_num [start,b170]) (by norm_num),
    log_div (by norm_num [start,b170]) (by norm_num [start,b170])] at t
  unfold Article169.A76N09.F start b170 at *
  linarith only [t,hlog]

theorem units (hn : threshold ≤ N) :
    (∑ r ∈ main N, unitCost N r) ≤ integral * H N := by
  have h := A80N19.interval hn (main N) Article169.A76N09.sub
    (show 0.4 ≤ start by norm_num [start,b170])
    (show start ≤ 0.5 by norm_num [start,b170]) le_rfl
    (fun _ hr ↦ (Article169.A76N09.lower hn hr).le)
    (fun _ hr ↦ Article169.A76N09.upper hn (Article169.A76N09.sub hr))
  have hu : Article169.A76N09.F 0.5 = 2 := by
    unfold Article169.A76N09.F
    rw [show (1:ℝ) - 0.5 = 0.5 by norm_num,sub_self]
    norm_num
  have hd : 88/log N ≤ 1/10^200 := by
    rw [div_le_iff₀ (log_pos (Article169.BG06.large hn))]
    linarith only [K15.huge hn]
  unfold unitCost
  rw [← mul_sum,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (P13.hpos (above hn)).le
  unfold integral
  linarith only [h,hu,hd,endpoint]

/-- In particular no second use of the marked-cofactor mass or of the
signed lower sieve occurs in this inequality. -/
theorem mixed_upper (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + (survivors N - A81N19.net81 N +
      B81N19.recovery N + harvest N) ≤ price * H N := by
  have h := row_sum hn he
  unfold quoteRow at h
  have hs := sum_congr (s₂:=main N) rfl fun r hr =>
    Article169.B81N19.restored hn (Article169.A76N09.sub hr)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hs
  have hcard : ((main N).card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card Article169.A76N09.sub)).trans (Quadratic.rows_card hn)
  have ho := Article169.B81N19.omitted_small hn
  unfold A78N09.omitted at ho
  unfold A81N19.discount A79N19.factor79 A81N19.price81 at hs
  have ht := units hn
  unfold integral at ht
  unfold price survivors B81N19.recovery A81N19.net81 A79N19.factor79
  simp only [sum_sub_distrib,← mul_sum] at h ⊢
  linarith only [hs,h,hcard,ho,ht,Article169.A79N19.overhead_sum hn,P13.hpos (above hn)]

#print axioms units
#print axioms mixed_upper

section Linear
open Sift GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open A77N09 A78N19 A79N19 A81N19
open private Article169.BQ06.weight_pos Article169.BQ06.u Article169.BQ06.range_u from Route60.Q06
open private Article169.BN06.short from Route58.N06
open private Article169.A77N09.facts Article169.A77N09.portion_nn
  Article169.A77N09.length_bound Article169.A77N09.proportions from A77N09
open private Article169.A79N19.y Article169.A79N19.logpos Article169.A79N19.logbounds
  Article169.A79N19.logs Article169.A79N19.ends Article169.A79N19.mean from A79N19
open private Article169.A76N09.active_sub from A76N09
open private Article169.R64A08.cost_eq from R64A08
open private Article169.A78N19.cover Article169.A78N19.split_comp Article169.A78N19.cutoff_le
  Article169.A78N19.removed_nn from A78N19
local notation "Y" => Article169.A79N19.y
local notation "U" => Article169.BQ06.u
local notation "τ" => A79N19.rate79
variable {a b : ℕ}

/-- The former comparison used a whole Mangoldt atom even on a
nonprime prime power, and could use more than one unit at a prime. -/
def atom (N r q : ℕ) :=
  min (BQ06.weight N r q / log (Y N r)) (if q.Prime then 1 else 0)

def unused (N r : ℕ) (w : Finset ℕ) :=
  ∑ q ∈ w, (BQ06.weight N r q / log (Y N r) - atom N r q)

theorem unused_nonneg (N r : ℕ) (w : Finset ℕ) : 0 ≤ unused N r w :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (min_le_left _ _)

/-- Adapt the endpoint comparison of A79N19, making both truncations
before extending the sum to the full interval. -/
private theorem clipped_compare (hn : threshold ≤ N) (hr : r ∈ rows N)
    {s w : Finset ℕ} (hs : s ⊆ row N r) (hw : s ⊆ w) :
    (s.card:ℝ) + unused N r w ≤ (∑ q ∈ w, BQ06.weight N r q) / log (Y N r) + 2 * Y N r := by
  have hl := Article169.A79N19.logpos hn hr
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hy : 0 < Y N r := by unfold Article169.A79N19.y; have := (row_prime hr).pos; positivity
  have hz : (N:ℝ) ^ (0.1249:ℝ) < Y N r := by
    rw [← log_lt_log_iff (by positivity) hy, log_rpow hp, (Article169.A79N19.logs hn hr).1]
    exact mul_lt_mul_of_pos_right (by linarith only [(Article169.BQ06.range_u hn hr).1])
      (log_pos (Article169.BG06.large hn))
  have point (q : ℕ) (hq : q ∈ s) :
      (1:ℝ) ≤ atom N r q + (if (q:ℝ) ≤ Y N r then 1 else 0) +
        (if (↑(N-r*q : ℕ) : ℝ) ≤ Y N r then 1 else 0) := by
    have hnq : 0 ≤ atom N r q := le_min
      (div_nonneg (Article169.BQ06.weight_pos N r q) hl.le) (by split <;> norm_num)
    split_ifs <;> try linarith only [hnq]
    rename_i h1 h2
    obtain ⟨_,hq',hval⟩ := mem_filter.mp (hs hq)
    have hsi : siftInd (BG06.sieving N) (N-r*q) = 1 := by
      apply ite_eq_left
      rcases hval with hval | hval
      · intro d hd hdv
        exact ((S10.small_lt_z hn hd).trans (hz.trans (lt_of_not_ge h2))).ne (congrArg Nat.cast
          ((Nat.prime_dvd_prime_iff_eq (is_prime N _ d hd) hval).mp hdv))
      · exact hval.2
    rw [add_zero,add_zero,atom,ite_eq_left hq',le_min_iff]
    refine ⟨?_,le_rfl⟩
    rw [one_le_div hl,BQ06.weight,hsi,mul_one,
      vonMangoldt_apply_prime hq']
    exact (log_lt_log hy (lt_of_not_ge h1)).le
  have hq := Article169.BN06.short (s := s) (f := fun q ↦ q)
    (fun _ h ↦ (Article169.A77N09.facts (hs h)).1.pos) (fun _ _ _ _ h ↦ h) hy.le
  have hv := Article169.BN06.short (s := s) (f := fun q ↦ N-r*q)
    (fun _ h ↦ (Article169.A77N09.facts (hs h)).2.1) (by
      intro a ha b hb heq
      have ha' := (Article169.A77N09.facts (hs ha)).2.2
      have hb' := (Article169.A77N09.facts (hs hb)).2.2
      exact Nat.eq_of_mul_eq_mul_left (row_prime hr).pos (by dsimp at heq; omega)) hy.le
  have hh := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib] at hh
  have he : (∑ q ∈ s, atom N r q) ≤ ∑ q ∈ w, atom N r q :=
    sum_le_sum_of_subset_of_nonneg hw fun q _ _ =>
      le_min (div_nonneg (Article169.BQ06.weight_pos N r q) hl.le) (by split <;> norm_num)
  rw [unused,sum_sub_distrib,← sum_div]
  linarith only [hh,hq,hv,he]

def lost (N r a b : ℕ) := unused N r (Ioc (a/r) (b/r))

/-- Reuse the analytic normalization in A81N19.linear. The unused
atoms are separate from leakage of the upper sieve coefficients. -/
theorem linear_atoms (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (_hb : b ≤ N) :
    ((slice N a b r).card:ℝ) + leakage N r a b + lost N r a b ≤ (proportion N a b + 1/10^120) *
      (price81 * H N * R64A08.rowCost N r) + 2 * Y N r + drift N r a b := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hu : 0 < U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have ht : 0 < τ := by norm_num [rate79]
  have hp : 0 < price81 := by norm_num [price81]
  have hlog := Article169.A79N19.logpos hn hr
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hM : 0 ≤ proportion N a b + 1/10^120 :=
    add_nonneg (Article169.A77N09.portion_nn N hab) (by positivity)
  have hw : slice N a b r ⊆ Ioc (a/r) (b/r) := by
    intro q hq
    obtain ⟨_,hu,hv⟩ := mem_filter.mp hq
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul (row_prime hr).pos,
      Nat.le_div_iff_mul_le (row_prime hr).pos,mul_comm q r]
    exact ⟨hu,hv⟩
  have hcmp := clipped_compare hn hr (filter_subset _ _) hw
  suffices ((↑(b/r:ℕ):ℝ) - (a/r:ℕ)) * Article169.A79N19.mean N r / log (Y N r) ≤
      (proportion N a b + 1/10^120) * (price81 * H N * R64A08.rowCost N r) by
    rw [drift,sub_div]
    rw [leakage,sum_sub_distrib,sub_div]
    unfold A77N09.slice lost
    linarith only [this,hcmp]
  rw [div_le_iff₀ hlog]
  apply le_of_mul_le_mul_right _ (mul_pos ht hu)
  have hd : Article169.A79N19.mean N r * (τ * U N r) ≤ (4+1/10^40) * CN N / log N :=
    A79N19.density hn he hr (by norm_num [rate79])
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hd
    (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.div_le_div_right hab)))).trans ?_
  refine (mul_le_mul_of_nonneg_right (Article169.A77N09.length_bound hn hr a b)
    (by positivity : 0 ≤ (4+1/10^40) * CN N / log N)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Article169.A79N19.logbounds hn hr).1 (by unfold R64A08.rowCost H; positivity :
        0 ≤ (proportion N a b + 1/10^120) * (price81 * H N * R64A08.rowCost N r)))
    (mul_pos ht hu).le)
  rw [Article169.R64A08.cost_eq,H]
  have hcoef : 4+1/10^40 ≤ price81 * (1-2/10^37) * τ := by
    norm_num [price81,rate79]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hM)
    (by positivity : 0 ≤ ((N:ℝ)/r) * (CN N / log N)) using 1 <;> field_simp

#print axioms linear_atoms

def oldPeak (N r : ℕ) := max (left N r - diffL N r) (right N r - diffR N r)

def peak (N r : ℕ) :=
  max (left N r - diffL N r + lost N r (lo 0 (N/2) r) (N/2))
      (right N r - diffR N r + lost N r (lo (N/2) N r) N)

def dividend (N : ℕ) := 2 * ∑ r ∈ main N, (peak N r - oldPeak N r)

theorem dividend_nonneg (N : ℕ) : 0 ≤ dividend N :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sub_nonneg.mpr
    (max_le_max (le_add_of_nonneg_right (unused_nonneg _ _ _))
      (le_add_of_nonneg_right (unused_nonneg _ _ _))))

/-- Re-optimize the two half-rows after accounting for the unusable
weights. The maximizing side need not stay the same. The cover and
the endpoint estimates below follow A81N19 with the smaller integral. -/
private theorem peak_bound (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ r ∈ main N, peak N r) + 1/10^60 * H N ≤ price * H N := by
  have hh := P13.hpos (above hn)
  have he' : (∑ r ∈ main N, 2 * Y N r) ≤ H N / 10^100 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.A76N09.active_sub hn) ?_)
      (Article169.A79N19.ends hn)
    intro r _ _
    unfold Article169.A79N19.y
    positivity
  have hw := units hn
  unfold integral unitCost at hw
  rw [← mul_sum] at hw
  have hu : N/2 ≤ N := Nat.div_le_self _ _
  have hrow (r : ℕ) (hr : r ∈ main N) :
      peak N r ≤
      (1/2+1/10^120) * (price81 * H N * R64A08.rowCost N r) + 2 * Y N r +
      (removed N 0 (N/2) r + removed N (N/2) N r) := by
    have hs (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (hp : proportion N a b = 1/2) :
        ((cell N a b r).card:ℝ) + lost N r (lo a b r) b - (drift N r (lo a b r) b - leakage N r (lo a b r) b) ≤
          (1/2+1/10^120) * (price81 * H N * R64A08.rowCost N r) + 2 * Y N r := by
      have h := linear_atoms hn he (Article169.A76N09.sub hr)
        (a := lo a b r) (max_le hab (min_le_left _ _)) hb
      have hk : proportion N (lo a b r) b ≤ 1/2 := by
        rw [← hp,proportion,proportion]
        exact div_le_div_of_nonneg_right (sub_le_sub_left (Nat.cast_le.mpr (le_max_left _ _)) _)
          (Nat.cast_nonneg _)
      have hm := mul_le_mul_of_nonneg_right (add_le_add hk (le_refl (1/10^120:ℝ)))
        (by unfold price81 R64A08.rowCost; positivity : 0 ≤ price81 * H N * R64A08.rowCost N r)
      unfold cell
      linarith only [h,hm]
    have hf := hs 0 (N/2) (Nat.zero_le _) hu (Article169.A77N09.proportions hn he).1
    have hg := hs (N/2) N hu le_rfl (Article169.A77N09.proportions hn he).2
    unfold peak left right value diffL diffR
    exact max_le (by linarith only [hf,Article169.A78N19.removed_nn hn hr (N/2) N])
      (by linarith only [hg,Article169.A78N19.removed_nn hn hr 0 (N/2)])
  have ht := sum_le_sum hrow
  simp only [sum_add_distrib,← mul_sum] at ht he'
  have hl : earlyLoss N + lateLoss N ≤ H N / 10^200 := by
    refine (restoration hn).trans ?_
    have hL := log_pos (Article169.BG06.large hn)
    field_simp
    linarith only [K15.huge hn]
  unfold earlyLoss lateLoss A78N19.saving at hl
  unfold price81 at ht
  unfold price
  linarith only [ht,he',hw,hh,hl]

theorem corrected_upper (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + (corrected N + dividend N) ≤ price * H N := by
  have hu : 2 * (∑ r ∈ main N, max (left N r - diffL N r) (right N r - diffR N r)) ≤
      price * H N - dividend N - 1/10^60 * H N := by
    unfold dividend oldPeak
    rw [sum_sub_distrib]
    linarith only [peak_bound hn he]
  rw [← add_assoc,← le_sub_iff_add_le]
  rw [corrected,add_max]
  refine max_le ?_ ?_
  · have h : (∑ r ∈ main N, left N r) + (∑ r ∈ main N, right N r) + adjusted N =
        2 * ∑ r ∈ main N, max (left N r - diffL N r) (right N r - diffR N r) := by
      rw [adjusted,← sum_add_distrib,← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rcases le_total (left N r - diffL N r) (right N r - diffR N r) with hl|hl
      · rw [max_eq_right hl,abs_of_nonpos (sub_nonpos.mpr hl)]
        ring
      · rw [max_eq_left hl,abs_of_nonneg (sub_nonneg.mpr hl)]
        ring
    rw [split_count,← Article169.A78N19.split_comp]
    unfold earlyCount lateCount earlyLoss lateLoss front back
    unfold left right at h
    linarith only [h.trans_le (hu),Article169.A78N19.cover hn 0 (N/2),Article169.A78N19.cover hn (N/2) N,Q06.bound hn,P13.hpos (above hn)]
  have hl := sum_le_sum (s := main N) fun r _ ↦ le_max_left (left N r - diffL N r) (right N r - diffR N r)
  have hr := sum_le_sum (s := main N) fun r _ ↦ le_max_right (left N r - diffL N r) (right N r - diffR N r)
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (parts hn).2.1
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (parts hn).2.2
  rw [Nat.cast_add] at h₁ h₂
  have hf : front N + earlyLoss N - shiftedL N + (splits N).card ≤
      (∑ r ∈ main N, max (left N r - diffL N r) (right N r - diffR N r)) + 2 * (H N / 10^150) := by
    rw [sum_sub_distrib] at hl
    unfold left at hl ⊢
    unfold front earlyLoss shiftedL
    linarith only [Article169.A78N19.cover hn 0 (N/2),hl,h₁,Article169.A78N19.cutoff_le hn]
  have hb : back N + lateLoss N - shiftedR N + (splits N).card ≤
      (∑ r ∈ main N, max (left N r - diffL N r) (right N r - diffR N r)) + 2 * (H N / 10^150) := by
    rw [sum_sub_distrib] at hr
    unfold right at hr ⊢
    unfold back lateLoss shiftedR
    linarith only [Article169.A78N19.cover hn (N/2) N,hr,h₂,Article169.A78N19.cutoff_le hn]
  have ht := max_le hf hb
  rw [max_add_add_right] at ht
  linarith only [ht,hu,split_count N,P13.hpos (above hn)]

#print axioms dividend_nonneg
#print axioms corrected_upper
end Linear

/-- Each refund stays with the method that paid for it. -/
def gain (N : ℕ) :=
  max (survivors N - A81N19.net81 N + B81N19.recovery N + harvest N)
      (A81N19.corrected N + dividend N)

theorem gain_ge (N : ℕ) :
    B81N19.combined N + min (harvest N) (dividend N) ≤ gain N := by
  rw [B81N19.combined,← max_add_add_right]
  exact max_le_max (add_le_add le_rfl (min_le_left _ _))
    (add_le_add le_rfl (min_le_right _ _))

theorem off_diagonal (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + gain N ≤
      5.25343840868536929757918271536253025932 * H N := by
  rw [gain,add_max]
  exact max_le (mixed_upper hn he) (corrected_upper hn he)

/-- Improvement over the finite B81N19 bound, measured in counts. -/
def improvement (N : ℕ) :=
  gain N - B81N19.combined N + (363/10^38)*H N

theorem improvement_pos (hn : threshold ≤ N) :
    min (harvest N) (dividend N) < improvement N := by
  unfold improvement
  linarith only [gain_ge N,P13.hpos (above hn)]

theorem rebated (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + B81N19.combined N + improvement N ≤
      5.25343840868536929757918271536253026295 * H N := by
  unfold improvement
  linarith only [off_diagonal hn he]

open private Article169.A78N09.loss_sum from A78N09
open private Article169.A81N10.vnn from A81N10

/-- The absolute estimate uses only the quadratic cost. All four terms
beside the count on the left are individually nonnegative. -/
theorem absolute_credit (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + harvest N + survivors N + B81N19.rejected N +
        (∑ r ∈ main N, switchedMass N r) ≤
      10.50687681737073859515836543080 * H N := by
  have h := row_sum hn he
  unfold quoteRow at h
  simp only [sum_sub_distrib] at h
  have ha (r : ℕ) (hr : r ∈ main N) :
      mixed N r 64 0 N + B81N19.discarded N r 0 N ≤
        (16+1/10^28)*unitCost N r + A78N09.loss N r :=
    (add_le_add ((B81N19.stop N r 64 0 N).trans (min_le_left _ _)) le_rfl).trans
      (B81N19.sieve_row hn he (Article169.A76N09.sub hr))
  have hs := sum_le_sum ha
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hs
  have ht := units hn
  unfold integral at ht
  unfold survivors B81N19.rejected
  linarith only [hs,h,ht,Article169.A78N09.loss_sum hn,P13.hpos (above hn)]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 10.50687681737073859515836543080 * H N := by
  have hr : 0 ≤ B81N19.rejected N := sum_nonneg fun _ _ => B81N19.discarded_nonneg _ _ _ _
  have hs : 0 ≤ survivors N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hm : 0 ≤ ∑ r ∈ main N, switchedMass N r :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Article169.A81N10.vnn _ _ _
  linarith only [absolute_credit hn he,harvest_nonneg hn he,hr,hs,hm]

#print axioms off_diagonal
#print axioms rebated
#print axioms improvement_pos
#print axioms absolute_credit
#print axioms absolute

section Net
open Sift Tables Angle Pricing Charge55

/-- Everything in the signed R84 bill except the off-diagonal count. -/
def other (N : ℕ) :=
  (∑ p ∈ live N, W N (N-p)) -
    (∑ p ∈ pool N \ live N, max (-W N (N-p)) 0) - Ledger77.refund N

theorem bill_eq (hn : threshold ≤ N) :
    Close83.rowBill N = other N + 18 * (OffDiagonal.count N:ℝ) := by
  rw [Close83.rowBill,Pool76.bill,A76N20.signed_bill hn,other]
  ring

def limit (N : ℕ) := min (price * H N - gain N)
  ((∑ r ∈ main N, (invoice N r:ℝ)) + 2 * (H N / 10^150))

theorem direct (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ limit N := by
  refine le_min (le_sub_iff_add_le.mpr (off_diagonal hn he)) ?_
  have h := row_sum hn he
  rw [harvest,sum_sub_distrib] at h
  linarith only [h]

/-- Apply Close84.margin only once. Neither the residue test nor the
linear atom accounting uses any part of Budget64.S. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N - other N - 18 * limit N <
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [Close84.margin hn he,bill_eq hn,direct hn he]

#print axioms direct
#print axioms margin
end Net

/-- Difference of the two prices, not a second credit for the same cells. -/
def uplift (N : ℕ) :=
  5.25343840868536929757918271536253026295 * H N - B81N19.combined N - limit N

theorem strict (hn : threshold ≤ N) (he : Even N) :
    0 < uplift N ∧ improvement N ≤ uplift N := by
  have h : limit N ≤ price * H N - gain N := min_le_left _ _
  have h' : improvement N ≤ uplift N := by
    unfold price at h
    unfold improvement uplift
    linarith only [h]
  exact ⟨(lt_of_le_of_lt (le_min (harvest_nonneg hn he) (dividend_nonneg N))
    (improvement_pos hn)).trans_le h',h'⟩

theorem count_budget (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + B81N19.combined N + uplift N ≤
      5.25343840868536929757918271536253026295 * H N := by
  unfold uplift
  linarith only [direct hn he]

/- Carry the improvement through both Select83 alternatives. It enters
only once in either branch. The algebra follows the Select83 proof. -/
section Pair
open Finset Real Charge55 Window78
open A79N08 (choice returned)
open A79N16 (orient lower_error)
open A80N16 (pairBill)
open A81N16 (kept pairErr)
open private Article169.A80N14.settle from A80N14
open private Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tailFee from A77N04
open private Article169.A80N16.floor from A80N16
open private Article169.A81N16.pair_price from A81N16
open Select83 (charge refunds)

private theorem excluded85 (hn : threshold ≤ N) (he : Even N) :
    0.201648998011963809836547621716121422 * H N + 6.191978599049586524147227031460674157 * (H N / log N) -
      4.00000000000005 * totalErr N - Window78.cost N + refunds N + uplift N + A80N14.bonus N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold refunds Window78.cost Window78.credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [B81N20.balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,count_budget hn he,hp,hh]

private theorem tilted85 (hn : threshold ≤ N) (he : Even N) :
    0.201174013445343809836547621716121422 * H N + 6.191978599049586524147227031460674157 * (H N / Real.log N) -
      pairErr N - Window78.cost N + refunds N + uplift N + kept N < (D b170 N:ℝ) := by
  have h := A81N16.before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  have hr := le_max_right ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  unfold refunds pairErr pairBill Window78.cost Window78.credit shortCredit A78N16.saved kept
  unfold Window79.pairGain
  rcases max_choice (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + A79N08.returned N + choice N -
      1.812721 * totalErr N) with hh'|hh' <;> rw [hh']
  · linarith only [B81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,Article169.A81N16.pair_price hn he,A81N16.fixed hn he,hl,hp,hh,
      A79N08.choice_nonneg N,count_budget hn he]
  · linarith only [B81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,Article169.A81N16.pair_price hn he,A81N16.moving hn he,hr,hp,hh,
      Band55.total_nonneg N,count_budget hn he]


theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.201648998011963809836547621716121422 * H N + 6.191978599049586524147227031460674157 * (H N / log N) -
      charge N - Window78.cost N + refunds N + uplift N < (D b170 N:ℝ) := by
  unfold charge
  rcases min_choice (4.00000000000005 * totalErr N - A80N14.bonus N)
    (pairErr N + 0.00047498456662 * H N - kept N) with e|e <;> rw [e]
  · linarith only [excluded85 hn he]
  linarith only [tilted85 hn he]


/-- A failure forces the excess above the old pair budget to be
strictly larger than the full new rebate. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    Close83.pairLimit N + uplift N < Window78.cost N + charge N ∧
    Close84.limit N < other N + 18 * limit N := by
  constructor
  · unfold Close83.pairLimit
    linarith only [hd,effective hn he]
  · linarith only [hd,margin hn he]

#print axioms strict
#print axioms effective
#print axioms obstruction
end Pair
end Article169.A85N05
