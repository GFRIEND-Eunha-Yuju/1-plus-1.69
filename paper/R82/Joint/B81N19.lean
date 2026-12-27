import Select81
import A81N10

/-! A common test on both kinds of cofactors. Intervals may use different
tests in a single row. The quadratic test discards impossible ranks, low
labels and proper divisors without testing primality of N-r*q. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.B81N19
open Finset Real U15 Quadratic Y15
open A76N09 (main covered)
open A77N09 (proportion)
open A78N09 (unitCost)
open A80N10 (pending)
open A81N10 (allowance switchedMass jointCost primeQuote testSq)
open A81N19 (amount extra survivors discount refund)
open Next75A09 (block)
open private Article169.A81N10.facts Article169.A81N10.cofactor Article169.A81N10.switched
  Article169.A81N10.vnn Article169.A81N10.logs Article169.A81N10.pool_eq
  Article169.A81N10.inside Article169.A81N10.prime_value from A81N10
open private Article169.A81N19.included Article169.A81N19.split_count_le
  Article169.A81N19.selberg_long Article169.A81N19.omitted_le from A81N19
open private Article169.A79N19.overhead Article169.A79N19.overhead_sum from A79N19
open private Article169.A78N09.full Article169.A78N09.unit_nn Article169.A78N09.loss_sum from A78N09
open private Article169.A76N09.sub from A76N09
open private Article169.R64A08.y from R64A08
open private Article169.L17.level_sq from Route52.L17
open private Article169.BG06.large from Route57.G06
variable {N r p q a b c : ℕ}
local notation "S" => Article169.A81N10.switched
local notation "C" => Article169.A81N10.cofactor
local notation "V" => A81N10.value
local notation "OH" => Article169.A79N19.overhead
local notation "κ" => A79N19.factor79

def markedShape (N r q : ℕ) : Prop :=
  q.primeFactorsList.length = 2 ∧ 8 ∉ V20.low N (r*q) ∧
    ((15 ∈ V20.low N (r*q) ∧
      (V20.low N (r*q) = [15] ∨ (V20.low N (r*q)).length = 2)) ∨
      ∃ i, 3 ≤ i ∧ i < 15 ∧ V20.low N (r*q) = [i])

def clean (N r q : ℕ) : Prop :=
  1 < N-r*q ∧ ∀ d ∈ primes r, d ≤ L17.D N r 1 → d < N-r*q → ¬ d ∣ N-r*q

def eligible (N r q : ℕ) : Prop :=
  clean N r q ∧ ((q.Prime ∧ r ≤ q) ∨ markedShape N r q)

private theorem clean_prime (h : (N-r*q).Prime) : clean N r q :=
  ⟨h.one_lt,fun _ hd _ hl hv => hl.ne
    ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hd).2 h).mp hv)⟩

/-- The switch only uses semiprimes of the indicated shapes. -/
theorem switched_shape (hn : threshold ≤ N) (hr : r ∈ rows N) (hp : p ∈ S N r) :
    eligible N r (C N r p) := by
  obtain ⟨hp',hh,hl,hm,_⟩ := Article169.A81N10.facts hn hr hp
  have hq := (mem_Ioc.mp hm).1
  have he : N-r*C N r p = p := by omega
  refine ⟨clean_prime (by rw [he]; exact hp'),Or.inr ?_⟩
  obtain ⟨h3,h8,hf⟩ := A80N10.shape hn (mem_filter.mp hp).1
  have pr := row_prime hr
  rw [hh,(Nat.perm_primeFactorsList_mul pr.ne_zero hq.ne').length_eq,
    Nat.primeFactorsList_prime pr,List.length_append,List.length_singleton] at h3
  unfold markedShape
  rw [← hh]
  refine ⟨by omega,h8,?_⟩
  rcases hf with ⟨h,⟨ha,_⟩|⟨hb,_⟩⟩|⟨i,hi,hi',heq,_⟩
  · exact Or.inl ⟨h,Or.inl ha⟩
  · exact Or.inl ⟨h,Or.inr hb⟩
  exact Or.inr ⟨i,hi,hi',heq⟩

private theorem eval_prime (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hq : q.Prime) (hl : r ≤ q) (hp : clean N r q) : V N r q = 1 := by
  unfold A81N10.value
  split
  · rfl
  rename_i h
  have hpos := zero_lt_one.trans hp.1
  have hh := lt_of_not_ge fun ht => h ⟨hpos,ht⟩
  have hd := L17.pos hn hr le_rfl (Article169.A81N10.logs hn hr).1
  have hunit : Selberg.weight N r (L17.D N r 1) ∅ = 1 := (Selberg.plan he hd r).unit
  unfold testSq test
  rw [sum_eq_single_of_mem ∅ (empty_mem r hd),ite_eq_left (by simp [hit]),hunit,one_pow]
  intro t ht hne
  apply ite_eq_right
  intro hhit
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
  have hpm := allowed ht hx
  have hlt := mem_range.mp (mem_filter.mp hpm).1
  rcases hhit x hx with hv|hv
  · exact (hlt.trans_le hl).ne ((Nat.prime_dvd_prime_iff_eq (all_prime ht hx) hq).mp hv)
  exact hp.2 x hpm (Article169.A81N10.inside ht hx) (hlt.trans hh)
    ((Nat.modEq_iff_dvd' (show r*q ≤ N by omega)).mp hv)

def window (r a b : ℕ) := Ioc (a/r) (b/r)
def pool (N r : ℕ) := (S N r).image (C N r)
def mass (N r a b : ℕ) := ∑ q ∈ window r a b ∩ pool N r, V N r q
def sieve (N r a b : ℕ) := ∑ q ∈ window r a b with eligible N r q, V N r q
def discarded (N r a b : ℕ) := ∑ q ∈ window r a b with ¬eligible N r q, V N r q

theorem mass_full (hn : threshold ≤ N) (hr : r ∈ rows N) :
    mass N r 0 N = switchedMass N r := by
  have hi : Set.InjOn (C N r) (S N r) := by
    intro p hp p' hp' h
    obtain ⟨_,heq,hl,_⟩ := Article169.A81N10.facts hn hr hp
    obtain ⟨_,heq',hl',_⟩ := Article169.A81N10.facts hn hr hp'
    rw [h] at heq
    omega
  have hs : pool N r ⊆ window r 0 N := by
    intro q h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [window,Nat.zero_div]
    exact (Article169.A81N10.facts hn hr hp).2.2.2.1
  rw [mass,inter_eq_right.mpr hs,pool,sum_image hi]
  rfl

theorem local_joint (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) (a b : ℕ) :
    amount N r a b + mass N r a b ≤ sieve N r a b := by
  let T := block N a b r ∪ extra N a b r
  have hi := Article169.A81N19.included hr a b
  have ht (q : ℕ) (hq : q ∈ T) : q.Prime ∧ r ≤ q ∧ clean N r q := by
    rcases mem_union.mp hq with h|h
    · obtain ⟨hm,hl,_,hp,_⟩ := mem_filter.mp (mem_filter.mp h).1
      exact ⟨(mem_filter.mp hm).2,hl.le,clean_prime hp⟩
    obtain ⟨_,hp,hl,hp',_,_,hd⟩ := mem_filter.mp h
    exact ⟨hp,hl,hp',fun p hpd hle _ => hd p hpd hle⟩
  have ht' : amount N r a b = ∑ q ∈ T, V N r q := by
    rw [sum_congr rfl (fun q hq => eval_prime hn he hr (ht q hq).1 (ht q hq).2.1 (ht q hq).2.2),
      sum_const,nsmul_eq_mul,mul_one,show T = _ from rfl,card_union_of_disjoint hi.2.2,
      Nat.cast_add]
    rfl
  have hd : Disjoint T (window r a b ∩ pool N r) := by
    refine disjoint_left.mpr fun q hq h => ?_
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_inter.mp h).2
    exact (Article169.A81N10.facts hn hr hp).2.2.2.2 (ht _ hq).1
  rw [ht',mass,← sum_union hd]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Article169.A81N10.vnn _ _ _
  intro q h
  rcases mem_union.mp h with h|h
  · obtain ⟨hp,hl,hc⟩ := ht q h
    exact mem_filter.mpr ⟨hi.2.1 h,hc,Or.inl ⟨hp,hl⟩⟩
  obtain ⟨hw,hpool⟩ := mem_inter.mp h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hpool
  exact mem_filter.mpr ⟨hw,switched_shape hn hr hp⟩

theorem sieve_row (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    sieve N r 0 N + discarded N r 0 N ≤
      (16+1/10^28) * unitCost N r + A78N09.loss N r := by
  rw [sieve,discarded,sum_filter_add_sum_filter_not,window,Nat.zero_div]
  have pr := U15.row_prime hr
  have hl := (Article169.A81N10.logs hn hr).1
  have hd := L17.pos hn hr le_rfl hl
  have ht := G18.test_Ioc_error r he hd r 0 (N/r) (by
    intro x hx h
    exact (mem_range.mp (mem_filter.mp hx).1).ne
      ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hx).2 pr).mp h))
  rw [Nat.sub_zero] at ht
  have hv : (∑ q ∈ Ioc 0 (N/r), V N r q) ≤
      (∑ q ∈ Ioc 0 (N/r), testSq N r q) + 1 := by
    let a := (N-1)/r
    have hx : (∑ q ∈ Ioc 0 (N/r), if q = a then (1:ℝ) else 0) ≤ 1 := by
      rw [sum_ite_eq']; split <;> norm_num
    refine le_trans ?_ (add_le_add le_rfl hx)
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    have hnon : 0 ≤ testSq N r q := sq_nonneg _
    unfold A81N10.value
    split
    · rename_i h
      have heq : q = a := by
        apply le_antisymm
        · rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]; omega
        · apply Nat.le_of_lt_succ
          rw [Nat.div_lt_iff_lt_mul pr.pos,mul_comm,Nat.mul_succ]; omega
      rw [ite_eq_left heq]
      exact le_add_of_nonneg_left hnon
    exact le_add_of_nonneg_right (by split <;> norm_num)
  have hg := Selberg.G_pos he hd r
  have htest := (sub_le_iff_le_add'.mp (le_of_abs_le ht))
  have hu := (div_le_div_of_nonneg_right (show ((N/r:ℕ):ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le) hg.le).trans
    (Article169.A81N19.selberg_long hn he hr)
  have hnorm : Selberg.norm N (L17.D N r 1) r ^ 2 ≤ L17.budget N 1 * (1/(r:ℝ)) := by
    refine le_trans ?_ (Article169.L17.level_sq hn hr le_rfl)
    refine pow_le_pow_left₀ (by unfold Selberg.norm; exact sum_nonneg fun _ _ ↦ by positivity)
      ((T18.norm_bound hn he hr).trans ?_) 2
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
      (zero_le_one.trans hl)
  have hm : L17.budget N 1 * (1/(r:ℝ)) + 1 ≤ A78N09.loss N r := by
    have hy : 0 ≤ Article169.R64A08.y N r := by unfold Article169.R64A08.y; positivity
    have hu' : 0 ≤ unitCost N r :=
      mul_nonneg (P13.hpos (above hn)).le (by unfold R64A08.rowCost; positivity)
    unfold A78N09.loss B76N09.factor
    linarith only [hy,hu']
  unfold testSq at hv
  unfold unitCost
  linarith only [htest,hv,hu,hnorm,hm]

/-- Joint cost on a product interval if the prime part is priced separately. -/
def separate (N r a b : ℕ) :=
  A81N19.plan N r 192 a b + (2:ℝ)^192 * (OH N r + 1) - refund N r a b + mass N r a b

def ticket (N r a b : ℕ) := min (sieve N r a b) (separate N r a b)

private theorem ticket_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b + mass N r a b ≤ ticket N r a b := by
  refine le_min (local_joint hn he hr a b) (add_le_add ?_ le_rfl)
  exact le_sub_iff_add_le.mpr (A81N19.tree_bound hn he hr 192 hab hb)

private theorem cuts (a b : ℕ) : (Icc a (max a b)).Nonempty :=
  ⟨a,mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩⟩

def mixed (N r : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, b => ticket N r a b
  | d+1, a, b => min (ticket N r a b) ((Icc a (max a b)).inf' (cuts a b)
      (fun c => mixed N r d a c + mixed N r d c b))

theorem split_at (N r d : ℕ) (ha : a ≤ c) (hb : c ≤ b) :
    mixed N r (d+1) a b ≤ mixed N r d a c + mixed N r d c b := by
  rw [mixed]
  exact (min_le_right _ _).trans (Finset.inf'_le _
    (mem_Icc.mpr ⟨ha,hb.trans (le_max_right _ _)⟩))

theorem stop (N r d a b : ℕ) : mixed N r d a b ≤ ticket N r a b := by
  cases d with
  | zero => rw [mixed]
  | succ d => rw [mixed]; exact min_le_left _ _

theorem mass_split (N r : ℕ) (ha : a ≤ c) (hb : c ≤ b) :
    mass N r a c + mass N r c b = mass N r a b := by
  have hs : window r a c ∪ window r c b = window r a b := by
    have h1 : a/r ≤ c/r := Nat.div_le_div_right ha
    have h2 : c/r ≤ b/r := Nat.div_le_div_right hb
    ext q
    simp only [window,mem_union,mem_Ioc]
    omega
  have hd : Disjoint (window r a c ∩ pool N r) (window r c b ∩ pool N r) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_Ioc.mp (mem_inter.mp h₁).1).2.not_gt
      (mem_Ioc.mp (mem_inter.mp h₂).1).1
  rw [mass,mass,mass,← sum_union hd,← union_inter_distrib_right,hs]

theorem mixed_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (d : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b + mass N r a b ≤ mixed N r d a b := by
  induction d generalizing a b with
  | zero => rw [mixed]; exact ticket_bound hn he hr hab hb
  | succ d ih =>
    rw [mixed]
    refine le_min (ticket_bound hn he hr hab hb) ?_
    apply Finset.le_inf'
    intro c hc
    obtain ⟨hl,hu⟩ := mem_Icc.mp hc
    rw [max_eq_right hab] at hu
    linarith only [Article169.A81N19.split_count_le (N:=N) (r:=r) hl hu,
      mass_split N r hl hu,ih hl (hu.trans hb),ih hu hb]

def book (N : ℕ) :=
  18 * (∑ r ∈ main N, mixed N r 64 0 N) + 36 * (H N / 10^150)

private theorem row (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    ((Q16.Q N r).card:ℝ) + (extra N 0 N r).card + switchedMass N r ≤
      mixed N r 64 0 N := by
  have h := mixed_bound hn he hr 64 (Nat.zero_le N) le_rfl
  have eq : block N 0 N r = Q16.Q N r := by
    refine filter_true_of_mem fun q hq => ?_
    exact ⟨Nat.mul_pos (row_prime hr).pos (mem_filter.mp (mem_filter.mp hq).1).2.pos,
      (mem_filter.mp hq).2.2.1.le⟩
  rwa [amount,eq,mass_full hn hr] at h

theorem joint (hn : threshold ≤ N) (he : Even N) :
    18 * ((OffDiagonal.count N:ℝ) + survivors N) + (∑ p ∈ pending N, allowance N p) ≤
      book N := by
  have hs := sum_le_sum (s:=main N) fun r hr => row hn he (Article169.A76N09.sub hr)
  rw [sum_add_distrib,sum_add_distrib] at hs
  have hu := covered hn
  unfold A76N09.pairs at hu
  rw [Article169.A81N10.pool_eq,book,survivors]
  linarith only [hs,hu]

open private Article169.BE13.cut Article169.BE13.cut_mem Article169.BE13.w from Route56.E13
open private Article169.A76N09.K Article169.A76N09.price Article169.A76N09.increasing
  Article169.A76N09.upper from A76N09
open private Article169.B76N09.cut_le from B76N09
local notation "K₀" => Article169.A76N09.K

/-- Mertens from below on an interior strip of *all* the main rows.
The multiplier is bounded below at the left endpoint. -/
theorem interior (hn : threshold ≤ N) :
    0.615 * H N ≤ ∑ r ∈ main N, unitCost N r := by
  let T := Article169.BE13.cut N 0.4999 \ Article169.BE13.cut N 0.412
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hh := P13.hpos (above hn)
  have hs (p : ℕ) (h : p ∈ T) : p ∈ main N ∧ 0.412 ≤ A76N09.z N p := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    have pr := (Nat.mem_primesLE.mp h₁).2
    rw [Article169.BE13.cut_mem pr] at h₁ h₂
    have hpp : (0:ℝ) < p := Nat.cast_pos.mpr pr.pos
    have hpn : p < N := by
      exact_mod_cast (log_lt_log_iff hpp hp).mp (by linarith only [h₁,hl])
    have hs : p^2 < N := by
      have ht : (p:ℝ)^2 < N := by
        rw [← log_lt_log_iff (by positivity) hp,log_pow,Nat.cast_ofNat]
        linarith only [h₁,hl]
      exact_mod_cast ht
    have he := log_le_log (by positivity : 0 < (Side75A09.cutoff N:ℝ)+1)
      (show (Side75A09.cutoff N:ℝ)+1 ≤ N by exact_mod_cast Article169.B76N09.cut_le hn)
    have hr : p ∈ rows N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr hpn,pr⟩,by linarith only [h₂,hl]⟩,hs⟩
    refine ⟨mem_filter.mpr ⟨hr,?_⟩,(le_div_iff₀ hl).mpr (not_le.mp h₂).le⟩
    unfold Side75A09.edge
    linarith only [h₂,he,hl]
  have hm : 0.08789 ≤ ∑ p ∈ T, Article169.BE13.w N p := by
    have hsub : Article169.BE13.cut N 0.412 ⊆ Article169.BE13.cut N 0.4999 :=
      Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr (by linarith only [hl])))
    unfold T
    rw [sum_sdiff_eq_sub hsub]
    unfold Article169.BE13.w
    simp only [← sum_div,← sub_div]
    change _ ≤ (M50.F (0.4999*log N) - M50.F (0.412*log N)) / log N
    rw [le_div_iff₀ hl]
    linarith only [(M59.F_bounds_five (show 0 ≤ 0.4999*log N by positivity)).1,
      (M59.F_bounds_five (show 0 ≤ 0.412*log N by positivity)).2,K15.huge hn]
  have hu : 7 * (∑ p ∈ T, Article169.BE13.w N p) ≤ ∑ r ∈ main N, R64A08.rowCost N r := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show T ⊆ main N from fun p h => (hs p h).1)
      (fun _ _ _ => by unfold R64A08.rowCost; positivity))
    refine sum_le_sum fun p h => ?_
    have hr := Article169.A76N09.sub (hs p h).1
    rw [Article169.A76N09.price hn hr,mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((show 7 ≤ K₀ 0.412 by norm_num [Article169.A76N09.K]).trans
        (Article169.A76N09.increasing (by norm_num) (hs p h).2 (Article169.A76N09.upper hn hr)))
      (div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hl.le)
  unfold unitCost
  rw [← mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,hm]) hh.le

private theorem refund_id (hn : threshold ≤ N) (hr : r ∈ rows N) :
    refund N r 0 N = discount * unitCost N r -
      discount * (proportion N 0 (r^2) * unitCost N r) := by
  have hs := (mem_filter.mp hr).2.le
  have h := congrArg (fun x : ℝ => x * (discount * unitCost N r)) (Article169.A78N09.full hn hs)
  rw [refund,max_eq_left (Nat.zero_le _),max_eq_right hs]
  linarith only [h]

private theorem omitted_small (hn : threshold ≤ N) :
    A78N09.omitted N ≤ H N / 10^200 := by
  refine (Article169.A81N19.omitted_le hn).trans ?_
  have hL := log_pos (Article169.BG06.large hn)
  have hh := P13.hpos (above hn)
  field_simp
  linarith only [K15.huge hn]

theorem refund_total (hn : threshold ≤ N) :
    (1069/10^35) * H N ≤ 18 * ∑ r ∈ main N, refund N r 0 N := by
  rw [sum_congr (s₂ := main N) rfl (fun r hr => refund_id hn (Article169.A76N09.sub hr)),
    sum_sub_distrib,← mul_sum,← mul_sum]
  have ht := omitted_small hn
  unfold A78N09.omitted at ht
  unfold discount A79N19.factor79 A81N19.price81
  linarith only [ht,interior hn,P13.hpos (above hn)]

def rowOld (N r : ℕ) :=
  min (A78N09.eta * unitCost N r + A78N09.loss N r) (primeQuote N r + switchedMass N r)

theorem discarded_nonneg (N r a b : ℕ) : 0 ≤ discarded N r a b :=
  sum_nonneg fun _ _ => Article169.A81N10.vnn _ _ _

theorem row_drop (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    mixed N r 64 0 N + refund N r 0 N ≤ rowOld N r := by
  have ha := stop N r 64 0 N
  apply le_min
  · have hw : 0 ≤ proportion N 0 (r^2) * unitCost N r :=
      mul_nonneg (div_nonneg (by rw [Nat.cast_zero,sub_zero]; positivity)
        (Nat.cast_nonneg _)) (Article169.A78N09.unit_nn hn r)
    have hs := sieve_row hn he hr
    have hv := ha.trans (min_le_left _ _)
    rw [refund_id hn hr]
    unfold discount A79N19.factor79 A81N19.price81 A78N09.eta
    linarith only [hw,hs,hv,discarded_nonneg N r 0 N,Article169.A78N09.unit_nn hn r]
  · have hp : mixed N r 64 0 N ≤ separate N r 0 N := ha.trans (min_le_right _ _)
    rw [separate,mass_full hn hr] at hp
    unfold primeQuote
    linarith only [hp,A81N19.plan_le N r 192 0 N]

theorem strict_drop (hn : threshold ≤ N) (he : Even N) :
    book N + (1069/10^35) * H N ≤ jointCost N := by
  have h := sum_le_sum (s:=main N) fun r hr => row_drop hn he (Article169.A76N09.sub hr)
  rw [sum_add_distrib] at h
  unfold rowOld at h
  unfold book jointCost
  linarith only [h,refund_total hn]

/-! Growth of the Selberg denominator in short logarithmic shells.
Extend each support by one new prime, and charge an image by log p.
The total multiplicity at the image is bounded by its log modulus. -/
open Sift (modulus)
open Y05 (g)
local notation "D₀" => L17.D
local notation "Y" => (fun (N r : ℕ) => log (L17.D N r 1))
variable {s : Finset ℕ} {x : ℝ}

private theorem scale (hn : threshold ≤ N) (hr : r ∈ rows N) :
    0.24 * log N ≤ Y N r ∧ Y N r < log r ∧ Y N r ≤ 0.294125 * log N := by
  obtain ⟨hl,hrl,hru,hd⟩ := Article169.A81N10.logs hn hr
  have h := (L17.log_scale hn hr le_rfl hl).1
  have hz := zero_lt_one.trans_le hl
  field_simp at h
  dsimp
  constructor
  · linarith only [hl,hru,h]
  exact ⟨by linarith only [hl,hd,hrl],by linarith only [hl,hd,hrl]⟩

private def layer (N r : ℕ) (x : ℝ) :=
  (family r (D₀ N r 1)).filter fun s => log (modulus s) ≤ x * Y N r
private def extendBy (N r : ℕ) (x : ℝ) (s : Finset ℕ) :=
  (primes r).filter fun p => p ∉ s ∧ ¬p ∣ N ∧
    x * Y N r < log (modulus s) + log p ∧
    log (modulus s) + log p ≤ 1.0515 * x * Y N r
private def volume (N r : ℕ) (x : ℝ) := ∑ s ∈ layer N r x, g (Y15.a N) s

private theorem divlog (N : ℕ) (hn : 0 < N) :
    (∑ p ∈ N.primeFactors, log p) ≤ log N := by
  have hne (p : ℕ) (h : p ∈ N.primeFactors) : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  have hpos : 0 < ∏ p ∈ N.primeFactors, p :=
    prod_pos fun _ h ↦ (Nat.prime_of_mem_primeFactors h).pos
  rw [← log_prod hne, ← Nat.cast_prod]
  exact log_le_log (by exact_mod_cast hpos)
    (by exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd N))

private theorem extension_mass (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hx : 0.15 ≤ x) (hx' : 1.0515*x ≤ 1) (hs : s ∈ layer N r x) :
    0.097 * (1.0515*x * Y N r) ≤
      ∑ p ∈ extendBy N r x s, Y15.a N p / (1-Y15.a N p) * log p := by
  have ht := K15.huge hn
  obtain ⟨hD,hr',hu⟩ := scale hn hr
  have hd : 0 ≤ Y N r := by linarith only [ht,hD]
  have hlo := mul_le_mul_of_nonneg_right hx hd
  have hhi := mul_le_mul_of_nonneg_right hx' hd
  obtain ⟨hs,hl⟩ := mem_filter.mp hs
  have hs' : 0 ≤ log (modulus s) := log_natCast_nonneg _
  let A := max (x*Y N r - log (modulus s)) 1000000
  let B := 1.0515*x*Y N r - log (modulus s)
  have hA : 1000000 ≤ A := le_max_right _ _
  have hB : A ≤ B := by
    apply max_le <;> unfold B <;> linarith only [hl,ht,hD,hlo]
  let T := (⌊exp B⌋₊).primesLE \ (⌊exp A⌋₊).primesLE
  have spec (p : ℕ) (hp : p ∈ T) : p.Prime ∧ A < log p ∧ log p ≤ B := by
    obtain ⟨hp,h⟩ := mem_sdiff.mp hp
    obtain ⟨hl,pr⟩ := Nat.mem_primesLE.mp hp
    have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr pr.pos
    rw [Nat.mem_primesLE,and_iff_left pr,Nat.le_floor_iff (exp_pos _).le,← log_le_iff_le_exp hp0] at h
    rw [Nat.le_floor_iff (exp_pos _).le,← log_le_iff_le_exp hp0] at hl
    exact ⟨pr,not_le.mp h,hl⟩
  let bad := s ∪ N.primeFactors
  have badsum : (∑ p ∈ T ∩ bad, log p / (p:ℝ)) ≤ 2 * log N / 1000000 := by
    have hb : (∑ p ∈ bad, log p) ≤ 2 * log N := by
      have hi : (∑ p ∈ s ∪ N.primeFactors, log p) + (∑ p ∈ s ∩ N.primeFactors, log p) = (∑ p ∈ s, log p) + ∑ p ∈ N.primeFactors, log p := sum_union_inter
      rw [← K13.log_modulus (mem_powerset.mpr (allowed hs))] at hi
      have hn' := divlog N (zero_lt_one.trans (above hn))
      unfold bad
      linarith only [hi,hn',hl,hhi,hu,ht,hd, sum_nonneg (s:=s ∩ N.primeFactors)
        (fun p _ => log_natCast_nonneg p)]
    refine le_trans (b := ∑ p ∈ T ∩ bad, log p / (1000000:ℝ)) ?_ ?_
    · refine sum_le_sum fun p h => div_le_div_of_nonneg_left (log_natCast_nonneg p)
        (by norm_num) (hA.trans ((spec p (mem_inter.mp h).1).2.1.le.trans
          (log_le_self (Nat.cast_nonneg p))))
    rw [← sum_div]
    exact div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg
      (inter_subset_right : T ∩ bad ⊆ bad) (fun p _ _ => log_natCast_nonneg p)).trans hb) (by norm_num)
  have hmass : B - A - 10 ≤ ∑ p ∈ T, log p / (p:ℝ) := by
    unfold T
    rw [sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hB)))]
    change B - A - 10 ≤ M50.F B - M50.F A
    linarith only [(M59.F_bounds_five (show 0 ≤ A by linarith only [hA])).2,
      (M59.F_bounds_five (show 0 ≤ B by linarith only [hA,hB])).1]
  have sub : T \ bad ⊆ extendBy N r x s := by
    intro p h
    obtain ⟨hp,hb⟩ := mem_sdiff.mp h
    obtain ⟨pr,hlo',hup⟩ := spec p hp
    unfold B at hup
    rw [show bad = _ from rfl,mem_union,not_or] at hb
    have hp' : p < r := by
      exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr pr.pos) (Nat.cast_pos.mpr (row_prime hr).pos)).mp
        (by linarith only [hup,hr',hs',hhi])
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hp',pr⟩,hb.1,
      fun hdv => hb.2 (Nat.mem_primeFactors.mpr ⟨pr,hdv,(zero_lt_one.trans (above hn)).ne'⟩),
      by linarith only [(le_max_left (x*Y N r-log (modulus s)) (1000000:ℝ)).trans_lt hlo'],
      by linarith only [hup]⟩
  have htotal : (∑ p ∈ T \ bad, log p / (p:ℝ)) + (∑ p ∈ T ∩ bad, log p / (p:ℝ)) =
      ∑ p ∈ T, log p / (p:ℝ) := by
    rw [← sum_union (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2)]
    congr 1
    ext p
    simp only [mem_union,mem_inter,mem_sdiff]; tauto
  have ha : A ≤ x*Y N r-log (modulus s)+1000000 :=
    max_le (by linarith) (by linarith only [hl])
  refine le_trans (b:=2 * ∑ p ∈ T \ bad, log p / (p:ℝ)) ?_ ?_
  · unfold B at hmass
    linarith only [htotal,hmass,ha,badsum,ht,hlo,hD]
  have hg (p : ℕ) (h : p ∈ extendBy N r x s) :
      2 * (log p / p) ≤ Y15.a N p / (1-Y15.a N p) * log p := by
    obtain ⟨hp,_,hnd,_⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := a_mem_Ioo he (mem_filter.mp hp).2
    have hm : Y15.a N p ≤ Y15.a N p / (1-Y15.a N p) :=
      (le_div_iff₀ (sub_pos.mpr h2)).mpr (by rw [mul_sub,mul_one]; exact sub_le_self _ (mul_self_nonneg _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (log_natCast_nonneg p))
    rw [Y15.a,ite_eq_right hnd]
    exact le_of_eq (by ring)
  rw [mul_sum]
  exact (sum_le_sum fun p h => hg p (sub h)).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun p h _ => le_trans (by positivity) (hg p h)))

private theorem inserted (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hx' : 1.0515*x ≤ 1) (hs : s ∈ layer N r x) (hp : p ∈ extendBy N r x s) :
    insert p s ∈ layer N r (1.0515*x) \ layer N r x := by
  obtain ⟨hpr,hps,_,hl,hu⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp hs).1
  have sub := insert_subset hpr (allowed hf)
  have eq : log (modulus (insert p s)) = log (modulus s) + log p := by
    rw [K13.log_modulus (mem_powerset.mpr sub),sum_insert hps,
      K13.log_modulus (mem_powerset.mpr (allowed hf)),add_comm]
  have hd : (0:ℝ) < D₀ N r 1 := by
    exact_mod_cast L17.pos hn hr le_rfl (Article169.A81N10.logs hn hr).1
  have hi : 0 < modulus (insert p s) :=
    prod_pos fun _ h => (mem_filter.mp (sub h)).2.pos
  have hx : modulus (insert p s) ≤ D₀ N r 1 := by
    have h := mul_le_mul_of_nonneg_right hx' (log_natCast_nonneg (D₀ N r 1))
    exact_mod_cast (log_le_log_iff (Nat.cast_pos.mpr hi) hd).mp (eq.le.trans
      (hu.trans (by rw [one_mul] at h; exact h)))
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_family.mpr ⟨sub,hx⟩,eq.le.trans hu⟩,
    fun h => hl.not_ge (eq.ge.trans (mem_filter.mp h).2)⟩

private theorem shell (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hx : 0.15 ≤ x) (hx' : 1.0515*x ≤ 1) :
    1.097 * volume N r x ≤ volume N r (1.0515*x) := by
  let U := layer N r x
  let B := layer N r (1.0515*x)
  let T := B \ U
  let A := fun p : ℕ => U.filter fun s => p ∈ extendBy N r x s
  let w := g (Y15.a N)
  let z := 1.0515*x * Y N r
  have hz : 0 < Y N r := lt_of_lt_of_le (by linarith only [K15.huge hn]) (scale hn hr).1
  have hx0 : 0 < x := by linarith only [hx]
  have hz' : 0 < z := mul_pos (by positivity) hz
  have us : U ⊆ B := by
    intro s hs
    obtain ⟨hs,h⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs,h.trans (mul_le_mul_of_nonneg_right (by linarith only [hx]) hz.le)⟩
  have wn (t : Finset ℕ) (ht : t ∈ B) : 0 ≤ w t :=
    (Y05.g_pos (a_bounds he r _ t (mem_filter.mp ht).1)).le
  have step (p : ℕ) (_hp : p ∈ primes r) :
      (∑ s ∈ A p, w (insert p s) * log p) ≤
        ∑ t ∈ T, if p ∈ t then w t * log p else 0 := by
    let f := fun s : Finset ℕ => insert p s
    have inj : Set.InjOn f (A p) := by
      intro s hs t ht h
      have h1 := (mem_filter.mp (mem_filter.mp hs).2).2.1
      have h2 := (mem_filter.mp (mem_filter.mp ht).2).2.1
      have hv := congrArg (fun u : Finset ℕ => u.erase p) h
      simpa only [f,erase_insert h1,erase_insert h2] using hv
    have sub : (A p).image f ⊆ T.filter (fun t => p ∈ t) := by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
      obtain ⟨hs,hp⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨inserted hn hr hx' hs hp,mem_insert_self _ _⟩
    rw [← sum_filter]
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun t => w t * log p) sub
      (fun t ht _ => mul_nonneg (wn t (mem_sdiff.mp (mem_filter.mp ht).1).1) (log_natCast_nonneg p))
    rw [sum_image inj] at h
    exact h
  have total := sum_le_sum step
  simp only [A,sum_filter] at total
  rw [sum_comm,sum_comm (s:=primes r) (t:=T)] at total
  have lower (s : Finset ℕ) (hs : s ∈ U) :
      0.097 * z * w s ≤ ∑ p ∈ primes r, if p ∈ extendBy N r x s then w (insert p s)*log p else 0 := by
    have h := mul_le_mul_of_nonneg_right (extension_mass hn he hr hx hx' hs) (wn s (us hs))
    refine h.trans ?_
    rw [sum_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (show extendBy N r x s ⊆ primes r from filter_subset _ _)]
    refine sum_le_sum fun p hp => ?_
    unfold w g
    rw [prod_insert (mem_filter.mp hp).2.1]
    exact le_of_eq (by ring)
  have upper (t : Finset ℕ) (ht : t ∈ T) :
      (∑ p ∈ primes r, if p ∈ t then w t * log p else 0) ≤ z * w t := by
    have hm := (mem_sdiff.mp ht).1
    have ha := allowed (mem_filter.mp hm).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha,← mul_sum,
      ← K13.log_modulus (mem_powerset.mpr ha),mul_comm]
    exact mul_le_mul_of_nonneg_right (mem_filter.mp hm).2 (wn t hm)
  have hc := (sum_le_sum lower).trans (total.trans (sum_le_sum upper))
  unfold T at hc
  rw [← mul_sum,← mul_sum,sum_sdiff_eq_sub us] at hc
  apply le_of_mul_le_mul_left _ hz'
  change z * (1.097 * ∑ s ∈ U, w s) ≤ z * ∑ t ∈ B, w t
  linarith only [hc]

private theorem iterate (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (n : ℕ) (hx : 0.15 ≤ x) (hcap : 1.0515^n * x ≤ 1) :
    1.097^n * volume N r x ≤ Selberg.G N r (D₀ N r 1) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_mul]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun t ht _ => (Y05.g_pos (a_bounds he _ _ t ht)).le
  | succ n ih =>
    rw [pow_succ,mul_assoc] at hcap ⊢
    have h : 1.0515*x ≤ 1 :=
      (le_mul_of_one_le_left (by linarith only [hx] : 0 ≤ 1.0515*x)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1.0515))).trans hcap
    exact (mul_le_mul_of_nonneg_left (shell hn he hr hx h) (by positivity)).trans
      (ih (by linarith only [hx]) hcap)

open private Article169.A81N10.numerator Article169.A81N10.single_test from A81N10
variable {u : ℕ}

private theorem subvolume (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hu : u.Prime) (hs : (1-x)*Y N r ≤ log u) :
    Selberg.G N (D₀ N r 1/u+1) (D₀ N r 1/u) ≤ volume N r x := by
  have hD := L17.pos hn hr le_rfl (Article169.A81N10.logs hn hr).1
  have hd : D₀ N r 1 < r := by
    exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr (row_prime hr).pos)).mp
      (scale hn hr).2.1
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun t ht _ =>
    (Y05.g_pos (a_bounds he _ _ t (mem_filter.mp ht).1)).le)
  intro t ht
  obtain ⟨hsub,hsmall⟩ := mem_family.mp ht
  have hmul := (Nat.le_div_iff_mul_le hu.pos).mp hsmall
  have hp : 0 < modulus t := prod_pos fun _ h => (all_prime ht h).pos
  have hlg := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hp hu.pos) : (0:ℝ) < ↑(modulus t*u))
    (Nat.cast_le.mpr hmul)
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr hu.ne_zero)] at hlg
  refine mem_filter.mpr ⟨mem_family.mpr ⟨?_,hsmall.trans (Nat.div_le_self _ _)⟩,?_⟩
  · intro p hp
    obtain ⟨h,hpr⟩ := mem_filter.mp (hsub hp)
    exact mem_filter.mpr ⟨mem_range.mpr
      (lt_of_le_of_lt ((Nat.le_of_lt_succ (mem_range.mp h)).trans (Nat.div_le_self _ _)) hd),hpr⟩
  dsimp at hs ⊢
  linarith only [hs,hlg]

/-- A coefficient bound obtained from the actual denominator, with
no upper estimate for the full Euler product. -/
theorem strike (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hu : u.Prime) (n : ℕ) {c : ℝ} (hx : 0.15 ≤ x) (hcap : 1.0515^n * x ≤ 1)
    (hc : 1 ≤ 1.097^n * 0.999 * (1-c))
    (hbig : 0.1345 * log N ≤ log u) (hs : (1-x)*Y N r ≤ log u) :
    c ≤ 1 - |Selberg.weight N r (D₀ N r 1) {u}| := by
  have hd := L17.pos hn hr le_rfl (Article169.A81N10.logs hn hr).1
  have hup : 0 < (u:ℝ) := Nat.cast_pos.mpr hu.pos
  have hu' : 2000 < (u:ℝ) := by
    linarith only [log_le_self hup.le,hbig,K15.huge hn]
  have ha : 0.999 ≤ 1 - Y15.a N u := by
    rw [le_sub_comm,Y15.a,div_le_iff₀ hup]
    split <;> linarith only [hu']
  let W := |Selberg.weight N r (D₀ N r 1) {u}|
  let G := Selberg.G N r (D₀ N r 1)
  have hg : 0 < G := Selberg.G_pos he hd r
  have hb : W * G * 0.999 ≤ volume N r x :=
    (mul_le_mul_of_nonneg_left ha (mul_nonneg (abs_nonneg _) hg.le)).trans
      ((Article169.A81N10.numerator (r:=r) he hd hu).trans (subvolume hn he hr hu hs))
  have h : 1.097^n * (W * G * 0.999) ≤ G :=
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans (iterate hn he hr n hx hcap)
  change c ≤ 1-W
  rw [le_sub_comm]
  apply le_of_mul_le_mul_right _ (show 0 < 1.097^n * 0.999 * G by positivity)
  linarith only [h,mul_le_mul_of_nonneg_right hc hg.le]

theorem strike_low (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hu : u.Prime) (h : 0.1345 ≤ V04.size N u) :
    0.67 ≤ 1 - |Selberg.weight N r (D₀ N r 1) {u}| := by
  have hl := log_pos (Article169.BG06.large hn)
  have h' := (le_div_iff₀ hl).mp h
  refine strike hn he hr hu 12 (x:=0.545) (by norm_num) (by norm_num)
    (by norm_num) h' ?_
  linarith only [h',(scale hn hr).2.2,hl]

theorem strike_high (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hu : u.Prime) (h : 0.18375 ≤ V04.size N u) :
    0.76 ≤ 1 - |Selberg.weight N r (D₀ N r 1) {u}| := by
  have hl := log_pos (Article169.BG06.large hn)
  have h' := (le_div_iff₀ hl).mp h
  refine strike hn he hr hu 18 (x:=0.4) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [hl,h']) ?_
  linarith only [h',(scale hn hr).2.2,hl]

open Tables
open A80N10 (deficit expense tariff)
open A81N10 (residual excess openRows bandRows)
open private Article169.A79N10.ticket from A79N10
open private Article169.A80N10.singleton Article169.A80N10.balance_raw from A80N10
open private Article169.A81N10.last_strike from A81N10

/-- With a single low label, payment has a strict margin even in
the first four bands. In particular label nine does not need a ticket. -/
theorem single_surplus (hn : threshold ≤ N) (he : Even N) (hp : p ∈ pending N)
    (hr : r ∈ main N) (hd : r ∣ N-p) {i : ℕ} (hi : V20.low N (N-p) = [i]) :
    deficit N p + 0.2688793 ≤ allowance N p := by
  have hr' := Article169.A76N09.sub hr
  have hshape := (A80N10.shape hn hp).2.2
  by_cases h15 : 15 ∈ V20.low N (N-p)
  · have hc := A80N10.last_cap hn hp h15
    rw [hi,List.mem_singleton] at h15
    have ha : 18 * (0.905:ℝ)^2 ≤ allowance N p := by
      refine Article169.A81N10.single_test hn he hp hr hd hi (by norm_num) (by norm_num) ?_
      intro u hu hu'
      linarith only [Article169.A81N10.last_strike hn he hr' (Nat.prime_of_mem_primeFactors hu)
        (hu'.trans h15.symm)]
    linarith only [hc,ha]
  obtain ⟨j,hl,_,hj,hc⟩ := hshape.resolve_left fun h => h15 h.1
  have hji : j = i := List.singleton_inj.mp (hj.symm.trans hi)
  subst j
  have hnd := A78N10.debit_nonneg N p
  unfold deficit
  by_cases h7 : 7 ≤ i
  · have ha : 18 * (0.76:ℝ)^2 ≤ allowance N p := by
      refine Article169.A81N10.single_test hn he hp hr hd hi (by norm_num) (by norm_num) ?_
      intro u hu hu'
      apply strike_high hn he hr' (Nat.prime_of_mem_primeFactors hu)
      have h := Top.edge_le (by decide : 6 < 24) (show 6 < level N u by omega)
      norm_num [edges,List.getD] at h
      unfold V04.size; linarith only [h]
    linarith only [ha,hc,hnd]
  have ha : 18 * (0.67:ℝ)^2 ≤ allowance N p := by
    refine Article169.A81N10.single_test hn he hp hr hd hi (by norm_num) (by norm_num) ?_
    intro u hu hu'
    apply strike_low hn he hr' (Nat.prime_of_mem_primeFactors hu)
    have h := Top.edge_le (by decide : 2 < 24) (show 2 < level N u by omega)
    norm_num [edges,List.getD] at h
    unfold V04.size; linarith only [h]
  have hb := Article169.A80N10.singleton (mem_filter.mp hp).1 hi
  have hu : i ≤ 6 := by omega
  interval_cases i <;>
    norm_num [Article169.A79N10.ticket,tariff,V20.debits,List.getD] at hb <;>
    linarith only [hb,ha,hnd]

open private Article169.A81N10.two_strikes Article169.A81N10.small_mem
  Article169.A81N10.double_cap Article169.A81N10.p227 from A81N10
open private Article169.A80N10.clean_row from A80N10

theorem last_weight (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hu : u.Prime) (hi : level N u = 15) :
    |Selberg.weight N r (D₀ N r 1) {u}| ≤ 0.04 := by
  have hl := log_pos (Article169.BG06.large hn)
  have hs := Top.edge_le (by decide : 14 < 24) (show 14 < level N u by omega)
  norm_num [edges,List.getD] at hs
  have h := (le_div_iff₀ hl).mp hs
  have hw := strike hn he hr hu 36 (x:=0.15) (c:=0.96) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [h,hl]) (by linarith only [h,hl,(scale hn hr).2.2])
  linarith only [hw]

/- Adapt the two-strike decomposition of A81N10, retaining a cash
margin from the new level-fifteen estimate on either branch. -/
theorem double_surplus (hn : threshold ≤ N) (he : Even N) (hp : p ∈ pending N)
    (hr : r ∈ main N) (hd : r ∣ N-p)
    (h2 : (V20.low N (N-p)).length = 2) :
    deficit N p + 2 ≤ allowance N p := by
  have h15 : 15 ∈ V20.low N (N-p) := by
    rcases (A80N10.shape hn hp).2.2 with h|⟨i,_,_,hi,_⟩
    · exact h.1
    simp [hi] at h2
  have hcap := A80N10.last_cap hn hp h15
  have hnet := (A80N10.two_labels (mem_filter.mp hp).1 h2
    (by have h := (mem_filter.mp hp).2; unfold deficit at h
        linarith only [h,A78N10.debit_nonneg N p])).2.2
  have hr' : r ∈ U15.rows N := (mem_filter.mp hr).1
  obtain ⟨hp',hh,hl,_⟩ := Article169.A81N10.facts hn hr' (mem_filter.mpr ⟨hp,hd⟩)
  obtain ⟨hL,hlo,hhi,hD⟩ := Article169.A81N10.logs hn hr'
  have hpos := zero_lt_one.trans_le hL
  have hrlo : 0.41175 < V04.size N r := (lt_div_iff₀ hpos).mpr hlo
  have hrhi : V04.size N r < 0.5 := (div_lt_iff₀ hpos).mpr hhi
  have hc : (BG19.lowFactors N p).card = 2 := by
    rw [BG19.lowFactors,← F04.smallCount_eq]; exact h2
  have hm := (List.mem_filter.mp h15).1
  rw [marks,List.mem_insertionSort] at hm
  obtain ⟨u,hu',hlev⟩ := List.mem_map.mp hm
  have hu : u ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hu')
  have huL : u ∈ BG19.lowFactors N p := mem_filter.mpr ⟨hu,by omega⟩
  obtain ⟨v,hv'⟩ := card_eq_one.mp (show ((BG19.lowFactors N p).erase u).card = 1 by
    rw [card_erase_of_mem huL,hc])
  obtain ⟨hvu,hvL⟩ := mem_erase.mp (show v ∈ (BG19.lowFactors N p).erase u by simp [hv'])
  have huv : BG19.lowFactors N p = {u,v} := by rw [← insert_erase huL,hv']
  obtain ⟨hv,hiv⟩ := mem_filter.mp hvL
  have hru : V04.size N u < 0.2945 := lt_of_not_ge (fun h ↦
    (show level N u < 16 by omega).not_ge (F04.level16_iff.mpr h))
  have hrv : V04.size N v < 0.2945 := lt_of_not_ge (fun h ↦ hiv.not_ge (F04.level16_iff.mpr h))
  have hur : u ≠ r := fun h ↦ by rw [h] at hru; linarith only [hrlo,hru]
  have hvr : v ≠ r := fun h ↦ by rw [h] at hrv; linarith only [hrlo,hrv]
  have hf := Article169.A80N10.clean_row hn (mem_filter.mp hp).1
  obtain ⟨hcard,hsize⟩ := BG19.clean_sizes hf
  rw [A80N10.third hn hp] at hcard
  have hrm := Nat.mem_primeFactors.mpr ⟨U15.row_prime hr',hd,Nat.sub_ne_zero_of_lt hl⟩
  have hset : (N-p).primeFactors = {u,v,r} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hrm)))
    simp [hcard,hvu.symm,hur,hvr]
  rw [hset,sum_insert (by simp [hvu.symm,hur]),sum_insert (by simp [hvr]),sum_singleton] at hsize
  have hs := Band59.cut hn hf
  have hbig : D₀ N r 1 < u*v := by
    have ht : 0.49 < V04.size N u + V04.size N v := by linarith only [hsize,hs,hrhi]
    rw [V04.size,V04.size,← add_div,lt_div_iff₀ hpos] at ht
    have hdu : 0 < (u:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hu).pos
    have hdv : 0 < (v:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hv).pos
    have hd0 : 0 < (D₀ N r 1:ℝ) := by exact_mod_cast L17.pos hn hr' le_rfl hL
    have h : (D₀ N r 1:ℝ) < u*(v:ℝ) := by
      rw [← log_lt_log_iff hd0 (mul_pos hdu hdv),log_mul hdu.ne' hdv.ne']
      linarith only [ht,hD,hL,hlo]
    exact_mod_cast h
  have honly (x : ℕ) (hx : x.Prime) (hx' : x ∣ C N r p) (hxD : x ≤ D₀ N r 1) :
      x = u ∨ x = v := by
    have hm : x ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hx,hh.symm ▸ dvd_mul_of_dvd_right hx' r,Nat.sub_ne_zero_of_lt hl⟩
    have hlt : level N x < 16 := by
      by_contra! hx16
      have h := (le_div_iff₀ hpos).mp (F04.level16_iff.mp hx16)
      linarith only [h,hL,hlo,hD,log_le_log (by exact_mod_cast hx.pos) (Nat.cast_le.mpr hxD)]
    have h : x ∈ BG19.lowFactors N p := mem_filter.mpr ⟨hm,hlt⟩
    simpa only [huv,mem_insert,mem_singleton] using h
  refine le_trans ?_ (single_le_sum (f:=fun x ↦ 18 * V N x (C N x p))
    (fun x _ ↦ mul_nonneg (by norm_num) (Article169.A81N10.vnn _ _ _)) (mem_filter.mpr ⟨hr,hd⟩))
  have heq : N-r*C N r p = p := by omega
  have hpr : (N-r*C N r p).Prime := heq.symm ▸ hp'
  unfold A81N10.value
  split
  · linarith only [hcap]
  rename_i hnot
  have hlt : r < N-r*C N r p := lt_of_not_ge fun h ↦ hnot ⟨hpr.pos,h⟩
  have hu1 := last_weight hn he hr' (Nat.prime_of_mem_primeFactors hu) hlev
  by_cases hv15 : level N v = 15
  · have hv1 := last_weight hn he hr' (Nat.prime_of_mem_primeFactors hv) hv15
    have hw := Article169.A81N10.two_strikes hn he hr' hpr hlt honly hvu.symm hbig
      (by norm_num : (0:ℝ) ≤ 0.92) (by linarith only [hu1,hv1])
    unfold deficit
    linarith only [hw,hnet,A78N10.debit_nonneg N p]
  have hd' : V20.low N (N-p) ≠ [15,15] := fun h ↦ by
    have hx := Article169.A81N10.small_mem hvL
    simp [h,hv15] at hx
  have hv1 := A81N10.tilted_strike hn he hr' (Nat.prime_of_mem_primeFactors hv) Article169.A81N10.p227
    (by linarith only [hs,hrhi,hru,hsize])
  have hw := Article169.A81N10.two_strikes hn he hr' hpr hlt honly hvu.symm hbig
    (by norm_num : (0:ℝ) ≤ 0.66) (by linarith only [hu1,hv1])
  linarith only [hw,Article169.A81N10.double_cap hp h2 h15 hd']
theorem surplus (hn : threshold ≤ N) (he : Even N) (hp : p ∈ pending N)
    (hr : r ∈ main N) (hd : r ∣ N-p) :
    deficit N p + 0.2688793 ≤ allowance N p := by
  rcases (A80N10.shape hn hp).2.2 with ⟨_,⟨hi,_⟩|⟨h2,_⟩⟩|⟨i,_,_,hi,_⟩
  · exact single_surplus hn he hp hr hd hi
  · linarith only [double_surplus hn he hp hr hd h2]
  exact single_surplus hn he hp hr hd hi

theorem paid (hn : threshold ≤ N) (he : Even N) (hp : p ∈ pending N)
    (hr : r ∈ main N) (hd : r ∣ N-p) :
    deficit N p ≤ allowance N p := by
  linarith only [surplus hn he hp hr hd]

theorem no_band (hn : threshold ≤ N) (he : Even N) : bandRows N = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨hop,r,hr,hl,hu⟩ := mem_filter.mp hp
  obtain ⟨hp,_,h⟩ := mem_filter.mp hop
  exact h.not_ge (paid hn he hp (A81N10.sector hn (Nat.prime_of_mem_primeFactors hr) hl hu)
    (Nat.dvd_of_mem_primeFactors hr))

def untouched (N : ℕ) := (pending N).filter fun p => ∀ r ∈ main N, ¬ r ∣ N-p
def remain (N : ℕ) := ∑ p ∈ untouched N, deficit N p

/-- Uniform over all switched pending rows. Each p is counted once
even if more than one r attains the switch. -/
theorem excess_lower (hn : threshold ≤ N) (he : Even N) :
    0.2688793 * ((pending N \ untouched N).card:ℝ) ≤ excess N := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show pending N \ untouched N ⊆ pending N from sdiff_subset)
    (f:=fun p => max 0 (allowance N p - deficit N p)) (fun _ _ _ => le_max_left _ _))
  refine sum_le_sum fun p h => le_trans ?_ (le_max_right _ _)
  obtain ⟨hp,h⟩ := mem_sdiff.mp h
  have hx : ¬ ∀ r ∈ main N, ¬r ∣ N-p := fun hf => h (mem_filter.mpr ⟨hp,hf⟩)
  push Not at hx
  obtain ⟨r,hr,hd⟩ := hx
  linarith only [surplus hn he hp hr hd]

theorem settlement (hn : threshold ≤ N) (he : Even N) :
    expense N + excess N = (∑ p ∈ pending N, allowance N p) + remain N := by
  rw [expense,excess,remain,untouched,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  split
  · rename_i h
    have hz : allowance N p = 0 := by
      rw [allowance,show ((main N).filter fun r => r ∣ N-p) = ∅ by
        exact eq_empty_of_forall_notMem fun r hr =>
          h r (mem_filter.mp hr).1 (mem_filter.mp hr).2,sum_empty]
    rw [hz,max_eq_left (by linarith only [(mem_filter.mp hp).2])]
    ring
  rename_i h
  push Not at h
  obtain ⟨r,hr,hd⟩ := h
  rw [max_eq_right (sub_nonneg.mpr (paid hn he hp hr hd))]
  ring

theorem expense_paid (hn : threshold ≤ N) (he : Even N) :
    expense N + 18 * ((OffDiagonal.count N:ℝ) + survivors N) + excess N ≤
      book N + remain N := by
  linarith only [settlement hn he,joint hn he]

/- Recompute the simultaneous tariff without band nine. -/
open B76N17 (singleErr)
open Next75A17 (pairErr tripleErr)
open A80N10 (toll reimburse)
open A80N06.Early (gain)
open Sift
open private Article169.A80N10.toll_sum from A80N10
open private Article169.A79N10.ticket Article169.A79N10.local_single
  Article169.A79N10.localErr Article169.A79N10.scale Article169.A79N10.surv
  Article169.A79N10.positive_count from A79N10
open private Article169.A76N18.counts from A76N18

private def prices (i : ℕ) : ℕ :=
  if i < 3 then Article169.A79N10.ticket i else tariff i

private theorem tariff_total (hn : threshold ≤ N) :
    A79N10.singles N + (∑ p ∈ V20.survivors N, toll N p) =
      ∑ i ∈ range 16, (prices i:ℝ) / 10^7 * J12a.bandCount N i := by
  rw [Article169.A80N10.toll_sum hn]
  norm_num [A79N10.singles,sum_range_succ,prices,tariff,Article169.A79N10.ticket,
    V20.debits,List.getD]
  ring

private theorem pooled (hn : threshold ≤ N) (he : Even N) :
    A79N10.singles N + (∑ p ∈ V20.survivors N, toll N p) ≤
    2.13041260526686 * Article169.A79N10.scale N + 8.7169811 * singleErr N := by
  rw [tariff_total hn]
  have hc : (∑ i ∈ range 16, (prices i:ℚ) / 10^7 * BE15.budget i) ≤
      2.13041260526686 := by decide +kernel
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hc'
  have hl : ∀ i ∈ range 16, prices i ≤ 87169811 := by decide +kernel
  have ht : (∑ i ∈ range 16, Article169.A79N10.localErr N i) ≤ singleErr N := by
    unfold Article169.A79N10.localErr J12a.band singleErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have h0 : 0 ≤ Article169.A79N10.scale N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hc' h0)
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8.7169811)))
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hu : (prices i:ℝ) / 10^7 ≤ 8.7169811 := by
    have hr := (Nat.cast_le (α:=ℝ)).mpr (hl i hi)
    push_cast at hr
    linarith only [hr]
  have hb : 0 ≤ Article169.A79N10.localErr N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (Article169.A79N10.local_single hn he (mem_range.mp hi))
    (show 0 ≤ (prices i:ℝ) / 10^7 by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (by unfold Article169.A79N10.scale; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hu hb)

open A79N10 (shortCount)
open Charge55 (totalErr)
open private Article169.A81N10.pooled from A81N10

def front (N : ℕ) := max (2.298464410981512618120146187 * H N)
  (0.335901916808054812928829187 * H N + 8.7169811 * J12a.bandCount N 9)

/-- Either omit band nine globally or retain its full measured
incidence. Both alternatives are priced against the same remainder. -/
theorem marked (hn : threshold ≤ N) (he : Even N) :
    front N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N - 9.5094336 * tripleErr N -
      book N - remain N + excess N + 18 * survivors N +
      18 * shortCount N + gain N + 3.1698114 * singleErr N +
      reimburse N < 18 * (Article169.D b170 N:ℝ) := by
  have hb := Article169.A80N10.balance_raw hn
  have ht := A80N06.Early.count hn he
  have hc := Article169.B81N19.pooled hn he
  have hd := Article169.A81N10.pooled hn he
  unfold Article169.A79N10.scale at hc hd
  unfold A80N06.Early.bandSlack at ht
  unfold reimburse front
  rcases max_choice (2.298464410981512618120146187 * H N)
    (0.335901916808054812928829187 * H N + 8.7169811 * J12a.bandCount N 9) with h|h <;> rw [h]
  · linarith only [hb,ht,hc,R66A10.scale hn he,expense_paid hn he]
  linarith only [hb,ht,hd,R66A10.scale hn he,expense_paid hn he]

theorem count (hn : threshold ≤ N) (he : Even N) :
    front N - 55.065440500000730654405 * totalErr N - book N - remain N +
      excess N + 18 * survivors N + 18 * shortCount N + gain N +
      12.679245 * singleErr N + 9.5094336 * pairErr N +
      reimburse N < 18 * (Article169.D b170 N:ℝ) := by
  linarith only [marked hn he,A77N10.joint_error hn he,
    A77N10.partition N,A77N10.window_nonneg N,R70A12.marked_le N]

/-! An independent refund for the Select81 branch. Its switched
cofactors are removed from the bill exactly once, in the same row. -/
def returned (N r : ℕ) := separate N r 0 N - mixed N r 64 0 N
def recovery (N : ℕ) := ∑ r ∈ main N, returned N r

theorem recovery_nonneg (N : ℕ) : 0 ≤ recovery N :=
  sum_nonneg fun r _ => sub_nonneg.mpr ((stop N r 64 0 N).trans (min_le_right _ _))

private theorem restored (hn : threshold ≤ N) (hr : r ∈ rows N) :
    mixed N r 64 0 N + returned N r - switchedMass N r + discount * unitCost N r =
      A81N19.plan N r 192 0 N + (2:ℝ)^192 * (OH N r + 1) +
        discount * (proportion N 0 (r^2) * unitCost N r) := by
  rw [returned,separate,mass_full hn hr,refund_id hn hr]
  ring

private theorem units_upper (hn : threshold ≤ N) :
    (∑ r ∈ main N, unitCost N r) ≤ 0.65667980108567116219739783942031628 * H N := by
  rw [show (∑ r ∈ main N, unitCost N r) = H N * A76N09.cost N (main N) by
    rw [A76N09.cost,mul_sum]; rfl,mul_comm]
  exact mul_le_mul_of_nonneg_right (A80N19.one_interval hn) (P13.hpos (above hn)).le

def rejected (N : ℕ) := ∑ r ∈ main N, discarded N r 0 N

theorem limits (hn : threshold ≤ N) (he : Even N) :
    book N + 18 * rejected N ≤ 189.123782712673294712850577755 * H N ∧
    book N + 18 * recovery N ≤ 18 * (5.25343840868536929757918271536253026295 * H N +
      A81N19.net81 N) + ∑ p ∈ pending N, allowance N p := by
  have ht := units_upper hn
  have hh := P13.hpos (above hn)
  constructor
  · have h (r : ℕ) (hr : r ∈ main N) :
        mixed N r 64 0 N + discarded N r 0 N ≤
          (16+1/10^28) * unitCost N r + A78N09.loss N r :=
      (add_le_add ((stop N r 64 0 N).trans (min_le_left _ _)) le_rfl).trans
        (sieve_row hn he (Article169.A76N09.sub hr))
    have hs := sum_le_sum h
    rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hs
    unfold book rejected
    linarith only [hs,ht,hh,Article169.A78N09.loss_sum hn]
  have hs := sum_congr (s₂:=main N) rfl fun r hr => restored hn (Article169.A76N09.sub hr)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hs
  have hcard : ((main N).card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card Article169.A76N09.sub)).trans (Quadratic.rows_card hn)
  have ho := omitted_small hn
  unfold A78N09.omitted at ho
  rw [book,recovery,A81N19.net81,sum_sub_distrib,← mul_sum,Article169.A81N10.pool_eq]
  unfold discount A79N19.factor79 A81N19.price81 at hs
  unfold A79N19.factor79
  linarith only [hs,Article169.A79N19.overhead_sum hn,hcard,hh,ht,ho]

def combined (N : ℕ) :=
  max (survivors N - A81N19.net81 N + recovery N) (A81N19.corrected N)

theorem keeps (N : ℕ) : A81N19.gain81 N ≤ combined N :=
  max_le_max (le_add_of_nonneg_right (recovery_nonneg N)) le_rfl

theorem off_diagonal (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + combined N ≤
      5.25343840868536929757918271536253026295 * H N := by
  rw [combined,add_max]
  exact max_le (by linarith only [joint hn he,(limits hn he).2]) (A81N19.recovered_finite hn he)

open private Article169.A81N10.settle9 from A81N10

theorem residual_eq (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ pending N, residual N p) = remain N := by
  have ht : expense N + excess N = (∑ p ∈ pending N, allowance N p) +
      ∑ p ∈ pending N, residual N p := by
    rw [expense,excess,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold A81N10.residual
    rcases le_total (allowance N p) (deficit N p) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]; ring
    rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]; ring
  linarith only [ht,settlement hn he]

/-- Compare the full variable part of A81N10.count. The new remainder
includes untouched ninth-band rows, so one must also restore the ninth
band in the old convention when comparing the two estimates. -/
theorem improves (hn : threshold ≤ N) (he : Even N) :
    0.335901916808054812928829187 * H N - jointCost N -
      (∑ p ∈ openRows N \ bandRows N, residual N p) -
      (∑ p ∈ bandRows N, A81N10.rate N p) + (∑ p ∈ bandRows N, B76N10.debit N p) +
      A81N10.other9 N + 18 * A78N09.credit N + (1069/10^35) * H N ≤
    front N - book N - remain N + 18 * survivors N := by
  rw [no_band hn he,sdiff_empty,sum_empty,sum_empty]
  have hs := Article169.A81N10.settle9 hn
  rw [residual_eq hn he,A81N10.reduced] at hs
  have hf : 0.335901916808054812928829187 * H N + 8.7169811 * J12a.bandCount N 9 ≤
      front N := le_max_right _ _
  linarith only [hs,hf,strict_drop hn he,A81N19.retained hn]

/-! Put the recovered amount into both alternatives of Select81. -/
open Finset Real Charge55 Window78

open A79N16 (orient lower_error)
open A80N16 (pairBill)

open private Article169.A80N14.settle from A80N14
open private Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tailFee from A77N04
open private Article169.A80N16.floor from A80N16
open private Article169.A81N16.pair_price from A81N16

def refunds (N : ℕ) := Window78.credit N + Window79.extra N + A80N13.uplift N +
  Window79.pairGain N + combined N + A81N20.recovered N

private theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.2000343956814999983 * H N + 6.19036441554430722 * (H N / log N) -
      4.00000000000005 * totalErr N - Window78.cost N + refunds N + A80N14.bonus N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold refunds Window78.cost Window78.credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [A81N20.balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,off_diagonal hn he,hp,hh]

private theorem tilted (hn : threshold ≤ N) (he : Even N) :
    0.1995594111148799983 * H N + 6.19036441554430722 * (H N / Real.log N) -
      A81N16.pairErr N - Window78.cost N + refunds N + A81N16.kept N < (D b170 N:ℝ) := by
  have h := A81N16.before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  have hr := le_max_right ((0.500000000000005 - (41/1698)*1.00000000000001) * A79N16.fee N 2 - 0.00054417634920 * H N)
    (0.606 * A79N16.fee N 2 - 1.13372 * totalErr N - 0.00047613494462 * H N)
  unfold refunds A81N16.pairErr pairBill Window78.cost Window78.credit shortCredit A78N16.saved A81N16.kept
  unfold Window79.pairGain
  rcases max_choice (0.277 * orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + orient N + A79N08.returned N + A79N08.choice N -
      1.812721 * totalErr N) with hh'|hh' <;> rw [hh']
  · linarith only [A81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,Article169.A81N16.pair_price hn he,A81N16.fixed hn he,hl,hp,hh,
      A79N08.choice_nonneg N,off_diagonal hn he]
  · linarith only [A81N20.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      lower_error hn he,Article169.A81N16.pair_price hn he,A81N16.moving hn he,hr,hp,hh,
      Band55.total_nonneg N,off_diagonal hn he]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.2000343956814999983 * H N + 6.19036441554430722 * (H N / log N) -
      Select81.charge N - Window78.cost N + refunds N < (D b170 N:ℝ) := by
  unfold Select81.charge
  rcases min_choice (4.00000000000005 * totalErr N - A80N14.bonus N)
    (A81N16.pairErr N + 0.00047498456662 * H N - A81N16.kept N) with e|e <;> rw [e]
  · linarith only [excluded hn he]
  linarith only [tilted hn he]

theorem refunds_le (N : ℕ) : Select81.refunds N ≤ refunds N :=
  add_le_add (add_le_add le_rfl (keeps N)) le_rfl

#print axioms switched_shape
#print axioms mass_full
#print axioms local_joint
#print axioms sieve_row
#print axioms split_at
#print axioms stop
#print axioms mass_split
#print axioms mixed_bound
#print axioms joint
#print axioms interior
#print axioms refund_total
#print axioms discarded_nonneg
#print axioms row_drop
#print axioms strict_drop
#print axioms strike
#print axioms strike_low
#print axioms strike_high
#print axioms single_surplus
#print axioms last_weight
#print axioms double_surplus
#print axioms surplus
#print axioms paid
#print axioms no_band
#print axioms excess_lower
#print axioms settlement
#print axioms expense_paid
#print axioms marked
#print axioms count
#print axioms recovery_nonneg
#print axioms limits
#print axioms keeps
#print axioms off_diagonal
#print axioms residual_eq
#print axioms improves
#print axioms effective
#print axioms refunds_le
end Article169.B81N19
