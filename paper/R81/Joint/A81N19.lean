import Close80

/-! Reprice all three methods on the very same cells. The two linear
estimates retain their signed discrepancies. In the quadratic estimate
a prime cannot occur in a supported divisor if it exceeds the level.
Keep the additional composite survivors even when the method changes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.A81N19
open Finset Real Filter Sift U15 A76N09 A77N09 A78N19 A79N19 A80N19
open A78N09 (unitCost)
open Next75A09 (block)
open private Article169.Next75A09.width from Next75A09
open private Article169.L17.level_sq from Route52.L17
open private Article169.BG06.large from Route57.G06
open private Article169.BE13.logs Article169.BE13.large from Route56.E13
open private Article169.A76N09.upper Article169.A76N09.sub Article169.A76N09.active_sub from A76N09
open private Article169.A77N09.compare Article169.A77N09.mean Article169.A77N09.upper
  Article169.A77N09.prefix_eq Article169.A77N09.length_bound Article169.A77N09.proportions
  Article169.A77N09.portion_nn from A77N09
open private Article169.R64A08.y Article169.R64A08.logbounds Article169.R64A08.logpos
  Article169.R64A08.cost_eq from R64A08
open private Article169.BQ06.u Article169.BQ06.range_u from Route60.Q06
open private Article169.A78N09.front Article169.A78N09.front_mem
  Article169.A78N09.relative_factor Article169.A78N09.unit_nn Article169.A78N09.full from A78N09
open private Article169.A79N19.y Article169.A79N19.logbounds Article169.A79N19.logpos
  Article169.A79N19.mean Article169.A79N19.major Article169.A79N19.upper
  Article169.A79N19.compare Article169.A79N19.ends Article169.A79N19.overhead
  Article169.A79N19.overhead_sum Article169.A79N19.overhead_nn from A79N19
open private Article169.A78N19.cover Article169.A78N19.split_comp Article169.A78N19.cutoff_le
  Article169.A78N19.removed_nn Article169.A78N19.both_eq from A78N19
attribute [local irreducible] Article169.A78N09.front
open Y15
open J18a (boost)
open Quadratic
variable {N r q k m D a b : ℕ}
local notation "U" => Article169.BQ06.u
local notation "Y" => Article169.A79N19.y
local notation "Y₀" => Article169.R64A08.y
local notation "OH" => Article169.A79N19.overhead
local notation "κ" => A79N19.factor79

def price81 : ℝ := 8 + 34/10^36
def discount : ℝ := κ - price81

/-- Only the union of the actual linear primes and the allowed
singleton support of the Selberg plan has to be excluded. -/
def extra (N k m r : ℕ) := (Ioc (k/r) (m/r)).filter fun q ↦
  q.Prime ∧ r ≤ q ∧ 1 < N-r*q ∧ ¬(N-r*q).Prime ∧
  (∀ p ∈ BG06.sieving N, ¬p ∣ N-r*q) ∧
  ∀ p ∈ primes r, p ≤ L17.D N r 1 → ¬p ∣ N-r*q

def amount (N r k m : ℕ) : ℝ := ((block N k m r).card:ℝ) + (extra N k m r).card
def survivors (N : ℕ) := ∑ r ∈ main N, ((extra N 0 N r).card:ℝ)

theorem contains (hn : threshold ≤ N) (hr : r ∈ rows N) (k m : ℕ) :
    more N k m r ⊆ extra N k m r := by
  intro q hq
  obtain ⟨hi,hp,hl,hs,hc,hd⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hi,hp,hl,(row_prime hr).one_lt.trans hs,hc,?_,fun p h _ => hd p h⟩
  intro d h
  have h1 := (div_lt_iff₀ (show 0 < log N by linarith only [K15.huge hn])).mp
    (mem_filter.mp h).2.1
  have h2 : log d < log r := by
    linarith only [h1,(Article169.BE13.logs hr).1,K15.huge hn]
  have pd := Sift.is_prime N 0.1249 d h
  have h3 : d < r := by
    exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr pd.pos) (Nat.cast_pos.mpr (row_prime hr).pos)).mp h2
  exact hd d (mem_filter.mpr ⟨mem_range.mpr h3,pd⟩)

theorem retained (hn : threshold ≤ N) : A78N09.credit N ≤ survivors N :=
  sum_le_sum fun _ hr => Nat.cast_le.mpr (card_le_card (contains hn (Article169.A76N09.sub hr) _ _))

private theorem included (hr : r ∈ rows N) (a b : ℕ) :
    block N a b r ∪ extra N a b r ⊆ A77N09.row N r ∧
    block N a b r ∪ extra N a b r ⊆ Ioc (a/r) (b/r) ∧
    Disjoint (block N a b r) (extra N a b r) := by
  have pr := row_prime hr
  refine ⟨?_,?_,disjoint_left.mpr fun q h h' ↦
    (mem_filter.mp h').2.2.2.2.1 (mem_filter.mp (mem_filter.mp h).1).2.2.2.1⟩
  · intro q hq
    rcases mem_union.mp hq with h|h
    · exact A77N09.included hr (mem_filter.mp h).1
    obtain ⟨_,pq,_,hp,_,hd,_⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pq.pos,?_⟩,pq,Or.inr ⟨hp,hd⟩⟩
    rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]
    omega
  · intro q hq
    rcases mem_union.mp hq with h|h
    · rw [mem_Ioc,Nat.div_lt_iff_lt_mul pr.pos,Nat.le_div_iff_mul_le pr.pos,mul_comm q r]
      exact (mem_filter.mp h).2
    · exact (mem_filter.mp h).1

/-- The extra survivors also give value one in the quadratic test.
Adapted from A77N09.block_plus with its support test restricted to p ≤ D. -/
private theorem block_plus (he : Even N) (hd : 1 ≤ D) (heq : D = L17.D N r 1) (hr : r ∈ U15.rows N)
    (k m : ℕ) :
    ((block N k m r).card:ℝ) + (extra N k m r).card ≤
      ((m/r - k/r : ℕ):ℝ) / Selberg.G N r D + Selberg.norm N D r ^ 2 + 1 := by
  have pr := U15.row_prime hr
  let S := (block N k m r).filter fun q ↦ r < N-r*q
  let T := extra N k m r
  have hs : S ∪ T ⊆ Ioc (k/r) (m/r) := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · obtain ⟨_,hl,hu⟩ := mem_filter.mp (mem_filter.mp h).1
      rw [mem_Ioc,Nat.div_lt_iff_lt_mul pr.pos,Nat.le_div_iff_mul_le pr.pos,mul_comm q r]
      exact ⟨hl,hu⟩
    · exact (mem_filter.mp h).1
  have facts' (q : ℕ) (hq : q ∈ S ∪ T) :
      q.Prime ∧ r ≤ q ∧ r*q < N ∧ ∀ d ∈ primes r, d ≤ D → ¬d ∣ N-r*q := by
    rcases mem_union.mp hq with h|h
    · obtain ⟨hm,hp⟩ := mem_filter.mp h
      obtain ⟨hpr,hq',hu,ht,_⟩ := mem_filter.mp (mem_filter.mp hm).1
      refine ⟨(mem_filter.mp hpr).2,hq'.le,hu,?_⟩
      intro d hd _ hdv
      exact ((mem_range.mp (mem_filter.mp hd).1).trans hp).ne
        ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hd).2 ht).mp hdv)
    · obtain ⟨_,hq',hl,hu,_,_,hd⟩ := mem_filter.mp h
      exact ⟨hq',hl,by omega,by rw [heq]; exact hd⟩
  have hdis : Disjoint S T := by
    refine disjoint_left.mpr fun q h h' ↦ ?_
    exact (mem_filter.mp h').2.2.2.2.1
      (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2.2.2.1
  have hex : (block N k m r).card ≤ S.card + 1 := by
    have sub : block N k m r ⊆ S ∪ {(N-1)/r} := by
      intro q hq
      by_cases h : r < N-r*q
      · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
      have hx := (mem_filter.mp (mem_filter.mp hq).1).2.2.1
      apply mem_union_right
      rw [mem_singleton]
      apply le_antisymm
      · rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]
        omega
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul pr.pos,mul_comm,Nat.mul_succ]
        omega
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_singleton]))
  have ht := G18.test_Ioc_error r he hd r (k/r) (m/r) (by
    intro a ha h
    exact (mem_range.mp (mem_filter.mp ha).1).ne
      ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp ha).2 pr).mp h))
  have hc := Nat.cast_le (α := ℝ) |>.mpr hex
  rw [Nat.cast_add,Nat.cast_one] at hc
  have hv : ((S ∪ T).card:ℝ) ≤ ((m/r-k/r:ℕ):ℝ) / Selberg.G N r D +
      Selberg.norm N D r ^ 2 := by
    refine le_trans ?_ (sub_le_iff_le_add'.mp (le_of_abs_le ht))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ sq_nonneg _))
    rw [show ((S ∪ T).card:ℝ) = ∑ _ ∈ S ∪ T, (1:ℝ) by simp]
    refine sum_le_sum fun q hq ↦ ?_
    obtain ⟨pq,hl,hu,hf⟩ := facts' q hq
    let v := Selberg.plan he hd r
    change 1 ≤ test N r q v.family v.weight ^ 2
    rw [test,sum_eq_single_of_mem ∅ v.empty]
    · simp [hit,v.unit]
    intro t ht' hne
    obtain ⟨p,hp'⟩ := nonempty_iff_ne_empty.mpr hne
    have hp := v.allowed t ht' hp'
    apply ite_eq_right
    intro h
    rcases h p hp' with hd'|hd'
    · exact ((mem_range.mp (mem_filter.mp hp).1).trans_le hl).ne
        ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hp).2 pq).mp hd')
    · have hm : t ∈ Y15.family r D := ht'
      have hsing := Y15.downward r D t hm {p} (singleton_subset_iff.mpr hp')
      have hpd : p ≤ D := by simpa only [Sift.modulus,prod_singleton] using (Y15.mem_family.mp hsing).2
      exact hf p hp hpd ((Nat.modEq_iff_dvd' hu.le).mp hd')
  rw [card_union_of_disjoint hdis,Nat.cast_add] at hv
  change _ + (T.card:ℝ) ≤ _
  linarith only [hc,hv]
private theorem scale_extra (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hk : k ≤ m) :
    ((block N k m r).card:ℝ) + (extra N k m r).card ≤
      (((m-k:ℕ):ℝ) / N) * (((N:ℝ)/r) / Selberg.G N r (L17.D N r 1)) +
        L17.budget N 1 * (1/(r:ℝ)) + 2 := by
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hd := L17.pos hn hr le_rfl hl
  have hg : 1 ≤ Selberg.G N r (L17.D N r 1) := by
    have h := single_le_sum (f := Y05.g (Y15.a N))
      (fun s hs ↦ (Y05.g_pos (Y15.a_bounds he r _ s hs)).le) (Y15.empty_mem r hd)
    simpa only [Selberg.G,Y05.g,prod_empty] using h
  have hg0 := zero_lt_one.trans_le hg
  have heps : Selberg.norm N (L17.D N r 1) r ^ 2 ≤ L17.budget N 1 * (1/(r:ℝ)) := by
    refine le_trans ?_ (Article169.L17.level_sq hn hr le_rfl)
    refine pow_le_pow_left₀ (by unfold Selberg.norm; exact sum_nonneg fun _ _ ↦ by positivity)
      ((T18.norm_bound hn he hr).trans ?_) 2
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
      (zero_le_one.trans hl)
  have hw := div_le_div_of_nonneg_right (Article169.Next75A09.width hk (U15.row_prime hr).pos) hg0.le
  rw [add_div] at hw
  have eq : (((m-k:ℕ):ℝ) / N) * (((N:ℝ)/r) / Selberg.G N r (L17.D N r 1)) =
      ((m-k:ℕ):ℝ) / r / Selberg.G N r (L17.D N r 1) := by
    rw [← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ hn0.ne']
  rw [eq]
  linarith only [hw,heps,one_div_le_one_div_of_le zero_lt_one hg,block_plus he hd rfl hr k m]

/- Keep the full Euler constant of A78N09.relative_factor before rounding. -/
private theorem mass_tight (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    (log N - log r)^2 ≤ (16+1/10^28) * CN N * Selberg.G N r (L17.D N r 1) := by
  have ht := K15.huge hn
  have hl := zero_lt_one.trans_le (Article169.BE13.large hn)
  have hN : N ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) (above hn)).ne'
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hd := L17.pos hn hr le_rfl (Article169.BE13.large hn)
  have hd' : 0 < (L17.D N r 1:ℝ) := by exact_mod_cast hd
  have hscale := (L17.log_scale hn hr le_rfl (Article169.BE13.large hn)).1
  field_simp at hscale
  let b := 0.4999999999999999999999999999999999999999 * (log N - log r) / log N
  let d := Cut.z N b
  have hb : 0.01 ≤ b := (le_div_iff₀ hl).mpr (by linarith only [(Article169.BE13.logs hr).2,hl])
  have hlog := R51.log_z hn hb
  rw [show b * log N = 0.4999999999999999999999999999999999999999 * (log N - log r) from div_mul_cancel₀ _ hl.ne'] at hlog
  have hd0 : 0 < (d:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (R51.three_le_z hn hb)
  have hdr : d < r := by
    exact_mod_cast (log_lt_log_iff hd0 hp).mp
      (by linarith only [hlog.2,ht,(Article169.BE13.logs hr).1])

  have hpr : ∀ p ∈ Article169.A78N09.front, p.Prime ∧ 2 < p :=
    fun p hp => ((Article169.A78N09.front_mem p).mp hp).2
  have hs : 1000000000000000000000000000000 < r := by
    have h : log (1000000000000000000000000000000:ℝ) < log r := by
      linarith only [ht, (Article169.BE13.logs hr).1, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000000000000000000000000000000)]
    exact_mod_cast (log_lt_log_iff (by norm_num) hp).mp h
  have hsub : Article169.A78N09.front ⊆ primes r := fun p h =>
    mem_filter.mpr ⟨mem_range.mpr (((Article169.A78N09.front_mem p).mp h).1.trans_lt hs), (hpr p h).1⟩
  have hcut : Sift.modulus Article169.A78N09.front * d ≤ L17.D N r 1 := by
    have hm0 : (0:ℝ) < Sift.modulus Article169.A78N09.front := by
      exact_mod_cast (show 0 < Sift.modulus Article169.A78N09.front from
        prod_pos (fun p h => (hpr p h).1.pos))
    have hm1 : log (Sift.modulus Article169.A78N09.front) ≤ 1000000000000000000000000000001 * (1000000000000000000000000000000:ℝ) := by
      have hcard : Article169.A78N09.front.card ≤ 1000000000000000000000000000001 := by
        have hsub' : Article169.A78N09.front ⊆ range 1000000000000000000000000000001 := fun p h =>
          mem_range.mpr (Nat.lt_succ_of_le ((Article169.A78N09.front_mem p).mp h).1)
        simpa using card_le_card hsub'
      rw [Sift.modulus, Nat.cast_prod, log_prod (fun (p : ℕ) (h : p ∈ Article169.A78N09.front) =>
        (show (0:ℝ) < p by exact_mod_cast (hpr p h).1.pos).ne')]
      refine le_trans (sum_le_sum (g := fun _ => (1000000000000000000000000000000:ℝ)) fun p h => ?_) ?_
      · exact (log_le_sub_one_of_pos (by exact_mod_cast (hpr p h).1.pos)).trans
          ((sub_le_self _ zero_le_one).trans (by exact_mod_cast ((Article169.A78N09.front_mem p).mp h).1))
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, ← log_le_log_iff (mul_pos hm0 hd0) hd', log_mul hm0.ne' hd0.ne']
    linarith only [hm1,hlog.2,ht,hscale,(Article169.BE13.logs hr).2]

  have hg := Selberg.G_pos he hd r

  have hboost : 0 < boost N Article169.A78N09.front := by
    unfold boost
    refine prod_pos fun p h => add_pos_of_pos_of_nonneg one_pos ?_
    exact div_nonneg (a_mem_Ioo he (hpr p h).1).1.le
      (sub_nonneg.mpr (a_mem_Ioo he (hpr p h).1).2.le)
  have h1 : 1 ≤ d := by exact_mod_cast hd0
  have h := (J18a.mass_comparison hN he hsub h1 hdr hcut).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Article169.A78N09.relative_factor hN he hpr)
      (by norm_num : (0:ℝ) ≤ 2)) hg.le)
  have hx : 0 ≤ 0.4999999999999999999999999999999999999999 * (log N - log r) := by linarith only [(Article169.BE13.logs hr).2,hl]
  apply le_of_mul_le_mul_left _ hboost
  linarith only [h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hlog.1 2) hboost.le,
    mul_nonneg hboost.le (sq_nonneg (log N - log r))]

/-- Retain the exact row-dependent sieve level. The factor (1-z)^2 comes from
the logarithm of the available length N/r in the two-form Selberg estimate. -/
private theorem selberg_long (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    ((N:ℝ)/r) / Selberg.G N r (L17.D N r 1) ≤ (16+1/10^28) * H N * R64A08.rowCost N r := by
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hl0 := zero_lt_one.trans_le hl
  have hp : 0 < (r:ℝ) := by exact_mod_cast (row_prime hr).pos
  have hd := Selberg.G_pos he (L17.pos hn hr le_rfl hl) r
  have hu : 0 < 1 - log r / log N := by
    have h := Article169.A76N09.upper hn hr
    unfold z at h
    linarith only [h]
  have h := mass_tight hn he hr
  have hpos : 0 < log N - log r :=
    sub_pos.mpr ((div_lt_one hl0).mp (by linarith only [hu]))
  unfold H R64A08.rowCost
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)]

theorem selberg (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) (hab : a ≤ b) :
    amount N r a b ≤ proportion N a b * ((16+1/10^28) * unitCost N r) +
      L17.budget N 1 * (1/(r:ℝ)) + 2 := by
  have h := scale_extra hn he hr hab
  rw [Nat.cast_sub hab] at h
  unfold unitCost
  rw [← mul_assoc (16+1/10^28:ℝ)]
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (selberg_long hn he hr) (Article169.A77N09.portion_nn N hab)) le_rfl) le_rfl)

open A78N09 (increment discrepancy)
local notation "τ₀" => B76N09.level
local notation "τ" => A79N19.rate79
def previous : ℝ := 8 + 1/10^17

/- Apply the paired density estimate of A79N19 to both levels,
without changing either progression discrepancy. -/
private theorem ap_tile (hn : threshold ≤ N) (hr : r ∈ rows N) (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b ≤
      (((↑(b/r:ℕ):ℝ) - (a/r:ℕ)) * Article169.A77N09.mean N r) / log (Y₀ N r) +
        increment N r a b + 2 * Y₀ N r := by
  have hi := included hr a b
  have h := Article169.A77N09.compare hn hr hi.1 hi.2.1
  rw [card_union_of_disjoint hi.2.2,Nat.cast_add] at h
  refine h.trans (add_le_add ?_ le_rfl)
  have hx : a/r ≤ b/r := Nat.div_le_div_right hab
  have hs : Ioc (a/r) (b/r) = Icc 1 (b/r) \ Icc 1 (a/r) := by
    refine Finset.ext fun q ↦ ?_
    rw [mem_Ioc,Finset.mem_sdiff,mem_Icc,mem_Icc]
    have ha0 : 0 ≤ a/r := Nat.zero_le _
    omega
  rw [increment,← add_div]
  apply div_le_div_of_nonneg_right _ (Article169.R64A08.logpos hn hr).le
  refine (sum_le_sum (fun q _ ↦ Article169.A77N09.upper hn r q)).trans ?_
  rw [hs,sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hx),
    Article169.A77N09.prefix_eq hn hr (Nat.div_le_div_right hb),
    Article169.A77N09.prefix_eq hn hr (Nat.div_le_div_right (hab.trans hb)),discrepancy,discrepancy]
  exact le_of_eq (by ring)

private theorem normalize (hn : threshold ≤ N) (hr : r ∈ rows N)
    {A M : ℝ} (hM : 0 ≤ M)
    (h : A * (τ₀ * U N r) ≤ (4+1/10^40) * M * (((N:ℝ)/r) * (CN N / log N))) :
    A / log (Y₀ N r) ≤ M * (previous * unitCost N r) := by
  rw [unitCost,← mul_assoc previous]
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hu : 0 < U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have ht : 0 < τ₀ := by norm_num [B76N09.level]
  have hp : 0 < previous := by norm_num [previous]
  have hlog := Article169.R64A08.logpos hn hr
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  rw [div_le_iff₀ hlog]
  apply le_of_mul_le_mul_right _ (mul_pos ht hu)
  refine h.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Article169.R64A08.logbounds hn hr).1 (by
      unfold R64A08.rowCost H; positivity :
        0 ≤ M * (previous * H N * R64A08.rowCost N r))) (mul_pos ht hu).le)
  rw [Article169.R64A08.cost_eq,H]
  have hcoef : (4+1/10^40) ≤ previous * 0.99999999999999999998 * τ₀ := by
    norm_num [previous,B76N09.level]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hM)
    (by positivity : 0 ≤ ((N:ℝ)/r) * (CN N / log N))) ?_
  exact le_of_eq (by field_simp)

private theorem linear_tile (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b ≤
      (proportion N a b + 1/10^120) * (previous * unitCost N r) + increment N r a b + 2 * Y₀ N r := by
  have ht : 0.49 ≤ τ₀ ∧ τ₀ ≤ 0.5 := by norm_num [B76N09.level]
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hx : a/r ≤ b/r := Nat.div_le_div_right hab
  have hlen : 0 ≤ (↑(b/r:ℕ):ℝ) - (a/r:ℕ) := sub_nonneg.mpr (Nat.cast_le.mpr hx)
  have hp := Article169.A77N09.portion_nn N hab
  have hm : 0 ≤ proportion N a b + 1/10^120 := by positivity
  refine (ap_tile hn hr hab hb).trans (add_le_add (add_le_add
    (normalize hn hr hm ?_) le_rfl) le_rfl)
  rw [mul_assoc ((↑(b/r:ℕ):ℝ) - (a/r:ℕ))]
  refine ((mul_le_mul_of_nonneg_left (A79N19.density hn he hr ht) hlen).trans
    (mul_le_mul_of_nonneg_right (Article169.A77N09.length_bound hn hr a b)
      (by positivity : 0 ≤ (4+1/10^40) * CN N / log N))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_refl (4+1/10^40:ℝ)) hm)
    (by positivity : 0 ≤ ((N:ℝ)/r) * (CN N / log N)))
  exact le_of_eq (by ring)

/-- The part of the upper weights exceeding the original sifted Mangoldt
weights, with no primality test for the subtracted argument. -/
def leakage (N r a b : ℕ) :=
  (∑ q ∈ Ioc (a/r) (b/r), (Article169.A79N19.major N r q - BQ06.weight N r q)) / log (Y N r)

theorem leakage_nn (hn : threshold ≤ N) (hr : r ∈ rows N) (a b : ℕ) :
    0 ≤ leakage N r a b :=
  div_nonneg (sum_nonneg fun q _ => sub_nonneg.mpr (Article169.A79N19.upper hn r q))
    (Article169.A79N19.logpos hn hr).le

theorem linear (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (_hb : b ≤ N) :
    ((slice N a b r).card:ℝ) + leakage N r a b ≤ (proportion N a b + 1/10^120) *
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
  have hcmp := Article169.A79N19.compare hn hr (filter_subset _ _) hw
  suffices ((↑(b/r:ℕ):ℝ) - (a/r:ℕ)) * Article169.A79N19.mean N r / log (Y N r) ≤
      (proportion N a b + 1/10^120) * (price81 * H N * R64A08.rowCost N r) by
    rw [drift,sub_div]
    rw [leakage,sum_sub_distrib,sub_div]
    unfold A77N09.slice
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

theorem tile (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b + discount * (proportion N a b * unitCost N r) ≤
      basic N r a b + OH N r := by
  have hinc := included hr a b
  have hcard : amount N r a b ≤ ((slice N a b r).card:ℝ) := by
    rw [amount,← Nat.cast_add,← card_union_of_disjoint hinc.2.2]
    refine Nat.cast_le.mpr (card_le_card fun q hq => mem_filter.mpr ⟨hinc.1 hq,?_⟩)
    have h := hinc.2.1 hq
    rwa [mem_Ioc,Nat.div_lt_iff_lt_mul (row_prime hr).pos,
      Nat.le_div_iff_mul_le (row_prime hr).pos,mul_comm q r] at h
  have hnew := (add_le_add hcard le_rfl).trans (linear hn he hr hab hb)
  rw [mul_assoc price81] at hnew
  change _ ≤ _ * (price81 * unitCost N r) + 2 * Y N r + drift N r a b at hnew
  have hu := Article169.A78N09.unit_nn hn r
  have hw := mul_nonneg (Article169.A77N09.portion_nn N hab) hu
  have hy : 0 ≤ 2 * Y N r := by unfold Article169.A79N19.y; positivity
  have hy₀ : 0 ≤ 2 * Y₀ N r := by unfold Article169.R64A08.y; positivity
  have hc : 0 ≤ L17.budget N 1 * (1/(r:ℝ)) := by unfold L17.budget; positivity
  have hs := selberg hn he hr hab
  have ho := linear_tile hn he hr hab hb
  have hl := leakage_nn hn hr a b
  rw [basic,clipped,A78N09.capped,← min_add_add_right,← min_add_add_left,
    ← min_add_add_right,← min_add_add_left,← min_add_add_right]
  unfold discount Article169.A79N19.overhead A78N09.loss A78N09.eta
  unfold previous at ho
  unfold price81 at hnew ⊢
  unfold B76N09.factor factor79
  refine le_min ?_ (le_min ?_ ?_) <;>
    linarith only [hu,hw,hy,hy₀,hc,hs,ho,hl,hnew]

/- Transport the saving through every node of the old partition.
Intervals below r² might use the free prefix instead of a sieve. They
are never assigned the discount twice. -/
private theorem split_count_le {c : ℕ} (_ha : a ≤ c) (_hb : c ≤ b) :
    amount N r a b ≤ amount N r a c + amount N r c b := by
  have hq : block N a b r ⊆ block N a c r ∪ block N c b r := by
    intro q hq
    obtain ⟨hp,hl,hu⟩ := mem_filter.mp hq
    exact mem_union.mpr ((le_or_gt (r*q) c).imp
      (fun h => mem_filter.mpr ⟨hp,hl,h⟩) (fun h => mem_filter.mpr ⟨hp,h,hu⟩))
  have hm : extra N a b r ⊆ extra N a c r ∪ extra N c b r := by
    intro q hq
    obtain ⟨hi,hp⟩ := mem_filter.mp hq
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_union.mpr ((le_or_gt q (c/r)).imp
      (fun h => mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,h⟩,hp⟩)
      (fun h => mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hu⟩,hp⟩))
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hq).trans (card_union_le _ _))
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hm).trans (card_union_le _ _))
  rw [Nat.cast_add] at h₁ h₂
  unfold amount
  linarith only [h₁,h₂]

private theorem prefix_le_one (hr : r ∈ rows N) (hb : b ≤ r^2) :
    amount N r a b ≤ 1 := by
  have hq : block N a b r = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨h,_,hh⟩ := mem_filter.mp hq
    rw [sq] at hb
    exact (hh.trans hb).not_gt (Nat.mul_lt_mul_of_pos_left (mem_filter.mp h).2.1 (row_prime hr).pos)
  have hm : extra N a b r ⊆ {r} := by
    intro q hq
    obtain ⟨hi,_,hl,_⟩ := mem_filter.mp hq
    have hu := (mem_Ioc.mp hi).2.trans (Nat.div_le_div_right hb)
    rw [sq,Nat.mul_div_cancel _ (row_prime hr).pos] at hu
    exact mem_singleton.mpr (hu.antisymm hl)
  rw [amount,hq,card_empty,Nat.cast_zero,zero_add]
  exact_mod_cast (card_le_card hm).trans (card_singleton _).le

def refund (N r a b : ℕ) :=
  discount * (proportion N (max (r^2) a) (max (r^2) b) * unitCost N r)

private theorem refund_le (hn : threshold ≤ N) (r : ℕ) (hab : a ≤ b) :
    refund N r a b ≤ discount * (proportion N a b * unitCost N r) := by
  have hd : 0 ≤ discount := by norm_num [discount,price81,factor79]
  apply mul_le_mul_of_nonneg_left _ hd
  apply mul_le_mul_of_nonneg_right _ (Article169.A78N09.unit_nn hn r)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le,← Nat.cast_add,
    ← Nat.cast_add,Nat.cast_le]
  omega

private theorem leaf_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b + refund N r a b ≤ leaf N r a b + (OH N r + 1) := by
  have h := (add_le_add le_rfl (refund_le hn r hab)).trans (tile hn he hr hab hb)
  unfold leaf
  split_ifs with hs
  · rw [← min_add_add_right]
    refine le_min ?_ (by linarith only [h])
    have hz : refund N r a b = 0 := by
      rw [refund,max_eq_left (hab.trans hs),max_eq_left hs,proportion,sub_self,zero_div,
        zero_mul,mul_zero]
    linarith only [hz,prefix_le_one (a:=a) hr hs,Article169.A79N19.overhead_nn hn r]
  · linarith only [h]

/-! A composite with a proper divisor in the quadratic support cannot
be in the extra refund. On a linear interval every such prime q in the
sifted row is still charged in full. Keep that disjoint contribution. -/
def blocked (N r a b : ℕ) := (Icc 1 (N/r)).filter fun q =>
  q.Prime ∧ a < r*q ∧ r*q ≤ b ∧ 1 < N-r*q ∧
  (∀ d ∈ BG06.sieving N, ¬d ∣ N-r*q) ∧
  ∃ p ∈ primes r, p ≤ L17.D N r 1 ∧ p ∣ N-r*q ∧ p < N-r*q

theorem separate (hr : r ∈ rows N) (a b : ℕ) :
    amount N r a b + (blocked N r a b).card ≤ ((slice N a b r).card:ℝ) := by
  have hi := included hr a b
  have hdis : Disjoint (block N a b r ∪ extra N a b r) (blocked N r a b) := by
    refine disjoint_left.mpr fun q hq h => ?_
    obtain ⟨_,_,_,_,_,p,hp,hd,hv,hl⟩ := (mem_filter.mp h).2
    rcases mem_union.mp hq with hq|hq
    · have hs := (mem_filter.mp (mem_filter.mp hq).1).2.2.2.1
      exact hl.ne ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hp).2 hs).mp hv)
    · obtain ⟨_,_,_,_,_,_,hf⟩ := mem_filter.mp hq
      exact hf p hp hd hv
  rw [amount,← Nat.cast_add,← Nat.cast_add,← card_union_of_disjoint hi.2.2,
    ← card_union_of_disjoint hdis,Nat.cast_le]
  have hx : blocked N r a b ⊆ slice N a b r := by
    intro q hq
    obtain ⟨hi,hp,hl,hu,hs,hf,_⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hp,Or.inr ⟨hs,hf⟩⟩,hl,hu⟩
  refine card_le_card (union_subset (fun q hq => mem_filter.mpr ⟨hi.1 hq,?_⟩) hx)
  have h := hi.2.1 hq
  rwa [mem_Ioc,Nat.div_lt_iff_lt_mul (row_prime hr).pos,
    Nat.le_div_iff_mul_le (row_prime hr).pos,mul_comm q r] at h

/-- Three optional prices with the *actual* Selberg denominator and
the shorter-level progression mean. No primality test on N-rq in the
divisor condition for the first price. -/
def localPrice (N r a b : ℕ) :=
  min (proportion N a b * (price81 * unitCost N r) + drift N r a b -
       leakage N r a b - (blocked N r a b).card)
    (min ((((↑(b/r:ℕ):ℝ) - (a/r:ℕ)) * Article169.A77N09.mean N r) / log (Y₀ N r) +
          increment N r a b)
      (proportion N a b * (((N:ℝ)/r) / Selberg.G N r (L17.D N r 1))))

theorem local_price (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b ≤ localPrice N r a b + OH N r := by
  have hs := scale_extra hn he hr hab
  rw [Nat.cast_sub hab] at hs
  change amount N r a b ≤ proportion N a b * _ + _ + _ at hs
  have ha := ap_tile hn hr hab hb
  have hl := linear hn he hr hab hb
  rw [mul_assoc price81] at hl
  change _ ≤ _ * (price81 * unitCost N r) + 2 * Y N r + drift N r a b at hl
  have hu := Article169.A78N09.unit_nn hn r
  have hy : 0 ≤ 2 * Y N r := by unfold Article169.A79N19.y; positivity
  have hy₀ : 0 ≤ 2 * Y₀ N r := by unfold Article169.R64A08.y; positivity
  have hc : 0 ≤ L17.budget N 1 * (1/(r:ℝ)) := by unfold L17.budget; positivity
  rw [localPrice,← min_add_add_right,← min_add_add_right]
  unfold Article169.A79N19.overhead A78N09.loss B76N09.factor factor79
  unfold price81 at hl ⊢
  refine le_min ?_ (le_min ?_ ?_) <;>
    linarith only [hu,hy,hy₀,hc,ha,hl,hs,separate hr a b]

def fresh (N r a b : ℕ) := min (leaf N r a b) (localPrice N r a b + refund N r a b)

private theorem fresh_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b + refund N r a b ≤ fresh N r a b + (OH N r + 1) := by
  rw [fresh,← min_add_add_right]
  exact le_min (leaf_bound hn he hr hab hb) (by linarith only [local_price hn he hr hab hb])

private theorem splits_nonempty (a b : ℕ) : (Icc a (max a b)).Nonempty :=
  ⟨a,mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩⟩

def plan (N r : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, b => fresh N r a b
  | d+1, a, b => min (fresh N r a b)
      ((Icc a (max a b)).inf' (splits_nonempty a b)
        (fun c => plan N r d a c + plan N r d c b))

theorem plan_le (N r d a b : ℕ) : plan N r d a b ≤ envelope N r d a b := by
  induction d generalizing a b with
  | zero => rw [plan,envelope]; exact min_le_left _ _
  | succ d ih =>
    rw [plan,envelope]
    refine min_le_min (min_le_left _ _) ?_
    apply Finset.le_inf'
    intro c hc
    refine le_trans (Finset.inf'_le _ hc) ?_
    exact add_le_add (ih a c) (ih c b)

def net81 (N : ℕ) := ∑ r ∈ main N, (plan N r 192 0 N - κ * unitCost N r)

theorem net_le (N : ℕ) : net81 N ≤ net80 N :=
  sum_le_sum fun r _ => sub_le_sub (plan_le N r 192 0 N) le_rfl

theorem tree_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (d : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    amount N r a b + refund N r a b ≤ plan N r d a b + (2:ℝ)^d * (OH N r + 1) := by
  induction d generalizing a b with
  | zero => simpa only [plan,pow_zero,one_mul] using fresh_bound hn he hr hab hb
  | succ d ih =>
    rw [plan,← sub_le_iff_le_add]
    refine le_min ?_ ?_
    · have h := mul_le_mul_of_nonneg_right
        (one_le_pow₀ (n:=d+1) (by norm_num : (1:ℝ) ≤ 2))
        (add_nonneg (Article169.A79N19.overhead_nn hn r) zero_le_one)
      linarith only [fresh_bound hn he hr hab hb,h]
    · apply Finset.le_inf'
      intro c hc
      obtain ⟨hl,hu⟩ := mem_Icc.mp hc
      rw [max_eq_right hab] at hu
      have heq : refund N r a c + refund N r c b = refund N r a b := by
        unfold refund proportion
        ring
      rw [pow_succ]
      linarith only [split_count_le (N:=N) (r:=r) hl hu,ih hl (hu.trans hb),ih hu hb,heq]

private theorem row_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    ((Q16.Q N r).card:ℝ) + (extra N 0 N r).card + discount * unitCost N r ≤
      plan N r 192 0 N + (2:ℝ)^192 * (OH N r + 1) +
        discount * (proportion N 0 (r^2) * unitCost N r) := by
  have h := tree_bound hn he hr 192 (Nat.zero_le N) le_rfl
  have eq : block N 0 N r = Q16.Q N r := by
    refine filter_true_of_mem fun q hq => ?_
    exact ⟨Nat.mul_pos (row_prime hr).pos (mem_filter.mp (mem_filter.mp hq).1).2.pos,
      (mem_filter.mp hq).2.2.1.le⟩
  have hs := (mem_filter.mp hr).2.le
  rw [amount,eq,refund,max_eq_left (Nat.zero_le _),max_eq_right hs] at h
  have hp := congrArg (fun z : ℝ => z * (discount * unitCost N r))
    (Article169.A78N09.full hn hs)
  linarith only [hp,h]

private theorem omitted_le (hn : threshold ≤ N) :
    A78N09.omitted N ≤ 90 * (H N / log N) := by
  refine le_trans ?_ (restoration hn)
  rw [earlyLoss,lateLoss,A78N19.saving,A78N19.saving,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  rw [Article169.A78N19.both_eq hr,A78N19.cap,mul_assoc,proportion,Nat.cast_zero,sub_zero]
  have hr' := (row_prime (Article169.A76N09.sub hr)).two_le
  have hu : (↑(r^2:ℕ):ℝ) ≤ 2 * (↑(r*r-1:ℕ):ℝ) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Nat.cast_le]
    have hrr : 2*2 ≤ r*r := Nat.mul_le_mul hr' hr'
    rw [sq,two_mul]
    omega
  rw [mul_left_comm _ B76N09.factor,← mul_assoc B76N09.factor]
  refine mul_le_mul_of_nonneg_right ?_ (Article169.A78N09.unit_nn hn r)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold B76N09.factor
  linarith only [hu,Nat.cast_nonneg (α:=ℝ) (r*r-1)]

theorem optimized (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + survivors N ≤
      5.25343840868536929757918271536253026295 * H N + net81 N := by
  have hh := P13.hpos (above hn)
  have hcard : ((main N).card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card Article169.A76N09.sub)).trans (Quadratic.rows_card hn)
  have hs := sum_le_sum (s:=main N) fun r hr => row_bound hn he (Article169.A76N09.sub hr)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hs
  have ht : (∑ r ∈ main N, unitCost N r) ≤
      0.65667980108567116219739783942031628 * H N := by
    rw [show (∑ r ∈ main N, unitCost N r) = H N * A76N09.cost N (main N) by
      rw [A76N09.cost,mul_sum]; rfl,mul_comm]
    exact mul_le_mul_of_nonneg_right (one_interval hn) hh.le
  have ho : A78N09.omitted N ≤ H N / 10^200 := by
    refine (omitted_le hn).trans ?_
    have hL := log_pos (Article169.BG06.large hn)
    field_simp
    linarith only [K15.huge hn]
  have hu := covered hn
  unfold pairs at hu
  rw [net81,sum_sub_distrib,← mul_sum,survivors]
  unfold A78N09.omitted at ho
  unfold discount factor79 price81 at hs
  unfold factor79
  linarith only [hs,hu,Article169.A79N19.overhead_sum hn,hcard,hh,ht,ho]

/-! Shift each half *before* choosing the larger value. The common
part of the two majorant gaps gives an explicit minimum improvement. -/
def diffL (N r : ℕ) := drift N r (lo 0 (N/2) r) (N/2) -
  leakage N r (lo 0 (N/2) r) (N/2)
def diffR (N r : ℕ) := drift N r (lo (N/2) N r) N -
  leakage N r (lo (N/2) N r) N
def common (N r : ℕ) := min (leakage N r (lo 0 (N/2) r) (N/2))
  (leakage N r (lo (N/2) N r) N)
def rebate (N : ℕ) := 2 * ∑ r ∈ main N, common N r
def adjusted (N : ℕ) := ∑ r ∈ main N,
  (|(left N r - diffL N r) - (right N r - diffR N r)| - diffL N r - diffR N r)
def shiftedL (N : ℕ) := ∑ r ∈ main N, diffL N r
def shiftedR (N : ℕ) := ∑ r ∈ main N, diffR N r
def corrected (N : ℕ) : ℝ :=
  max ((roughComposites N).card + ((Q06.diagonal N).card:ℝ) + earlyLoss N + lateLoss N +
    adjusted N)
    (2 * (splits N).card + 2 * max (front N + earlyLoss N - shiftedL N)
      (back N + lateLoss N - shiftedR N) - (front N + back N))

theorem rebate_nonneg (hn : threshold ≤ N) : 0 ≤ rebate N := by
  apply mul_nonneg (by norm_num)
  exact sum_nonneg fun r hr => le_min (leakage_nn hn (Article169.A76N09.sub hr) _ _)
    (leakage_nn hn (Article169.A76N09.sub hr) _ _)

private theorem adj_le (N r : ℕ) :
    diffL N r ≤ worst N r - common N r ∧ diffR N r ≤ worst N r - common N r :=
  ⟨sub_le_sub (le_max_left _ _) (min_le_left _ _),
   sub_le_sub (le_max_right _ _) (min_le_right _ _)⟩

theorem corrected_le (N : ℕ) : recovered N - error N + rebate N ≤ corrected N := by
  have hi : imbalance N - error N + rebate N ≤ adjusted N := by
    rw [imbalance,error,rebate,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    rcases le_total (left N r) (right N r) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [(adj_le N r).2, neg_le_abs ((left N r - diffL N r) - (right N r - diffR N r))]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [(adj_le N r).1, le_abs_self ((left N r - diffL N r) - (right N r - diffR N r))]
  have hl : 2 * shiftedL N ≤ error N - rebate N := by
    rw [shiftedL,error,rebate,← mul_sub,← sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => (adj_le N r).1) (by norm_num)
  have hr : 2 * shiftedR N ≤ error N - rebate N := by
    rw [shiftedR,error,rebate,← mul_sub,← sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => (adj_le N r).2) (by norm_num)
  rw [recovered,corrected,sub_eq_add_neg,← max_add_add_right,← max_add_add_right]
  apply max_le_max
  · linarith only [hi]
  rcases le_total (front N + earlyLoss N) (back N + lateLoss N) with h|h
  · rw [max_eq_right h]
    linarith only [hr,le_max_right (front N + earlyLoss N - shiftedL N)
      (back N + lateLoss N - shiftedR N)]
  · rw [max_eq_left h]
    linarith only [hl,le_max_left (front N + earlyLoss N - shiftedL N)
      (back N + lateLoss N - shiftedR N)]

private theorem halves (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ r ∈ main N, max (left N r - diffL N r) (right N r - diffR N r)) ≤
      5.2534384086853692975791827153625302629 * H N := by
  have hh := P13.hpos (above hn)
  have he' : (∑ r ∈ main N, 2 * Y N r) ≤ H N / 10^100 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.A76N09.active_sub hn) ?_)
      (Article169.A79N19.ends hn)
    intro r _ _
    unfold Article169.A79N19.y
    positivity
  have hw := one_interval hn
  unfold A76N09.cost at hw
  have hu : N/2 ≤ N := Nat.div_le_self _ _
  have hrow (r : ℕ) (hr : r ∈ main N) :
      max (left N r - diffL N r) (right N r - diffR N r) ≤
      (1/2+1/10^120) * (price81 * H N * R64A08.rowCost N r) + 2 * Y N r +
      (removed N 0 (N/2) r + removed N (N/2) N r) := by
    have hs (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) (hp : proportion N a b = 1/2) :
        ((cell N a b r).card:ℝ) - (drift N r (lo a b r) b - leakage N r (lo a b r) b) ≤
          (1/2+1/10^120) * (price81 * H N * R64A08.rowCost N r) + 2 * Y N r := by
      have h := linear hn he (Article169.A76N09.sub hr)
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
    unfold left right value diffL diffR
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
  linarith only [ht,he',mul_le_mul_of_nonneg_left hw hh.le,hh,hl]

theorem recovered_finite (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + corrected N ≤
      5.25343840868536929757918271536253026295 * H N := by
  have hu := halves hn he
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

def gain81 (N : ℕ) := max (survivors N - net81 N) (corrected N)

/-! A concrete evaluation at the cut r². The remaining error is a
single signed progression discrepancy over the suffix, per row. -/
private theorem stop (N r d a b : ℕ) : plan N r d a b ≤ fresh N r a b := by
  cases d with
  | zero => rw [plan]
  | succ d => rw [plan]; exact min_le_left _ _

private theorem prefix_split (N r d : ℕ) (hr : r^2 ≤ N) :
    plan N r (d+1) 0 N ≤ plan N r d 0 (r^2) + plan N r d (r^2) N := by
  rw [plan]
  exact (min_le_right _ _).trans (Finset.inf'_le _
    (mem_Icc.mpr ⟨Nat.zero_le _,hr.trans (le_max_right _ _)⟩))

def suffixPay (N r : ℕ) :=
  drift N r (r^2) N - leakage N r (r^2) N - (blocked N r (r^2) N).card

theorem suffix_row (hn : threshold ≤ N) (hr : r ∈ rows N) :
    plan N r 192 0 N - κ * unitCost N r +
      κ * (proportion N 0 (r^2) * unitCost N r) ≤ suffixPay N r := by
  have hs := (mem_filter.mp hr).2.le
  have ht := (prefix_split N r 191 hs).trans (add_le_add (stop _ _ _ _ _) (stop _ _ _ _ _))
  have h₁ : fresh N r 0 (r^2) ≤ 0 := by
    refine (min_le_left _ _).trans ?_
    simp only [leaf,le_refl,↓reduceIte]
    exact min_le_left _ _
  have h₂ : fresh N r (r^2) N ≤
      proportion N (r^2) N * (price81 * unitCost N r) +
      drift N r (r^2) N - leakage N r (r^2) N - (blocked N r (r^2) N).card +
      refund N r (r^2) N :=
    (min_le_right _ _).trans (add_le_add (min_le_left _ _) le_rfl)
  rw [refund,max_self,max_eq_right hs,discount] at h₂
  have hp := congrArg (fun z : ℝ => z * (κ * unitCost N r))
    (Article169.A78N09.full hn hs)
  unfold suffixPay
  linarith only [ht,h₁,h₂,hp]

private theorem prefix_mass (hn : threshold ≤ N) :
    26.15932999999999994 * (H N / log N) ≤ κ * A78N09.omitted N := by
  have h : earlyLoss N + lateLoss N ≤ B76N09.factor * A78N09.omitted N := by
    rw [earlyLoss,lateLoss,A78N19.saving,A78N19.saving,← sum_add_distrib,
      A78N09.omitted,mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [Article169.A78N19.both_eq hr,A78N19.cap,mul_assoc,proportion,Nat.cast_zero,
      sub_zero,unitCost,mul_left_comm B76N09.factor ((↑(r^2:ℕ):ℝ)/N)]
    have hp : (↑(r*r-1:ℕ):ℝ) ≤ (↑(r^2:ℕ):ℝ) :=
      Nat.cast_le.mpr (by rw [sq]; exact Nat.sub_le _ _)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num [B76N09.factor]) (Article169.A78N09.unit_nn hn r))
  unfold B76N09.factor at h
  unfold factor79
  linarith only [h,full_finite hn,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem suffix_gain (hn : threshold ≤ N) :
    survivors N + 26.15932999999999994 * (H N / log N) -
      (∑ r ∈ main N, suffixPay N r) ≤ gain81 N := by
  have hs := sum_le_sum (s:=main N) fun r hr => suffix_row hn (Article169.A76N09.sub hr)
  rw [sum_add_distrib,← mul_sum] at hs
  refine le_trans ?_ (le_max_left _ _)
  unfold net81
  have ht := prefix_mass hn
  unfold A78N09.omitted at ht
  linarith only [hs,ht]

theorem retained_gain (hn : threshold ≤ N) : offGain80 N ≤ gain81 N :=
  max_le_max (sub_le_sub (retained hn) (net_le N))
    ((le_add_of_nonneg_right (rebate_nonneg hn)).trans (corrected_le N))

theorem off_diagonal (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + gain81 N ≤
      5.25343840868536929757918271536253026295 * H N := by
  rw [gain81,add_max]
  exact max_le (by linarith only [optimized hn he]) (recovered_finite hn he)

open private Article169.A79N19.distribution from A79N19

/-- The two tangible refunds on q > r, with the same block cutoff. -/
def released (N : ℕ) :=
  ∑ r ∈ main N, (leakage N r (r^2) N + ((blocked N r (r^2) N).card:ℝ))

theorem released_nonneg (hn : threshold ≤ N) : 0 ≤ released N :=
  sum_nonneg fun _ hr => add_nonneg (leakage_nn hn (Article169.A76N09.sub hr) _ _)
    (Nat.cast_nonneg _)

/-- Only here do we pass to an unspecified distribution threshold.
All finite inequalities retain the signed progression errors. -/
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + survivors N + released N +
        26.15932999999999994 * (H N / log N) ≤
      5.253438408685369297579182715362530263 * H N := by
  filter_upwards [eventually_ge_atTop threshold,Article169.A79N19.distribution] with N hn hd he
  have hp := P13.hpos (above hn)
  have hu := one_interval hn
  unfold A76N09.cost at hu
  have h (r : ℕ) (hr : r ∈ main N) :
      drift N r (r^2) N ≤ 1/10^118 * (κ * H N * R64A08.rowCost N r) :=
    drift_upper hn (Article169.A76N09.sub hr) (hd r hr)
      (mem_filter.mp (Article169.A76N09.sub hr)).2.le le_rfl
  have hs := sum_le_sum h
  rw [← mul_sum,← mul_sum] at hs
  unfold factor79 at hs
  have ht := suffix_gain hn
  unfold suffixPay at ht
  rw [sum_sub_distrib,sum_sub_distrib] at ht
  rw [released,sum_add_distrib]
  linarith only [hs,ht,mul_le_mul_of_nonneg_left hu hp.le,hp,off_diagonal hn he]

/-! Both Select80 alternatives pay the same off-diagonal bill. -/
open Charge55 Window78
open private Article169.A80N14.settle from A80N14
open private Article169.A77N16.exact0 from A77N16
open private Article169.A77N04.tailFee from A77N04
open private Article169.A80N16.before Article169.A80N16.floor from A80N16

def refunds81 (N : ℕ) := Window78.credit N + Window79.extra N + A80N13.uplift N +
  Window79.pairGain N + gain81 N

theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.19938043756048876240000000000000064705 * H N + 6.18971045742329664 * (H N / log N) -
      4.00000000000005 * totalErr N - Window78.cost N + refunds81 N + A80N14.bonus N < (Article169.D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold refunds81 Window78.cost Window78.credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,off_diagonal hn he,hp,hh]

theorem tilted (hn : threshold ≤ N) (he : Even N) :
    0.19890545299386876240000000000000064705 * H N + 6.18971045742329664 * (H N / log N) -
      (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N) - Window78.cost N + refunds81 N <
      (Article169.D b170 N:ℝ) := by
  have h := Article169.A80N16.before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  have hr := le_max_right (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  unfold refunds81 A80N16.pairErr A80N16.pairBill Window78.cost Window78.credit shortCredit A78N16.saved
  unfold Window79.pairGain
  rcases max_choice (0.277 * A79N16.orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + A79N16.orient N + A79N08.returned N + A79N08.choice N -
      1.812721 * totalErr N) with hh'|hh' <;> rw [hh']
  · linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      A79N16.lower_error hn he,A80N16.adaptive_pair hn he,A80N16.fixed_bill hn he,hl,hp,hh,
      A79N08.choice_nonneg N,off_diagonal hn he]
  · linarith only [Select80.balance hn he,A79N04.book hn,Balance78.separate hn,h,
      A79N16.lower_error hn he,A80N16.adaptive_pair hn he,A80N16.moving_bill hn he,hr,hp,hh,
      Band55.total_nonneg N,off_diagonal hn he]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.19938043756048876240000000000000064705 * H N + 6.18971045742329664 * (H N / log N) -
      Select80.charge N - Window78.cost N + refunds81 N < (Article169.D b170 N:ℝ) := by
  unfold Select80.charge
  rcases min_choice (4.00000000000005 * totalErr N - A80N14.bonus N)
    (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N + 0.00047498456662 * H N)
      with h|h <;> rw [h]
  · linarith only [excluded hn he]
  linarith only [tilted hn he]

theorem refunds_le (hn : threshold ≤ N) : Select80.refunds N ≤ refunds81 N :=
  add_le_add le_rfl (retained_gain hn)

#print axioms contains
#print axioms retained
#print axioms selberg
#print axioms leakage_nn
#print axioms linear
#print axioms tile
#print axioms separate
#print axioms local_price
#print axioms plan_le
#print axioms net_le
#print axioms tree_bound
#print axioms optimized
#print axioms rebate_nonneg
#print axioms corrected_le
#print axioms recovered_finite
#print axioms suffix_row
#print axioms suffix_gain
#print axioms retained_gain
#print axioms off_diagonal
#print axioms released_nonneg
#print axioms eventual
#print axioms excluded
#print axioms tilted
#print axioms effective
#print axioms refunds_le
end Article169.A81N19
