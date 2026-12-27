import A77N09
import Pair77

/-! Two unconditional upper bounds on the same actual row, before
    summing over r. The progression error is signed and no BV constant
    is assumed at the printed threshold. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.A78N09
open Finset Real Filter U15 A76N09
open private Article169.BE13.factor_bound Article169.BE13.corr
  Article169.BE13.logs Article169.BE13.large Article169.BE13.price
  Article169.BE13.row_corrected from Route56.E13
open private Article169.A76N09.sub Article169.A76N09.upper from A76N09
open Y15
open J18a (F boost)
variable {N r q a b : ℕ}

/- The Euler prefix in BE13 is 10^18. Keep all odd primes up to 10^30
   symbolically instead. Charge its full modulus before estimating G.
   Adapted from BE13.telescoping, relative, and A76N09.mass_tight. -/
private theorem telescoping (s : Finset ℕ) (hs : ∀ n ∈ s, 1000000000000000000000000000001 ≤ n) :
    (999999999999999999999999999999 : ℝ) / 1000000000000000000000000000000 ≤ ∏ n ∈ s, cFactor n := by
  have interval (m : ℕ) (hm : 1000000000000000000000000000000 ≤ m) :
      (∏ n ∈ Finset.Icc 1000000000000000000000000000001 m, cFactor n) =
        (999999999999999999999999999999 : ℝ) / 1000000000000000000000000000000 * ((m : ℝ) / (m - 1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty_of_lt (show (1000000000000000000000000000000 : ℕ) < 1000000000000000000000000000001 by decide)]
      norm_num
    | succ m hm ih =>
      have hm' : (1000000000000000000000000000000 : ℝ) ≤ m := by exact_mod_cast hm
      have hpos : 0 < (m : ℝ) := by linarith
      have hsub : 0 < (m : ℝ) - 1 := by linarith
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ hm), ih, cFactor,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      ring
  let m := 1000000000000000000000000000000 + s.sup id
  have hm : 1000000000000000000000000000000 ≤ m := Nat.le_add_right _ _
  have hsub : s ⊆ Finset.Icc 1000000000000000000000000000001 m := by
    intro n hn
    have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_Icc.mpr ⟨hs n hn, hn'.trans (Nat.le_add_left _ _)⟩
  calc
    (999999999999999999999999999999 : ℝ) / 1000000000000000000000000000000 ≤ ∏ n ∈ Finset.Icc 1000000000000000000000000000001 m, cFactor n := by
      rw [interval m hm]
      have hm' : (1000000000000000000000000000000 : ℝ) ≤ m := by exact_mod_cast hm
      exact le_mul_of_one_le_right (by norm_num)
        ((one_le_div (by linarith : 0 < (m : ℝ) - 1)).mpr (by linarith))
    _ ≤ ∏ n ∈ s, cFactor n := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      · intro n hn
        have hn' : (1000000000000000000000000000001 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hsq : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := one_le_pow₀ (by linarith)
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
      · intro n _ _
        exact sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))

private def front := (range 1000000000000000000000000000001).filter (fun p : ℕ => p.Prime ∧ 2 < p)

private theorem front_mem (p : ℕ) :
    p ∈ front ↔ p ≤ 1000000000000000000000000000000 ∧ p.Prime ∧ 2 < p := by
  rw [front,mem_filter,mem_range,Nat.lt_succ_iff]

attribute [local irreducible] front

/-- Keep the very same finite product on both sides until the last step. -/
private theorem relative :
    (999999999999999999999999999999 : ℝ) / 1000000000000000000000000000000 * (∏ p ∈ front, cFactor p) ≤ C2 := by
  refine ge_of_tendsto P13.product_converges.hasProd (Filter.Eventually.of_forall ?_)
  intro s
  let u := s.image (fun p : OddPrime => p.val)
  have e : (∏ p ∈ u, cFactor p) = ∏ p ∈ s, cFactor p.val := by
    unfold u
    rw [prod_image]
    exact fun _ _ _ _ h => Subtype.ext h
  have hs : ∀ p ∈ u, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  have hi := telescoping (u.filter fun p => 1000000000000000000000000000000 < p)
    (fun _ h => (mem_filter.mp h).2)
  have lo : (∏ p ∈ front, cFactor p) ≤ ∏ p ∈ u with ¬1000000000000000000000000000000 < p, cFactor p := by
    apply prod_le_prod_of_subset_of_le_one₀
    · intro p h
      obtain ⟨hp,hl⟩ := mem_filter.mp h
      exact (front_mem p).mpr ⟨le_of_not_gt hl,hs p hp⟩
    · intro p hp
      have h : (2:ℝ) < p := by exact_mod_cast ((front_mem p).mp hp).2.2
      have hsq : (1:ℝ) ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
    · exact fun _ _ _ => sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))
  rw [← e, ← prod_filter_mul_prod_filter_not u (fun p => 1000000000000000000000000000000 < p)]
  exact mul_le_mul hi lo (le_trans (by norm_num) (G13.finite_lower front
    (fun p h => ((front_mem p).mp h).2))) ((by norm_num : (0:ℝ) ≤ 999999999999999999999999999999/1000000000000000000000000000000).trans hi)

private theorem relative_factor (hN : N ≠ 0) (he : Even N)
    (hpr : ∀ p ∈ front, p.Prime ∧ 2 < p) :
    F front * F (front ∪ N.primeFactors) ≤ 2.000000000000000000000000000003 * boost N front * CN N := by
  have hb : 0 ≤ boost N front := prod_nonneg fun p h => add_nonneg zero_le_one
    (div_nonneg (a_mem_Ioo he (hpr p h).1).1.le
      (sub_nonneg.mpr (a_mem_Ioo he (hpr p h).1).2.le))
  have hd : 0 ≤ ∏ p ∈ X02.divisors N, Article169.BE13.corr p := by
    refine prod_nonneg fun p h => ?_
    have ht : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp h).2
    exact div_nonneg (by linarith) (by linarith)
  refine (Article169.BE13.factor_bound hN he hpr).trans ?_
  change _ ≤ 2.000000000000000000000000000003 * boost N front * (C2 * ∏ p ∈ X02.divisors N, Article169.BE13.corr p)
  rw [← mul_assoc (2.000000000000000000000000000003 * boost N front)]
  exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right relative hb,mul_nonneg (show 0 ≤ C2 by linarith only [G13.c2_lower]) hb]) hd

private theorem mass_tight (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    (log N - log r)^2 ≤ 16.00000000000000000000000001 * CN N * Selberg.G N r (L17.D N r 1) := by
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

  have hpr : ∀ p ∈ front, p.Prime ∧ 2 < p :=
    fun p hp => ((front_mem p).mp hp).2
  have hs : 1000000000000000000000000000000 < r := by
    have h : log (1000000000000000000000000000000:ℝ) < log r := by
      linarith only [ht, (Article169.BE13.logs hr).1, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000000000000000000000000000000)]
    exact_mod_cast (log_lt_log_iff (by norm_num) hp).mp h
  have hsub : front ⊆ primes r := fun p h =>
    mem_filter.mpr ⟨mem_range.mpr (((front_mem p).mp h).1.trans_lt hs), (hpr p h).1⟩
  have hcut : Sift.modulus front * d ≤ L17.D N r 1 := by
    have hm0 : (0:ℝ) < Sift.modulus front := by
      exact_mod_cast (show 0 < Sift.modulus front from
        prod_pos (fun p h => (hpr p h).1.pos))
    have hm1 : log (Sift.modulus front) ≤ 1000000000000000000000000000001 * (1000000000000000000000000000000:ℝ) := by
      have hcard : front.card ≤ 1000000000000000000000000000001 := by
        have hsub' : front ⊆ range 1000000000000000000000000000001 := fun p h =>
          mem_range.mpr (Nat.lt_succ_of_le ((front_mem p).mp h).1)
        simpa using card_le_card hsub'
      rw [Sift.modulus, Nat.cast_prod, log_prod (fun (p : ℕ) (h : p ∈ front) =>
        (show (0:ℝ) < p by exact_mod_cast (hpr p h).1.pos).ne')]
      refine le_trans (sum_le_sum (g := fun _ => (1000000000000000000000000000000:ℝ)) fun p h => ?_) ?_
      · exact (log_le_sub_one_of_pos (by exact_mod_cast (hpr p h).1.pos)).trans
          ((sub_le_self _ zero_le_one).trans (by exact_mod_cast ((front_mem p).mp h).1))
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, ← log_le_log_iff (mul_pos hm0 hd0) hd', log_mul hm0.ne' hd0.ne']
    linarith only [hm1,hlog.2,ht,hscale,(Article169.BE13.logs hr).2]

  have hg := Selberg.G_pos he hd r

  have hboost : 0 < boost N front := by
    unfold boost
    refine prod_pos fun p h => add_pos_of_pos_of_nonneg one_pos ?_
    exact div_nonneg (a_mem_Ioo he (hpr p h).1).1.le
      (sub_nonneg.mpr (a_mem_Ioo he (hpr p h).1).2.le)
  have h1 : 1 ≤ d := by exact_mod_cast hd0
  have h := (J18a.mass_comparison hN he hsub h1 hdr hcut).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (relative_factor hN he hpr)
      (by norm_num : (0:ℝ) ≤ 2)) hg.le)
  have hx : 0 ≤ 0.4999999999999999999999999999999999999999 * (log N - log r) := by linarith only [(Article169.BE13.logs hr).2,hl]
  apply le_of_mul_le_mul_left _ hboost
  linarith only [h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hlog.1 2) hboost.le,
    mul_nonneg hboost.le (sq_nonneg (log N - log r))]

/-- Retain the exact row-dependent sieve level. The factor (1-z)^2 comes from
the logarithm of the available length N/r in the two-form Selberg estimate. -/
private theorem selberg_long (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    ((N:ℝ)/r) / Selberg.G N r (L17.D N r 1) ≤ 16.00000000000000000000000001 * H N * R64A08.rowCost N r := by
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

open A77N09 (more proportion)
open Next75A09 (block)
open private Article169.A77N09.scale_extra Article169.A77N09.compare
  Article169.A77N09.prefix_eq Article169.A77N09.mean Article169.A77N09.major
  Article169.A77N09.upper Article169.A77N09.length_bound Article169.A77N09.portion_nn
  Article169.A77N09.deviation Article169.A77N09.distribution from A77N09
open private Article169.BQ06.u Article169.BQ06.range_u Article169.BQ06.lam from Route60.Q06
open private Article169.R64A08.y Article169.R64A08.logbounds Article169.R64A08.logpos
  Article169.R64A08.ends Article169.R64A08.cost_eq Article169.R64A08.density from R64A08
open private Article169.A76N09.active_sub from A76N09
local notation "Y" => Article169.R64A08.y
local notation "U" => Article169.BQ06.u
local notation "τ" => B76N09.level
local notation "κ" => B76N09.factor

def eta : ℝ := 16.00000000000000000000000001
def unitCost (N r : ℕ) := H N * R64A08.rowCost N r
def localCount (N r a b : ℕ) : ℝ := ((block N a b r).card:ℝ) + (more N a b r).card

theorem selberg_tile (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) (hab : a ≤ b) :
    localCount N r a b ≤ proportion N a b * (eta * unitCost N r) +
      L17.budget N 1 * (1/(r:ℝ)) + 2 := by
  have h := Article169.A77N09.scale_extra hn he hr hab
  rw [Nat.cast_sub hab] at h
  unfold unitCost eta
  rw [← mul_assoc (16.00000000000000000000000001:ℝ)]
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (selberg_long hn he hr) (Article169.A77N09.portion_nn N hab)) le_rfl) le_rfl)

/-- Only prime powers in the specified progression enter this error.
    It does not use a count of prime values of N-rq. -/
def discrepancy (N r x : ℕ) :=
  (∑ d ∈ BG06.moduli N, Article169.BQ06.lam τ N r d *
    F20.psiAP (x:ℝ) d (BG06.residue N r d)) - x * Article169.A77N09.mean N r

def increment (N r a b : ℕ) :=
  (discrepancy N r (b/r) - discrepancy N r (a/r)) / log (Y N r)

private theorem unit_nn (hn : threshold ≤ N) (r : ℕ) : 0 ≤ unitCost N r :=
  mul_nonneg (P13.hpos (above hn)).le (by unfold R64A08.rowCost; positivity)

private theorem included (hn : threshold ≤ N) (hr : r ∈ rows N) (a b : ℕ) :
    block N a b r ∪ more N a b r ⊆ A77N09.row N r ∧
    block N a b r ∪ more N a b r ⊆ Ioc (a/r) (b/r) ∧
    Disjoint (block N a b r) (more N a b r) := by
  have pr := row_prime hr
  refine ⟨?_,?_,disjoint_left.mpr fun q h h' ↦
    (mem_filter.mp h').2.2.2.2.1 (mem_filter.mp (mem_filter.mp h).1).2.2.2.1⟩
  · intro q hq
    rcases mem_union.mp hq with h|h
    · exact A77N09.included hr (mem_filter.mp h).1
    obtain ⟨_,pq,_,hp,_,hd⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pq.pos,?_⟩,pq,Or.inr ⟨pr.one_lt.trans hp,?_⟩⟩
    · rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]
      omega
    · intro d h
      have h1 := (div_lt_iff₀ (show 0 < log N by linarith only [K15.huge hn])).mp
        (mem_filter.mp h).2.1
      have h2 : log d < log r := by
        linarith only [h1,(Article169.BE13.logs hr).1,K15.huge hn]
      have pd := Sift.is_prime N 0.1249 d h
      have h3 : d < r := by
        exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr pd.pos) (Nat.cast_pos.mpr pr.pos)).mp h2
      exact hd d (mem_filter.mpr ⟨mem_range.mpr h3,pd⟩)
  · intro q hq
    rcases mem_union.mp hq with h|h
    · rw [mem_Ioc,Nat.div_lt_iff_lt_mul pr.pos,Nat.le_div_iff_mul_le pr.pos,mul_comm q r]
      exact (mem_filter.mp h).2
    · exact (mem_filter.mp h).1

private theorem ap_tile (hn : threshold ≤ N) (hr : r ∈ rows N) (hab : a ≤ b) (hb : b ≤ N) :
    localCount N r a b ≤
      (((↑(b/r:ℕ):ℝ) - (a/r:ℕ)) * Article169.A77N09.mean N r) / log (Y N r) +
        increment N r a b + 2 * Y N r := by
  have hi := included hn hr a b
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

open private Article169.BG06.large from Route57.G06

private theorem normalize (hn : threshold ≤ N) (hr : r ∈ rows N)
    {A M : ℝ} (hM : 0 ≤ M)
    (h : A * (τ * U N r) ≤ 4.0000000000000000081 * M * (((N:ℝ)/r) * (CN N / log N))) :
    A / log (Y N r) ≤ M * (κ * unitCost N r) := by
  rw [unitCost,← mul_assoc κ]
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hu : 0 < U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have ht : 0 < τ := by norm_num [B76N09.level]
  have hp : 0 < κ := by norm_num [B76N09.factor]
  have hlog := Article169.R64A08.logpos hn hr
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  rw [div_le_iff₀ hlog]
  apply le_of_mul_le_mul_right _ (mul_pos ht hu)
  refine h.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Article169.R64A08.logbounds hn hr).1 (by
      unfold R64A08.rowCost H; positivity :
        0 ≤ M * (κ * H N * R64A08.rowCost N r))) (mul_pos ht hu).le)
  rw [Article169.R64A08.cost_eq,H]
  have hcoef : 4.0000000000000000081 ≤ κ * 0.99999999999999999998 * τ := by
    norm_num [B76N09.factor,B76N09.level]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hM)
    (by positivity : 0 ≤ ((N:ℝ)/r) * (CN N / log N))) ?_
  exact le_of_eq (by field_simp)

theorem linear_tile (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    localCount N r a b ≤
      (proportion N a b + 1/10^120) * (κ * unitCost N r) + increment N r a b + 2 * Y N r := by
  have ht : 0.49 ≤ τ ∧ τ ≤ 0.5 := by norm_num [B76N09.level]
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hx : a/r ≤ b/r := Nat.div_le_div_right hab
  have hlen : 0 ≤ (↑(b/r:ℕ):ℝ) - (a/r:ℕ) := sub_nonneg.mpr (Nat.cast_le.mpr hx)
  have hp := Article169.A77N09.portion_nn N hab
  have hm : 0 ≤ proportion N a b + 1/10^120 := by positivity
  refine (ap_tile hn hr hab hb).trans (add_le_add (add_le_add
    (normalize hn hr hm ?_) le_rfl) le_rfl)
  rw [mul_assoc ((↑(b/r:ℕ):ℝ) - (a/r:ℕ))]
  refine ((mul_le_mul_of_nonneg_left (Article169.R64A08.density hn he hr ht) hlen).trans
    (mul_le_mul_of_nonneg_right (Article169.A77N09.length_bound hn hr a b)
      (by positivity : 0 ≤ 4.000000000000000008 * CN N / log N))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4.000000000000000008:ℝ) ≤ 4.0000000000000000081) hm)
    (by positivity : 0 ≤ ((N:ℝ)/r) * (CN N / log N)))
  exact le_of_eq (by ring)

/-- At any pair of endpoints, replace an expensive progression error
    by the difference of the two sieve costs. Negative increments survive. -/
def capped (N r a b : ℕ) := min (increment N r a b)
  (proportion N a b * ((eta - κ) * unitCost N r))

def loss (N r : ℕ) := 2 * Y N r + L17.budget N 1 * (1/(r:ℝ)) + 2 +
  (1/10^120) * (κ * unitCost N r)

theorem tile (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    localCount N r a b ≤ proportion N a b * (κ * unitCost N r) +
      capped N r a b + loss N r := by
  have h₁ : 0 ≤ L17.budget N 1 * (1/(r:ℝ)) := by unfold L17.budget; positivity
  have h₂ : 0 ≤ Y N r := by unfold Article169.R64A08.y; positivity
  have h₃ := mul_nonneg (show 0 ≤ κ by norm_num [B76N09.factor]) (unit_nn hn r)
  unfold capped loss
  rcases min_choice (increment N r a b) (proportion N a b * ((eta - κ) * unitCost N r)) with h|h
  · rw [h]
    linarith only [linear_tile hn he hr hab hb,h₁]
  · rw [h]
    linarith only [selberg_tile hn he hr hab,h₂,h₃]

/-- No sign is lost on the progression estimate when the same method
    is used on both sides of a cut. Changing the method can only help. -/
theorem split_le (N r : ℕ) {c : ℕ} :
    capped N r a c + capped N r c b ≤ capped N r a b := by
  have eq : proportion N a c + proportion N c b = proportion N a b := by
    unfold proportion
    ring
  unfold capped
  refine le_min ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq ?_)
    ((add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq ?_)
  · unfold increment
    ring
  · rw [← add_mul,eq]
#print axioms tile

private theorem unit_sum (hn : threshold ≤ N) :
    (∑ r ∈ main N, unitCost N r) ≤ 0.656679801085671162197423 * H N := by
  unfold unitCost
  rw [← mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (B76N09.one_interval hn) (P13.hpos (above hn)).le

private theorem loss_sum (hn : threshold ≤ N) :
    (∑ r ∈ main N, loss N r) ≤ 4 * (H N / 10^100) := by
  have hl := zero_lt_one.trans_le (Article169.BE13.large hn)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hb : 0 ≤ L17.budget N 1 := by unfold L17.budget; positivity
  have heps : L17.budget N 1 ≤ H N / 10^100 := by
    rw [L17.budget,H]
    field_simp
    linarith only [mul_le_mul (Sector.cn N).le (K15.huge hn) (by positivity)
      (show 0 ≤ CN N by linarith only [Sector.cn N])]
  have hc : ((main N).card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card Article169.A76N09.sub)).trans (Quadratic.rows_card hn)
  have hm : (∑ r ∈ main N, 1 / (r:ℝ)) ≤ 0.19421 :=
    (sum_le_sum_of_subset_of_nonneg Article169.A76N09.sub (fun _ _ _ ↦ by positivity)).trans
      (J18a.row_mass hn)
  have hy : (∑ r ∈ main N, 2 * Y N r) ≤ H N / 10^100 :=
    (sum_le_sum_of_subset_of_nonneg (Article169.A76N09.active_sub hn)
      (fun _ _ _ ↦ by unfold Article169.R64A08.y; positivity)).trans (Article169.R64A08.ends hn)
  unfold loss
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← mul_sum,sum_const,nsmul_eq_mul]
  rw [← mul_sum] at hy
  rw [← mul_sum]
  unfold B76N09.factor
  linarith only [hy,hc,heps,mul_le_mul_of_nonneg_left hm hb,unit_sum hn,P13.hpos (above hn)]

/-- Partition the actual Q16 row at a product endpoint, retaining the
    additional two-form survivors across both pieces. -/
theorem glue (hr : r ∈ rows N) (ha : a ≤ N) :
    ((Q16.Q N r).card:ℝ) + (more N 0 N r).card =
      localCount N r 0 a + localCount N r a N := by
  have hq : (Q16.Q N r).card = (block N 0 a r).card + (block N a N r).card := by
    have e : Q16.Q N r = block N 0 a r ∪ block N a N r := by
      refine Finset.ext fun q ↦ ?_
      rw [Next75A09.block,Next75A09.block,mem_union,mem_filter,mem_filter]
      constructor
      · intro h
        have hl := Nat.mul_pos (row_prime hr).pos (mem_filter.mp (mem_filter.mp h).1).2.pos
        exact (le_or_gt (r*q) a).imp (fun h1 ↦ ⟨h,hl,h1⟩)
          (fun h1 ↦ ⟨h,h1,(mem_filter.mp h).2.2.1.le⟩)
      · exact fun h ↦ h.elim And.left And.left
    have hd : Disjoint (block N 0 a r) (block N a N r) :=
      disjoint_left.mpr fun _ h h' ↦ (mem_filter.mp h').2.1.not_ge (mem_filter.mp h).2.2
    exact (congrArg Finset.card e).trans (card_union_of_disjoint hd)
  have hm : (more N 0 N r).card = (more N 0 a r).card + (more N a N r).card := by
    have e : more N 0 N r = more N 0 a r ∪ more N a N r := by
      have he : Ioc (0/r) (N/r) = Ioc (0/r) (a/r) ∪ Ioc (a/r) (N/r) := by
        refine Finset.ext fun q ↦ ?_
        rw [mem_union,mem_Ioc,mem_Ioc,mem_Ioc,Nat.zero_div]
        have hle : a/r ≤ N/r := Nat.div_le_div_right ha
        have h0 := Nat.zero_le (a/r)
        omega
      rw [more,he,filter_union]
      rfl
    have hd : Disjoint (more N 0 a r) (more N a N r) :=
      disjoint_left.mpr fun _ h h' ↦ (mem_Ioc.mp (mem_filter.mp h').1).1.not_ge
        (mem_Ioc.mp (mem_filter.mp h).1).2
    exact (congrArg Finset.card e).trans (card_union_of_disjoint hd)
  rw [hq,hm,Nat.cast_add,Nat.cast_add,localCount,localCount]
  ring

def credit (N : ℕ) := ∑ r ∈ main N, ((more N 0 N r).card:ℝ)

def bill (N : ℕ) (cut : ℕ → ℕ) := ∑ r ∈ main N,
  (capped N r 0 (cut r) + capped N r (cut r) N)

private theorem full (hn : threshold ≤ N) (_ha : a ≤ N) :
    proportion N 0 a + proportion N a N = 1 := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  unfold proportion
  rw [← add_div,Nat.cast_zero,sub_zero,add_sub_cancel,div_self hp.ne']

theorem mixed (hn : threshold ≤ N) (he : Even N) (cut : ℕ → ℕ)
    (hc : ∀ r ∈ main N, cut r ≤ N) :
    (OffDiagonal.count N:ℝ) + credit N ≤
      κ * (∑ r ∈ main N, unitCost N r) + bill N cut + 9 * (H N / 10^100) := by
  have loc (r : ℕ) (hr : r ∈ main N) : ((Q16.Q N r).card:ℝ) + (more N 0 N r).card ≤
      κ * unitCost N r + (capped N r 0 (cut r) + capped N r (cut r) N) + 2 * loss N r := by
    have hr' := Article169.A76N09.sub hr
    have ht := hc r hr
    rw [glue hr' ht]
    have hp := congrArg (fun z : ℝ ↦ z * (κ * unitCost N r)) (full hn ht)
    linarith only [tile hn he hr' (Nat.zero_le _) ht,tile hn he hr' ht le_rfl,hp]
  have h := sum_le_sum loc
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
  have hu := covered hn
  unfold pairs at hu
  unfold credit bill
  linarith only [hu,h,loss_sum hn,P13.hpos (above hn)]
#print axioms mixed

/-- The clipped bill can always be bounded without a distribution estimate. -/
theorem bill_ceiling (hn : threshold ≤ N) (cut : ℕ → ℕ) :
    bill N cut ≤ (eta - κ) * (∑ r ∈ main N, unitCost N r) := by
  rw [bill,mul_sum]
  refine sum_le_sum fun r _ ↦ (split_le N r).trans ?_
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have he : proportion N 0 N = 1 := by
    rw [proportion,Nat.cast_zero,sub_zero,div_self hp.ne']
  exact (min_le_right _ _).trans_eq (by rw [he,one_mul])

/-- Usable at the printed threshold. Each row can choose its own cut. -/
theorem certified (hn : threshold ≤ N) (he : Even N) (cut : ℕ → ℕ)
    (hc : ∀ r ∈ main N, cut r ≤ N) :
    (OffDiagonal.count N:ℝ) + credit N ≤
      5.25343840868536930937467 * H N + bill N cut := by
  have h := mixed hn he cut hc
  unfold B76N09.factor at h
  linarith only [h,unit_sum hn,P13.hpos (above hn)]

/-- A direct numerical improvement at every even N from threshold onward. -/
theorem finite (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + credit N ≤ 10.506876817370738595158769 * H N := by
  have h := mixed hn he (fun _ ↦ 0) (fun _ _ ↦ Nat.zero_le _)
  have hc := bill_ceiling hn (fun _ ↦ 0)
  unfold eta at hc
  linarith only [h,hc,unit_sum hn,P13.hpos (above hn)]

theorem strict_improvement (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 10.506876817370738595158769 * H N ∧
      10.506876817370738595158769 * H N < 10.50687681737073861101 * H N := by
  have hp := P13.hpos (above hn)
  have hc : 0 ≤ credit N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact ⟨by linarith only [hc,finite hn he],by linarith only [hp]⟩
#print axioms strict_improvement
#print axioms certified

/-! Quantify the empty initial interval in every row. This comparison
    takes place before rounding the numerical coefficient. -/
open private Article169.Ux18.band Article169.Ux18.band_mass from Route54.U18
open private Article169.B76N09.cut_le from B76N09

def omitted (N : ℕ) := ∑ r ∈ main N, proportion N 0 (r^2) * unitCost N r

private theorem root_band (hn : threshold ≤ N) :
    ∃ T : Finset ℕ, T ⊆ main N ∧ 0.4266 / log N ≤ ∑ p ∈ T, 1 / (p:ℝ) ∧
      ∀ p ∈ T, 0.11 ≤ proportion N 0 (p^2) ∧ 3.9 / (p:ℝ) ≤ R64A08.rowCost N p := by
  let x := ⌊0.999 * √(N:ℝ)⌋₊
  let T := Article169.Ux18.band 3 x
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hs : 10^30 ≤ √(N:ℝ) := by
    have h := log_le_self (sqrt_nonneg (N:ℝ))
    rw [log_sqrt hN.le] at h
    linarith only [h,K15.huge hn]
  have hxf : 0.999 * √(N:ℝ) < (x:ℝ)+1 := Nat.lt_floor_add_one _
  have hxu : (x:ℝ) ≤ 0.999 * √(N:ℝ) := Nat.floor_le (by positivity)
  have hxl : 10^20 ≤ (x:ℝ) := by linarith only [hxf,hs]
  have hy : (x:ℝ) < √(N:ℝ) := by linarith only [hxu,hs]
  have hxlog := log_lt_log (show (0:ℝ) < x by linarith only [hxl]) hy
  rw [log_sqrt hN.le] at hxlog
  have mass := Article169.Ux18.band_mass 3 hxl (le_refl (log x))
  have hp : 0 ≤ ∑ p ∈ T, 1 / (p:ℝ) := sum_nonneg fun _ _ ↦ by positivity
  have hm : 0.4266 / log N ≤ ∑ p ∈ T, 1 / (p:ℝ) := by
    unfold Ux18.rate at mass
    apply (div_le_iff₀ hl).mpr
    unfold T at hp ⊢
    norm_num only [Nat.cast_ofNat] at mass
    linarith only [mass,mul_le_mul_of_nonneg_left hxlog.le hp]
  suffices h : ∀ p ∈ T, p ∈ main N ∧ 0.11 ≤ proportion N 0 (p^2) ∧
      3.9 / (p:ℝ) ≤ R64A08.rowCost N p from
    ⟨T,fun p h' ↦ (h p h').1,hm,fun p h' ↦ (h p h').2⟩
  intro p h
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
  obtain ⟨hpx,pr⟩ := Nat.mem_primesLE.mp h₁
  have hx : x < p*3 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mp
    (lt_of_not_ge fun e ↦ h₂ (Nat.mem_primesLE.mpr ⟨e,pr⟩))
  have hxp : (x:ℝ) < p*3 := by exact_mod_cast hx
  have lo : 0.332 * √(N:ℝ) ≤ (p:ℝ) := by linarith only [hxp,hxf,hs]
  have hi : (p:ℝ) < √(N:ℝ) := (Nat.cast_le.mpr hpx).trans_lt hy
  have hp0 := Nat.cast_pos (α := ℝ) |>.mpr pr.pos
  have hi2 : (p:ℝ)^2 < N := by
    nlinarith only [sq_sqrt hN.le,mul_pos (sub_pos.mpr hi) (show 0 < √(N:ℝ) + p by positivity)]
  have hi' : p^2 < N := by exact_mod_cast hi2
  have hlog := log_le_log (by positivity : 0 < 0.332 * √(N:ℝ)) lo
  rw [log_mul (by norm_num) (by positivity),log_sqrt hN.le] at hlog
  have hm0 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (0.332:ℝ)⁻¹)
  rw [log_inv] at hm0
  have hlo : 0.499 * log N < log p := by linarith only [hlog,hm0,K15.huge hn]
  have hpn : p < N := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans_lt hi'
  have hu := log_le_log (show 0 < (Side75A09.cutoff N:ℝ)+1 by positivity)
    (show (Side75A09.cutoff N:ℝ)+1 ≤ N by exact_mod_cast Article169.B76N09.cut_le hn)
  have hr : p ∈ rows N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr hpn,pr⟩,by linarith only [hl,hlo]⟩,hi'⟩
  refine ⟨mem_filter.mpr ⟨hr,?_⟩,?_,?_⟩
  · unfold Side75A09.edge
    linarith only [hu,hlo,hl]
  · rw [proportion,Nat.cast_zero,sub_zero,Nat.cast_pow,le_div_iff₀ hN]
    have he := pow_le_pow_left₀ (by positivity) lo 2
    rw [mul_pow,sq_sqrt hN.le] at he
    linarith only [he,hN]
  · have hv : 0 ≤ 1 - log p / log N := by
      have hz := Article169.A76N09.upper hn hr
      unfold z at hz
      linarith only [hz]
    have ht : 1 - log p / log N ≤ 0.501 := by
      linarith only [(lt_div_iff₀ hl).mpr hlo]
    have hz : 0 < 1 - log p / log N := by
      have hh := Article169.A76N09.upper hn hr
      unfold z at hh
      linarith only [hh]
    rw [R64A08.rowCost,div_le_div_iff₀ hp0 (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv ht 2) hp0.le,hp0]

theorem omitted_lower (hn : threshold ≤ N) :
    0.183 * (H N / log N) ≤ omitted N := by
  obtain ⟨T,hs,hm,hr⟩ := root_band hn
  have hp := P13.hpos (above hn)
  have h : (0.11 * (H N * 3.9)) * (∑ p ∈ T, 1 / (p:ℝ)) ≤ omitted N := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun r _ _ ↦
      mul_nonneg (Article169.A77N09.portion_nn _ (Nat.zero_le _)) (unit_nn hn r)))
    refine sum_le_sum fun p h ↦ ?_
    refine le_trans ?_ (mul_le_mul (hr p h).1 (mul_le_mul_of_nonneg_left (hr p h).2 hp.le)
      (by positivity) (by linarith only [(hr p h).1]))
    exact le_of_eq (by ring)
  have hL := log_pos (Article169.BG06.large hn)
  have hu := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 0.11 * (H N * 3.9))
  refine le_trans ?_ (hu.trans h)
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hp]) hL.le
#print axioms omitted_lower

/-- No prime pair lies in the first interval. Its only possible
    auxiliary survivor is the diagonal q=r. -/
private theorem empty_start (hr : r ∈ rows N) :
    localCount N r 0 (r^2) ≤ 1 := by
  have hf : block N 0 (r^2) r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨h,_,hu⟩ := mem_filter.mp hq
    rw [sq] at hu
    exact hu.not_gt (Nat.mul_lt_mul_of_pos_left (mem_filter.mp h).2.1 (row_prime hr).pos)
  have hs : more N 0 (r^2) r ⊆ {r} := by
    intro q hq
    obtain ⟨hi,_,hl,_⟩ := mem_filter.mp hq
    have hu := (mem_Ioc.mp hi).2
    rw [sq,Nat.mul_div_cancel _ (row_prime hr).pos] at hu
    exact mem_singleton.mpr (hu.antisymm hl)
  rw [localCount,hf,card_empty,Nat.cast_zero,zero_add]
  exact_mod_cast (card_le_card hs).trans (card_singleton _).le

/-- Savings over using only Selberg on the nonempty interval. -/
def saving (N : ℕ) := ∑ r ∈ main N, max 0
  (proportion N (r^2) N * ((eta - κ) * unitCost N r) - increment N r (r^2) N)

theorem before_rounding (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + credit N + saving N + eta * omitted N ≤
      eta * (∑ r ∈ main N, unitCost N r) + 6 * (H N / 10^100) := by
  have loc (r : ℕ) (hr : r ∈ main N) :
      ((Q16.Q N r).card:ℝ) + (more N 0 N r).card +
        max 0 (proportion N (r^2) N * ((eta - κ) * unitCost N r) - increment N r (r^2) N) +
        eta * (proportion N 0 (r^2) * unitCost N r) ≤ eta * unitCost N r + loss N r + 1 := by
    have hr' := Article169.A76N09.sub hr
    have hsq : r^2 ≤ N := (mem_filter.mp hr').2.le
    have h := tile hn he hr' hsq le_rfl
    have eq := congrArg (fun x : ℝ ↦ x * (eta * unitCost N r)) (full hn hsq)
    rw [glue hr' hsq]
    unfold capped at h
    generalize increment N r (r^2) N = x at h ⊢
    rcases le_total x (proportion N (r^2) N * ((eta - κ) * unitCost N r)) with hu|hu
    · rw [min_eq_left hu] at h
      rw [max_eq_right (sub_nonneg.mpr hu)]
      linarith only [eq,h,empty_start hr']
    · rw [min_eq_right hu] at h
      rw [max_eq_left (sub_nonpos.mpr hu)]
      linarith only [eq,h,empty_start hr']
  have hs := sum_le_sum loc
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hs
  have hc : ((main N).card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card Article169.A76N09.sub)).trans (Quadratic.rows_card hn)
  have hu := covered hn
  unfold pairs at hu
  unfold credit saving omitted
  linarith only [hs,hu,loss_sum hn,hc,P13.hpos (above hn)]

theorem geometric (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + credit N + saving N + 2.928 * (H N / log N) ≤
      10.506876817370738595158769 * H N := by
  have h := before_rounding hn he
  unfold eta at h
  have hp := P13.hpos (above hn)
  linarith only [h,hp,unit_sum hn,omitted_lower hn,div_nonneg hp.le (log_natCast_nonneg N)]
#print axioms geometric

/-- Signed discrepancy on the nonempty part only. Clipping happens
    separately in every row. No hypothesis about its size is built in. -/
def remainder (N : ℕ) := ∑ r ∈ main N, capped N r (r^2) N

theorem cancellation (hn : threshold ≤ N) :
    saving N + remainder N = (eta - κ) * ((∑ r ∈ main N, unitCost N r) - omitted N) := by
  rw [saving,remainder,← sum_add_distrib,omitted,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  have hsq := (mem_filter.mp (Article169.A76N09.sub hr)).2.le
  have eq := congrArg (fun x : ℝ ↦ x * ((eta-κ) * unitCost N r)) (full hn hsq)
  unfold capped
  generalize increment N r (r^2) N = x
  rcases le_total x (proportion N (r^2) N * ((eta - κ) * unitCost N r)) with hu|hu
  · rw [min_eq_left hu,max_eq_right (sub_nonneg.mpr hu)]
    linarith only [eq]
  · rw [min_eq_right hu,max_eq_left (sub_nonpos.mpr hu)]
    linarith only [eq]

theorem pointwise (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + credit N + 1.464 * (H N / log N) ≤
      5.25343840868536930937467 * H N + remainder N := by
  have h := before_rounding hn he
  have hc := cancellation hn
  unfold B76N09.factor at hc
  have hp := P13.hpos (above hn)
  linarith only [h,hp,hc,unit_sum hn,omitted_lower hn,div_nonneg hp.le (log_natCast_nonneg N)]

/-- The classical BV estimate controls the signed remainder without having
    to choose or know the threshold constants in advance. -/
private theorem increment_small (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hd : BQ06.uniform (τ+0.0000000000000000001) (N/r+1))
    (ha : a ≤ N) (hb : b ≤ N) :
    increment N r a b ≤ 1/10^120 * (κ * unitCost N r) := by
  have dev (x : ℕ) (hx : x ≤ N) : |discrepancy N r (x/r)| ≤
      ((N:ℝ)/r) * ((1/10^120) * CN N / log N) := by
    rw [discrepancy,← Article169.A77N09.prefix_eq hn hr (Nat.div_le_div_right hx)]
    exact Article169.A77N09.deviation hn hr hd (Nat.div_le_div_right hx)
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hv : 0 ≤ ((N:ℝ)/r) * (CN N / log N) := by positivity
  have hu := Article169.BQ06.range_u hn hr
  have htu : τ * U N r ≤ 1 := by unfold B76N09.level; linarith only [hu.2]
  have htl : 0 ≤ τ * U N r := by unfold B76N09.level; linarith only [hu.1]
  have hh : discrepancy N r (b/r) - discrepancy N r (a/r) ≤
      2 * (((N:ℝ)/r) * ((1/10^120) * CN N / log N)) := by
    linarith only [(abs_le.mp (dev a ha)).1,(abs_le.mp (dev b hb)).2]
  refine normalize hn hr (by norm_num) ?_
  refine ((mul_le_mul_of_nonneg_right hh htl).trans
    (mul_le_of_le_one_right (by positivity) htu)).trans ?_
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

theorem remainder_eventual : ∀ᶠ N : ℕ in atTop, remainder N ≤ 6 * (H N / 10^120) := by
  filter_upwards [eventually_ge_atTop threshold,Article169.A77N09.distribution] with N hn hd
  have h := sum_le_sum (s := main N) (fun r hr ↦ (min_le_left
    (increment N r (r^2) N) (proportion N (r^2) N * ((eta - κ) * unitCost N r))).trans
    (increment_small hn (Article169.A76N09.sub hr) (hd r hr)
      (mem_filter.mp (Article169.A76N09.sub hr)).2.le le_rfl))
  rw [← mul_sum,← mul_sum] at h
  unfold remainder capped
  unfold B76N09.factor at h ⊢
  linarith only [h,unit_sum hn,P13.hpos (above hn)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + credit N + 1.464 * (H N / log N) ≤
      5.25343840868536930937468 * H N := by
  filter_upwards [eventually_ge_atTop threshold,remainder_eventual] with N hn h he
  linarith only [pointwise hn he,h,P13.hpos (above hn)]

#print axioms before_rounding
#print axioms pointwise
#print axioms remainder_eventual
#print axioms eventual

/-- Optimize a single interior switch per row over the whole finite
    interval. Also allow the row to discard its empty initial interval. -/
def selected (N r x : ℕ) := min (capped N r 0 x + capped N r x N)
  (capped N r (r^2) N - proportion N 0 (r^2) * (κ * unitCost N r))

private theorem exists_best (N r : ℕ) : ∃ x ∈ range (N+1), ∀ y ∈ range (N+1),
    selected N r x ≤ selected N r y :=
  exists_min_image _ _ (nonempty_range_iff.mpr (Nat.succ_ne_zero N))

def best (N r : ℕ) := Classical.choose (exists_best N r)
def net (N : ℕ) := ∑ r ∈ main N, selected N r (best N r)

theorem net_le (N : ℕ) (cut : ℕ → ℕ) (hc : ∀ r ∈ main N, cut r ≤ N) :
    net N ≤ bill N cut := by
  refine sum_le_sum fun r hr ↦ ?_
  exact ((Classical.choose_spec (exists_best N r)).2 (cut r)
    (mem_range.mpr (Nat.lt_succ_of_le (hc r hr)))).trans (min_le_left _ _)

theorem net_le_remainder (N : ℕ) : net N ≤ remainder N - κ * omitted N := by
  rw [net,remainder,omitted,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun r _ ↦ ?_
  exact (min_le_right _ _).trans_eq (by ring)

theorem optimized (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + credit N ≤ 5.25343840868536930937467 * H N + net N := by
  have loc (r : ℕ) (hr : r ∈ main N) : ((Q16.Q N r).card:ℝ) + (more N 0 N r).card ≤
      κ * unitCost N r + selected N r (best N r) + 2 * loss N r + 1 := by
    have hr' := Article169.A76N09.sub hr
    have ht : best N r ≤ N := Nat.le_of_lt_succ (mem_range.mp
      (Classical.choose_spec (exists_best N r)).1)
    have hsq : r^2 ≤ N := (mem_filter.mp hr').2.le
    unfold selected
    rcases min_choice (capped N r 0 (best N r) + capped N r (best N r) N)
      (capped N r (r^2) N - proportion N 0 (r^2) * (κ * unitCost N r)) with hx|hx
    · rw [hx,glue hr' ht]
      have hp := congrArg (fun z : ℝ ↦ z * (κ * unitCost N r)) (full hn ht)
      linarith only [tile hn he hr' (Nat.zero_le _) ht,tile hn he hr' ht le_rfl,hp]
    · rw [hx,glue hr' hsq]
      have hp := congrArg (fun z : ℝ ↦ z * (κ * unitCost N r)) (full hn hsq)
      have hl : 0 ≤ loss N r := by
        have := unit_nn hn r
        unfold loss Article169.R64A08.y L17.budget B76N09.factor
        positivity
      linarith only [tile hn he hr' hsq le_rfl,hp,hl,empty_start hr']
  have hs := sum_le_sum loc
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hs
  have hcard : ((main N).card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card Article169.A76N09.sub)).trans (Quadratic.rows_card hn)
  have hu := covered hn
  unfold pairs at hu
  unfold credit net
  unfold B76N09.factor at hs
  linarith only [hs,hu,loss_sum hn,hcard,P13.hpos (above hn),unit_sum hn]

theorem pair (hn : threshold ≤ N) (he : Even N) :
    0.02210961691940945062533 * H N + 5.963748024437799 * (H N / log N) +
    credit N - net N - 48.185 * Charge55.totalErr N - Pair77.cost N < (D b170 N:ℝ) := by
  linarith only [Pair77.count hn he,optimized hn he]

theorem pair_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.02210961691940945 * H N + 5.963748024437799 * (H N / log N) -
    Pair77.cost N + max (A77N09.gain N) (credit N + 1.464 * (H N / log N)) < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,Pair77.eventual,eventual]
    with N hn hb h g he
  rcases max_choice (A77N09.gain N) (credit N + 1.464 * (H N / log N)) with hx|hx
  · rw [hx]; exact h he
  · rw [hx]
    linarith only [Pair77.count hn he,g he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms net_le
#print axioms net_le_remainder
#print axioms optimized
#print axioms pair
#print axioms pair_eventual
end Article169.A78N09
