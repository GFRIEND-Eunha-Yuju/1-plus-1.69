import Next75A09
import R64A08
import Article169.P05

/-! Three intervals for the strict off-diagonal pairs. We adapt the primitive and
finite Abel argument of R66A16 to two movable endpoints. All decimal bounds
are checked on the kernel side. The finite and eventual estimates are separate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.A76N09
open Finset Real Filter Sift U15
open private Article169.BE13.strip Article169.BE13.x Article169.BE13.w
  Article169.BE13.dist Article169.BE13.strip_mem from Route56.E13
open private Article169.BN06.in_strip from Route58.N06

variable {N r : ℕ}

private def K (x : ℝ) := 1 / (x * (1 - x)^2)
private def F (x : ℝ) := log x - log (1 - x) + 1 / (1 - x)
def z (N p : ℕ) : ℝ := log p / log N

private theorem increasing {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    K a ≤ K b := by
  have hb0 : 0 < b := by linarith only [ha,hab]
  have hb1 : 0 < 1 - b := by linarith only [hb]
  apply one_div_le_one_div_of_le (by positivity : 0 < b * (1 - b)^2)
  have h : 0 ≤ (1-b) * (2*a+b-1) + a*(b-a) :=
    add_nonneg (mul_nonneg hb1.le (by linarith only [ha,hab]))
      (mul_nonneg (by linarith only [ha]) (sub_nonneg.mpr hab))
  linarith only [mul_nonneg (sub_nonneg.mpr hab) h]

private theorem primitive {x : ℝ} (hl : 0.4 ≤ x) (hu : x ≤ 0.5) :
    HasDerivAt F (K x) x := by
  have h : 0 < x := by linarith only [hl]
  have h' : 0 < 1 - x := by linarith only [hu]
  have d := (hasDerivAt_id' x).const_sub (1:ℝ)
  have e := (((hasDerivAt_id' x).log h.ne').sub (d.log h'.ne')).add
    ((hasDerivAt_const x (1:ℝ)).div d h'.ne')
  convert e using 1
  · rfl
  unfold K
  field_simp
  ring

private theorem tangent {a b : ℝ} (ha : 0.4 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5) :
    K a * (b - a) ≤ F b - F a ∧ F b - F a ≤ K b * (b - a) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  obtain ⟨x,hx,hd⟩ := exists_hasDerivAt_eq_slope F K h
    (fun t ht ↦ (primitive (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
    (fun t ht ↦ primitive (ha.trans ht.1.le) (ht.2.le.trans hb))
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp
    ((increasing ha hx.1.le (hx.2.le.trans hb)).trans hd.le),
    (div_le_iff₀ (sub_pos.mpr h)).mp
      (hd.symm.le.trans (increasing (ha.trans hx.1.le) hx.2.le hb))⟩

private theorem w_nonneg (N r : ℕ) : 0 ≤ Article169.BE13.w N r :=
  div_nonneg (div_nonneg (log_natCast_nonneg r) (Nat.cast_nonneg _)) (log_natCast_nonneg N)

private theorem upper (hn : threshold ≤ N) (hr : r ∈ rows N) : z N r ≤ 0.5 := by
  have h := (Article169.BE13.strip_mem hn (Article169.BN06.in_strip hr)).2
  unfold Article169.BE13.x at h
  unfold z
  linarith only [h]


/-- The left endpoint is inclusive, allowing an atom there. -/
private theorem tail (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a b : ℝ} (ha : 0.411764013840016 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a ≤ z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    ∑ p ∈ s, Article169.BE13.w N p ≤ b - a + 3/10^24 := by
  let u := a - 0.41175 - 1/10^24
  let v := b - 0.41175
  have hu' : u ∈ Set.Icc (0:ℝ) 0.08825 := by
    unfold u
    constructor <;> linarith only [ha,hab,hb]
  have hv' : v ∈ Set.Icc (0:ℝ) 0.08825 := by
    unfold v
    constructor <;> linarith only [ha,hab,hb]
  have hlw := (Article169.BE13.dist hn u hu').1
  have hup := (Article169.BE13.dist hn v hv').2
  let T (x : ℝ) := (Article169.BE13.strip N).filter fun p ↦ Article169.BE13.x N p ≤ x
  have sub : s ⊆ T v \ T u := by
    intro p hp
    have h₁ := hl p hp
    have h₂ := hu p hp
    unfold z at h₁ h₂
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨Article169.BN06.in_strip (hs hp),?_⟩,?_⟩
    · unfold Article169.BE13.x v
      linarith only [h₂]
    · intro h
      have h' := (mem_filter.mp h).2
      unfold Article169.BE13.x u at h'
      linarith only [h₁,h']
  have hm : T u ⊆ T v := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
      (mem_filter.mp hp).2.trans (by unfold u v; linarith only [hab])⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ ↦ w_nonneg N p)).trans ?_
  rw [sum_sdiff_eq_sub hm]
  rw [← sum_filter] at hlw hup
  change u - 1/10^24 ≤ ∑ p ∈ T u, Article169.BE13.w N p at hlw
  change (∑ p ∈ T v, Article169.BE13.w N p) ≤ v + 1/10^24 at hup
  linarith only [hlw,hup,show u = a - 0.41175 - 1/10^24 from rfl,
    show v = b - 0.41175 from rfl]

private theorem abel (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a b : ℝ} (ha : 0.411764013840016 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a ≤ z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    (∑ p ∈ s, Article169.BE13.w N p * K (z N p)) +
      (b - a + 3/10^24 - ∑ p ∈ s, Article169.BE13.w N p) * K a ≤
    F b - F a + 3/10^24 * K b := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    have ha' : 0.4 ≤ a := by linarith only [ha]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty,sum_empty]
      linarith only [(tangent ha' hab hb).1,increasing ha' hab hb]
    obtain ⟨p,hp,hmin⟩ := s.exists_min_image (z N) hne
    have hpa := hl p hp
    have hpb := hu p hp
    have ht := tail hn s hs (ha.trans hpa) hpb hb hmin hu
    have hi := ih (s.erase p) (erase_ssubset hp) ((erase_subset p s).trans hs)
      (ha.trans hpa) hpb (fun _ h ↦ hmin _ (mem_of_mem_erase h))
      (fun _ h ↦ hu _ (mem_of_mem_erase h))
    have hm := mul_nonneg (sub_nonneg.mpr ht)
      (sub_nonneg.mpr (increasing ha' hpa (hpb.trans hb)))
    rw [← add_sum_erase s (Article169.BE13.w N) hp] at hm ⊢
    rw [← add_sum_erase s (fun q ↦ Article169.BE13.w N q * K (z N q)) hp]
    linarith only [hi,hm,(tangent ha' hpa (hpb.trans hb)).1]
private theorem price (hn : threshold ≤ N) (hr : r ∈ rows N) :
    R64A08.rowCost N r = Article169.BE13.w N r * K (z N r) := by
  have hx := (Article169.BE13.strip_mem hn (Article169.BN06.in_strip hr)).1
  unfold Article169.BE13.x at hx
  have hp : 0 < z N r := by unfold z; linarith only [hx]
  have he : Article169.BE13.w N r = z N r / r := by
    unfold Article169.BE13.w z
    ring
  rw [he, K, R64A08.rowCost]
  change 1 / ((r:ℝ) * (1 - z N r)^2) = _
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hq : 0 < 1 - z N r := by linarith only [upper hn hr]
  field_simp

private theorem interval (hn : threshold ≤ N) (s : Finset ℕ) (hs : s ⊆ rows N)
    {a b : ℝ} (ha : 0.411764013840016 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5)
    (hl : ∀ p ∈ s, a ≤ z N p) (hu : ∀ p ∈ s, z N p ≤ b) :
    ∑ p ∈ s, R64A08.rowCost N p ≤ F b - F a + 24/10^24 := by
  have ha' : 0 < a := by linarith only [ha]
  have hk : 0 ≤ K a := by unfold K; positivity
  have hm := mul_nonneg (sub_nonneg.mpr (tail hn s hs ha hab hb hl hu)) hk
  rw [sum_congr (s₂ := s) rfl (fun p hp ↦ price hn (hs hp))]
  have hi := abel hn s hs ha hab hb hl hu
  have hu' := increasing (show 0.4 ≤ b by linarith only [ha,hab]) hb le_rfl
  rw [show K 0.5 = 8 by norm_num [K]] at hu'
  linarith only [hm,hi,hu']

/-- Rows outside this band have product below the threshold in Side75A09.
The first interval includes the transition near 0.411764. -/
def start : ℝ := (1 - 1/10^40) * b170 / (1+b170)
def main (N : ℕ) := Side75A09.band N (Side75A09.cutoff N)
def low (N : ℕ) := (main N).filter fun r ↦ z N r ≤ 0.44
def rest (N : ℕ) := (main N).filter fun r ↦ ¬ z N r ≤ 0.44
def middle (N : ℕ) := (rest N).filter fun r ↦ z N r ≤ 0.47
def high (N : ℕ) := (rest N).filter fun r ↦ ¬ z N r ≤ 0.47
def cost (N : ℕ) (s : Finset ℕ) := ∑ r ∈ s, R64A08.rowCost N r
def pairs (N : ℕ) (s : Finset ℕ) := ∑ r ∈ s, ((Q16.Q N r).card:ℝ)

private theorem sub : main N ⊆ rows N := filter_subset _ _
private theorem lower (hn : threshold ≤ N) (hr : r ∈ main N) : start < z N r :=
  (Side75A09.window hn hr).2.1

private theorem split (N : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ main N, f r) =
      (∑ r ∈ low N, f r) + (∑ r ∈ middle N, f r) + (∑ r ∈ high N, f r) := by
  rw [add_assoc,middle,high,sum_filter_add_sum_filter_not,low,rest,sum_filter_add_sum_filter_not]

private theorem left_F : 1.343320198914328837799 ≤ F start := by
  have ha : 0 < start := by norm_num [start,b170]
  have hb : 0 < 1 - start := by norm_num [start,b170]
  have t := log_le_sub_one_of_pos
    (show 0 < (1-start)/start / (500000/349999) by positivity)
  rw [log_div (by positivity) (by norm_num),log_div hb.ne' ha.ne'] at t
  have h := P05.log_cap
  unfold F start b170 at *
  linarith only [t,h]

private theorem mid_F :
    1.5445522288973976438250 ≤ F 0.44 ∧ F 0.44 ≤ 1.5445522288973976438251 := by
  have h := Real.sum_range_sub_log_div_le (x := 3/25) (by norm_num) 14
  norm_num [sum_range_succ] at h
  have e : F 0.44 = -log (14/11) + 25/14 := by
    rw [F,← log_div (by norm_num) (by norm_num),← log_inv,
      show ((14:ℝ)/11)⁻¹ = 0.44/(1-0.44) by norm_num]
    norm_num
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> linarith only [a,b,e]

private theorem right_F :
    1.7666481409881254319217 ≤ F 0.47 ∧ F 0.47 ≤ 1.7666481409881254319218 := by
  have h := Real.sum_range_sub_log_div_le (x := 3/50) (by norm_num) 12
  norm_num [sum_range_succ] at h
  have e : F 0.47 = -log (53/47) + 100/53 := by
    rw [F,← log_div (by norm_num) (by norm_num),← log_inv,
      show ((53:ℝ)/47)⁻¹ = 0.47/(1-0.47) by norm_num]
    norm_num
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor <;> linarith only [a,b,e]

theorem three_costs (hn : threshold ≤ N) :
    cost N (low N) ≤ 0.201232029983068806027 ∧
    cost N (middle N) ≤ 0.222095912090727788097 ∧
    cost N (high N) ≤ 0.233351859011874568079 := by
  have h₁ := interval hn (low N) ((filter_subset _ _).trans sub)
    (show 0.411764013840016 ≤ start by norm_num [start,b170])
    (show start ≤ 0.44 by norm_num [start,b170]) (by norm_num)
    (fun _ h ↦ (lower hn (mem_filter.mp h).1).le) (fun _ h ↦ (mem_filter.mp h).2)
  have hs : rest N ⊆ rows N := (filter_subset _ _).trans sub
  have h₂ := interval hn (middle N) ((filter_subset _ _).trans hs)
    (show (0.411764013840016:ℝ) ≤ 0.44 by norm_num) (show (0.44:ℝ) ≤ 0.47 by norm_num)
    (by norm_num) (fun _ h ↦ (lt_of_not_ge (mem_filter.mp (mem_filter.mp h).1).2).le)
    (fun _ h ↦ (mem_filter.mp h).2)
  have h₃ := interval hn (high N) ((filter_subset _ _).trans hs)
    (show (0.411764013840016:ℝ) ≤ 0.47 by norm_num) (by norm_num) le_rfl
    (fun _ h ↦ (lt_of_not_ge (mem_filter.mp h).2).le)
    (fun _ h ↦ upper hn (hs (mem_filter.mp h).1))
  have e : F 0.5 = 2 := by
    unfold F
    rw [show (1:ℝ)-0.5 = 0.5 by norm_num,sub_self]
    norm_num
  unfold cost
  exact ⟨by linarith only [h₁,left_F,mid_F.2],
    by linarith only [h₂,mid_F.1,right_F.2],by linarith only [h₃,right_F.1,e]⟩

theorem combined_cost (hn : threshold ≤ N) :
    cost N (main N) ≤ 0.656679801085671162203 := by
  obtain ⟨h₁,h₂,h₃⟩ := three_costs hn
  unfold cost at *
  rw [split]
  linarith only [h₁,h₂,h₃]

theorem covered (hn : threshold ≤ N) :
    (OffDiagonal.count N:ℝ) ≤ pairs N (main N) + 2 * (H N / 10^150) := by
  refine (Side75A09.chart_paid hn).trans (add_le_add ?_ le_rfl)
  refine sum_le_sum fun r hr ↦ Nat.cast_le.mpr ?_
  rw [Side75A09.row_eq (row_prime (sub hr))]
  exact card_filter_le _ _

open private Article169.BE13.price Article169.BE13.subset_corrected from Route56.E13

open private Article169.BE13.relative_factor Article169.BE13.front Article169.BE13.front_mem
  Article169.BE13.logs Article169.BE13.large from Route56.E13
attribute [local irreducible] Article169.BE13.front
open Y15
open J18a (boost)

/-- BE13.mass_lower with the same prefix, tracking the exact coefficient
from BE13.relative_factor until the final comparison of squares. -/
private theorem mass_tight (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    (log N - log r)^2 ≤ 16.00000000000000002400000001 * CN N * Selberg.G N r (L17.D N r 1) := by
  have ht := K15.huge hn
  have hl := zero_lt_one.trans_le (Article169.BE13.large hn)
  have hN : N ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) (above hn)).ne'
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hd := L17.pos hn hr le_rfl (Article169.BE13.large hn)
  have hd' : 0 < (L17.D N r 1:ℝ) := by exact_mod_cast hd
  have hscale := (L17.log_scale hn hr le_rfl (Article169.BE13.large hn)).1
  field_simp at hscale
  let b := 0.4999999999999999999999999999 * (log N - log r) / log N
  let d := Cut.z N b
  have hb : 0.01 ≤ b := (le_div_iff₀ hl).mpr (by linarith only [(Article169.BE13.logs hr).2,hl])
  have hlog := R51.log_z hn hb
  rw [show b * log N = 0.4999999999999999999999999999 * (log N - log r) from div_mul_cancel₀ _ hl.ne'] at hlog
  have hd0 : 0 < (d:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (R51.three_le_z hn hb)
  have hdr : d < r := by
    exact_mod_cast (log_lt_log_iff hd0 hp).mp
      (by linarith only [hlog.2,ht,(Article169.BE13.logs hr).1])

  have hpr : ∀ p ∈ Article169.BE13.front, p.Prime ∧ 2 < p :=
    fun p hp => ((Article169.BE13.front_mem p).mp hp).2
  have hs : 1000000000000000000 < r := by
    have h : log (1000000000000000000:ℝ) < log r := by
      linarith only [ht, (Article169.BE13.logs hr).1, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000000000000000000)]
    exact_mod_cast (log_lt_log_iff (by norm_num) hp).mp h
  have hsub : Article169.BE13.front ⊆ primes r := fun p h =>
    mem_filter.mpr ⟨mem_range.mpr (((Article169.BE13.front_mem p).mp h).1.trans_lt hs), (hpr p h).1⟩
  have hcut : Sift.modulus Article169.BE13.front * d ≤ L17.D N r 1 := by
    have hm0 : (0:ℝ) < Sift.modulus Article169.BE13.front := by
      exact_mod_cast (show 0 < Sift.modulus Article169.BE13.front from
        prod_pos (fun p h => (hpr p h).1.pos))
    have hm1 : log (Sift.modulus Article169.BE13.front) ≤ 1000000000000000001 * (1000000000000000000:ℝ) := by
      have hcard : Article169.BE13.front.card ≤ 1000000000000000001 := by
        have hsub' : Article169.BE13.front ⊆ range 1000000000000000001 := fun p h =>
          mem_range.mpr (Nat.lt_succ_of_le ((Article169.BE13.front_mem p).mp h).1)
        simpa using card_le_card hsub'
      rw [Sift.modulus, Nat.cast_prod, log_prod (fun (p : ℕ) (h : p ∈ Article169.BE13.front) =>
        (show (0:ℝ) < p by exact_mod_cast (hpr p h).1.pos).ne')]
      refine le_trans (sum_le_sum (g := fun _ => (1000000000000000000:ℝ)) fun p h => ?_) ?_
      · exact (log_le_sub_one_of_pos (by exact_mod_cast (hpr p h).1.pos)).trans
          ((sub_le_self _ zero_le_one).trans (by exact_mod_cast ((Article169.BE13.front_mem p).mp h).1))
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, ← log_le_log_iff (mul_pos hm0 hd0) hd', log_mul hm0.ne' hd0.ne']
    linarith only [hm1,hlog.2,ht,hscale,(Article169.BE13.logs hr).2]

  have hg := Selberg.G_pos he hd r

  have hboost : 0 < boost N Article169.BE13.front := by
    unfold boost
    refine prod_pos fun p h => add_pos_of_pos_of_nonneg one_pos ?_
    exact div_nonneg (a_mem_Ioo he (hpr p h).1).1.le
      (sub_nonneg.mpr (a_mem_Ioo he (hpr p h).1).2.le)
  have h1 : 1 ≤ d := by exact_mod_cast hd0
  have h := (J18a.mass_comparison hN he hsub h1 hdr hcut).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Article169.BE13.relative_factor hN he hpr)
      (by norm_num : (0:ℝ) ≤ 2)) hg.le)
  have hx : 0 ≤ 0.4999999999999999999999999999 * (log N - log r) := by linarith only [(Article169.BE13.logs hr).2,hl]
  apply le_of_mul_le_mul_left _ hboost
  linarith only [h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hlog.1 2) hboost.le,
    mul_nonneg hboost.le (sq_nonneg (log N - log r))]

/-- Retain the exact row-dependent sieve level. The factor (1-z)^2 comes from
the logarithm of the available length N/r in the two-form Selberg estimate. -/
private theorem selberg_row (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    Article169.BE13.price N r ≤ 16.00000000000000002400000001 * H N * R64A08.rowCost N r := by
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hl0 := zero_lt_one.trans_le hl
  have hp : 0 < (r:ℝ) := by exact_mod_cast (row_prime hr).pos
  have hd := Selberg.G_pos he (L17.pos hn hr le_rfl hl) r
  have hu : 0 < 1 - log r / log N := by
    have h := upper hn hr
    unfold z at h
    linarith only [h]
  have hlen : ((N/r-r : ℕ):ℝ) ≤ (N:ℝ)/r :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans Nat.cast_div_le
  refine (div_le_div_of_nonneg_right hlen hd.le).trans ?_
  have h := mass_tight hn he hr
  have hpos : 0 < log N - log r :=
    sub_pos.mpr ((div_lt_one hl0).mp (by linarith only [hu]))
  unfold H R64A08.rowCost
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)]

theorem selberg (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ} (hs : s ⊆ rows N)
    (d : ℕ) :
    pairs N s + (∑ r ∈ s, S15.rebate N r d) ≤
      16.00000000000000002400000001 * H N * cost N s + 2/10^100 * H N := by
  refine (Article169.BE13.subset_corrected hn he hs d).trans (add_le_add ?_ le_rfl)
  rw [cost,mul_sum]
  exact sum_le_sum fun r hr ↦ selberg_row hn he (hs hr)

private theorem fin_part (hn : threshold ≤ N) (he : Even N) {s : Finset ℕ}
    (hs : s ⊆ main N) {a c : ℝ} (ha : cost N s ≤ a)
    (hc : 16.00000000000000002400000001 * a + 2/10^100 ≤ c) : pairs N s ≤ c * H N := by
  have h0 : 0 ≤ ∑ r ∈ s, S15.rebate N r 7 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ite_nonneg (sq_nonneg _) le_rfl
  have hh := (P13.hpos (above hn)).le
  linarith only [selberg hn he (hs.trans sub) 7,h0,
    mul_le_mul_of_nonneg_right ha hh,mul_le_mul_of_nonneg_right hc hh]

theorem three_finite (hn : threshold ≤ N) (he : Even N) :
    pairs N (low N) ≤ 3.21971247972910090127 * H N ∧
    pairs N (middle N) ≤ 3.55353459345164461489 * H N ∧
    pairs N (high N) ≤ 3.73362974418999309487 * H N := by
  obtain ⟨a,b,c⟩ := three_costs hn
  have hs : rest N ⊆ main N := filter_subset _ _
  exact ⟨fin_part hn he (filter_subset _ _) a (by norm_num),
    fin_part hn he ((filter_subset _ _).trans hs) b (by norm_num),
    fin_part hn he ((filter_subset _ _).trans hs) c (by norm_num)⟩

/-- Keep the struck-point rebate on every retained row. -/
theorem finite_charged (hn : threshold ≤ N) (he : Even N) (d : ℕ) :
    (OffDiagonal.count N:ℝ) + (∑ r ∈ main N, S15.rebate N r d) ≤
      10.50687681737073861101 * H N := by
  have hh := P13.hpos (above hn)
  linarith only [hh,covered hn,selberg hn he sub d,
    mul_le_mul_of_nonneg_right (combined_cost hn) hh.le]

theorem finite (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + 52.317 * (H N / log N) ≤ 10.50687681737073861101 * H N ∧
      10.50687681737073861101 * H N < 10.50687681737078 * H N := by
  have hh := P13.hpos (above hn)
  have h0 : 0 ≤ ∑ r ∈ main N, S15.rebate N r 7 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ite_nonneg (sq_nonneg _) le_rfl
  have h₁ := div_le_div_of_nonneg_left hh.le (by norm_num : (0:ℝ)<10^240) (K15.huge hn)
  constructor <;> linarith only [hh,covered hn,selberg hn he sub 7,h₁,h0,
    mul_le_mul_of_nonneg_right (combined_cost hn) hh.le]

/-! Retain the unrounded R64 mass until after the switch to log(N/r).
The BV exponent is strictly less than 1/2. -/
open BQ06
open private Article169.BQ06.bv Article169.BQ06.u Article169.BQ06.range_u
  Article169.BQ06.window Article169.BQ06.weight_pos from Route60.Q06
open private Article169.BG06.large Article169.BG06.scale from Route57.G06
open private Article169.R64A08.mass Article169.R64A08.cost_eq Article169.R64A08.y
  Article169.R64A08.logbounds Article169.R64A08.logs Article169.R64A08.logpos
  Article169.R64A08.ends Article169.R64A08.compare from R64A08
variable {t : ℝ}

private theorem switch_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) (hb : uniform (t+0.0000000000000000001) (N/r+1)) :
    (((Q16.Q N r).card:ℝ) + extra N r - 2 * ((N:ℝ)^ (0.99999999999999999999:ℝ) / r)) *
      (t * log ((N:ℝ)/r)^2) ≤ 4.000000000000000008181 * (((N:ℝ)/r) * CN N) := by
  let D := (∑ q ∈ Icc 1 (N/r), weight N r q) / log (Article169.R64A08.y N r)
  let A := ((N:ℝ)/r) * CN N
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ht0 : 0 < t := by linarith only [ht.1]
  have htu : 0 ≤ t * Article169.BQ06.u N r := by linarith only [(Article169.BQ06.window hn hr ht).1]
  have ha : 0 ≤ A := by unfold A; positivity
  have hd : 0 ≤ D := div_nonneg (sum_nonneg fun q _ => Article169.BQ06.weight_pos N r q) (Article169.R64A08.logpos hn hr).le
  have h : D * (0.99999999999999999998 * Article169.BQ06.u N r * log N) * (t * Article169.BQ06.u N r) ≤
      4.0000000000000000081 * (((N:ℝ)/r) * (CN N / log N)) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Article169.R64A08.logbounds hn hr).1 hd) htu).trans ?_
    rw [show D * log (Article169.R64A08.y N r) = (∑ q ∈ Icc 1 (N/r), weight N r q)
      from div_mul_cancel₀ _ (Article169.R64A08.logpos hn hr).ne']
    exact Article169.R64A08.mass hn he hr ht hb
  have hh := mul_le_mul_of_nonneg_right h hl.le
  rw [mul_assoc (4.0000000000000000081:ℝ),mul_assoc ((N:ℝ)/r), div_mul_cancel₀ _ hl.ne'] at hh
  refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (Article169.R64A08.compare hn hr))
    (by positivity : 0 ≤ t * log ((N:ℝ)/r)^2)).trans ?_
  rw [(Article169.R64A08.logs hn hr).2]
  change D * (t * (Article169.BQ06.u N r * log N)^2) ≤ 4.000000000000000008181 * A
  change _ ≤ 4.0000000000000000081 * A at hh
  linarith only [hh,ha]



private theorem quote {k : ℝ} (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (ht : 0.49 ≤ t ∧ t ≤ 0.5) (hb : uniform (t+0.0000000000000000001) (N/r+1))
    (hk : 4.000000000000000008181 ≤ k * t) :
    ((Q16.Q N r).card:ℝ) + BQ06.extra N r ≤ k * H N * Article169.R64A08.rowCost N r + 2 * Article169.R64A08.y N r := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ht0 : 0 < t := by linarith only [ht.1]
  have hp : 0 < log ((N:ℝ)/r) := (Article169.R64A08.logpos hn hr).trans_le (Article169.R64A08.logbounds hn hr).2
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hu : 0 < Article169.BQ06.u N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  apply sub_le_iff_le_add.mp
  apply le_of_mul_le_mul_right _ (show 0 < t * log ((N:ℝ)/r)^2 by positivity)
  refine (switch_bound hn he hr ht hb).trans ?_
  refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ ((N:ℝ)/r) * CN N)).trans_eq ?_
  rw [Article169.R64A08.cost_eq, (Article169.R64A08.logs hn hr).2, H]
  field_simp


def rate : ℝ := 0.499999999999999999899
def multiplier : ℝ := 8.000000000000000018
def allowance (N : ℕ) (s : Finset ℕ) := ∑ r ∈ s, BQ06.extra N r

private theorem active_sub (hn : threshold ≤ N) : main N ⊆ BE13.active N := by
  intro r hr
  exact mem_filter.mpr ⟨sub hr, (lt_trans
    (by norm_num [start,b170] : 0.411764013840016 < start) (lower hn hr)).not_ge⟩

theorem nonneg (hn : threshold ≤ N) {s : Finset ℕ} (hs : s ⊆ main N) :
    0 ≤ allowance N s := by
  refine sum_nonneg fun r hr ↦
    div_nonneg (sum_nonneg fun q _ ↦ Article169.BQ06.weight_pos N r q) ?_
  have h := sub (hs hr)
  exact (Article169.R64A08.logpos hn h).le.trans (Article169.R64A08.logbounds hn h).2

def needed (N : ℕ) := ∀ r ∈ main N, uniform (rate + 0.0000000000000000001) (N/r+1)

theorem on_subset (hn : threshold ≤ N) (he : Even N) (hv : needed N)
    {s : Finset ℕ} (hs : s ⊆ main N) :
    pairs N s + allowance N s ≤ multiplier * H N * cost N s + H N / 10^100 := by
  have h := sum_le_sum (s := s) fun r hr ↦
    quote hn he (sub (hs hr)) (t := rate) (k := multiplier) (by norm_num [rate])
      (hv r (hs hr)) (by norm_num [rate,multiplier])
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (hs.trans (active_sub hn)) ?_)
    (Article169.R64A08.ends hn)
  intro r _ _
  unfold Article169.R64A08.y
  positivity

theorem available : ∀ᶠ N : ℕ in atTop, needed N := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Article169.BQ06.bv
    (by norm_num [rate] : rate + 0.0000000000000000001 < 0.5))
  filter_upwards [eventually_ge_atTop (m^2)] with N hN r hr
  have h : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hN)
  exact hm _ (Nat.cast_le.mp (h.trans (Article169.BG06.scale (sub hr))))

/-- Lower bounds for the actual logarithmic Selberg levels. -/
theorem levels (hn : threshold ≤ N) :
    (∀ r ∈ low N, 0.28 - 1/10^100 ≤ log (L17.D N r 1) / log N) ∧
    (∀ r ∈ middle N, 0.265 - 1/10^100 ≤ log (L17.D N r 1) / log N) ∧
    (∀ r ∈ high N, 0.25 - 1/10^100 ≤ log (L17.D N r 1) / log N) := by
  have h (r : ℕ) (hr : r ∈ rows N) : (1-z N r)/2 - 1/10^100 ≤ log (L17.D N r 1) / log N :=
    (L17.log_scale hn hr le_rfl (by linarith only [Sector.at_tower hn])).1
  refine ⟨fun r hr ↦ ?_,fun r hr ↦ ?_,fun r hr ↦ ?_⟩
  · obtain ⟨hm,hu⟩ := mem_filter.mp hr
    linarith only [h r (sub hm),hu]
  · obtain ⟨hm,hu⟩ := mem_filter.mp hr
    linarith only [h r (sub (mem_filter.mp hm).1),hu]
  · have hm := sub (mem_filter.mp (mem_filter.mp hr).1).1
    linarith only [h r hm,upper hn hm]

private theorem part (hn : threshold ≤ N) (he : Even N) (hv : needed N)
    {s : Finset ℕ} (hs : s ⊆ main N) {a c : ℝ} (ha : cost N s ≤ a)
    (hc : 8.000000000000000018 * a + 1/10^100 ≤ c) :
    pairs N s + allowance N s ≤ c * H N := by
  have hh := (P13.hpos (above hn)).le
  have h := on_subset hn he hv hs
  unfold multiplier at h
  linarith only [h,mul_le_mul_of_nonneg_right ha hh,mul_le_mul_of_nonneg_right hc hh]

theorem three_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    pairs N (low N) + allowance N (low N) ≤ 1.60985623986455045184 * H N ∧
    pairs N (middle N) + allowance N (middle N) ≤ 1.77676729672582230878 * H N ∧
    pairs N (high N) + allowance N (high N) ≤ 1.86681487209499654884 * H N := by
  filter_upwards [eventually_ge_atTop threshold,available] with N hn hv he
  obtain ⟨a,b,c⟩ := three_costs hn
  have hs : rest N ⊆ main N := filter_subset _ _
  exact ⟨part hn he hv (filter_subset _ _) a (by norm_num),
    part hn he hv ((filter_subset _ _).trans hs) b (by norm_num),
    part hn he hv ((filter_subset _ _).trans hs) c (by norm_num)⟩

/-- The two discarded ends, the diagonal and the nonnegative outside-pair
mass are accounted for on the same side. -/
theorem eventual_charged : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + (Q06.diagonal N).card + allowance N (main N) ≤
      5.253438408685369309445 * H N := by
  filter_upwards [eventually_ge_atTop threshold,available] with N hn hv he
  have hh := P13.hpos (above hn)
  have h := on_subset hn he hv (Subset.refl (main N))
  unfold multiplier at h
  linarith only [h,hh,covered hn,Q06.bound hn,
    mul_le_mul_of_nonneg_right (combined_cost hn) hh.le]

/-- Comparison of the uncredited numerical bounds. This does not compare
the auxiliary row credits pointwise with those of R70A09. -/
theorem improved : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + (Q06.diagonal N).card + 10.66 * (H N / log N) ≤
      5.253438408685369309446 * H N ∧
    5.253438408685369309446 * H N < 5.253438408685369310711 * H N := by
  filter_upwards [eventually_ge_atTop threshold,eventual_charged] with N hn h he
  have hh := P13.hpos (above hn)
  have h₁ := div_le_div_of_nonneg_left hh.le (by norm_num : (0:ℝ)<10^240) (K15.huge hn)
  constructor <;> linarith only [hh,h₁,h he,nonneg hn (Subset.refl (main N))]

theorem excluded : ∀ᶠ N : ℕ in atTop, Even N →
    (B b170 N:ℝ) + allowance N (main N) < 5.253438408685369309446 * H N := by
  filter_upwards [eventually_ge_atTop threshold,eventual_charged] with N hn h he
  linarith only [h he,(OffDiagonal.sandwich hn).2,P13.hpos (above hn),
    Nat.cast_nonneg (α := ℝ) (Q06.diagonal N).card]

/-- The V16 level and U18 fee calculation gives no saving on the target pairs. -/
theorem fixed_weight {q : ℕ} (hn : threshold ≤ N) (hr : r ∈ rows N) (hq : q ∈ Q16.Q N r) :
    Angle.pay (Pricing.charge N) (r*q) = 0 ∧ V17.positive N (r*q) = 18 ∧
    U20.residual N (r*q) = 18 :=
  Next75A09.no_fee hn (V15.strict_support (mem_filter.mp hr).1 hq).2.1

/-! Put back the original exponent intervals, including points between
0.411764 and the sharper product threshold. -/
def initial (N : ℕ) := (rows N).filter fun p ↦ z N p < 0.411764
def firstBand (N : ℕ) := (rows N).filter fun p ↦ 0.411764 ≤ z N p ∧ z N p ≤ 0.44
def secondBand (N : ℕ) := (rows N).filter fun p ↦ 0.44 < z N p ∧ z N p ≤ 0.47
def thirdBand (N : ℕ) := (rows N).filter fun p ↦ 0.47 < z N p ∧ z N p ≤ 0.5

theorem partition (hn : threshold ≤ N) :
    (OffDiagonal.count N:ℝ) = pairs N (initial N) + pairs N (firstBand N) +
      pairs N (secondBand N) + pairs N (thirdBand N) := by
  rw [U15.count_eq,Nat.cast_sum]
  simp only [pairs,initial,firstBand,secondBand,thirdBand,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have h := upper hn hp
  rcases lt_or_ge (z N p) 0.411764 with a|a
  · simp [a,a.not_ge,show ¬ (0.44:ℝ) < z N p by linarith,
      show ¬ (0.47:ℝ) < z N p by linarith]
  rcases le_or_gt (z N p) 0.44 with b|b
  · simp [a.not_gt,a,b,b.not_gt,show ¬ (0.47:ℝ) < z N p by linarith]
  rcases le_or_gt (z N p) 0.47 with c|c
  · simp [a.not_gt,b.not_ge,b,c,c.not_gt]
  · simp [a.not_gt,b.not_ge,c.not_ge,c,h]

theorem outside (hn : threshold ≤ N) :
    pairs N (rows N \ main N) ≤ 2 * (H N / 10^150) := by
  have h := covered hn
  rw [U15.count_eq,Nat.cast_sum] at h
  unfold pairs at h ⊢
  rw [sum_sdiff_eq_sub sub]
  linarith only [h]

private theorem inside (hn : threshold ≤ N) {s t : Finset ℕ} (hs : s ⊆ rows N)
    (ht : ∀ p ∈ s, p ∈ main N → p ∈ t) :
    pairs N s ≤ pairs N t + 2 * (H N / 10^150) := by
  have hu : s ⊆ t ∪ (rows N \ main N) := by
    intro p hp
    by_cases h : p ∈ main N
    · exact mem_union_left _ (ht p hp h)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hs hp,h⟩)
  refine le_trans ?_ (add_le_add le_rfl (outside hn))
  unfold pairs
  refine (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ ↦ Nat.cast_nonneg _)).trans ?_
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- The error here is a common budget, charged once across all rows. -/
theorem restore (hn : threshold ≤ N) :
    pairs N (initial N) ≤ 2 * (H N / 10^150) ∧
    pairs N (firstBand N) ≤ pairs N (low N) + 2 * (H N / 10^150) ∧
    pairs N (secondBand N) ≤ pairs N (middle N) + 2 * (H N / 10^150) ∧
    pairs N (thirdBand N) ≤ pairs N (high N) + 2 * (H N / 10^150) := by
  have hs : initial N ⊆ rows N \ main N := by
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨h,fun hm ↦ hp.not_ge
      ((by norm_num [start,b170] : 0.411764 ≤ start).trans (lower hn hm).le)⟩
  refine ⟨(sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Nat.cast_nonneg _)).trans
    (outside hn),inside hn (filter_subset _ _) ?_,inside hn (filter_subset _ _) ?_,
    inside hn (filter_subset _ _) ?_⟩
  · exact fun _ hp hm ↦ mem_filter.mpr ⟨hm,(mem_filter.mp hp).2.2⟩
  · intro p hp hm
    obtain ⟨_,a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,a.not_ge⟩,b⟩
  · intro p hp hm
    have a := (mem_filter.mp hp).2.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,by linarith only [a]⟩,a.not_ge⟩

theorem raw_finite (hn : threshold ≤ N) (he : Even N) :
    pairs N (firstBand N) ≤ 3.2197124797291009013 * H N ∧
    pairs N (secondBand N) ≤ 3.5535345934516446149 * H N ∧
    pairs N (thirdBand N) ≤ 3.7336297441899930949 * H N := by
  obtain ⟨_,a,b,c⟩ := restore hn
  obtain ⟨x,y,w⟩ := three_finite hn he
  exact ⟨by linarith only [a,x,P13.hpos (above hn)],by linarith only [b,y,P13.hpos (above hn)],
    by linarith only [c,w,P13.hpos (above hn)]⟩

theorem raw_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    pairs N (firstBand N) ≤ 1.6098562398645504519 * H N ∧
    pairs N (secondBand N) ≤ 1.7767672967258223088 * H N ∧
    pairs N (thirdBand N) ≤ 1.8668148720949965489 * H N := by
  filter_upwards [eventually_ge_atTop threshold,three_eventual] with N hn h he
  obtain ⟨_,a,b,c⟩ := restore hn
  obtain ⟨x,y,w⟩ := h he
  have hs : rest N ⊆ main N := filter_subset _ _
  have ha := nonneg hn (show low N ⊆ main N from filter_subset _ _)
  have hb := nonneg hn (show middle N ⊆ main N from (filter_subset _ _).trans hs)
  have hc := nonneg hn (show high N ⊆ main N from (filter_subset _ _).trans hs)
  exact ⟨by linarith only [a,x,ha,P13.hpos (above hn)],
    by linarith only [b,y,hb,P13.hpos (above hn)],by linarith only [c,w,hc,P13.hpos (above hn)]⟩

#print axioms levels
#print axioms three_costs
#print axioms three_finite
#print axioms finite_charged
#print axioms finite
#print axioms three_eventual
#print axioms eventual_charged
#print axioms improved
#print axioms excluded
#print axioms fixed_weight
#print axioms partition
#print axioms restore
#print axioms raw_finite
#print axioms raw_eventual
end Article169.A76N09
