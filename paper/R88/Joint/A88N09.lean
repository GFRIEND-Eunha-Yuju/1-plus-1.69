import Close87
import C86N09
import A86N05
import C86N06
import C86N19

/-! Absolute weighted volume bound for the switched rough tail. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A88N09
open Finset Real Charge55
open C86N09 (anchors panel part price)
open V04 (size)
open private Article169.BE13.cut Article169.BE13.cut_mem Article169.BE13.w from Route56.E13
open private Article169.A86N05.logs_le from A86N05
local notation "ω" => Article169.BE13.w
variable {N r p q m j : ℕ} {S : Finset ℕ} {a b x : ℝ}

theorem ln (hn : threshold ≤ N) : 0 < log N := by linarith only [Sector.at_tower hn]
theorem npos (hn : threshold ≤ N) : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
theorem wn (N p : ℕ) : 0 ≤ ω N p :=
  div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) (log_natCast_nonneg N)
theorem weq (N p : ℕ) : ω N p = size N p / p := by
  unfold Article169.BE13.w V04.size
  ring

/-- Log-weighted Mertens measure, also for incomplete subintervals. -/
theorem mass (hn : threshold ≤ N) (ha : 0 ≤ a) (hab : a ≤ b)
    (hs : ∀ p ∈ S, p.Prime ∧ a < size N p ∧ size N p ≤ b) :
    (∑ p ∈ S, ω N p) ≤ b-a+0.000000001 := by
  have hL := ln hn
  have h0 := mul_nonneg ha hL.le
  have h1 := mul_le_mul_of_nonneg_right hab hL.le
  have hsub : S ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N a := by
    intro p hp
    obtain ⟨h,hp1,hp2⟩ := hs p hp
    rw [mem_sdiff,Article169.BE13.cut_mem h,Article169.BE13.cut_mem h]
    exact ⟨(div_le_iff₀ hL).mp hp2,not_le.mpr ((lt_div_iff₀ hL).mp hp1)⟩
  have hm : Article169.BE13.cut N a ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr h1))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => wn N p)).trans ?_
  rw [sum_sdiff_eq_sub hm]
  simp only [Article169.BE13.w,← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (a*log N)) / log N ≤ _
  rw [div_le_iff₀ hL]
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans h1)).2,Sector.at_tower hn]

theorem rising (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b)
    (hs : ∀ p ∈ S, p.Prime ∧ a < size N p ∧ size N p ≤ b) :
    ∑ p ∈ S, ω N p * (size N p - a) ≤ (b-a)^2/2 + 0.000000002*(b-a) := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty]; nlinarith only [hab,sq_nonneg (b-a)]
    obtain ⟨p,hp,hmin⟩ := s.exists_min_image (size N) hne
    have lo := (hs p hp).2.1
    have hi := (hs p hp).2.2
    have hh : ∀ q ∈ s.erase p, q.Prime ∧ size N p < size N q ∧ size N q ≤ b := by
      intro q hq
      obtain ⟨hnq,hq⟩ := mem_erase.mp hq
      refine ⟨(hs q hq).1,lt_of_le_of_ne (hmin q hq) ?_,(hs q hq).2.2⟩
      intro h
      unfold V04.size at h
      apply hnq
      have he := (div_left_inj₀ (ln hn).ne').mp h
      exact Nat.cast_injective (R:=ℝ) ((log_injOn_pos
        (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (hs p hp).1.pos)) (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (hs q hq).1.pos)) he).symm)
    have h := ih (s.erase p) (erase_ssubset hp) (ha.trans lo.le) hi hh
    have htail := mass hn (S:=s) (a:=size N p-0.000000001) (b:=b)
      (by linarith) (by linarith) (fun q hq => ⟨(hs q hq).1,
        by linarith only [hmin q hq],(hs q hq).2.2⟩)
    have hm := mul_le_mul_of_nonneg_right htail (sub_nonneg.mpr lo.le)
    have heq : (∑ q ∈ s, ω N q * (size N q - a)) =
        (∑ q ∈ s.erase p, ω N q * (size N q - size N p)) + (∑ q ∈ s, ω N q) * (size N p-a) := by
      rw [← add_sum_erase s _ hp,← add_sum_erase s (ω N) hp,add_mul,sum_mul,add_comm _ (ω N p * _ + _),
        add_assoc,← sum_add_distrib]
      exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)
    rw [heq]
    linarith only [h,hm,sq_nonneg (size N p-a)]

theorem falling (hn : threshold ≤ N) (ha : 0 ≤ a) (hab : a ≤ b)
    (hs : ∀ p ∈ S, p.Prime ∧ a < size N p ∧ size N p ≤ b) :
    ∑ p ∈ S, ω N p * (b - size N p) ≤ (b-a)^2/2 + 0.000000001*(b-a) := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty]; nlinarith only [hab,sq_nonneg (b-a)]
    obtain ⟨p,hp,hmax⟩ := s.exists_max_image (size N) hne
    have lo := (hs p hp).2.1
    have hi := (hs p hp).2.2
    have h := ih (s.erase p) (erase_ssubset hp) lo.le (fun q hq =>
      ⟨(hs q (mem_of_mem_erase hq)).1,(hs q (mem_of_mem_erase hq)).2.1,hmax q (mem_of_mem_erase hq)⟩)
    have htail := mass hn (S:=s) ha lo.le (fun q hq => ⟨(hs q hq).1,
      (hs q hq).2.1,hmax q hq⟩)
    have hm := mul_le_mul_of_nonneg_right htail (sub_nonneg.mpr hi)
    have heq : (∑ q ∈ s, ω N q * (b-size N q)) =
        (∑ q ∈ s.erase p, ω N q * (size N p - size N q)) + (∑ q ∈ s, ω N q) * (b-size N p) := by
      rw [← add_sum_erase s _ hp,← add_sum_erase s (ω N) hp,add_mul,sum_mul,add_comm _ (ω N p * _ + _),
        add_assoc,← sum_add_distrib]
      exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)
    rw [heq]
    linarith only [h,hm,sq_nonneg (b-size N p)]


/-- The last prime can have exponent below one half. -/
theorem prime_row (hn : threshold ≤ N) (hx : 0 < x) (hxN : 0.2 * log N ≤ log x)
    (hs : ∀ p ∈ S, p.Prime ∧ 0.2 * log N ≤ log p ∧ (p:ℝ) ≤ x) :
    (S.card:ℝ) * log x ≤ 1.000001 * x := by
  have hh : ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ x := fun p hp => ⟨(hs p hp).1,(hs p hp).2.2⟩
  have hl := K15.huge hn
  have hL := ln hn
  have hy : 10^38 ≤ log x := by linarith only [hl,hxN]
  have h2 : 2 ≤ x := by linarith only [hy,log_le_sub_one_of_pos hx]
  have ht : (∑ p ∈ S, log p) ≤ 1.0000001 * x := by
    have h3 : log x ≤ log x ^ 14 := le_self_pow₀ (by linarith only [hy]) (by decide)
    have he : 2 * x / log x ^ 14 ≤ 0.0000001 * x := by
      rw [div_le_iff₀ (by linarith only [hy,h3])]
      linarith only [mul_le_mul_of_nonneg_left (hy.trans h3) hx.le,hx]
    linarith only [Article169.A86N05.logs_le hh,(abs_le.mp (A81N11.theta_fourteen h2 hy)).2,he]
  have hd : 0.2 * log N * (∑ p ∈ S, (log x - log p)) ≤ 2*x := by
    rw [mul_sum]
    refine (sum_le_sum ?_).trans (A86N05.deficit hx hh)
    intro p hp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hs p hp).2.1
      (sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (hh p hp).1.pos) (hh p hp).2))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hd
  apply le_of_mul_le_mul_left _ hL
  linarith only [hd,mul_le_mul_of_nonneg_left ht hL.le,mul_le_mul_of_nonneg_right hl hx.le,hx]

theorem anchor_bounds (hn : threshold ≤ N) (hr : r ∈ anchors N) :
    0.087032 < size N r ∧ size N r ≤ 0.105 := by
  have hn0 := npos hn
  have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr (C86N09.anchor_prime hr).pos
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  have hh : (N:ℝ)^(0.087032:ℝ) < r := (Nat.floor_lt (by positivity)).mp h1
  have hh' : (r:ℝ) ≤ (N:ℝ)^(0.105:ℝ) := (Nat.le_floor_iff (by positivity)).mp h2
  rw [← log_lt_log_iff (by positivity) hr0,log_rpow hn0] at hh
  rw [← log_le_log_iff hr0 (by positivity),log_rpow hn0] at hh'
  exact ⟨(lt_div_iff₀ (ln hn)).mpr hh,(div_le_iff₀ (ln hn)).mpr hh'⟩

theorem anchor_mass (hn : threshold ≤ N) :
    ∑ r ∈ anchors N, (r:ℝ)⁻¹ ≤ 0.18769 := by
  have hlog : log ((0.10500001:ℝ)/0.087032) + 1/10^12 ≤ 0.18769 := by
    rw [← le_sub_iff_add_le, log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [sum_range_succ,Nat.factorial]
  have hs : anchors N ⊆ primes (Cut.z N 0.10500001) \ primes (Cut.z N 0.087032) := by
    intro r hr
    have hp := C86N09.anchor_prime hr
    have hr0 : (0:ℝ)<r := Nat.cast_pos.mpr hp.pos
    have hn0 := npos hn
    obtain ⟨lo,hi⟩ := anchor_bounds hn hr
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr ?_),hp⟩,?_⟩
    · rw [← log_lt_log_iff hr0 (by positivity),log_rpow hn0]
      linarith only [(div_le_iff₀ (ln hn)).mp hi,ln hn]
    intro h
    have hu : (r:ℝ) < (N:ℝ)^(0.087032:ℝ) := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1)
    rw [← log_lt_log_iff hr0 (by positivity),log_rpow hn0] at hu
    exact hu.not_ge ((lt_div_iff₀ (ln hn)).mp lo).le
  refine le_trans ?_ ((BL09.interval_sharp hn (by norm_num) (by norm_num)).trans hlog)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun r hr _ =>
    one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast
      (mem_filter.mp (mem_sdiff.mp hr).1).2.one_lt.le))))
  refine sum_le_sum fun r hr => ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast
    (C86N09.anchor_prime hr).one_lt)) (sub_le_self _ zero_le_one)

def ramp (s : ℝ) := min 0.18 ((s-0.24356)/0.283)
theorem ramp_nn (h : 0.24356 < x) : 0 ≤ ramp x :=
  le_min (by norm_num) (div_nonneg (sub_nonneg.mpr h.le) (by norm_num))

def g (s : ℝ) := 1.000001 * ramp s / (0.895-s)

theorem low_g (hl : 0.24356 < x) (hu : x ≤ 0.2945) :
    g x ≤ x * (22.29*(x-0.24356)) := by
  have h : 0.1586 ≤ x*(0.895-x) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl.le) (show 0 ≤ 0.895-0.24356-x by linarith)]
  have h' : 1.000001 / 0.283 ≤ 22.29 * (x*(0.895-x)) := by linarith only [h]
  rw [g,div_le_iff₀ (by linarith : 0 < 0.895-x)]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
    (by rw [← mul_div_assoc, div_le_iff₀ (by norm_num : (0:ℝ) < 0.283)]; linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hl.le),hl])

/-- An interval majorant retains both first moments of Mertens measure. -/
def Bound (N : ℕ) (f : ℝ → ℝ) (a b u : ℝ) : Prop :=
  ∀ {S : Finset ℕ}, (∀ p ∈ S, p.Prime ∧ a < size N p ∧ size N p ≤ b) →
    (∑ p ∈ S, f (size N p) / p) ≤ u

theorem combine {f : ℝ → ℝ} {u v t d : ℝ}
    (hl : Bound N f a t u) (hr : Bound N f t b v) (h : u+v ≤ d) : Bound N f a b d := by
  intro S hs
  rw [← sum_filter_add_sum_filter_not S (fun p => size N p ≤ t)]
  refine (add_le_add (hl ?_) (hr ?_)).trans h
  · exact fun p hp => ⟨(hs p (mem_filter.mp hp).1).1,(hs p (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩
  · exact fun p hp => ⟨(hs p (mem_filter.mp hp).1).1,lt_of_not_ge (mem_filter.mp hp).2,
      (hs p (mem_filter.mp hp).1).2.2⟩

theorem affine (hn : threshold ≤ N) {f : ℝ → ℝ} {u : ℝ} (c d e : ℝ)
    (ha : 0.01 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : ∀ x, a < x → x ≤ b → f x ≤ x * (c + d*(x-a) + e*(b-x)))
    (hu : c*(b-a+0.000000001) + d*((b-a)^2/2+0.000000002*(b-a)) +
      e*((b-a)^2/2+0.000000001*(b-a)) ≤ u) : Bound N f a b u := by
  intro S hs
  have ha0 : 0 ≤ a := by linarith
  refine le_trans ?_ ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mass hn ha0 hab hs) hc)
    (mul_le_mul_of_nonneg_left (rising hn ha hab hs) hd))
      (mul_le_mul_of_nonneg_left (falling hn ha0 hab hs) he)).trans hu)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [weq]
  exact (div_le_div_of_nonneg_right (hf _ (hs p hp).2.1 (hs p hp).2.2)
    (Nat.cast_nonneg p)).trans_eq (by ring)

/-- Keep the actual upper endpoint (1-u)/2 of the smaller prime. -/
theorem envelope (hn : threshold ≤ N) {u : ℝ} (hu : 0.087032 < u) (hu' : u ≤ 0.105) :
    Bound N g 0.24356 ((1-u)/2) (0.18011-0.449*(u-0.087032)) := by
  have h1 : Bound N g 0.24356 0.26903 0.007231 := by
    refine affine hn 0 22.29 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    intro x hx hy
    simpa using low_g hx (by linarith)
  have h2 : Bound N g 0.26903 0.2945 0.020435 := by
    refine affine hn (21*0.02547) 21 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    intro x hx hy
    have h : 0.1684 ≤ x*(0.895-x) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ 0.895-0.26903-x by linarith)]
    rw [g,div_le_iff₀ (by linarith : 0 < 0.895-x)]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < 0.283)]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ x-0.24356 by linarith),hx]
  have h3 : Bound N g 0.2945 0.37 0.073438 := by
    refine affine hn 0.927 0 1.21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    intro x hx hy
    have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hy))
      (show 0 ≤ 0.927+1.21*(0.895-0.2945)-1.21*x by linarith)
    rw [g,div_le_iff₀ (by linarith : 0 < 0.895-x)]
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans ?_
    linarith only [hp,hx,hy]
  have h4 : Bound N g 0.37 ((1-u)/2) (0.078987-0.449*(u-0.087032)) := by
    refine affine hn (0.8993+0.324*(0.456484-(1-u)/2)) 0 0.324
      (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) ?_ ?_
    · intro x hx hy
      have hb : x ≤ 0.456484 := by linarith
      have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hb))
        (show 0 ≤ 0.8993+0.324*(0.895-0.37)-0.324*x by linarith)
      rw [g,div_le_iff₀ (by linarith : 0 < 0.895-x)]
      refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans ?_
      linarith only [hp,hx,hb]
    · linarith only [sq_nonneg (u-0.087032),hu]
  intro S hs
  exact combine (d:=0.18011-0.449*(u-0.087032)) (combine h1 h2 (d:=0.027666) (by norm_num))
    (combine h3 h4 (d:=0.152425-0.449*(u-0.087032)) (by linarith)) (by linarith) hs

def shrink (u : ℝ) := 1 - 1.49*(0.105-u)
def gh (u s : ℝ) := 1.000001*ramp s/(1-u-s)

theorem adjusted (hn : threshold ≤ N) {u : ℝ} (hu : 0.087032 < u) (hu' : u ≤ 0.105) :
    Bound N (gh u) 0.24356 ((1-u)/2) 0.17529 := by
  intro S hs
  have h0 : 0 ≤ shrink u := by unfold shrink;linarith
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (envelope hn hu hu' hs) h0).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,hx,hy⟩ := hs p hp
    have h : 1 / (1-u-size N p) ≤ shrink u / (0.895-size N p) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith),shrink]
      linarith only [mul_nonneg (sub_nonneg.mpr hu')
        (show 0 ≤ 1-1.49*(1-u-size N p) by linarith)]
    have ht := mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.000001) (ramp_nn hx))
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold gh g
    convert ht using 1 <;> ring
  · unfold shrink
    linarith only [hu,sq_nonneg (u-0.087032)]

def width (x : ℝ) := min 0.62 (17.55*(0.304324-x))
def tri (x : ℝ) := ramp x * width x
theorem triple_mass (hn : threshold ≤ N) : Bound N tri 0.24356 0.304323 0.0089 := by
  have h1 : Bound N tri 0.24356 0.26903 0.002924 := by
    refine affine hn 0 9.01 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    intro x hx hy
    have hnw : 0 ≤ width x := le_min (by norm_num) (by linarith)
    have hnr : 0 ≤ (x-0.24356)/0.283 := div_nonneg (by linarith) (by norm_num)
    unfold tri ramp width
    unfold width at hnw
    refine (mul_le_mul (min_le_right 0.18 _) (min_le_left _ _) hnw hnr).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<0.283)]
    linarith only [hx,sq_nonneg (x-0.24356)]
  have h2 : Bound N tri 0.26903 0.2945 0.0054 := by
    refine affine hn 0.212 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    intro x hx hy
    have hnw : 0 ≤ width x := le_min (by norm_num) (by linarith)
    have hnr : 0 ≤ (x-0.24356)/0.283 := div_nonneg (by linarith) (by norm_num)
    unfold tri ramp width
    unfold width at hnw
    refine (mul_le_mul (min_le_right 0.18 _) (min_le_right _ _) hnw hnr).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ)<0.283)]
    linarith only [hx,hy,sq_nonneg (x-0.27223)]
  have h3 : Bound N tri 0.2945 0.304323 0.00052 := by
    refine affine hn 0.000011 0 10.74 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    intro x hx hy
    have hnw : 0 ≤ width x := le_min (by norm_num) (by linarith)
    unfold tri ramp width
    unfold width at hnw
    refine (mul_le_mul (min_le_left _ ((x-0.24356)/0.283)) (min_le_right _ _) hnw (by norm_num : (0:ℝ) ≤ 0.18)).trans ?_
    linarith only [hx,hy,mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hy)]
  intro S hs
  exact combine (d:=0.0089) h1 (combine h2 h3 (d:=0.00592) (by norm_num)) (by norm_num) hs



#print axioms adjusted

theorem middle_mass (hn : threshold ≤ N) (hx : 0.24356 < x) (hx' : x ≤ 0.304323)
    (hs : ∀ q ∈ S, q.Prime ∧ x < size N q ∧ 0.53806 < x + size N q ∧
      x + 2 * size N q ≤ 0.912968) :
    (∑ q ∈ S, 1.000001 / (0.895-x-size N q) / q) ≤ width x := by
  let a := max x (0.53806-x)
  let b := (0.912970-x)/2
  have hab : a ≤ b := max_le (by unfold b; linarith) (by unfold b; linarith)
  have ha : 0.269 ≤ a := by
    unfold a
    linarith only [le_max_left x (0.53806-x),le_max_right x (0.53806-x)]
  have hb : b ≤ 0.335 := by unfold b; linarith
  have hw : b - a ≤ 0.05297 := by
    unfold a b
    linarith only [le_max_left x (0.53806-x),le_max_right x (0.53806-x)]
  have hf : ∀ q ∈ S, q.Prime ∧ a < size N q ∧ size N q ≤ b := by
    intro q hq
    obtain ⟨h1,h2,h3,h4⟩ := hs q hq
    exact ⟨h1,max_lt h2 (by linarith),by unfold b;linarith⟩
  have he : ∑ q ∈ S, 1.000001 / (0.895-x-size N q) / q ≤ 11.7 * ∑ q ∈ S, ω N q := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    have h1 := ha.trans (hf q hq).2.1.le
    have h2 := (hf q hq).2.2.trans hb
    have h3 : 1.000001 / (0.895-x-size N q) ≤ 11.7 * size N q := by
      rw [div_le_iff₀ (by linarith)]
      linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
        mul_nonneg (sub_nonneg.mpr hx') (le_trans (by norm_num) h1),h1,h2]
    rw [weq]
    exact (div_le_div_of_nonneg_right h3 (Nat.cast_nonneg q)).trans_eq (by ring)
  have hm := mass hn (by linarith) hab hf
  refine le_min (by linarith only [he,hm,hw]) ?_
  have hba : b-a ≤ (0.912970-x)/2-x := sub_le_sub_left (le_max_left _ _) _
  linarith only [he,hm,hba]


#print axioms triple_mass
#print axioms middle_mass

abbrev Entry := ℕ × ℕ
variable {T : Finset Entry} {k : ℕ} {v : ℝ}
def unit (N r : ℕ) := (N:ℝ) / log N * (r:ℝ)⁻¹
theorem unit_nn (N r : ℕ) : 0 ≤ unit N r :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) (by positivity)

theorem last (hn : threshold ≤ N) (hr : r ∈ anchors N) {c : ℝ} (hlo : size N r ≤ c) (hhi : c ≤ 0.105) (hk : 0 < k)
    (hs : size N k ≤ 0.695) (hv : 0 ≤ v) (Q : Entry → ℕ)
    (ht : ∀ e ∈ T, e.1 = r ∧ e.2 = k * Q e ∧ r * e.2 ≤ N ∧
      (Q e).Prime ∧ 0.24356 < size N (Q e) ∧ price N e.2 ≤ v) :
    (∑ e ∈ T, price N e.2) ≤ unit N r * (1.000001 * v / (1-c - size N k) / k) := by
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (C86N09.anchor_prime hr).pos
  have hk0 : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hn0 := npos hn
  have hl := ln hn
  let X := (N:ℝ) / (r*k)
  have hx : 0 < X := by unfold X; positivity
  have hlog : (1-c - size N k)*log N ≤ log X := by
    rw [show X = (N:ℝ) / (r*k) from rfl, log_div hn0.ne' (by positivity),
      log_mul hr0.ne' hk0.ne',sub_mul,V04.size,div_mul_cancel₀ _ hl.ne']
    linarith only [(div_le_iff₀ hl).mp hlo]
  have hcount := prime_row hn (S:=T.image Q) hx
    (by linarith only [hlog,mul_le_mul_of_nonneg_right hs hl.le,mul_le_mul_of_nonneg_right hhi hl.le]) (by
      intro q hq
      obtain ⟨e,he,rfl⟩ := mem_image.mp hq
      obtain ⟨_,h2,h3,h4,h5,_⟩ := ht e he
      rw [h2,← Nat.mul_assoc] at h3
      refine ⟨h4,by linarith only [(lt_div_iff₀ hl).mp h5,hl],?_⟩
      rw [show X = (N:ℝ)/(r*k) from rfl,le_div_iff₀ (by positivity),mul_comm]
      exact_mod_cast h3)
  have hi : Set.InjOn Q T := by
    intro x hx y hy he
    exact Prod.ext ((ht x hx).1.trans (ht y hy).1.symm)
      ((ht x hx).2.1.trans (by rw [he,← (ht y hy).2.1]))
  rw [card_image_of_injOn hi] at hcount
  have hc : (T.card:ℝ) ≤ 1.000001 * X / ((1-c - size N k)*log N) := by
    rw [le_div_iff₀ (mul_pos (by linarith) hl)]
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans hcount
  refine (sum_le_sum (s:=T) (g:=fun _ => v) (fun e he => (ht e he).2.2.2.2.2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hz : 0 < 1-c-size N k := by linarith
  exact (mul_le_mul_of_nonneg_right hc hv).trans_eq (by unfold X unit; field_simp)

theorem s_mul (N : ℕ) (hp : 0 < p) (hq : 0 < q) :
    size N (p*q) = size N p + size N q := by
  simp only [V04.size,Nat.cast_mul,log_mul (Nat.cast_pos.mpr hp).ne' (Nat.cast_pos.mpr hq).ne',add_div]

theorem s_lt (hn : threshold ≤ N) (hp : p.Prime) (h : p < q) : size N p < size N q :=
  div_lt_div_of_pos_right (log_lt_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_lt.mpr h)) (ln hn)

theorem total_size (hn : threshold ≤ N) (hr : r ∈ anchors N) (hm : 0 < m) (h : r*m ≤ N) :
    size N m ≤ 0.912968 := by
  have hx : size N (r*m) ≤ 1 := (div_le_one (ln hn)).mpr
    (log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (C86N09.anchor_prime hr).pos hm)) (Nat.cast_le.mpr h))
  rw [s_mul _ (C86N09.anchor_prime hr).pos hm] at hx
  linarith only [hx,(anchor_bounds hn hr).1]

theorem price_le {e : Entry} (he : e ∈ panel N j) (hp : p ∈ e.2.primeFactors) :
    price N e.2 ≤ ramp (size N p) := by
  have hs := (mem_filter.mp he).2.2.1 p hp
  have h : Base57.pay N p ≤ ∑ q ∈ e.2.primeFactors, Base57.pay N q :=
    single_le_sum (f:=Base57.pay N) (fun _ _ => le_max_left _ _) hp
  have h1 : 0 ≤ Base57.pay N p := le_max_left _ _
  have h2 : 0.2945-size N p ≤ Base57.pay N p := le_max_right _ _
  refine max_le (ramp_nn hs) (le_min ?_ ?_)
  · exact sub_le_self _ (div_nonneg (h1.trans h) (by norm_num))
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)]
  linarith only [h,h2]

#print axioms last

private theorem two {s : Finset ℕ} (h : s.card = 2) :
    ∃ p q : ℕ, p < q ∧ s = {p,q} := by
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne hpq with h|h
  · exact ⟨p,q,h,rfl⟩
  exact ⟨q,p,h,by ext; simp [or_comm]⟩

private theorem three {s : Finset ℕ} (h : s.card = 3) :
    ∃ p q t : ℕ, p < q ∧ q < t ∧ s = {p,q,t} := by
  obtain ⟨p,hp,hmin⟩ := s.exists_min_image id (card_pos.mp (by omega))
  have hc : (s.erase p).card = 2 := by rw [card_erase_of_mem hp,h]
  obtain ⟨q,t,hqt,he⟩ := two hc
  have hq : q ∈ s.erase p := by simp [he]
  have hqp := mem_erase.mp hq
  exact ⟨p,q,t,lt_of_le_of_ne (hmin q hqp.2) hqp.1.symm,hqt,
    (insert_erase hp).symm.trans (by rw [he])⟩

structure Duo (N r : ℕ) (e : Entry) (p t : ℕ) : Prop where
  rfl1 : e.1 = r
  prod : e.2 = p*t
  cut : r*e.2 ≤ N
  pp : p.Prime
  tp : t.Prime
  lp : 0.24356 < size N p
  up : size N p ≤ (1-size N r)/2
  lt' : 0.24356 < size N t
  pay : price N e.2 ≤ ramp (size N p)

theorem duo (hn : threshold ≤ N) (hr : r ∈ anchors N)
    {e : Entry} (he : e ∈ panel N 2) (hf : e.1 = r) : ∃ p t, Duo N r e p t := by
  obtain ⟨hx,hc,hl,_⟩ := mem_filter.mp he
  obtain ⟨hb,hx⟩ := mem_filter.mp hx
  have hsq := (mem_filter.mp (mem_product.mp hb).2).2.1
  obtain ⟨p,t,hpt,heq⟩ := two hc
  have hp : p ∈ e.2.primeFactors := by simp [heq]
  have ht : t ∈ e.2.primeFactors := by simp [heq]
  have pp := Nat.prime_of_mem_primeFactors hp
  have tp := Nat.prime_of_mem_primeFactors ht
  have he' : e.2 = p*t := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [heq,prod_insert (by simp [hpt.ne]),prod_singleton] at h
    exact h.symm
  rw [hf] at hx
  refine ⟨p,t,hf,he',hx,pp,tp,hl _ hp,?_,hl _ ht,price_le he hp⟩
  rw [he'] at hx
  have h := total_size hn hr (Nat.mul_pos pp.pos tp.pos) hx
  rw [s_mul _ pp.pos tp.pos] at h
  have h1 : size N (r*(p*t)) ≤ 1 := (div_le_one (ln hn)).mpr (log_le_log
    (Nat.cast_pos.mpr (Nat.mul_pos (C86N09.anchor_prime hr).pos (Nat.mul_pos pp.pos tp.pos)))
    (Nat.cast_le.mpr hx))
  rw [s_mul _ (C86N09.anchor_prime hr).pos (Nat.mul_pos pp.pos tp.pos),s_mul _ pp.pos tp.pos] at h1
  linarith only [h1,s_lt hn pp hpt]

structure Trio (N r : ℕ) (e : Entry) (p q t : ℕ) : Prop where
  rfl1 : e.1 = r
  prod : e.2 = (p*q)*t
  cut : r*e.2 ≤ N
  pp : p.Prime
  qp : q.Prime
  tp : t.Prime
  lp : 0.24356 < size N p
  up : size N p ≤ 0.304323
  pq : size N p < size N q
  lo : 0.53806 < size N p + size N q
  hi : size N p + 2 * size N q ≤ 0.912968
  lt' : 0.24356 < size N t
  pay : price N e.2 ≤ ramp (size N p)

theorem trio (hn : threshold ≤ N) (hr : r ∈ anchors N)
    {e : Entry} (he : e ∈ panel N 3) (hf : e.1 = r) : ∃ p q t, Trio N r e p q t := by
  obtain ⟨hx,hc,hl,hd⟩ := mem_filter.mp he
  obtain ⟨hb,hx⟩ := mem_filter.mp hx
  have hsq := (mem_filter.mp (mem_product.mp hb).2).2.1
  obtain ⟨p,q,t,hpq,hqt,heq⟩ := three hc
  have hp : p ∈ e.2.primeFactors := by simp [heq]
  have hq : q ∈ e.2.primeFactors := by simp [heq]
  have ht : t ∈ e.2.primeFactors := by simp [heq]
  have pp := Nat.prime_of_mem_primeFactors hp
  have qp := Nat.prime_of_mem_primeFactors hq
  have tp := Nat.prime_of_mem_primeFactors ht
  have hn1 : p ∉ ({q,t} : Finset ℕ) := by simp [hpq.ne,(hpq.trans hqt).ne]
  have hn2 : q ∉ ({t} : Finset ℕ) := by simp [hqt.ne]
  have he' : e.2 = p*q*t := by
    have h := Nat.prod_primeFactors_of_squarefree hsq
    rw [heq,prod_insert hn1,prod_insert hn2,prod_singleton,← Nat.mul_assoc] at h
    exact h.symm
  rw [hf] at hx
  have hcut := hx
  rw [he'] at hcut
  have h := total_size hn hr (Nat.mul_pos (Nat.mul_pos pp.pos qp.pos) tp.pos) hcut
  rw [s_mul _ (Nat.mul_pos pp.pos qp.pos) tp.pos,s_mul _ pp.pos qp.pos] at h
  have h1 := s_lt hn pp hpq
  have h2 := s_lt hn qp hqt
  refine ⟨p,q,t,hf,he',hx,pp,qp,tp,hl _ hp,by linarith only [h,h1,h2],h1,?_,
    by linarith only [h,h2],hl _ ht,price_le he hp⟩
  rw [heq,sum_insert hn1,sum_insert hn2,sum_singleton] at hd
  have ha : 0.2945-size N p ≤ Base57.pay N p := le_max_right _ _
  have hb' : 0.2945-size N q ≤ Base57.pay N q := le_max_right _ _
  have hh : 0 ≤ Base57.pay N t := le_max_left _ _
  linarith only [ha,hb',hh,hd]

theorem slice_two (hn : threshold ≤ N) (hr : r ∈ anchors N)
    (ht : ∀ e ∈ T, e ∈ panel N 2 ∧ e.1 = r) :
    (∑ e ∈ T, price N e.2) ≤ unit N r * 0.17529 := by
  choose! P Q h using fun e he => duo hn hr (ht e he).1 (ht e he).2
  have hs : ∀ p ∈ T.image P, p.Prime ∧ 0.24356 < size N p ∧ size N p ≤ (1-size N r)/2 := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact ⟨(h e he).pp,(h e he).lp,(h e he).up⟩
  obtain ⟨hrl,hrh⟩ := anchor_bounds hn hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (adjusted hn hrl hrh hs) (unit_nn _ _))
  rw [← sum_fiberwise_of_maps_to (g:=P) (t:=T.image P) (fun e he => mem_image_of_mem _ he),mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨pp,lp,up⟩ := hs p hp
  refine last hn hr le_rfl hrh pp.pos (by linarith) (ramp_nn lp) Q ?_
  intro e he
  obtain ⟨hT,hP⟩ := mem_filter.mp he
  rw [← hP]
  have u := h e hT
  exact ⟨u.rfl1,u.prod,u.cut,u.tp,u.lt',u.pay⟩

#print axioms slice_two
#print axioms trio

theorem middle (hn : threshold ≤ N) (hr : r ∈ anchors N)
    (Q L : Entry → ℕ) (hp : p.Prime) (h1 : 0.24356 < size N p) (h2 : size N p ≤ 0.304323)
    (ht : ∀ e ∈ T, Trio N r e p (Q e) (L e)) :
    (∑ e ∈ T, price N e.2) ≤ (unit N r * (ramp (size N p) / p)) * width (size N p) := by
  have hs : ∀ q ∈ T.image Q, q.Prime ∧ size N p < size N q ∧
      0.53806 < size N p + size N q ∧ size N p + 2 * size N q ≤ 0.912968 := by
    intro q hq
    obtain ⟨e,he,rfl⟩ := mem_image.mp hq
    exact ⟨(ht e he).qp,(ht e he).pq,(ht e he).lo,(ht e he).hi⟩
  have hv := ramp_nn h1
  have hh := middle_mass hn h1 h2 hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (mul_nonneg (unit_nn _ _)
    (div_nonneg hv (Nat.cast_nonneg _))))
  rw [← sum_fiberwise_of_maps_to (g:=Q) (t:=T.image Q) (fun e he => mem_image_of_mem _ he),mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq',_,_,hhi⟩ := hs q hq
  have hsz : size N (p*q) ≤ 0.695 := by
    rw [s_mul _ hp.pos hq'.pos]
    linarith only [hhi,h2]
  refine (last hn hr (anchor_bounds hn hr).2 le_rfl (Nat.mul_pos hp.pos hq'.pos) hsz hv L ?_).trans_eq ?_
  · intro e he
    obtain ⟨he',hQ⟩ := mem_filter.mp he
    rw [← hQ]
    have u := ht e he'
    exact ⟨u.rfl1,u.prod,u.cut,u.tp,u.lt',u.pay⟩
  rw [s_mul _ hp.pos hq'.pos,Nat.cast_mul,← sub_sub,show (1:ℝ)-0.105=0.895 by norm_num]
  ring

theorem slice_three (hn : threshold ≤ N) (hr : r ∈ anchors N)
    (ht : ∀ e ∈ T, e ∈ panel N 3 ∧ e.1 = r) :
    (∑ e ∈ T, price N e.2) ≤ unit N r * 0.0089 := by
  choose! P Q L h using fun e he => trio hn hr (ht e he).1 (ht e he).2
  have hs : ∀ p ∈ T.image P, p.Prime ∧ 0.24356 < size N p ∧ size N p ≤ 0.304323 := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    exact ⟨(h e he).pp,(h e he).lp,(h e he).up⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (triple_mass hn hs) (unit_nn _ _))
  rw [← sum_fiberwise_of_maps_to (g:=P) (t:=T.image P) (fun e he => mem_image_of_mem _ he),mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨pp,lp,up⟩ := hs p hp
  rw [tri,mul_div_right_comm,← mul_assoc]
  refine middle hn hr Q L pp lp up ?_
  intro e he
  obtain ⟨he',hP⟩ := mem_filter.mp he
  rw [← hP]
  exact h e he'

theorem across (hn : threshold ≤ N) (hv : 0 ≤ v)
    (h : ∀ r ∈ anchors N, ∀ T : Finset Entry, (∀ e ∈ T, e ∈ panel N j ∧ e.1 = r) →
      (∑ e ∈ T, price N e.2) ≤ unit N r * v) :
    part N j ≤ ((N:ℝ)/log N) * 0.18769 * v := by
  have hs : ∀ e ∈ panel N j, e.1 ∈ anchors N :=
    fun _ he => (mem_product.mp (mem_filter.mp (mem_filter.mp he).1).1).1
  rw [part,← sum_fiberwise_of_maps_to (g:=Prod.fst) hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (anchor_mass hn) (div_nonneg (Nat.cast_nonneg _) (ln hn).le)) hv)
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun r hr => h r hr _ (fun _ he => mem_filter.mp he)

theorem two_bound (hn : threshold ≤ N) :
    part N 2 ≤ ((N:ℝ)/log N) * 0.18769 * 0.17529 :=
  across hn (by norm_num) fun _ hr _ ht => slice_two hn hr ht

theorem three_bound (hn : threshold ≤ N) :
    part N 3 ≤ ((N:ℝ)/log N) * 0.18769 * 0.0089 :=
  across hn (by norm_num) fun _ hr _ ht => slice_three hn hr ht

#print axioms two_bound
#print axioms three_bound

theorem volume (hn : threshold ≤ N) :
    C86N09.volume N ≤ 0.0345706211 * ((N:ℝ)/log N) := by
  rw [C86N09.volume_eq hn]
  linarith only [two_bound hn,three_bound hn]

theorem bill (hn : threshold ≤ N) :
    C86N09.bill N ≤ 0.0345706211 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  rw [C86N09.bill,← C86N09.volume_eq hn]
  refine (mul_le_mul_of_nonneg_left (volume hn) (div_nonneg hc (ln hn).le)).trans_eq ?_
  unfold H
  ring

theorem tailCost (hn : threshold ≤ N) (he : Even N) :
    C86N09.tailCost N ≤ 0.276620887541 * H N := by
  have h := C86N09.tail_bound hn he
  rw [C86N09.volume_eq hn,mul_div_assoc,mul_assoc,← C86N09.bill] at h
  linarith only [bill hn,h,P13.hpos (above hn)]

theorem with_credit (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + A86N18.cutCredit N + 0.74136 * A86N18.refund N +
      0.31456 * A78N17.plus00 N ≤ 1.859114097031 * H N := by
  linarith only [C86N09.clipped hn he,tailCost hn he]

theorem curved_bound (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N ≤ 1.859114097031 * H N := by
  linarith only [with_credit hn he,A86N18.cutCredit_ge N,A85N18.relief_nn N,
    B86N18.refund_nn hn,A78N17.plus_nonneg N]

#print axioms volume
#print axioms tailCost
#print axioms with_credit
#print axioms curved_bound

/- The residual head needs only 0.82 per rough row. This allows the
discounted pair price to remain nonnegative even at three side marks. -/
open A81N14 (rough)
open A85N18 (live edgeCost roughCost otherSingles relief)
open Base59 (single)
open private Article169.A85N01.small_card from A85N01

def tariff (b : ℕ) : ℝ := 0.716536 * (A86N18.tariff b - 0.04358 * (b.choose 2:ℝ)) + 0.103464

theorem tariff_nn (b : ℕ) : 0 ≤ tariff b := by
  by_cases h : b < 4
  · interval_cases b <;> norm_num [tariff,A86N18.tariff,Nat.choose]
  have hb : (4:ℝ) ≤ b := by exact_mod_cast (le_of_not_gt h)
  rw [tariff,A86N18.tariff,Nat.cast_choose_two]
  linarith only [hb,sq_nonneg ((b:ℝ)-4)]

theorem book (N : ℕ) :
    0.82 * (rough N).card + 0.3676216 * (live N).card ≤
      0.716536 * (A86N18.pool N - 0.04358 * C86N06.mass N) +
         0.103464 * ((live N).card + (otherSingles N).card) := by
  let f := fun p => tariff (Base60.b N p)
  have hl : live N ⊆ single N := fun _ hp =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hs : rough N ∪ live N ⊆ single N := union_subset
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1) hl
  have hd : Disjoint (rough N) (live N) := by
    refine disjoint_left.mpr fun _ hp hq => Nat.zero_ne_one ?_
    exact (mem_filter.mp hp).2.symm.trans (mem_filter.mp (mem_filter.mp hq).1).2.1
  have ha : ∑ _p ∈ rough N, (0.82:ℝ) ≤ ∑ p ∈ rough N, f p := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hc,h0⟩ := mem_filter.mp hp
    have hb := Article169.A85N01.small_card hc
    have hz : Base60.b N p = 0 := by omega
    norm_num [f,tariff,A86N18.tariff,hz,Nat.choose]
  have hb : ∑ _p ∈ live N, (0.3676216:ℝ) ≤ ∑ p ∈ live N, f p := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hc,h1,_⟩ := mem_filter.mp (mem_filter.mp hp).1
    have hh := Article169.A85N01.small_card hc
    rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 by omega) with h|h <;>
      norm_num [f,tariff,A86N18.tariff,h,Nat.choose]
  have h := add_le_add ha hb
  rw [← sum_union hd,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h
  have hu := h.trans (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => tariff_nn _)
  have hc : ((otherSingles N).card:ℝ) + (live N).card = (single N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hl
  unfold f tariff at hu
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hu
  unfold A86N18.pool C86N06.mass
  linarith only [hc,hu]

theorem main (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + relief N + 1.38 * A86N18.unused N 0.002 +
      0.716536 * A86N18.refund N + 0.413856 * A78N17.plus00 N +
      0.0376 * (H N / log N) ≤ 1.84158811 * H N := by
  have he' := A86N18.envelope hn he (by norm_num : (0:ℝ) ≤ 0.002)
  unfold A85N18.rate A85N18.base Sift.ordinary at he'
  change roughCost N + edgeCost N + _ + _ + _ + _ + _ ≤ _
  linarith only [he',C86N09.head_cost N,book N,A86N18.population hn he,
    C86N06.discounted_price hn he,tailCost hn he,A86N18.unused_nn N 0.002,
    Nat.cast_nonneg (α:=ℝ) (live N).card,div_nonneg (P13.hpos (above hn)).le (ln hn).le,
    P13.hpos (above hn)]

theorem residual_bound (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N ≤ 1.84158811 * H N := by
  linarith only [main hn he,A85N18.relief_nn N,A86N18.unused_nn N 0.002,
    B86N18.refund_nn hn,A78N17.plus_nonneg N,div_nonneg (P13.hpos (above hn)).le (ln hn).le]

#print axioms book
#print axioms main
#print axioms residual_bound

open private Article169.A86N04.price from A86N04

theorem net_pool (hn : threshold ≤ N) (he : Even N) :
    A86N18.pool N - 0.04358 * C86N06.mass N + 3 * Quartic70.fourth N +
      A86N04.kept N ≤ 1.8056 * H N + B81N14.excess true N := by
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ Base60.mixed N := sum_nonneg fun _ _ => by positivity
  have h0 := C86N19.pool hn
  rw [show C86N19.singlePairs N = C86N06.mass N from rfl] at h0
  have h := Article169.A86N04.price hn he
    (x := A86N18.pool N - 0.04358 * C86N06.mass N + 3 * Quartic70.fourth N -
      B81N14.excess true N - 2400 * (H N / 10^150))
    (c := 0.398271932) (d := 0.254427390)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [h0,hm,C86N06.mass_le N])
  linarith only [h,hp,R71A08.base_tight hn he,div_nonneg hp.le (log_natCast_nonneg N)]

/-- The signed option spends only 0.716536 of the repeated-row reserve. -/
theorem net_residual (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + relief N + 1.38 * A86N18.unused N 0.002 +
      0.716536 * (A86N04.kept N + 3 * Quartic70.fourth N) + 0.413856 * A78N17.plus00 N +
      0.0376 * (H N / log N) ≤ 1.786 * H N + 0.716536 * B81N14.excess true N := by
  have he' := A86N18.envelope hn he (by norm_num : (0:ℝ) ≤ 0.002)
  unfold A85N18.rate A85N18.base Sift.ordinary at he'
  change roughCost N + edgeCost N + _ + _ + _ + _ + _ ≤ _
  linarith only [he',C86N09.head_cost N,book N,A86N18.population hn he,
    net_pool hn he,tailCost hn he,A86N18.unused_nn N 0.002,
    Nat.cast_nonneg (α:=ℝ) (live N).card,div_nonneg (P13.hpos (above hn)).le (ln hn).le,
    P13.hpos (above hn)]

#print axioms net_pool
#print axioms net_residual
end Article169.A88N09
