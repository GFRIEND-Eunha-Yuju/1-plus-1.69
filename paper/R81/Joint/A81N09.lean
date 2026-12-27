import Close80
import Correct80
import A80N09

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A81N09
open Finset Real LeanLab.PNTPort
open A80N05 (Pair atMod packet proj)
open private Article169.A80N05.phi_sum from A80N05
open private Article169.A80N09.peak_le from A80N09
variable {b N Q q m X a d r k : ℕ} {x Z U : ℝ}

/- Separate the ambient cap Q from the residue a.  Both remain fixed
during the inversion. The modulus-to-conductor step must be performed
on signed sums, before taking absolute values. -/
def ambient (b Q : ℕ) :=
  if b = 0 then Icc 1 Q else (Icc 1 Q).filter fun q ↦ q ∣ b

theorem mem_ambient : q ∈ ambient b Q ↔ q ∈ Icc 1 Q ∧ q ∣ b := by
  by_cases hb : b = 0 <;> simp [ambient,hb]

private theorem bounds (h : q ∈ ambient b Q) : 1 ≤ q ∧ q ≤ Q :=
  mem_Icc.mp (mem_ambient.mp h).1

def slice (b Q a : ℕ) := (ambient b Q).filter fun q ↦ q.Coprime a
def low (b Q a : ℕ) (Z : ℝ) := (slice b Q a).filter fun d : ℕ ↦ (d:ℝ) ≤ Z
def block (Q a : ℕ) (x : ℝ) (d : ℕ) :=
  (if d = 1 then Chebyshev.psi x - x else 0) +
    ∑ p ∈ (packet Q).filter (fun p ↦ p.1 = d), proj x a p
def total (b Q m a : ℕ) := ∑ q ∈ slice b Q a, Prefix54.err a m q
def high (x Z : ℝ) :=
  ∑ p ∈ (BV.primSigma ⌊√x / Z⌋₊).filter (fun p ↦ Z < p.1),
    ‖BV.psiChi x p.2‖ / p.1.totient

private theorem down (hq : q ∈ slice b Q a) (hd : d ∣ q) : d ∈ slice b Q a := by
  obtain ⟨hh,hc⟩ := mem_filter.mp hq
  obtain ⟨hp,hu⟩ := bounds hh
  exact mem_filter.mpr ⟨mem_ambient.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hp,
    (Nat.le_of_dvd hp hd).trans hu⟩,hd.trans (mem_ambient.mp hh).2⟩, Nat.Coprime.of_dvd_left hd hc⟩

private theorem low_down (hq : q ∈ low b Q a Z) (hd : d ∣ q) : d ∈ low b Q a Z := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨down ha hd,(Nat.cast_le.mpr (Nat.le_of_dvd
    (bounds (mem_filter.mp ha).1).1 hd)).trans hb⟩

private theorem grouping (Q a : ℕ) (x : ℝ) (s : Finset ℕ)
    (hs : s ⊆ q.divisors) (h1 : 1 ∈ s) :
    ∑ d ∈ s, block Q a x d =
      Chebyshev.psi x - x + ∑ p ∈ (atMod Q q).filter (fun p ↦ p.1 ∈ s), proj x a p := by
  unfold block
  rw [sum_add_distrib,sum_ite_eq' _ 1,ite_eq_left h1]
  congr 1
  let t := (atMod Q q).filter fun p ↦ p.1 ∈ s
  have ht : ∀ p ∈ t, p.1 ∈ s := fun p hp ↦ (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to (g:=fun p : Pair ↦ p.1) ht (proj x a)]
  refine sum_congr rfl fun d hd ↦ sum_congr ?_ fun _ _ ↦ rfl
  have hdiv := (Nat.mem_divisors.mp (hs hd)).1
  ext p
  simp only [t,atMod,mem_filter]
  exact ⟨fun ⟨hp,e⟩ ↦ ⟨⟨⟨hp,e.symm ▸ hdiv⟩,e.symm ▸ hd⟩,e⟩,
    fun h ↦ ⟨h.1.1.1,h.2⟩⟩

private theorem full (hq : q ∈ slice b Q a) (x : ℝ) :
    ∑ d ∈ q.divisors, block Q a x d =
      Chebyshev.psi x - x + ∑ p ∈ atMod Q q, proj x a p := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt (bounds (mem_filter.mp hq).1).1
  rw [grouping Q a x _ (Subset.refl _) (Nat.mem_divisors.mpr ⟨one_dvd _,hq0⟩),
    show ((atMod Q q).filter (fun p ↦ p.1 ∈ q.divisors)) = atMod Q q from
      filter_true_of_mem (by intro p hp; exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,hq0⟩)]

private theorem truncated (hq : q ∈ slice b Q a) (hZ : 1 ≤ Z) (x : ℝ) :
    ∑ d ∈ (low b Q a Z).filter (fun d ↦ d ∣ q), block Q a x d =
      Chebyshev.psi x - x + ∑ p ∈ (atMod Q q).filter (fun p ↦ (p.1:ℝ) ≤ Z), proj x a p := by
  have hq0 : q ≠ 0 := Nat.ne_of_gt (bounds (mem_filter.mp hq).1).1
  have h1 : 1 ∈ (low b Q a Z).filter (fun d ↦ d ∣ q) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨down hq (one_dvd _),by simpa using hZ⟩,one_dvd _⟩
  rw [grouping Q a x _ (fun _ hd ↦ Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hq0⟩) h1]
  congr 1
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [mem_filter,low]
  exact ⟨fun h ↦ ⟨h.1,h.2.1.2⟩,fun h ↦
    ⟨h.1,⟨down hq (mem_filter.mp h.1).2,h.2⟩,(mem_filter.mp h.1).2⟩⟩

private theorem modulus_bound (hq : q ∈ slice b Q a) (x : ℝ) :
    |∑ d ∈ q.divisors, block Q a x d| ≤ q.totient * Invert80.error a x q := by
  obtain ⟨hh,ha⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := bounds hh
  have : NeZero q := ⟨by omega⟩
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1)
  rw [full hq x,sub_add_eq_add_sub,mul_comm,← div_le_iff₀ ht,← abs_of_pos ht,← abs_div,sub_div]
  unfold Invert80.error
  rw [add_comm |F20.psiAP x q a - x / q.totient|]
  have hs := A80N05.signed h2 x ha.symm
  rw [abs_sub_comm] at hs
  exact (abs_sub_le _ (F20.psiAP x q a) _).trans (add_le_add hs le_rfl)

theorem inverted (hd : d ∈ low b Q a Z)
    (h : ∀ q ∈ low b Q a Z, Invert80.error a x q ≤ U) : |block Q a x d| ≤ d * U := by
  have hd0 : 0 < d := (bounds (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=block Q a x)
    (g:=fun q ↦ ∑ j ∈ q.divisors, block Q a x j)).mp (fun _ _ ↦ rfl) d hd0
  rw [← hi,Nat.sum_divisorsAntidiagonal' (fun u v ↦
      (ArithmeticFunction.moebius u:ℝ) * ∑ j ∈ v.divisors, block Q a x j)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (d:ℝ)*U = ∑ b ∈ d.divisors, (b.totient:ℝ) * U := by
    rw [← sum_mul,← Nat.cast_sum,Nat.sum_totient]
  rw [he]
  refine sum_le_sum fun j hj ↦ ?_
  have hq := low_down hd (Nat.mem_divisors.mp hj).1
  rw [abs_mul]
  have hu : |(ArithmeticFunction.moebius (d/j):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d/j))
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans
    ((modulus_bound (mem_filter.mp hq).1 x).trans
      (mul_le_mul_of_nonneg_left (h j hq) (Nat.cast_nonneg _)))

private theorem multiple_phi (b Q a : ℕ) (hd : 0 < d) :
    ∑ q ∈ (slice b Q a).filter (fun q ↦ d ∣ q), (q.totient:ℝ)⁻¹ ≤
      4 * (1 + log Q) * (d.totient:ℝ)⁻¹ := by
  let t := (slice b Q a).filter (fun q ↦ d ∣ q)
  have recov {q : ℕ} (h : q ∈ t) : q/d*d = q := Nat.div_mul_cancel (mem_filter.mp h).2
  have inj : Set.InjOn (fun q : ℕ ↦ q/d) ↑t := by
    intro i hi j hj eq
    exact (recov hi).symm.trans ((congrArg (· * d) eq).trans (recov hj))
  have sub : t.image (fun q ↦ q/d) ⊆ Icc 1 Q := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    exact (mem_ambient.mp (mem_filter.mp (down (mem_filter.mp hq).1 (Nat.div_dvd_of_dvd (mem_filter.mp hq).2))).1).1
  have h := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
    sub (fun _ _ _ ↦ by positivity)).trans (Article169.A80N05.phi_sum _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (d.totient:ℝ)⁻¹))
  rw [sum_image inj,sum_mul]
  refine sum_le_sum fun q hq ↦ ?_
  have hpos := (bounds (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hdiv : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hpos (mem_filter.mp hq).2) hd
  have hr := Nat.totient_super_multiplicative (q/d) d
  rw [recov hq] at hr
  rw [← mul_inv,← Nat.cast_mul]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.mul_pos
    (Nat.totient_pos.mpr hdiv) (Nat.totient_pos.mpr hd))) (Nat.cast_le.mpr hr)
    |>.trans_eq (by rw [one_div]) |>.trans' (by rw [one_div])

#print axioms inverted

def tail (a : ℕ) (x Z : ℝ) (p : Pair) := if (p.1:ℝ) ≤ Z then 0 else |proj x a p|

private theorem large_part {W : ℝ} (hw : 0 ≤ W)
    (hmul : ∀ d > 0, ∑ q ∈ (slice b Q a).filter (fun q ↦ d ∣ q), (q.totient:ℝ)⁻¹ ≤
      W * (d.totient:ℝ)⁻¹) (hQ : Q ≤ ⌊√x / Z⌋₊) :
    (∑ q ∈ slice b Q a, (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod Q q, tail a x Z p) ≤
    W * high x Z := by
  have hl := log_natCast_nonneg Q
  have hs : (packet Q).filter (fun p ↦ ¬ (p.1:ℝ) ≤ Z) ⊆
      (BV.primSigma ⌊√x / Z⌋₊).filter (fun p ↦ Z < p.1) := by
    intro p hp
    obtain ⟨ha,hh⟩ := mem_filter.mp hp
    obtain ⟨h1,h2,h3⟩ := A80N05.in_packet.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp (A80N05.in_packet.mpr
      ⟨h1,h2.trans hQ,h3⟩ : p ∈ packet ⌊√x / Z⌋₊)).1,lt_of_not_ge hh⟩
  have h := BV.sum_swap_filter (slice b Q a) (packet Q) (fun _ ↦ True)
    (fun p q ↦ p.1 ∣ q) (fun q ↦ (q.totient:ℝ)⁻¹) (tail a x Z)
  simp only [true_and,filter_true] at h
  unfold atMod
  rw [h,← sum_filter_add_sum_filter_not (packet Q) (fun p ↦ (p.1:ℝ) ≤ Z)]
  rw [sum_eq_zero (s:=(packet Q).filter (fun p ↦ (p.1:ℝ) ≤ Z))
      (by intro p hp; simp [tail,(mem_filter.mp hp).2]),zero_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (f:=fun p : Pair ↦ ‖BV.psiChi x p.2‖ / p.1.totient) hs (by intros; positivity)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have hd : 0 < p.1 := lt_of_lt_of_le (by decide) (A80N05.in_packet.mp (mem_filter.mp hp).1).1
  rw [tail,ite_eq_right (mem_filter.mp hp).2]
  exact (mul_le_mul (A80N05.abs_proj x a p) (hmul _ hd)
    (by positivity) (norm_nonneg _)).trans_eq (by rw [div_eq_mul_inv]; ring)

private theorem small_part {W : ℝ} (hw : 0 ≤ W)
    (hmul : ∀ d > 0, ∑ q ∈ (slice b Q a).filter (fun q ↦ d ∣ q), (q.totient:ℝ)⁻¹ ≤
      W * (d.totient:ℝ)⁻¹) (hL : 1 ≤ Z)
    (hu : 0 ≤ U) (h : ∀ q ∈ low b Q a Z, Invert80.error a x q ≤ U) :
    ∑ q ∈ slice b Q a, (q.totient:ℝ)⁻¹ * |∑ d ∈ (low b Q a Z).filter (fun d ↦ d ∣ q), block Q a x d| ≤
      W * (4 * Z * U) := by
  let T := low b Q a Z
  have hi : T ⊆ Icc 1 ⌊Z⌋₊ := by
    intro d hd
    obtain ⟨ha,hb⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(bounds (mem_filter.mp ha).1).1,Nat.le_floor hb⟩
  have hw : ∑ d ∈ T, (d:ℝ)*(d.totient:ℝ)⁻¹ ≤ 4 * Z :=
    ((sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (d:ℝ)*(d.totient:ℝ)⁻¹)
      hi (by intros; positivity)).trans (Weight80.mean _)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
  let g := fun q : ℕ => (q.totient:ℝ)⁻¹
  have hl := log_natCast_nonneg Q
  refine le_trans (b:=∑ q ∈ slice b Q a, g q * ∑ d ∈ T with True ∧ d ∣ q, (d:ℝ)*U) ?_ ?_
  · refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [true_and]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
      inverted (mem_filter.mp hd).1 h)
  rw [BV.sum_swap_filter (slice b Q a) T (fun _ => True) (fun d q => d ∣ q)
    g (fun d => (d:ℝ)*U),filter_true]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw hu) (by positivity))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd1 := (mem_Icc.mp (hi hd)).1
  exact (mul_le_mul_of_nonneg_left (hmul _ hd1)
    (by positivity : 0 ≤ (d:ℝ)*U)).trans_eq (by ring)

private theorem point (hq : q ∈ slice b Q a) (hZ : 1 ≤ Z) (x : ℝ) :
    |F20.psiAP x q a - x / q.totient| ≤ BV.psiBad x q +
      ((q.totient:ℝ)⁻¹ * |∑ d ∈ (low b Q a Z).filter (fun d ↦ d ∣ q), block Q a x d| + (q.totient:ℝ)⁻¹ *
        ∑ p ∈ atMod Q q, tail a x Z p) := by
  rw [truncated hq hZ]
  obtain ⟨ha,hb⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := bounds ha
  have : NeZero q := ⟨by omega⟩
  refine (abs_sub_le _ _ _).trans (add_le_add (A80N05.signed h2 x hb.symm) ?_)
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),div_eq_inv_mul,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let s := atMod Q q
  let P := fun p : Pair => (p.1:ℝ) ≤ Z
  rw [← sum_filter_add_sum_filter_not s P (proj x a),← sum_filter_add_sum_filter_not s P (tail a x Z)]
  have hz : ∑ p ∈ s.filter P, tail a x Z p = 0 :=
    sum_eq_zero fun _ hp => ite_eq_left (mem_filter.mp hp).2
  rw [hz,zero_add,← add_assoc,add_sub_right_comm,add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun p hp =>
    (ite_eq_right (mem_filter.mp hp).2).symm)

theorem transfer {W : ℝ} (hw : 0 ≤ W)
    (hmul : ∀ d > 0, ∑ q ∈ (slice b Q a).filter (fun q ↦ d ∣ q), (q.totient:ℝ)⁻¹ ≤
      W * (d.totient:ℝ)⁻¹) (hQ : Q ≤ ⌊√(m:ℝ) / Z⌋₊) (hZ : 1 ≤ Z)
    (hu : 0 ≤ U) (h : ∀ q ∈ low b Q a Z, Invert80.error a m q ≤ U) :
    total b Q m a ≤ ∑ q ∈ slice b Q a, BV.psiBad m q +
      W*(4*Z*U + high m Z) := by
  refine (sum_le_sum (fun q hq ↦ point hq hZ m)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,mul_add W]
  exact add_le_add le_rfl (add_le_add (small_part hw hmul hZ hu h) (large_part hw hmul hQ))

#print axioms transfer

theorem log_uniform {b : ℝ} (h0 : 0 ≤ b) (h8 : b ≤ 10) (x : ℝ) (hx : 2 ≤ x) :
    log x ^ b ≤ 100^10 * x ^ (1/20:ℝ) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  by_cases h : 1 ≤ log x
  · refine (rpow_le_rpow_of_exponent_le h h8).trans ?_
    have ht : 0 < x ^ (1/200:ℝ) := by positivity
    have hm := log_le_sub_one_of_pos (div_pos ht (show (0:ℝ)<2 by norm_num))
    rw [log_div ht.ne' (by norm_num),log_rpow hx0] at hm
    have hl : log x ≤ 100 * x ^ (1/200:ℝ) := by linarith only [hm,log_two_lt_d9]
    have hh := pow_le_pow_left₀ (log_nonneg hx1) hl 10
    rw [mul_pow, ← rpow_mul_natCast hx0.le] at hh
    norm_num at hh ⊢
    exact hh
  exact (rpow_le_one (log_nonneg hx1) (le_of_not_ge h) h0).trans
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_rpow hx1 (by norm_num)))

def cut (s : ℕ) (x : ℝ) := (10:ℝ)^30 * log x ^ (s+5)
def tol (s m : ℕ) := 0.053 * m / (cut s m * log m ^ s)

/-- The extra log powers are paid for in the small-conductor cutoff. -/
theorem estimate {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 4) (hx : 2 ≤ x) (hL : 10^30 ≤ log x) :
    high x (cut s x) ≤ 0.0024 * x / log x ^ s := by
  by_cases htwo : s = 2
  · subst s
    exact (Large80.estimate hx hL).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) (sq_nonneg _))
  have hs0 : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (s:ℝ) ≤ 4 := by exact_mod_cast hs'
  have hl : 1 < log x := by linarith
  have hp : 0 < log x := by linarith
  let t := logb (log x) (10^30)
  have ht : log x ^ t = 10^30 := Real.rpow_logb hp hl.ne' (by norm_num)
  have ht1 : t ≤ 1 := (rpow_le_rpow_left_iff hl).mp (by rw [ht,rpow_one]; exact hL)
  have ht0 : 0 ≤ t := (rpow_le_rpow_left_iff hl).mp (by rw [ht,rpow_zero]; norm_num)
  let A := t + s
  have hA : 0 < A := by unfold A; linarith
  have h7 : log x ^ (A + 5) = cut s x := by
    rw [show A + 5 = t + ↑(s+5 : ℕ) by push_cast; unfold A; ring,rpow_add hp,ht,rpow_natCast]
    rfl
  have h2 : log x ^ A = 10^30 * log x ^ s := by
    rw [show A = t + s from rfl,rpow_add hp,ht,rpow_natCast]
  obtain ⟨hk,hi⟩ := Witness80.explicit_typeII
  have hu := BV.main_case hA hk (show (0:ℝ)<100^10 by norm_num) hi
    (log_uniform (by linarith : 0 ≤ A + 5) (by unfold A; linarith)) hx hl.le
  rw [h7,h2] at hu
  refine hu.trans ?_
  rw [div_mul_eq_div_div,div_le_div_iff_of_pos_right (by positivity)]
  apply (div_le_iff₀ (by norm_num)).mpr
  have ht' := Witness80.size
  apply le_trans _ (le_of_eq (show 0.0024 * 10^30 * x = 0.0024 * x * 10^30 by ring))
  exact mul_le_mul_of_nonneg_right (by linarith only [ht']) (by linarith)

#print axioms estimate

private theorem growth (hx : 0 < x) (hl : 10^100 ≤ log x) :
    10^40 * log x ^ 15 ≤ √x := by
  have hp : 0 < log x := by linarith
  have h := Real.pow_div_factorial_le_exp (log x / 2) (by positivity) 16
  rw [← log_sqrt hx.le,exp_log (sqrt_pos.mpr hx)] at h
  norm_num [log_sqrt hx.le,Nat.factorial] at h
  linarith only [h,show (0:ℝ) ≤ log x ^ 15 by positivity,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ log x ^ 15)]

private theorem small_cap (hQ : Q ≤ ⌊√(m:ℝ) / Z⌋₊) (hZ : 1 ≤ Z) :
    (Q:ℝ) ≤ √(m:ℝ) := by
  have : 0 < Z := by linarith
  exact (Nat.cast_le.mpr hQ).trans ((Nat.floor_le (by positivity)).trans
    (div_le_self (by positivity) hZ))

private theorem logarithmic (hQ : (Q:ℝ) ≤ √(m:ℝ)) (hl : 10^100 ≤ log m) :
    4*(1+log Q) ≤ 2.01*log m := by
  rcases eq_zero_or_pos Q with h|h
  · rw [h,Nat.cast_zero,log_zero]
    linarith
  have hh := log_le_log (Nat.cast_pos.mpr h) hQ
  rw [log_sqrt (Nat.cast_nonneg m)] at hh
  linarith

private theorem fee (hQ : (Q:ℝ) ≤ √(m:ℝ)) (hl : 10^100 ≤ log m) (hq : q ∈ slice b Q a) :
    BV.psiBad m q ≤ 4*log m ^ 2 := by
  obtain ⟨h1,h2⟩ := bounds (mem_filter.mp hq).1
  have hm : 1 ≤ (m:ℝ) := by linarith only [hl,log_le_self (Nat.cast_nonneg m)]
  have hl0 : 0 < log m := by linarith
  have h3 := log_le_log (Nat.cast_pos.mpr h1)
    ((Nat.cast_le.mpr h2).trans (hQ.trans (show √(m:ℝ) ≤ (m:ℝ) from Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)))
  have h4 : log q / log 2 ≤ 4 * log m := by
    rw [div_le_iff₀ (by linarith only [log_two_gt_d9] : 0 < log 2)]
    linarith only [h3,hl0,mul_le_mul_of_nonneg_left log_two_gt_d9.le hl0.le]
  exact (BV.psiBad_le hm h1).trans ((mul_le_mul_of_nonneg_right h4 hl0.le).trans_eq (by ring))

variable {s : ℕ}

private theorem cut_one (s : ℕ) (hl : 1 ≤ log x) : 1 ≤ cut s x :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hl)

private theorem overhead (hs : s ≤ 4) (hx : 0 < x) (hl : 10^100 ≤ log x) :
    4 * log x ^ 2 * √x ≤ 0.0001 * x / (cut s x * log x ^ s) := by
  have hl1 : 1 ≤ log x := by linarith
  have hl0 : 0 < log x := by linarith
  have hc := cut_one s hl1
  rw [le_div_iff₀ (by positivity)]
  have h : 4 * log x ^ 2 * (cut s x * log x ^ s) ≤ 0.0001 * √x := by
    rw [show 4 * log x ^ 2 * (cut s x * log x ^ s) =
      4 * 10^30 * log x ^ (2+(s+5)+s) by unfold cut; rw [pow_add,pow_add]; ring]
    have ha := pow_le_pow_right₀ hl1 (show 2+(s+5)+s ≤ 15 by omega)
    linarith only [ha,growth hx hl,show 0 ≤ log x ^ 15 by positivity]
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h (sqrt_nonneg x)).trans_eq
    (by rw [mul_assoc,mul_self_sqrt hx.le])

/-- Charge the actual excess at q, without a hypothesis about primes. -/
def extra (b s Q m a : ℕ) :=
  (insert 0 (low b Q a (cut s m))).sup' (insert_nonempty _ _) fun q ↦
    if q = 0 then (0:ℝ) else Prefix54.err a m q - tol s m

theorem extra_nn (b s Q m a : ℕ) : 0 ≤ extra b s Q m a := by
  unfold extra
  exact le_trans (by simp) (le_sup' _ (mem_insert_self _ _))

private theorem priced (a : ℕ) {W : ℝ} (hw : 0 ≤ W)
    (hmul : ∀ d > 0, ∑ q ∈ (slice b Q a).filter (fun q ↦ d ∣ q), (q.totient:ℝ)⁻¹ ≤
      W * (d.totient:ℝ)⁻¹) (hs : 2 ≤ s) (hs' : s ≤ 4) (hl : 10^100 ≤ log m)
    (hQ : Q ≤ ⌊√(m:ℝ) / cut s m⌋₊) :
    total b Q m a ≤ 0.0001 * m / log m ^ s + W * (0.2148 * m / log m ^ s +
      4 * cut s m * extra b s Q m a) := by
  have hl1 : 1 ≤ log m := by linarith
  have hl0 : 0 < log m := by linarith
  have hm : 2 ≤ (m:ℝ) := by linarith only [hl,log_le_self (Nat.cast_nonneg m)]
  have hm0 : 0 < (m:ℝ) := by linarith
  have hc := cut_one s hl1
  have hq := small_cap hQ hc
  have hu := extra_nn b s Q m a
  let z := cut s m
  have hz : 0 < z := by unfold z; linarith
  let u := 0.0531 * m / (z * log m ^ s) + extra b s Q m a
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hb := overhead hs' hm0 hl
  have hh : 4 * log m ^ 2 ≤ 0.0001 * m / (z * log m ^ s) :=
    le_trans (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (by linarith))) hb
  have he : ∀ q ∈ low b Q a z, Invert80.error a m q ≤ u := by
    intro q h
    have hp : q ≠ 0 := Nat.ne_of_gt (bounds (mem_filter.mp (mem_filter.mp h).1).1).1
    have h1 := le_sup' (fun q ↦ if q = 0 then (0:ℝ) else Prefix54.err a m q - tol s m)
      (mem_insert_of_mem h : q ∈ insert 0 (low b Q a z))
    rw [ite_eq_right hp] at h1
    have h2 : Prefix54.err a m q ≤ tol s m + extra b s Q m a := by
      exact (sub_le_iff_le_add'.mp h1)
    refine (add_le_add h2 ((fee hq hl (mem_filter.mp h).1).trans hh)).trans_eq ?_
    unfold tol u z
    ring
  have hbad : ∑ q ∈ slice b Q a, BV.psiBad m q ≤ 0.0001 * m / log m ^ s := by
    have hcard : (slice b Q a).card ≤ Q := by
      simpa [Nat.card_Icc] using card_le_card (show slice b Q a ⊆ Icc 1 Q from fun _ h ↦ (mem_ambient.mp (mem_filter.mp h).1).1)
    refine (sum_le_sum (fun q h ↦ fee hq hl h)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcard).trans hq) (by positivity)).trans ?_
    refine hb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) hc))
  refine (transfer hw hmul hQ hc hu0 he).trans (add_le_add hbad
    (mul_le_mul_of_nonneg_left ((add_le_add le_rfl (estimate hs hs' hm (by linarith))).trans ?_) hw))
  unfold u
  rw [show cut s m = z from rfl]
  field_simp
  linarith only [hm0,hz]

theorem actual (hs : 2 ≤ s) (hs' : s ≤ 4) (hl : 10^100 ≤ log m)
    (hQ : Q ≤ ⌊√(m:ℝ) / cut s m⌋₊) (a : ℕ) :
    total b Q m a ≤ 0.44 * m * log m / log m ^ s +
      8.04 * log m * cut s m * extra b s Q m a := by
  have hl1 : 1 ≤ log m := by linarith
  have hl0 : 0 < log m := by linarith
  have hc := cut_one s hl1
  have ht := logarithmic (small_cap hQ hc) hl
  have hu := extra_nn b s Q m a
  have h0 := log_natCast_nonneg Q
  refine (priced a (by positivity) (fun d hd ↦ multiple_phi b Q a hd) hs hs' hl hQ).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by positivity))).trans ?_
  field_simp
  nlinarith only [hl1,hl0]
#print axioms actual

def cap (X : ℕ) := ⌊(X:ℝ)^A80N09.exponent⌋₊
def near (X m : ℕ) := log X - 6 * log (log X) ≤ log m

private theorem log_gap (hl : 10^200 ≤ log x) : 10^50 * log (log x) ≤ log x := by
  have h : 0 ≤ log x := by linarith
  have ht : 10^100 ≤ √(log x) := le_sqrt_of_sq_le (by linarith only [hl])
  have hh := log_le_self (sqrt_nonneg (log x))
  rw [log_sqrt h] at hh
  have hp := mul_le_mul_of_nonneg_right ht (sqrt_nonneg (log x))
  rw [mul_self_sqrt h] at hp
  linarith only [hh,hp,ht]

private theorem cap_le (hX : 10^200 ≤ log X) (hm : m ≤ X) (hg : near X m)
    (hs : s ≤ 4) : cap X ≤ ⌊√(m:ℝ) / cut s m⌋₊ := by
  unfold near at hg
  have hm1 : 1 ≤ log m := by linarith only [hX,hg,log_gap hX]
  have hm0 : 0 < (m:ℝ) := by linarith only [hm1,log_le_self (Nat.cast_nonneg m)]
  have hX0 := hm0.trans_le (Nat.cast_le.mpr hm)
  have hL := log_le_log hm0 (Nat.cast_le.mpr hm)
  have hc : cut s m ≤ 10^30 * log X ^ 9 :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) hL _).trans
      (pow_le_pow_right₀ (by linarith) (show s+5 ≤ 9 by omega))) (by norm_num)
  have hc1 := cut_one s hm1
  have hl : 0 < log X := by linarith
  apply Nat.floor_mono
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hX0,
    log_div (by positivity) (by positivity),log_sqrt hm0.le,A80N09.exponent]
  have h := log_le_log (by positivity) hc
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hg,hX,log_gap hX,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

theorem near_actual (b : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 4) (hX : 10^200 ≤ log X)
    (hm : m ≤ X) (hg : near X m) (a : ℕ) :
    total b (cap X) m a * log X ^ 3 / X ≤
      0.445 * log X ^ (4-s) + 8.04 * cut s m * extra b s (cap X) m a * log X ^ 4 / X := by
  have hL : 0.999 * log X ≤ log m := by
    unfold near at hg
    linarith only [hX,hg,log_gap hX]
  have hl : 10^100 ≤ log m := by linarith only [hL,hX]
  have hm0 : 0 < (m:ℝ) := by linarith only [hl,log_le_self (Nat.cast_nonneg m)]
  have hX0 := hm0.trans_le (Nat.cast_le.mpr hm)
  have hl0 : 0 < log m := by linarith
  have hx : 0 < log X := by linarith
  have hu := log_le_log hm0 (Nat.cast_le.mpr hm)
  have h := actual (b:=b) hs hs' hl (cap_le hX hm hg hs') a
  have hc := cut_one s (by linarith : 1 ≤ log m)
  have he := extra_nn b s (cap X) m a
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ log X ^ 3)) hX0.le).trans ?_
  rw [add_mul,add_div]
  refine add_le_add ?_ ?_
  · have ht := pow_le_pow_left₀ (by positivity) hL s
    rw [mul_pow] at ht
    have hw : 0.995 * log X ^ s ≤ log m ^ s := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ht
      exact le_trans (by norm_num : (0.995:ℝ) ≤ 0.999^4)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs')
    have hp : 0.44 * m * log m ≤ 0.44 * X * log X :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num))
        hu hl0.le (by positivity)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right hp (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hw)) (by positivity)) hX0.le).trans ?_
    field_simp
    have heq := pow_add (log X) (4-s) s
    rw [Nat.sub_add_cancel hs'] at heq
    nlinarith only [heq,pow_nonneg hx.le 4]
  · refine div_le_div_of_nonneg_right ?_ hX0.le
    exact (mul_le_mul_of_nonneg_right hu (by positivity :
      0 ≤ 8.04 * cut s m * extra b s (cap X) m a * log X ^ 3)).trans' (by apply le_of_eq; ring)
      |>.trans_eq (by ring)

private theorem monotone_bill (hm : m ≤ k) (Q a : ℕ) :
    total 0 Q m a ≤ total 0 Q k a + 4*(1+log Q)*k := by
  have hphi := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
    (show slice 0 Q a ⊆ Icc 1 Q from filter_subset _ _) (by intros; positivity)).trans
    (Article169.A80N05.phi_sum _)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right hphi (Nat.cast_nonneg k)))
  unfold total
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  have hmono : F20.psiAP m q a ≤ F20.psiAP k q a := by
    unfold F20.psiAP
    refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
      (Icc_subset_Icc le_rfl (Nat.floor_mono (Nat.cast_le.mpr hm)))) ?_
    exact fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hn : 0 ≤ F20.psiAP m q a := sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  have hdiv := div_le_div_of_nonneg_right (Nat.cast_le.mpr hm : (m:ℝ) ≤ k)
    (Nat.cast_nonneg q.totient)
  unfold Prefix54.err
  rw [← div_eq_inv_mul]
  exact abs_le.mpr ⟨by linarith only [hn,hdiv,abs_nonneg (F20.psiAP k q a - (k:ℝ)/q.totient)],
    by linarith only [hmono,le_abs_self (F20.psiAP k q a - (k:ℝ)/q.totient),
      show 0 ≤ (m:ℝ)/q.totient by positivity]⟩

#print axioms near_actual

/-- Only the low moduli for a *single* progression in each sample enter. -/
def cost (s X m a : ℕ) :=
  8.04 * cut s m * extra 0 s (cap X) m a * log X ^ 4 / X

def smallPeak (s N : ℕ) :=
  ((insert (⟨N,(0,N)⟩ : Σ _ : ℕ, ℕ × ℕ) (A80N09.samples N)).sup' (insert_nonempty _ _)
    fun p ↦ if p.2.1 ≠ 0 ∧ near p.1 p.2.1 then cost s p.1 p.2.1 p.2.2 else 0)

theorem smallPeak_nn (s N : ℕ) : 0 ≤ smallPeak s N := by
  unfold smallPeak
  exact le_trans (by simp) (le_sup' _ (mem_insert_self _ _))

private theorem tall (hn : threshold ≤ N) (hx : X ∈ A80N09.domain N) :
    10^200 ≤ log X := by
  linarith only [(mem_filter.mp hx).2,K15.huge hn]

private theorem core (hs : 2 ≤ s) (hs' : s ≤ 4) (hn : threshold ≤ N)
    (hx : X ∈ A80N09.domain N) (hm : m ≤ X) (hg : near X m)
    (ha : a ∈ insert N (A79N09.choices N)) :
    A80N09.discrepancy X m a * log X ^ 3 / X ≤
      0.445 * log N ^ (4-s) + smallPeak s N := by
  have hl := tall hn hx
  have hp : m ≠ 0 := by
    rintro rfl
    unfold near at hg
    rw [Nat.cast_zero,log_zero] at hg
    linarith only [hg,log_gap hl,hl]
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hx).1
  have hX := log_le_log (Nat.cast_pos.mpr h1) (Nat.cast_le.mpr h2)
  refine (near_actual 0 hs hs' hl hm hg a).trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg X) hX _) (by norm_num)) ?_)
  let p : Σ _ : ℕ, ℕ × ℕ := ⟨X,m,a⟩
  have hh : p ∈ A80N09.samples N :=
    mem_sigma.mpr ⟨hx,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm),ha⟩⟩
  unfold smallPeak
  exact le_trans (by simp [p,hp,hg,cost])
    (le_sup' _ (mem_insert_of_mem hh))

/-- Raise very short prefixes to a single integer just above X/log^6 X. -/
private theorem anchor (hX : 10^200 ≤ log X) :
    ∃ k ≤ X, near X k ∧ (k:ℝ) ≤ 2 * X / log X ^ 6 := by
  have hx : 0 < (X:ℝ) := by linarith only [hX,log_le_self (Nat.cast_nonneg X)]
  have hl : 1 ≤ log X := by linarith
  have hl0 : 0 < log X := by linarith
  have h1 : log X ^ 6 ≤ (X:ℝ) := by
    have h := pow_le_pow_right₀ hl (by decide : 6 ≤ 15)
    have h2 : √(X:ℝ) ≤ (X:ℝ) := Real.sqrt_le_iff.mpr ⟨hx.le,by
      have : (1:ℝ) ≤ X := by linarith only [hX,log_le_self (Nat.cast_nonneg X)]
      nlinarith⟩
    linarith only [h,h2,growth hx (by linarith),show 0 ≤ log X ^ 15 by positivity]
  let k := ⌊(X:ℝ)/log X ^ 6⌋₊ + 1
  have hk : (X:ℝ)/log X ^ 6 ≤ k := by
    unfold k
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hu : (k:ℝ) ≤ 2 * X / log X ^ 6 := by
    unfold k
    push_cast
    have h2 := (one_le_div (by positivity : 0 < log X ^ 6)).mpr h1
    rw [mul_div_assoc]
    linarith only [Nat.floor_le (by positivity : 0 ≤ (X:ℝ)/log X ^ 6),h2]
  refine ⟨k,Nat.cast_le.mp (hu.trans ?_),?_,hu⟩
  · rw [div_le_iff₀ (by positivity),mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((show 2 ≤ log X by linarith).trans
      (le_self_pow₀ hl (by decide : (6:ℕ) ≠ 0))) hx.le
  have hh := log_le_log (by positivity) hk
  rw [log_div hx.ne' (by positivity),log_pow] at hh
  simpa [near] using hh

private theorem tiny (hX : 10^200 ≤ log X) (hk : (k:ℝ) ≤ 2 * X / log X ^ 6) :
    4 * (1 + log (cap X)) * k * log X ^ 3 / X ≤ 0.005 := by
  have hx : 0 < (X:ℝ) := by linarith only [hX,log_le_self (Nat.cast_nonneg X)]
  have hx1 : (1:ℝ) ≤ X := by linarith only [hX,log_le_self (Nat.cast_nonneg X)]
  have hl0 : 0 < log X := by linarith
  have hQ : log (cap X) ≤ log X := by
    rcases eq_zero_or_pos (cap X) with h|h
    · rw [h,Nat.cast_zero,log_zero]; exact hl0.le
    exact log_le_log (Nat.cast_pos.mpr h) ((Nat.floor_le (by positivity :
      0 ≤ (X:ℝ)^A80N09.exponent)).trans (rpow_le_self_of_one_le hx1
      (by norm_num [A80N09.exponent])))
  have ha : 4 * (1 + log (cap X)) ≤ 5 * log X := by linarith
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul ha hk (by positivity) (by positivity)) (by positivity)) hx.le).trans ?_
  field_simp
  nlinarith only [hX]

theorem peak (hs : 2 ≤ s) (hs' : s ≤ 4) (hn : threshold ≤ N) :
    A80N09.peak N ≤ 0.45 * log N ^ (4-s) + smallPeak s N := by
  have hl : 1 ≤ log N := by linarith only [K15.huge hn]
  have hi := one_le_pow₀ (n:=4-s) hl
  have hp := smallPeak_nn s N
  refine Article169.A80N09.peak_le (by linarith only [hi,hp]) fun X hx m hm a ha ↦ ?_
  by_cases hg : near X m
  · linarith only [core hs hs' hn hx hm hg ha,hi]
  obtain ⟨k,hk,hnk,hu⟩ := anchor (tall hn hx)
  have hmk : m ≤ k := by
    by_contra! h
    apply hg
    have hk0 : 0 < (k:ℝ) := by
      unfold near at hnk
      have ht := tall hn hx
      linarith only [ht,log_gap ht,hnk,log_le_self (Nat.cast_nonneg k)]
    exact le_trans hnk (log_le_log hk0 (Nat.cast_le.mpr h.le))
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (monotone_bill hmk (cap X) a) (by positivity : 0 ≤ log X ^ 3)) (Nat.cast_nonneg (α:=ℝ) X)
  rw [add_mul,add_div] at h
  change total 0 (cap X) m a * _ / X ≤ _
  refine h.trans ?_
  change A80N09.discrepancy X k a * _ / X + _ ≤ _
  linarith only [core hs hs' hn hx hk hnk ha,tiny (tall hn hx) hu,hi]

#print axioms peak

/-- Each row tests only its own residue. s = 2 has exactly the tolerance
and conductor limit of Single80; s = 3 absorbs the signed switching cost. -/
def Test (s X m a : ℕ) : Prop :=
  ∀ q ∈ low 0 (cap X) a (cut s m), Prefix54.err a m q ≤ tol s m

theorem single (X m a : ℕ) :
    Test 2 X m a ↔ ∀ q ∈ low 0 (cap X) a (Large80.bound m),
      Prefix54.err a m q ≤ Single80.tolerance m := by
  have ht : tol 2 m = Single80.tolerance m := by
    unfold tol cut Single80.tolerance
    congr 1
    ring
  simp only [Test,ht]
  rfl

theorem extra_zero (h : Test s X m a) : extra 0 s (cap X) m a = 0 := by
  refine le_antisymm ?_ (extra_nn _ _ _ _ _)
  refine sup'_le _ _ fun q hq ↦ ?_
  split
  · exact le_rfl
  next h0 => exact sub_nonpos.mpr (h q ((mem_insert.mp hq).resolve_left h0))

def Tests (s N : ℕ) : Prop :=
  ∀ X ∈ A80N09.domain N, ∀ m ≤ X, near X m →
    ∀ a ∈ insert N (A79N09.choices N), Test s X m a

theorem small_zero (h : Tests s N) : smallPeak s N = 0 := by
  refine le_antisymm ?_ (smallPeak_nn _ _)
  refine sup'_le _ _ fun p hp ↦ ?_
  rcases mem_insert.mp hp with rfl|hp
  · simp
  obtain ⟨hx,hh⟩ := mem_sigma.mp hp
  obtain ⟨hm,ha⟩ := mem_product.mp hh
  split
  · next hg =>
      have he := extra_zero (h _ hx _ (Nat.le_of_lt_succ (mem_range.mp hm)) hg.2 _ ha)
      simp [cost,he]
  · exact le_rfl

theorem offGain (hn : threshold ≤ N) :
    A78N09.credit N + (22.577329 - 7.96 * (smallPeak 3 N / log N)) * (H N / log N)
      ≤ A80N19.offGain80 N := by
  have hh := peak (s:=3) (by decide) (by decide) hn
  simp only [show 4-3 = (1:ℕ) by decide,pow_one] at hh
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  have h1 := (div_le_iff₀ hl).mpr (show A80N09.peak N ≤
      (0.45 + smallPeak 3 N / log N) * log N by
    rw [add_mul,div_mul_cancel₀ _ hl.ne']
    exact hh)
  refine le_trans ?_ (show A78N09.credit N - A80N19.net80 N ≤ A80N19.offGain80 N
    from le_max_left _ _)
  linarith only [A80N19.net_le hn,A80N09.net_peak hn,
    mul_le_mul_of_nonneg_right h1 (div_pos hp hl).le]

theorem switched (hn : threshold ≤ N) (h : Tests 3 N) :
    A78N09.credit N + 22.577329 * (H N / log N) ≤ A80N19.offGain80 N := by
  simpa only [small_zero h,zero_div,mul_zero,sub_zero] using offGain hn

#print axioms switched
#print axioms offGain

/- A second route. On the switched rows there is no need to test a
cartesian product of endpoints and residues. At most one pair per row
suffices, and a positive weighted proportion of failures is necessary. -/
open Sift U15 A76N09 GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.A76N09.sub from A76N09
open private Article169.A80N09.reduced Article169.A80N09.at_length from A80N09
open A80N09 (inner length moduli rate spanErr delta doubleBad)
open A79N09 (label)

private theorem near_succ (hX : 10^200 ≤ log (m+1:ℕ)) : near (m+1) m := by
  have hm : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    norm_num [this] at hX
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hh := log_le_log (by positivity : 0 < ((m+1:ℕ):ℝ))
    (show ((m+1:ℕ):ℝ) ≤ 2 * (m:ℝ) by exact_mod_cast (by omega : m+1 ≤ 2*m))
  rw [log_mul (by norm_num) hm0.ne'] at hh
  have h2 := log_le_log (by norm_num : (0:ℝ) < 2)
    (by linarith only [hX] : 2 ≤ log (m+1:ℕ))
  unfold near
  linarith only [h2,hh,log_two_gt_d9]

def rowSet (N r : ℕ) := low (A79N09.base N) (cap (length N r)) (label N r) (cut 3 (↑(N/r:ℕ):ℝ))
def allowance (m : ℕ) := 0.12 * m / (10^30 * log m ^ 11)
def fails (N r : ℕ) : Prop :=
  ∃ q ∈ rowSet N r, allowance (N/r) < Prefix54.err (label N r) (N/r) q
def failures (N : ℕ) := (inner N).filter (fails N)

private theorem head_extra (h : ¬ fails N r) (hl : 0 < log (↑(N/r:ℕ):ℝ)) :
    extra (A79N09.base N) 3 (cap (length N r)) (N/r) (label N r) ≤
      0.067 * (↑(N/r:ℕ):ℝ) / (cut 3 (↑(N/r:ℕ):ℝ) * log (↑(N/r:ℕ):ℝ)^3) := by
  refine sup'_le _ _ fun q hq ↦ ?_
  split
  · unfold cut; positivity
  next h0 =>
    have hq' : q ∈ rowSet N r := (mem_insert.mp hq).resolve_left h0
    have h1 := le_of_not_gt (fun hh ↦ h ⟨q,hq',hh⟩)
    refine (sub_le_sub h1 le_rfl).trans_eq ?_
    unfold allowance tol cut
    rw [show 3+5 = (8:ℕ) by decide, mul_assoc ((10:ℝ)^30),← pow_add]
    rw [show 8+3 = (11:ℕ) by decide]
    ring

private theorem row_bound (hX : 10^200 ≤ log X) (hg : near X m) (hm : m ≤ X)
    (h : extra b 3 (cap X) m a ≤ 0.067 * m / (cut 3 m * log m ^ 3)) :
    total b (cap X) m a * log X ^ 2 / X ≤ 1 := by
  have hL : 0.999 * log X ≤ log m := by
    unfold near at hg
    linarith only [hX,hg,log_gap hX]
  have hl0 : 0 < log m := by linarith
  have hx : 0 < log X := by linarith
  have hx0 : 0 < (X:ℝ) := by linarith only [hX,log_le_self (Nat.cast_nonneg X)]
  have hc := cut_one 3 (by linarith : 1 ≤ log m)
  have h1 := near_actual b (s:=3) (by decide) (by decide) hX hm hg a
  simp only [show 4-3 = (1:ℕ) by decide,pow_one] at h1
  have h2 : 8.04 * cut 3 m * extra b 3 (cap X) m a * log X ^ 4 / X ≤ 0.555 * log X := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)) hx0.le).trans ?_
    rw [show 8.04 * cut 3 m * (0.067 * m / (cut 3 m * log m ^ 3)) * log X ^ 4 / X =
      0.53868 * ((m:ℝ)/X) * (log X / log m)^3 * log X by field_simp; ring]
    have h3 : (m:ℝ)/X ≤ 1 := (div_le_one hx0).mpr (Nat.cast_le.mpr hm)
    have h4 : log X / log m ≤ 1.002 := (div_le_iff₀ hl0).mpr (by linarith)
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 0.53868))
        (pow_le_pow_left₀ (by positivity) h4 3) (by positivity) (by positivity)).trans
          (by norm_num)) hx.le
  apply le_of_mul_le_mul_right _ hx
  rw [one_mul,div_mul_eq_mul_div, mul_assoc,← pow_succ]
  linarith only [h1,h2]

theorem one_row (hn : threshold ≤ N) (hr : r ∈ rows N) (h : ¬ fails N r) :
    rate N r 0 ≤ 1 := by
  have ht := tall hn (Article169.A80N09.at_length hn hr)
  have hg := near_succ ht
  have hl : 0 < log (↑(N/r:ℕ):ℝ) := by
    unfold near at hg
    unfold length at ht
    linarith only [ht,hg,log_gap ht]
  have hh : spanErr N r 0 ≤ total (A79N09.base N) (cap (length N r)) (N/r) (label N r) := by
    unfold spanErr
    have hz (d : ℕ) : delta N r d 0 = 0 := by simp [delta,F20.psiAP]
    simp only [hz,sub_zero]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
    intro d hd
    obtain ⟨hb,hc⟩ := mem_filter.mp (Article169.A80N09.reduced hn hr hd)
    exact mem_filter.mpr ⟨mem_ambient.mpr ⟨hb,(Nat.mem_divisors.mp (mem_filter.mp hd).1).1⟩,hc⟩
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
    (Nat.cast_nonneg _)).trans (row_bound ht hg (Nat.le_succ _) (head_extra h hl))

#print axioms one_row

def mass (N : ℕ) := ∑ r ∈ failures N, 1/(r:ℝ)
def rho : ℝ := (1 - 1/10^40) * b170 / (1+b170)

theorem mass_le (hn : threshold ≤ N) : mass N ≤ (failures N).card / (N:ℝ)^rho := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hn0 : 0 < (N:ℝ) := by linarith only [hl,log_le_self (Nat.cast_nonneg N)]
  have hw := rpow_pos_of_pos hn0 rho
  rw [le_div_iff₀ hw,mass,sum_mul]
  refine le_trans ?_ (le_of_eq (show (∑ _r ∈ failures N, (1:ℝ)) =
    ((failures N).card:ℝ) by simp))
  refine sum_le_sum fun r hr ↦ ?_
  have hm := (mem_filter.mp (mem_filter.mp hr).1).1
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime (Article169.A76N09.sub hm)).pos
  rw [one_div,inv_mul_le_iff₀ hrp,mul_one,← log_le_log_iff hw hrp,log_rpow hn0]
  exact ((lt_div_iff₀ hl).mp (Side75A09.window hn hm).2.1).le

theorem mass_cover (hn : threshold ≤ N) : A80N09.badMass N 1 ≤ mass N := by
  have hs : doubleBad N 1 ⊆ failures N := by
    intro r hr
    obtain ⟨hi,hh,_⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hi,by
      by_contra h
      exact hh.not_ge (one_row hn (Article169.A76N09.sub (mem_filter.mp hi).1) h)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity :
    ∀ i ∈ failures N, i ∉ doubleBad N 1 → 0 ≤ 1/(i:ℝ)))
  refine sum_le_sum fun r _ ↦ ?_
  have hx : 0 ≤ A77N09.proportion N 0 (r^2) := by
    rw [A77N09.proportion,Nat.cast_zero,sub_zero]
    positivity
  exact mul_le_of_le_one_left (by positivity) (by linarith only [hx])

theorem sparse (hn : threshold ≤ N) (he : Even N) :
    A80N19.net80 N + 1.179199999999999 * (H N / log N) ≤ 32.000001 * mass N * H N := by
  have hp := (P13.hpos (above hn)).le
  linarith only [A80N19.net_le hn,A80N09.net_sparse hn he (show (0:ℝ) ≤ 1 by norm_num),
    mul_le_mul_of_nonneg_right (mass_cover hn) hp]

/-- A failure to earn the credit implies many prime rows with actual
low-modulus discrepancies, all at their own upper endpoints. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N) (h : A80N19.offGain80 N ≤ A78N09.credit N) :
    0.03684 / log N < mass N ∧ 0.03684 * (N:ℝ)^rho / log N < ((failures N).card:ℝ) := by
  have hb := le_trans (show A78N09.credit N - A80N19.net80 N ≤ A80N19.offGain80 N
    from le_max_left _ _) h
  have hs := (A80N09.many_bad hn he (by linarith only [hb,A80N19.net_le hn])).1.trans_le
    (mass_cover hn)
  refine ⟨hs,?_⟩
  have hn0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le (above hn))
  rw [← div_mul_eq_mul_div]
  exact (lt_div_iff₀ (rpow_pos_of_pos hn0 rho)).mp (hs.trans_le (mass_le hn))

theorem sparse_gain (hn : threshold ≤ N) (he : Even N) (h : mass N ≤ 0.03684/log N) :
    A78N09.credit N + 0.00031996 * (H N / log N) ≤ A80N19.offGain80 N := by
  have hp := P13.hpos (above hn)
  have h1 := mul_le_mul_of_nonneg_right h hp.le
  rw [div_mul_eq_mul_div,mul_div_assoc] at h1
  refine le_trans ?_ (show A78N09.credit N - A80N19.net80 N ≤ A80N19.offGain80 N
    from le_max_left _ _)
  linarith only [sparse hn he,h1,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms sparse
#print axioms obstruction
#print axioms sparse_gain

open private Article169.A79N09.base_pos Article169.A79N09.base_coprime from A79N09
open private Article169.BG06.separated Article169.BG06.solution from Route57.G06

theorem witness (hn : threshold ≤ N) (hr : r ∈ failures N) :
    r.Prime ∧ r^2 ≤ N/2 ∧ ∃ q : ℕ, 1 ≤ q ∧ q ∣ A79N09.base N ∧
      Squarefree q ∧ q.Coprime N ∧ q.Coprime r ∧
      (q:ℝ) ≤ 10^30 * log (↑(N/r:ℕ):ℝ)^8 ∧
      r * label N r ≡ N [MOD q] ∧
      0.12 * (↑(N/r:ℕ):ℝ) / (10^30 * log (↑(N/r:ℕ):ℝ)^11) <
        |F20.psiAP (↑(N/r:ℕ):ℝ) q (label N r) - (↑(N/r:ℕ):ℝ)/q.totient| := by
  obtain ⟨hi,q,hq,hf⟩ := mem_filter.mp hr
  have hrs := Article169.A76N09.sub (mem_filter.mp hi).1
  obtain ⟨ha,hu⟩ := mem_filter.mp hq
  obtain ⟨hb,hd⟩ := mem_ambient.mp (mem_filter.mp ha).1
  have hc := Article169.BG06.separated hn hrs
  have hnq := Article169.A79N09.base_coprime N
  have hsf := Nat.squarefree_prod_primeFactors (modulus (BG06.sieving N))
  rw [show (modulus (BG06.sieving N)).primeFactors = BG06.sieving N from
    Nat.primeFactors_prod (is_prime N 0.1249)] at hsf
  exact ⟨row_prime hrs,(mem_filter.mp hi).2,q,(mem_Icc.mp hb).1,hd,hsf.squarefree_of_dvd hd,
    (Nat.Coprime.of_dvd_right hd hnq).symm,(Nat.Coprime.of_dvd_right hd hc).symm,hu,
    (Article169.BG06.solution (Article169.A79N09.base_pos N) hc hnq).of_dvd hd,hf⟩

def refunds (N : ℕ) := Window78.credit N + Window79.extra N + A80N13.uplift N +
  Window79.pairGain N + A78N09.credit N

/-- The cost of all switched arithmetic is now paid only on prime rows
which have an explicit squarefree small-modulus witness. -/
theorem selected (hn : threshold ≤ N) (he : Even N) :
    0.1993804375604887624 * H N + 7.36891045742329564 * (H N / log N) -
      Select80.charge N - Window78.cost N + refunds N -
      32.000001 * mass N * H N < (D b170 N:ℝ) := by
  have hc : A78N09.credit N - A80N19.net80 N ≤ A80N19.offGain80 N := le_max_left _ _
  have h := Select80.effective hn he
  unfold Select80.refunds at h
  unfold refunds
  linarith only [hc,h,sparse hn he]

/-- Direct low-modulus version covering both the ordinary and switched costs. -/
theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.1993804375604887623 * H N +
      (26.8946 - 12.121 * smallPeak 4 N) * (H N / log N) -
      Window78.cost N + refunds N < (D b170 N:ℝ) := by
  have hh := peak (s:=4) (by decide) (by decide) hn
  simp only [show 4-4 = (0:ℕ) by decide,pow_zero,mul_one] at hh
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  have hs := smallPeak_nn 4 N
  have h1 : A80N09.peak N / log N ≤ 0.000001 * (0.45 + smallPeak 4 N) := by
    rw [div_le_iff₀ hl]
    have hx : 1 ≤ 0.000001 * log N := by linarith only [K15.huge hn]
    exact hh.trans ((le_mul_of_one_le_left (by positivity) hx).trans_eq (by ring))
  have hc : A78N09.credit N - A80N19.net80 N ≤ A80N19.offGain80 N := le_max_left _ _
  have ht := (Select80.charge_le hn he).trans (min_le_left _ _)
  have h := Select80.effective hn he
  unfold Select80.refunds at h
  unfold refunds
  have hy := div_pos hp hl
  linarith only [hc,ht,h,hp,hy,A80N19.net_le hn,A80N09.net_peak hn,A80N09.total_peak hn,
    mul_le_mul_of_nonneg_right h1 hy.le,mul_le_mul_of_nonneg_right hh hy.le,mul_nonneg hs hy.le]

#print axioms witness
#print axioms selected
#print axioms effective

/-- The original seventh-power window and ninth-power precision suffice
for this weaker, but H-scale, bound. -/
theorem original (hn : threshold ≤ N) (he : Even N) (hl : 10^100 ≤ log m)
    (hQ : Q ≤ ⌊√(m:ℝ) / cut 2 m⌋₊) (hq : Q ≤ Wider51.capN N)
    (a : ℕ) (ht : ∀ q ∈ low (A79N09.base N) Q a (Large80.bound m),
      Prefix54.err a m q ≤ Single80.tolerance m) :
    total (A79N09.base N) Q m a ≤ 0.06961 * log N * m / log m ^ 2 := by
  have hl0 : 0 < log m := by linarith
  have hn1 : 10^6 ≤ log N := by linarith only [K15.huge hn]
  have hn0 := log_natCast_nonneg N
  have hmul (d : ℕ) (hd : 0 < d) :
      ∑ q ∈ (slice (A79N09.base N) Q a).filter (fun q ↦ d ∣ q), (q.totient:ℝ)⁻¹ ≤
        0.324021 * log N * (d.totient:ℝ)⁻¹ := by
    refine le_trans ?_ (A78N12.multiple_phi hn he hd)
    refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro q h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨hu,hc⟩ := mem_ambient.mp (mem_filter.mp ha).1
    obtain ⟨h1,h2⟩ := mem_Icc.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans hq⟩,
      (Nat.Coprime.of_dvd_right hc (Article169.A79N09.base_coprime N)).symm⟩,hb⟩
  have hz : extra (A79N09.base N) 2 Q m a ≤ 0 := by
    refine sup'_le _ _ fun q h ↦ ?_
    split
    · exact le_rfl
    next h0 =>
      refine sub_nonpos.mpr ((ht q ((mem_insert.mp h).resolve_left h0)).trans_eq ?_)
      unfold Single80.tolerance tol cut
      congr 1
      ring
  have h := priced a (by positivity) hmul (by decide : 2 ≤ 2) (by decide) hl hQ
  rw [le_antisymm hz (extra_nn _ _ _ _ _),mul_zero,add_zero] at h
  refine h.trans ?_
  field_simp
  nlinarith only [hn1,hn0]
#print axioms original

open private Article169.A79N09.log_range from A79N09

def originalRow (N r : ℕ) : Prop :=
  ∀ q ∈ low (A79N09.base N) (cap (length N r)) (label N r)
    (Large80.bound (↑(N/r:ℕ):ℝ)),
    Prefix54.err (label N r) (N/r) q ≤ Single80.tolerance (N/r)

private theorem switched_cap (hn : threshold ≤ N) (hr : r ∈ rows N) :
    cap (length N r) ≤ Wider51.capN N := by
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr (row_prime hr).pos
  have hn0 : (0:ℝ) < N := Nat.cast_pos.mpr (zero_lt_two.trans_le (above hn))
  have hx : 0 < (length N r:ℝ) := by unfold length; positivity
  have h := (A79N09.transport hn hr)
  have ht := log_le_log hx ((Nat.cast_le.mpr h.1).trans h.2.2.1)
  rw [log_mul (by norm_num) (by positivity)] at ht
  apply Nat.floor_mono
  change (length N r:ℝ)^A80N09.exponent ≤ (N:ℝ)^(0.4999:ℝ)
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hx,log_rpow hn0,A80N09.exponent]
  linarith only [ht,(Article169.A79N09.log_range hn hr).2,K15.huge hn,
    log_le_self (show (0:ℝ) ≤ 1.000023 by norm_num)]

theorem original_rate (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (h : originalRow N r) : rate N r 0 ≤ 0.07 * log N := by
  let m := N/r
  let X := length N r
  have ht : 10^200 ≤ log X := tall hn (Article169.A80N09.at_length hn hr)
  have hg : near X m := near_succ ht
  have hl : 0.999 * log X ≤ log m := by
    unfold near at hg
    linarith only [ht,hg,log_gap ht]
  have hm : m ≤ X := Nat.le_succ _
  have hx : 0 < (X:ℝ) := by linarith only [ht,log_le_self (Nat.cast_nonneg X)]
  have hl0 : 0 < log m := by linarith
  have hy : 0 < log X := by linarith
  have hn0 := log_natCast_nonneg N
  have hs := original hn he (m:=m) (by linarith)
    (cap_le ht hm hg (show 2 ≤ (4:ℕ) by decide)) (switched_cap hn hr) (label N r) h
  have hh : spanErr N r 0 ≤ total (A79N09.base N) (cap X) m (label N r) := by
    unfold spanErr
    have hz (d : ℕ) : delta N r d 0 = 0 := by simp [delta,F20.psiAP]
    simp only [hz,sub_zero]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
    intro d hd
    obtain ⟨hb,hc⟩ := mem_filter.mp (Article169.A80N09.reduced hn hr hd)
    exact mem_filter.mpr ⟨mem_ambient.mpr ⟨hb,(Nat.mem_divisors.mp (mem_filter.mp hd).1).1⟩,hc⟩
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hh.trans hs) (sq_nonneg (log X))) hx.le).trans ?_
  rw [show 0.06961 * log N * m / log m ^ 2 * log X ^ 2 / X =
    (0.06961 * ((m:ℝ)/X) * (log X / log m)^2) * log N by field_simp]
  have h3 : (m:ℝ)/X ≤ 1 := (div_le_one hx).mpr (Nat.cast_le.mpr hm)
  have h4 : log X / log m ≤ 1.002 := (div_le_iff₀ hl0).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 0.06961))
      (pow_le_pow_left₀ (by positivity) h4 2) (by positivity) (by positivity)).trans
        (by norm_num)) hn0

theorem original_gain (hn : threshold ≤ N) (he : Even N)
    (h : ∀ r ∈ inner N, originalRow N r) :
    A78N09.credit N + 3.169199999999999 * (H N / log N) - 0.1393 * H N ≤
      A80N19.offGain80 N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hz : doubleBad N (0.07 * log N) = ∅ := by
    refine eq_empty_of_forall_notMem fun r hr ↦ ?_
    obtain ⟨hi,hh,_⟩ := mem_filter.mp hr
    exact hh.not_ge (original_rate hn he (Article169.A76N09.sub (mem_filter.mp hi).1) (h r hi))
  have hu := A80N09.net_sparse hn he (by positivity : 0 ≤ 0.07 * log N)
  rw [A80N09.badMass,hz,sum_empty,mul_zero,zero_mul] at hu
  refine le_trans ?_ (show A78N09.credit N - A80N19.net80 N ≤ A80N19.offGain80 N
    from le_max_left _ _)
  have heq : log N * (H N / log N) = H N := by field_simp
  linarith only [hu,A80N19.net_le hn,heq]

#print axioms original_rate
#print axioms original_gain
end Article169.A81N09
