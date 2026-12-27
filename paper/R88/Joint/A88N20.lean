import Close87
import A86N05

/-! A finite lower certificate for the cost of a pure volume switch.
In the one-small-factor triple take log sizes r in [.105,.1345),
s in [.16675,.432), t above .432. These are strictly ordered.
Only r and s are sieved against divisors of N. The last prime t is
counted *before* testing N-r*s*t for primality, as in a volume charge.
No lower bound for the surviving prime count is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A88N20
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open private Article169.A81N07.facts from A81N07
open private Article169.Next75A19.strip from Next75A19
open private Article169.A77N01.log_down from A77N01
open private Article169.A86N11.split_interval from A86N11
open private Article169.A86N05.logs_le Article169.A86N05.theta_short from A86N05
local notation "strip" => Article169.Next75A19.strip
local notation "facts" => Article169.A81N07.facts
variable {N r s t : ℕ} {a b : ℝ}

def tails (N r s : ℕ) :=
  (Nat.primesLE ⌊(N:ℝ)/r/s⌋₊).filter fun (t : ℕ) => 0.432 * log N < log t

def price (N s : ℕ) : ℝ := min 0.178 (size N s - 0.1165)

def volume (N : ℕ) : ℝ :=
  ∑ r ∈ strip N 0.105 0.1345, ∑ s ∈ strip N 0.16675 0.432,
    price N s * (tails N r s).card

private theorem large (hn : threshold ≤ N) (ha : 0.1 ≤ a)
    {q : ℕ} (hq : q ∈ strip N a b) : 10^7 ≤ (q:ℝ) := by
  obtain ⟨hp,_,hl,_⟩ := facts hn hq
  have hL := Grid80.tall hn
  have h := (le_div_iff₀ (by linarith only [hL] : 0 < log N)).mp
    (show 0.1 ≤ log q / log N from ha.trans hl)
  linarith only [hL,h,log_le_sub_one_of_pos (Nat.cast_pos.mpr hp.pos)]

private theorem theta_lower {x : ℝ} (hx : 0 < x) (hy : 10^38 ≤ log x) :
    0.999999 * x ≤ Chebyshev.theta x := by
  have h2 : 2 ≤ x := by linarith only [hy,log_le_sub_one_of_pos hx]
  have hpow : 2000000 ≤ log x ^ 14 :=
    le_trans (by linarith only [hy] : 2000000 ≤ log x)
      (le_self_pow₀ (by linarith only [hy]) (by decide))
  have hE : 2*x/log x ^ 14 ≤ 0.000001 * x := by
    rw [div_le_iff₀ (by linarith only [hpow])]
    linarith only [mul_le_mul_of_nonneg_right hpow hx.le]
  linarith only [(abs_le.mp (A81N11.theta_fourteen h2 hy)).1,hE]

private theorem count (hn : threshold ≤ N) (hr : r ∈ strip N 0.105 0.1345)
    (hs : s ∈ strip N 0.16675 0.432) :
    0.99998 * ((N:ℝ)/r/s) ≤
      (tails N r s).card * ((0.895 - size N s) * log N) := by
  obtain ⟨pr,_,lr,ur⟩ := facts hn hr
  obtain ⟨ps,_,ls,us⟩ := facts hn hs
  have hL := Grid80.tall hn
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have lp : 0 < log N := by linarith only [hL]
  have rp : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have sp : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  let x := (N:ℝ)/r/s
  have hx : 0 < x := by unfold x; positivity
  have e : log x = log N - log r - log s := by
    unfold x
    rw [log_div (by positivity) sp.ne',log_div hN.ne' rp.ne']
  unfold size at lr ur ls us
  have hlog : 0.4335 * log N ≤ log x := by
    linarith only [e,(div_lt_iff₀ lp).mp ur,(div_lt_iff₀ lp).mp us]
  have hup : log x ≤ (0.895-size N s)*log N := by
    unfold size
    rw [sub_mul,div_mul_cancel₀ _ lp.ne']
    linarith only [e,(le_div_iff₀ lp).mp lr]
  let P := Nat.primesLE ⌊x⌋₊
  let f := fun t : ℕ => 0.432 * log N < log t
  have hi : (∑ t ∈ P.filter f, log t) ≤
      (tails N r s).card * ((0.895-size N s)*log N) := by
    refine le_trans (sum_le_sum (g:=fun _ => (0.895-size N s)*log N) (fun t ht => ?_)) ?_
    · obtain ⟨le,pt⟩ := Nat.mem_primesLE.mp (mem_filter.mp ht).1
      exact (log_le_log (Nat.cast_pos.mpr pt.pos) ((Nat.le_floor_iff hx.le).mp le)).trans hup
    rw [sum_const,nsmul_eq_mul,show P.filter f = tails N r s by ext t; simp [P,f,x,tails]]
  have lo : (∑ t ∈ P.filter (fun t => ¬ f t), log t) ≤ 1.5 * (x / 10^5) := by
    apply le_trans _ (Article169.A86N05.theta_short _ (by positivity))
    apply Article169.A86N05.logs_le
    intro t ht
    obtain ⟨h,hl⟩ := mem_filter.mp ht
    have pt := Nat.prime_of_mem_primesLE h
    refine ⟨pt,(log_le_log_iff (Nat.cast_pos.mpr pt.pos) (by positivity)).mp ?_⟩
    rw [log_div hx.ne' (by norm_num)]
    have h5 : log (10^5:ℝ) ≤ 10^5-1 := log_le_sub_one_of_pos (by norm_num)
    linarith only [not_lt.mp hl,hlog,hL,h5]
  have ht := theta_lower hx (by linarith only [hlog,hL])
  rw [Chebyshev.theta_eq_sum_primesLE,← sum_filter_add_sum_filter_not P f] at ht
  change 0.99998 * x ≤ _
  linarith only [hi,lo,ht,hx]

private theorem compare {q : ℕ} (h : 10^7 ≤ (q:ℝ)) :
    0.999999 * Z13.a q ≤ (1:ℝ) / q := by
  unfold Z13.a
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith only [h]) (by linarith only [h])]
  linarith only [h]

def kernel (x : ℝ) := min 0.178 (x - 0.1165) / (0.895 - x)

private theorem point (hn : threshold ≤ N) (hr : r ∈ strip N 0.105 0.1345)
    (hs : s ∈ strip N 0.16675 0.432) :
    (0.9999 * ((N:ℝ) / log N) * Z13.a r) * (kernel (size N s) * Z13.a s) ≤
      price N s * (tails N r s).card := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hr0 := large hn (by norm_num) hr
  have hs0 := large hn (by norm_num) hs
  have hr1 : 0 ≤ Z13.a r := by unfold Z13.a; exact div_nonneg zero_le_one (by linarith only [hr0])
  have hs1 : 0 ≤ Z13.a s := by unfold Z13.a; exact div_nonneg zero_le_one (by linarith only [hs0])
  obtain ⟨_,_,sl,su⟩ := facts hn hs
  have hc : 0 < 0.895 - size N s := by linarith only [su]
  have hp : 0 ≤ price N s := le_min (by norm_num) (by linarith only [sl])
  have h := mul_le_mul (compare hr0) (compare hs0) (by positivity) (by positivity)
  have h' : 0.9999 * (N:ℝ) * Z13.a r * Z13.a s ≤ 0.99998 * ((N:ℝ)/r/s) := by
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) N),
      show 0 ≤ (N:ℝ) * Z13.a r * Z13.a s by positivity]
  have hh := mul_le_mul_of_nonneg_left (h'.trans (count hn hr hs)) hp
  refine (mul_le_mul_iff_left₀ (mul_pos hc hL)).mp ?_
  change _ * (price N s / (0.895 - size N s) * _) * _ ≤ _
  convert hh using 1 <;> field_simp

private theorem mass (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) {l : ℝ} (hx : l + 2/10^12 ≤ log (b/a)) :
    l ≤ ∑ q ∈ strip N a b, Z13.a q :=
  le_trans (by linarith only [hx]) (BD11.interval_lower hn ha hab hb)

private theorem band (hn : threshold ≤ N) (ha : 0.16675 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 0.432) (l w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 0.178)
    (hc : w ≤ a - 0.1165) (hx : l + 2/10^12 ≤ log (b/a)) :
    w / (0.895-a) * l ≤ ∑ q ∈ strip N a b, kernel (size N q) * Z13.a q := by
  have h : 0 < 0.895-a := by linarith only [hab,hb]
  refine le_trans (mul_le_mul_of_nonneg_left (mass hn (by linarith only [ha]) hab
    (by linarith only [hb]) hx) (div_nonneg hw h.le)) ?_
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,hl,hu⟩ := facts hn hq
  refine mul_le_mul_of_nonneg_right ?_
    (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le)))
  rw [kernel,div_le_div_iff₀ h (by linarith only [hu,hb])]
  have hm : w ≤ min 0.178 (size N q - 0.1165) := le_min hw' (by linarith only [hc,hl])
  exact (mul_le_mul_of_nonneg_left (by linarith only [hl] : 0.895 - size N q ≤ 0.895-a) hw).trans
    (mul_le_mul_of_nonneg_right hm h.le)

private theorem inner (hn : threshold ≤ N) :
    0.202307 ≤ ∑ q ∈ strip N 0.16675 0.432, kernel (size N q) * Z13.a q := by
  have u0 := Article169.A86N11.split_interval hn (by norm_num : (0.16675:ℝ) ≤ 0.2)
    (by norm_num : (0.2:ℝ) ≤ 0.432)
  rw [u0.1,sum_union u0.2]
  have p0 := band hn (a:=0.16675) (b:=0.2) (by norm_num) (by norm_num) (by norm_num)
    0.18182 0.05025 (by norm_num) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have u1 := Article169.A86N11.split_interval hn (by norm_num : (0.2:ℝ) ≤ 0.23)
    (by norm_num : (0.23:ℝ) ≤ 0.432)
  rw [u1.1,sum_union u1.2]
  have p1 := band hn (a:=0.2) (b:=0.23) (by norm_num) (by norm_num) (by norm_num)
    0.13976 0.0835 (by norm_num) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have u2 := Article169.A86N11.split_interval hn (by norm_num : (0.23:ℝ) ≤ 0.26)
    (by norm_num : (0.26:ℝ) ≤ 0.432)
  rw [u2.1,sum_union u2.2]
  have p2 := band hn (a:=0.23) (b:=0.26) (by norm_num) (by norm_num) (by norm_num)
    0.122601 0.1135 (by norm_num) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have u3 := Article169.A86N11.split_interval hn (by norm_num : (0.26:ℝ) ≤ 0.2945)
    (by norm_num : (0.2945:ℝ) ≤ 0.432)
  rw [u3.1,sum_union u3.2]
  have p3 := band hn (a:=0.26) (b:=0.2945) (by norm_num) (by norm_num) (by norm_num)
    0.124596 0.1435 (by norm_num) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have u4 := Article169.A86N11.split_interval hn (by norm_num : (0.2945:ℝ) ≤ 0.33)
    (by norm_num : (0.33:ℝ) ≤ 0.432)
  rw [u4.1,sum_union u4.2]
  have p4 := band hn (a:=0.2945) (b:=0.33) (by norm_num) (by norm_num) (by norm_num)
    0.113812 0.178 (by norm_num) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have u5 := Article169.A86N11.split_interval hn (by norm_num : (0.33:ℝ) ≤ 0.37)
    (by norm_num : (0.37:ℝ) ≤ 0.432)
  rw [u5.1,sum_union u5.2]
  have p5 := band hn (a:=0.33) (b:=0.37) (by norm_num) (by norm_num) (by norm_num)
    0.114409 0.178 (by norm_num) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have u6 := Article169.A86N11.split_interval hn (by norm_num : (0.37:ℝ) ≤ 0.402)
    (by norm_num : (0.402:ℝ) ≤ 0.432)
  rw [u6.1,sum_union u6.2]
  have p6 := band hn (a:=0.37) (b:=0.402) (by norm_num) (by norm_num) (by norm_num)
    0.082948 0.178 (by norm_num) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have p7 := band hn (a:=0.402) (b:=0.432) (by norm_num) (by norm_num) (by norm_num)
    0.071972 0.178 (by norm_num) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  linarith only [p0,p1,p2,p3,p4,p5,p6,p7]

theorem volume_floor (hn : threshold ≤ N) :
    0.05008 * ((N:ℝ)/log N) ≤ volume N := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hr : 0.24760 ≤ ∑ q ∈ strip N 0.105 0.1345, Z13.a q :=
    mass hn (by norm_num) (by norm_num) (by norm_num)
      (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have h := sum_le_sum fun r h => sum_le_sum fun s k => point hn (r:=r) (s:=s) h k
  simp only [← mul_sum,← sum_mul] at h
  refine le_trans ?_ h
  have hc : 0 ≤ 0.9999 * ((N:ℝ)/log N) := by positivity
  have hx := mul_le_mul_of_nonneg_left hr hc
  refine le_trans ?_ (mul_le_mul hx (inner hn) (by norm_num)
    (le_trans (by positivity) hx))
  linarith only [show 0 ≤ ((N:ℝ)/log N) by positivity]

/-- A pure pre-sieve volume charge already exceeds all three R87 net
targets on this single piece if no credits are applied. -/
theorem switch_floor (hn : threshold ≤ N) :
    0.40064 * H N ≤ 8 * CN N / log N * volume N := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (volume_floor hn)
    (by positivity : 0 ≤ 8 * CN N / log N))
  exact le_of_eq (by unfold H; ring)

#print axioms volume_floor
#print axioms switch_floor

/-! Optimize the medium-prime debit in the signed cancellation identity.
On each bin use a separate secant of s F(s) followed by a separate
secant of the weighted rate. Only the global error is charged. -/
namespace Medium
open Kernel53 Scheme53 Ideal53 Ux17
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open Core53 GoldbachBelowTwo.Sieve.Linear Moment79
open A81N07 (stage right)
open C86N02 (rate debit)
open private Article169.A81N07.X Article169.A81N07.rad Article169.A81N07.moment
  Article169.A81N07.stage_eq from A81N07
open private Article169.BN05.point Article169.BN05.area Article169.BN05.integral_cap from Route58.N05
open private Article169.C86N02.stageAct Article169.C86N02.jointErr
  Article169.C86N02.joint_error Article169.C86N02.coeff_eq from C86N02
open private Article169.A78N02.scale from A78N02
local notation "rad" => Article169.A81N07.rad
local notation "X₀" => Article169.A81N07.X
local notation "act" => Article169.C86N02.stageAct
local notation "err" => Article169.C86N02.jointErr
attribute [local irreducible] Mertens52.eps

private theorem vertex (i : ℕ) (h : i ≤ 94) {s a : ℚ} {A B : ℝ}
    (hs : Article169.BN05.point i = s-1) (ha : Article169.BN05.area i = a)
    (hl : (3:ℝ) ≤ s) (hr : (s:ℝ) ≤ 5) (hn : (0:ℝ) ≤ a)
    (hh : 3.5621452 * (1 + (a:ℝ)) ≤ A + B * (s:ℝ)) :
    (s:ℝ) * buchstabF cBuchstab s ≤ A + B * (s:ℝ) := by
  have hJ := Article169.BN05.integral_cap i h
  rw [hs,ha,Rat.cast_sub,Rat.cast_one] at hJ
  rw [buchstabF_eq_on_3_5 _ hl hr,← mul_assoc,mul_div_cancel₀ _ (by linarith : (s:ℝ) ≠ 0)]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ) cBuchstab_pos.le).trans
    ((mul_le_mul_of_nonneg_right BP15.constant_upper (by linarith : (0:ℝ) ≤ 1 + a)).trans hh)

private def env (A B x : ℝ) := (x-0.1165) * (A*0.105/(0.499899-x) + (B+1/10^12))

private theorem chord {x A B m c : ℝ} (hl : a ≤ x) (hu : x ≤ b) (hab : a < b)
    (hb : b ≤ 0.16675) (hm : B+1/10^12 ≤ m)
    (ha : env A B a ≤ m*a-c) (hr : env A B b ≤ m*b-c) :
    env A B x ≤ m*x-c := by
  unfold env at ha hr ⊢
  simp only [mul_add,← mul_div_assoc,← le_sub_iff_add_le] at ha hr ⊢
  rw [div_le_iff₀ (by linarith only [hb,hab] : 0 < 0.499899-a)] at ha
  rw [div_le_iff₀ (by linarith only [hb] : 0 < 0.499899-b)] at hr
  rw [div_le_iff₀ (by linarith only [hb,hu] : 0 < 0.499899-x)]
  refine (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp ?_
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sub_pos.mpr hab).le)
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
  linarith only [h1,h2,h3]

private theorem local_factor (hn : threshold ≤ N) {q : ℕ} {l u A B : ℝ}
    (hl : 0.1345 ≤ size N q) (hu : size N q ≤ 0.16675)
    (hs₁ : 2 ≤ l) (hs₂ : l ≤ (0.499899-size N q)/0.105)
    (hs₃ : (0.499899-size N q)/0.105 ≤ u)
    (h1 : l * buchstabF cBuchstab l ≤ A+B*l)
    (h2 : u * buchstabF cBuchstab u ≤ A+B*u) :
    rate N q * Kernel53.factor true N 0.105 (rad N q) ≤ env A B (size N q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.105 (rad N q)) / log (Core53.z N 0.105) =
      (0.499899-size N q)/0.105 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899-size N q by linarith only [hu])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  have hx := BQ15.numerator (by linarith only [hs₁] : 0 < l) hs₂ hs₃ (Or.inl hs₁) h1 h2
  unfold rate env
  simp only [Kernel53.factor,ite_true,hs]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hl])
  rw [← add_assoc]
  refine add_le_add ?_ he
  rw [← sub_le_iff_le_add,le_div_iff₀ (by linarith only [hu] : 0 < 0.499899-size N q)]
  linear_combination 0.105 * hx

private def netAt (N q : ℕ) := rate N q * act N q - 0.05025 * err N q

private theorem major (hn : threshold ≤ N) (he : Even N) {q : ℕ} {v : ℝ}
    (pr : q.Prime) (hl : 0.1345 ≤ size N q) (hu : size N q ≤ 0.16675)
    (hh : rate N q * Kernel53.factor true N 0.105 (rad N q) ≤ v) :
    netAt N q ≤ X₀ N * (v * Z13.a q) := by
  have hX : 0 ≤ X₀ N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hw : 0 ≤ rate N q := by unfold rate; linarith only [hl]
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) q (rad N q)).2
  have hi' := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
      Ideal53.price true N q 0.105 (rad N q) (T09.X N)))
  unfold netAt
  rw [sub_le_iff_le_add]
  refine (mul_le_mul_of_nonneg_left (hi.trans hi') hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold rate; linarith only [hu]) (abs_nonneg _))
  rw [← Article169.C86N02.coeff_eq pr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity : (0:ℝ) ≤ 1/q.totient)) hX)
  exact le_of_eq (by unfold Article169.A81N07.X Ideal53.price; ring)

private theorem bin (hn : threshold ≤ N) (he : Even N) (a b A B m c z v : ℝ) (l u : ℚ)
    (ha : 0.1345 ≤ a) (hab : a < b) (hb : b ≤ 0.16675)
    (hl : (2:ℝ) ≤ l) (hlo : (l:ℝ) ≤ (0.499899-b)/0.105)
    (hhi : (0.499899-a)/0.105 ≤ (u:ℝ))
    (h1 : (l:ℝ) * buchstabF cBuchstab l ≤ A+B*l)
    (h2 : (u:ℝ) * buchstabF cBuchstab u ≤ A+B*u)
    (hm : B+1/10^12 ≤ m) (hm' : 0 ≤ m) (hc : 0 ≤ c)
    (h3 : env A B a ≤ m*a-c) (h4 : env A B b ≤ m*b-c)
    (hz : z ≤ log (b/a)) (hv : m*(b-a+1/10^12) - c*(z-2/10^12) ≤ v) :
    (∑ q ∈ strip N a b, netAt N q) ≤ X₀ N * v := by
  have hX : 0 ≤ X₀ N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hy : (∑ q ∈ strip N a b, size N q * Z13.a q) ≤ b-a + 1/10^12 := by
    simpa only [size,Z13.a,mul_one_div] using Article169.A81N07.moment hn
      (by linarith only [ha] : 0.01 ≤ a) hab.le
  have hx : z-2/10^12 ≤ ∑ q ∈ strip N a b, Z13.a q :=
    (sub_le_sub hz le_rfl).trans (BD11.interval_lower hn (by linarith only [ha]) hab.le
      (by linarith only [hb]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sub_le_sub (mul_le_mul_of_nonneg_left hy hm') (mul_le_mul_of_nonneg_left hx hc)).trans hv) hX)
  rw [mul_sum,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,hs,ht⟩ := facts hn hq
  rw [← mul_assoc,← sub_mul]
  have hL := ha.trans hs
  have hU := ht.le.trans hb
  exact major hn he pr hL hU ((local_factor hn hL hU hl
    (hlo.trans (div_le_div_of_nonneg_right (sub_le_sub_left ht.le _) (by norm_num)))
    ((div_le_div_of_nonneg_right (sub_le_sub_left hs _) (by norm_num)).trans hhi) h1 h2).trans
    (chord hs ht.le hab hb hm h3 h4))

private theorem panel0 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.1345 0.13738760145, netAt N q) ≤ X₀ N * 0.00044192311 := by
  refine bin hn he 0.1345 0.13738760145 1.7803965776 0.5564593948
    1.0975475218 0.1283948995 0.0212419397 0.00044192311 3.45248951 3.48993951
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 61 (by decide) (a:=0.039139786) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 66 (by decide) (a:=0.044990026) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel1 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.13738760145 0.13948760145, netAt N q) ≤ X₀ N * 0.00035729454 := by
  refine bin hn he 0.13738760145 0.13948760145 1.8568990205 0.5343007633
    1.1064487545 0.1296178185 0.0151695799 0.00035729454 3.43248951 3.45248951
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 59 (by decide) (a:=0.036139904) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 61 (by decide) (a:=0.039139786) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel2 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.13948760145 0.14170520145, netAt N q) ≤ X₀ N * 0.00040932212 := by
  refine bin hn he 0.13948760145 0.14170520145 1.9138157061 0.5177190125
    1.114512134 0.1307425599 0.0157731346 0.00040932212 3.41136951 3.43248951
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 56 (by decide) (a:=0.033070342) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 59 (by decide) (a:=0.036139904) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel3 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.14170520145 0.14386662645, netAt N q) ≤ X₀ N * 0.00042991979 := by
  refine bin hn he 0.14170520145 0.14386662645 1.9732461974 0.5002977126
    1.123191497 0.1319724708 0.0151378116 0.00042991979 3.39078451 3.41136951
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 53 (by decide) (a:=0.030179211) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 56 (by decide) (a:=0.033070342) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel4 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.14386662645 0.14668745145, netAt N q) ≤ X₀ N * 0.00060604214 := by
  refine bin hn he 0.14386662645 0.14668745145 2.0431534591 0.4796808726
    1.1337397999 0.1334900196 0.0194174774 0.00060604214 3.36391951 3.39078451
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 50 (by decide) (a:=0.026561552) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 53 (by decide) (a:=0.030179211) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel5 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.14668745145 0.14910035145, netAt N q) ≤ X₀ N * 0.00055788558 := by
  refine bin hn he 0.14668745145 0.14910035145 2.1190330097 0.4571239861
    1.1455942555 0.1352289195 0.0163154362 0.00055788558 3.34093951 3.36391951
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 46 (by decide) (a:=0.023612568) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 50 (by decide) (a:=0.026561552) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel6 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.14910035145 0.15199887645, netAt N q) ≤ X₀ N * 0.00071725715 := by
  refine bin hn he 0.14910035145 0.15199887645 2.1990384868 0.4331769865
    1.1585486912 0.1371604304 0.01925355 0.00071725715 3.31333451 3.34093951
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 43 (by decide) (a:=0.020255644) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 46 (by decide) (a:=0.023612568) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel7 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.15199887645 0.15392615145, netAt N q) ≤ X₀ N * 0.00050479718 := by
  refine bin hn he 0.15199887645 0.15392615145 2.2741009106 0.4105223395
    1.1711172354 0.139070835 0.0125998222 0.00050479718 3.29497951 3.31333451
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 40 (by decide) (a:=0.018140307) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 43 (by decide) (a:=0.020255644) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel8 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.15392615145 0.15618260145, netAt N q) ≤ X₀ N * 0.00061887474 := by
  refine bin hn he 0.15392615145 0.15618260145 2.3414325648 0.3900877195
    1.1827344255 0.1408590243 0.0145528934 0.00061887474 3.27348951 3.29497951
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 37 (by decide) (a:=0.015786954) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 40 (by decide) (a:=0.018140307) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel9 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.15618260145 0.15814872645, netAt N q) ≤ X₀ N * 0.00056340215 := by
  refine bin hn he 0.15618260145 0.15814872645 2.4113453857 0.3687304429
    1.1951309439 0.1427951448 0.012510052 0.00056340215 3.25476451 3.27348951
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 34 (by decide) (a:=0.013848662) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 37 (by decide) (a:=0.015786954) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel10 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.15814872645 0.16040517645, netAt N q) ≤ X₀ N * 0.00067397401 := by
  refine bin hn he 0.15814872645 0.16040517645 2.4834620251 0.3465731903
    1.2082750893 0.1448738747 0.01416707 0.00067397401 3.23327451 3.25476451
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 31 (by decide) (a:=0.011757827) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 34 (by decide) (a:=0.013848662) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel11 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.16040517645 0.16301337645, netAt N q) ≤ X₀ N * 0.00081504764 := by
  refine bin hn he 0.16040517645 0.16301337645 2.5693078081 0.3200224651
    1.2243839453 0.1474578186 0.0161292944 0.00081504764 3.20843451 3.23327451
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 28 (by decide) (a:=0.009526206) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 31 (by decide) (a:=0.011757827) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel12 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.16301337645 0.16523097645, netAt N q) ≤ X₀ N * 0.00072298509 := by
  refine bin hn he 0.16301337645 0.16523097645 2.6573330797 0.292586882
    1.2414194252 0.1502348297 0.0135120906 0.00072298509 3.18731451 3.20843451
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 25 (by decide) (a:=0.007791455) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 28 (by decide) (a:=0.009526206) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem panel13 (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ strip N 0.16523097645 0.16675, netAt N q) ≤ X₀ N * 0.00051099909 := by
  refine bin hn he 0.16523097645 0.16675 2.7448618107 0.2651252899
    1.256203726 0.1526776541 0.0091513324 0.00051099909 3.16433451 3.18731451
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (vertex 21 (by decide) (a:=0.006081087) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (vertex 25 (by decide) (a:=0.007791455) (by decide +kernel) (by decide +kernel)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [env]) (by norm_num [env])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
    (by norm_num)

private theorem all_bins (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ right N, netAt N q) ≤ X₀ N * 0.00792972433 := by
  unfold right
  have u0 := Article169.A86N11.split_interval hn (by norm_num : (0.1345:ℝ) ≤ 0.13738760145)
    (by norm_num : (0.13738760145:ℝ) ≤ 0.16675)
  rw [u0.1,sum_union u0.2]
  have u1 := Article169.A86N11.split_interval hn (by norm_num : (0.13738760145:ℝ) ≤ 0.13948760145)
    (by norm_num : (0.13948760145:ℝ) ≤ 0.16675)
  rw [u1.1,sum_union u1.2]
  have u2 := Article169.A86N11.split_interval hn (by norm_num : (0.13948760145:ℝ) ≤ 0.14170520145)
    (by norm_num : (0.14170520145:ℝ) ≤ 0.16675)
  rw [u2.1,sum_union u2.2]
  have u3 := Article169.A86N11.split_interval hn (by norm_num : (0.14170520145:ℝ) ≤ 0.14386662645)
    (by norm_num : (0.14386662645:ℝ) ≤ 0.16675)
  rw [u3.1,sum_union u3.2]
  have u4 := Article169.A86N11.split_interval hn (by norm_num : (0.14386662645:ℝ) ≤ 0.14668745145)
    (by norm_num : (0.14668745145:ℝ) ≤ 0.16675)
  rw [u4.1,sum_union u4.2]
  have u5 := Article169.A86N11.split_interval hn (by norm_num : (0.14668745145:ℝ) ≤ 0.14910035145)
    (by norm_num : (0.14910035145:ℝ) ≤ 0.16675)
  rw [u5.1,sum_union u5.2]
  have u6 := Article169.A86N11.split_interval hn (by norm_num : (0.14910035145:ℝ) ≤ 0.15199887645)
    (by norm_num : (0.15199887645:ℝ) ≤ 0.16675)
  rw [u6.1,sum_union u6.2]
  have u7 := Article169.A86N11.split_interval hn (by norm_num : (0.15199887645:ℝ) ≤ 0.15392615145)
    (by norm_num : (0.15392615145:ℝ) ≤ 0.16675)
  rw [u7.1,sum_union u7.2]
  have u8 := Article169.A86N11.split_interval hn (by norm_num : (0.15392615145:ℝ) ≤ 0.15618260145)
    (by norm_num : (0.15618260145:ℝ) ≤ 0.16675)
  rw [u8.1,sum_union u8.2]
  have u9 := Article169.A86N11.split_interval hn (by norm_num : (0.15618260145:ℝ) ≤ 0.15814872645)
    (by norm_num : (0.15814872645:ℝ) ≤ 0.16675)
  rw [u9.1,sum_union u9.2]
  have u10 := Article169.A86N11.split_interval hn (by norm_num : (0.15814872645:ℝ) ≤ 0.16040517645)
    (by norm_num : (0.16040517645:ℝ) ≤ 0.16675)
  rw [u10.1,sum_union u10.2]
  have u11 := Article169.A86N11.split_interval hn (by norm_num : (0.16040517645:ℝ) ≤ 0.16301337645)
    (by norm_num : (0.16301337645:ℝ) ≤ 0.16675)
  rw [u11.1,sum_union u11.2]
  have u12 := Article169.A86N11.split_interval hn (by norm_num : (0.16301337645:ℝ) ≤ 0.16523097645)
    (by norm_num : (0.16523097645:ℝ) ≤ 0.16675)
  rw [u12.1,sum_union u12.2]
  linarith only [panel0 hn he,panel1 hn he,panel2 hn he,panel3 hn he,panel4 hn he,panel5 hn he,panel6 hn he,panel7 hn he,panel8 hn he,panel9 hn he,panel10 hn he,panel11 hn he,panel12 hn he,panel13 hn he]

theorem stage_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, debit N p) ≤ 0.08481357191628211 * H N := by
  have h : (∑ p ∈ stage N, debit N p) = ∑ q ∈ right N, rate N q * act N q := by
    simp only [debit,C86N02.marks,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [Article169.C86N02.stageAct,← V04.sift_mark,expand _ _ _ (is_prime _ _),mul_sum,
      Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  have ht := all_bins hn he
  unfold netAt Article169.A81N07.X at ht
  rw [sum_sub_distrib,← mul_sum] at ht
  rw [h]
  linarith only [ht,Article169.A78N02.scale hn he,Article169.C86N02.joint_error hn he]

end Medium

open Close86 (gap)
open Cut87 (bill plain tailRows cut)
open Panel87 (middle remaining)

theorem left_budget (hn : threshold ≤ N) (he : Even N) :
    0.309501087244093768 * H N < Close87.left N + 0.178 * gap N := by
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  unfold Close87.left Panel87.credit
  linarith only [Balance87.direct hn he,hs,C86N02.net_identity hn,
    Medium.stage_upper hn he,C86N13.pair_price hn he,C86N13.pair_count hn he]

#print axioms Medium.stage_upper
#print axioms left_budget

/-! In the ordered large triple, retain the increase in the second
factor's denominator across each of four moving subintervals. -/
namespace Triple
open Next75A03 (interval)
open C86N10 (leftSet block union_mass harm triangle core core_mono)
open private Article169.C86N10.Edge.pos_interval Article169.C86N10.Edge.refined
  Article169.C86N10.Edge.quarter Article169.C86N10.Edge.half from C86N10

private def slope (a b : ℝ) :=
  (1/a + 1/(a+(1-3*a)/8) + 1/(a+2*(1-3*a)/8) + 1/(b+3*(1-3*b)/8))/4

private theorem pos (ha : 0.2945 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    0 ≤ slope a b := by
  have h0 : 0 < a := by linarith
  have h1 : 0 < b := by linarith
  have h2 : 0 ≤ 1-3*a := by linarith
  have h3 : 0 ≤ 1-3*b := by linarith
  unfold slope
  positivity

private theorem row (hn : threshold ≤ N) (ha : 0.2945 ≤ a) (hb : b ≤ 1/3)
    (hl : a ≤ size N r) (hu : size N r ≤ b) :
    (∑ t ∈ interval N (size N r) ((1-size N r)/2), (t:ℝ)⁻¹) ≤
      ((1-3*size N r)/2 + 4/10^12) * slope a b := by
  have hh := Article169.C86N10.Edge.refined hn (by linarith : 0.01 ≤ size N r)
    (by linarith : size N r ≤ (1-size N r)/2)
  simp only [one_div] at hh
  refine hh.trans ?_
  let w := ((1-3*size N r)/2 + 4/10^12)/4
  have cmp (x y d : ℝ) (h : 0 < d) (hx : d ≤ x) (hy : y - x + 1/10^12 = w) :
      (y-x+1/10^12)/x ≤ w/d := by
    rw [hy]
    exact div_le_div_of_nonneg_left (by unfold w; linarith) h hx
  unfold Article169.C86N10.Edge.quarter Article169.C86N10.Edge.half
  refine le_trans (b:=(w/a + w/(a+(1-3*a)/8)) +
      (w/(a+2*(1-3*a)/8) + w/(b+3*(1-3*b)/8))) ?_ (le_of_eq ?_)
  · refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_) <;>
      apply cmp <;> first | ring1 | linarith
  unfold w slope
  ring

private def area (a b : ℝ) :=
  ((b-a+2/10^12) * ((1-3*b)/2+4/10^12) + (3/4)*(b-a+2/10^12)^2) / a * slope a b

private theorem bound (hn : threshold ≤ N) (ha : 0.2945 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    ∑ m ∈ leftSet N a b, (m:ℝ)⁻¹ ≤ area a b := by
  have ha' : 0.01 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  let S := interval N a b
  have hs : ∀ r ∈ S, r.Prime ∧ a ≤ size N r ∧ size N r ≤ b := by
    intro r hr
    obtain ⟨pr,h1,h2⟩ := Article169.C86N10.Edge.pos_interval hn hr
    exact ⟨pr,h1,h2.le⟩
  have e : 0 ≤ (1-3*b)/2+4/10^12 := by linarith
  have h0 := pos ha hab hb
  refine (sum_le_sum_of_subset_of_nonneg (show leftSet N a b ⊆ S.biUnion (block N)
    from filter_subset _ _) (fun _ _ _ => by positivity)).trans ((union_mass S N).trans ?_)
  refine le_trans (b:=(∑ r ∈ S, (r:ℝ)⁻¹) * (((1-3*b)/2+4/10^12)*slope a b) +
    (∑ r ∈ S, (r:ℝ)⁻¹ * (b-size N r)) * ((3/2)*slope a b)) ?_ ?_
  · rw [sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨pr,hl,hu⟩ := hs r hr
    rw [block,sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left pr.pos h)]
    simp only [Nat.cast_mul,mul_inv_rev,← sum_mul]
    exact (mul_le_mul_of_nonneg_right (row hn ha hb hl hu)
      (by positivity : 0 ≤ (r:ℝ)⁻¹)).trans_eq (by ring)
  refine (add_le_add (mul_le_mul_of_nonneg_right (harm hn ha' hab hs) (mul_nonneg e h0))
    (mul_le_mul_of_nonneg_right (triangle hn ha' hab hs) (by positivity))).trans_eq ?_
  unfold area
  ring

private theorem step (hn : threshold ≤ N) (he : Even N) (a b c : ℝ)
    (ha : 0.2945 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3)
    (hc : (24.00535 * area a b + 1/10^99) * 0.178 ≤ c) :
    C86N10.bill N a - C86N10.bill N b ≤ c * H N := by
  have h := (card_le_card (C86N10.cover hn a b)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le card_image_le))
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hp := (P13.hpos (above hn)).le
  have harea := mul_le_mul_of_nonneg_left (bound hn ha hab hb)
    (show 0 ≤ 24.00535 * H N by positivity)
  have hk : ((core N a \ core N b).card:ℝ) ≤ (24.00535 * area a b + 1/10^99) * H N := by
    linarith only [hp,h',Product86.cutoff_small hn,
      C86N10.sieve hn he (C86N10.good_left (b:=b) hn (by linarith : 0.166633 ≤ a)),harea]
  rw [C86N10.bill,C86N10.bill,← sum_sdiff_eq_sub (core_mono N hab)]
  refine (sum_le_sum (fun i hi => (C86N10.price hn hi).trans (min_le_left _ _))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [hk,mul_le_mul_of_nonneg_right hc hp]

set_option maxHeartbeats 18000000 in
theorem closed_slice (hn : threshold ≤ N) (he : Even N) :
    C86N10.bill N 0.2945 ≤ 0.0491480349 * H N := by
  have t0 := step hn he 0.294500 0.295831 0.0035047259
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t1 := step hn he 0.295831 0.297185 0.0034174790
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t2 := step hn he 0.297185 0.298563 0.0033269573
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t3 := step hn he 0.298563 0.299967 0.0032350113
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t4 := step hn he 0.299967 0.301400 0.0031429339
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t5 := step hn he 0.301400 0.302863 0.0030453488
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t6 := step hn he 0.302863 0.304361 0.0029495131
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t7 := step hn he 0.304361 0.305896 0.0028477591
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t8 := step hn he 0.305896 0.307472 0.0027425556
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t9 := step hn he 0.307472 0.309095 0.0026351855
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t10 := step hn he 0.309095 0.310771 0.0025227910
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t11 := step hn he 0.310771 0.312507 0.0024037560
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t12 := step hn he 0.312507 0.314315 0.0022805610
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t13 := step hn he 0.314315 0.316208 0.0021480393
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t14 := step hn he 0.316208 0.318205 0.0020047368
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t15 := step hn he 0.318205 0.320334 0.0018470167
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t16 := step hn he 0.320334 0.322644 0.0016716511
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t17 := step hn he 0.322644 0.325220 0.0014644411
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t18 := step hn he 0.325220 0.328269 0.0012010115
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  have t19 := step hn he 0.328269 (1/3) 0.0007565609
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,slope])
  linarith only [C86N10.end_bill hn,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19]
end Triple
#print axioms Triple.closed_slice

def duplicate (N : ℕ) := bill N (C86N01.first N 0.16675 0.16935 \ tailRows N 39000)

theorem duplicate_nn (N : ℕ) : 0 ≤ duplicate N := by
  unfold duplicate Cut87.bill
  refine sum_nonneg fun p hp => ?_
  have h := (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1
  exact (mem_filter.mp (mem_filter.mp h).1).2.le

private theorem exact_cut (N : ℕ) (S T : Finset ℕ) :
    bill N S + bill N (T \ S) = bill N (S \ T) + bill N T := by
  have e : S ∪ (T \ S) = (S \ T) ∪ T := by
    ext i
    simp only [mem_union,mem_sdiff]
    tauto
  have h1 : Disjoint S (T \ S) := disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
  have h2 : Disjoint (S \ T) T := disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 g
  unfold bill
  rw [← sum_union h1,← sum_union h2,e]

theorem net_budget (hn : threshold ≤ N) (he : Even N) :
    0.227627616457693768 * H N + duplicate N < Close87.net N + 0.178 * gap N := by
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h1 : C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := cut N (plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have hs : C86N04.peak N ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hc : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by
    norm_num; exact h
  have h3 : bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have h4 : bill N (C86N10.core N 0.2945) ≤ 0.0491480349 * H N :=
    Triple.closed_slice hn he
  have h5 : bill N (tailRows N 39000) + duplicate N =
      bill N (middle N) + bill N (C86N01.first N 0.16675 0.16935) := exact_cut N _ _
  have h6 : bill N (middle N) ≤ bill N (remaining N) + bill N (C86N10.core N 0.2945) :=
    cut N _ _ (filter_subset _ _)
  have h7 : bill N (Cut87.strip N 39000) ≤ bill N (tailRows N 39000) + bill N (C86N04.peak N) :=
    cut N _ _ hs
  have hl := left_budget hn he
  unfold Close87.left at hl
  unfold Close87.net
  linarith only [hl,h1,h2,h3,h4,h5,h6,h7,hc]

#print axioms net_budget
#print axioms duplicate_nn
end Article169.A88N20
