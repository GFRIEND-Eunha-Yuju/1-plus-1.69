import Rank86
import B86N11
import B86N18

/-! Direct use of the short complement in the balanced inequality.
The anchor residual need not be paid when the short count itself is kept. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.C86N18
open Finset Real Charge55 Sift
open A85N12 (Account full hard net)
variable {N : ℕ}

theorem error (a : Account N) (hn : threshold ≤ N) :
    1.00000000000001 * (full a + (A85N12.fee a 1 + A85N12.fee a 2 + A85N12.fee a 3)) -
      hard a ≤ 0.000186000019 * H N := by
  have ha := A85N12.split_marked a
  have hn4 : 0 ≤ net a 4 := sum_nonneg fun _ _ => abs_nonneg _
  have hb := A85N12.split_net a
  unfold full A85N12.fee
  linarith only [ha,hb,hn4,a.cost,P13.hpos (above hn)]

theorem triples (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.020946534 * H N := by
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [ht,(Next75A17.pure_bounds hn he).2,A85N04.error_budget hn he,hs,hw,
    Integrated56.product hn he,P13.hpos (above hn)]

def retained (N : ℕ) : ℝ :=
  Window79.extra N + A80N13.uplift N + B81N20.recovered N - B81N20.margin N

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  have h : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    have hm := le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)
    linarith only [hm,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
      A81N04.retainedRebate_nonneg N]
  unfold retained
  linarith only [h,Window79.extra_nn N,A80N13.uplift_nonneg hn he]

def excessCount (N : ℕ) : ℝ := (D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N

/-- Retain the full count of short complements before any expansion into
side labels. The coefficient of their count is exactly the one in the book. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.410625775 * H N + 0.9900791898 * (H N / log N) +
      0.178 * ((Band59.short N).card + retained N) <
      Rank86.openCost N + 0.178 * excessCount N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hp := P13.hpos (above hn)
  unfold Rank86.openCost retained B81N20.margin excessCount
  linarith only [error a hn,triples hn he,A85N12.balance a hn he,
    Product86.off_diagonal hn he,A79N04.book hn,Balance78.separate hn,
    A86N11.budget hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem thin (hn : threshold ≤ N) (he : Even N) :
    0.331667598 * H N + 0.9900791898 * (H N / log N) +
      0.178 * ((Band59.short N).card + retained N) <
      B86N11.due N - B86N11.refund N + 0.178 * excessCount N := by
  have h := joint hn he
  unfold Rank86.openCost at h
  linarith only [h,B86N11.net_cap hn he]

/-! A corrected upper sieve at 0.105 for the whole thin family.
The same interval pays for rows with and without a low side. -/
open GoldbachBelowTwo.Sieve
open Base57
open B76N01 (paid ticket)
open V04 (band size mem_band)
open private Article169.A77N01.e Article169.A77N01.radius Article169.A77N01.w
  Article169.A77N01.stop Article169.A77N01.price Article169.A77N01.scalar
  Article169.A77N01.peakRight Article169.A77N01.tipRight Article169.A77N01.tail from A77N01
open private Article169.A85N11.Shift.corrected from A85N11
open private Article169.A78N02.scale from A78N02
open private Article169.BG11.facts from Route57.G11
open private Article169.B76N01.distribute from B76N01
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A79N07.bare_le from A79N07
attribute [local irreducible] Mertens52.eps
variable {p q : ℕ} {a b k : ℝ}

local notation "rad" => Article169.A77N01.radius
local notation "endAt" => Article169.A77N01.stop
local notation "quote" => Article169.A77N01.price
local notation "expo" => Article169.A77N01.e

def discrepancy (N q : ℕ) := |Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
    Ideal53.price true N q 0.105 (rad N q) (T09.X N)|

private theorem mass (hn : threshold ≤ N) (ha : 0.21 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.39) :
    (∑ q ∈ band N a b, (1:ℝ) / q.totient) ≤ 1 := by
  have h := Article169.A77N01.tail hn (by linarith only [ha] : (0.01:ℝ) ≤ a) hab
    (Subset.refl (band N a b))
  have ht : log b - log a + 1/10^12 ≤ 1 := by
    rw [← log_div (by linarith : b ≠ 0) (by linarith : a ≠ 0)]
    have hz : b/a ≤ 1.9 := (div_le_iff₀ (by linarith : 0 < a)).mpr (by linarith)
    linarith only [hz,log_le_sub_one_of_pos
      (div_pos (by linarith : 0 < b) (by linarith : 0 < a))]
  refine le_trans ?_ (h.trans ht)
  refine sum_le_sum fun q hq => ?_
  have pr := (Article169.BG11.facts hq).1
  rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,Article169.A77N01.w]

theorem corrected (hn : threshold ≤ N) (he : Even N)
    (ha : 0.21 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.39) :
    (∑ q ∈ band N a b, discrepancy N q) ≤ 0.000186108 * H N := by
  obtain ⟨acc⟩ := A85N12.exists_account hn he
  have hc := acc.cost
  have hp := P13.hpos (above hn)
  have hf : ∀ q ∈ band N a b, 0 < q ∧ q.Coprime N ∧ Ideal53.separated N q 0.105 := by
    intro q hq
    obtain ⟨pr,cp,hq',_⟩ := Article169.BG11.facts hq
    exact ⟨pr.pos,cp,V04.coprime_small pr (by linarith only [ha,hq'])⟩
  have hs : ∀ q ∈ band N a b, (q:ℝ) * Kernel53.level N 0.105 (rad N q) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro q hq
    obtain ⟨pr,_,_,hx⟩ := Article169.BG11.facts hq
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    have hd : (N:ℝ)^size N q = q := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast pr.pos)]
    rw [Kernel53.level,Core53.z,Article169.A77N01.radius,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ expo-size N q by unfold Article169.A77N01.e; linarith only [hb,hx]))]
    calc
      _ = (N:ℝ)^size N q * (N:ℝ)^(expo-size N q) := by rw [hd]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]; exact le_rfl
  unfold discrepancy
  rcases acc.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hc
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hc
    refine (A76N02.Triangle.shared_error_at hn (by norm_num : (0:ℝ) < 0.105)
      (by norm_num : (0:ℝ) ≤ 0.000001) _ (rad N) ?_ hf hs).trans ?_
    · exact fun _ _ => A81N07.small_beta hn he (by norm_num) (by norm_num) true _
    linarith only [ht,hp]
  refine (Article169.A85N11.Shift.corrected hn he hm true _ (rad N) hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.105)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)
  linarith only [hc,hp,mul_le_of_le_one_right hk (mass hn ha hab hb),
    Article169.A78N02.scale hn he]

theorem eligible (hn : threshold ≤ N) (hp : p ∈ B86N11.thin N) :
    p ∈ Balance78.rows N := by
  obtain ⟨hl,hs⟩ := mem_filter.mp hp
  obtain ⟨hf,ha⟩ := mem_filter.mp hl
  rcases (A85N11.active hn hf ha).1 with h|⟨hb,hu,_⟩
  · exact h
  omega

theorem broad (hn : threshold ≤ N) : B86N11.thin N ⊆ A78N01.broad N := by
  intro p hp
  have hr := eligible hn hp
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_inter.mp (Support77.clean hn (mem_filter.mp hr).1)).1).1,
    (Cover78.geometry hn hr).2.2.2.2.1⟩

def charge (N : ℕ) (a k : ℝ) := ∑ p ∈ A78N01.broad N, paid N p a k

private theorem hits (N q : ℕ) :
    (∑ p ∈ A78N01.broad N, if q ∣ N-p then (1:ℝ) else 0) ≤
      V04.restricted N 0.105 (fun _ => 1) q := by
  rw [← V04.sift_mark,expand _ _ _ (is_prime _ _)]
  have hs : A78N01.broad N ⊆ Sift.pool N := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine sum_le_sum fun p hp => ?_
    have h : ∀ r ∈ small N 0.105, ¬ r ∣ N-p := by
      intro r hr hd
      have hm := (mem_filter.mp (hs hp)).2.1
      have hq := Nat.mem_primeFactors.mpr ⟨is_prime _ _ _ hr,hd,(zero_lt_one.trans hm).ne'⟩
      exact (mem_filter.mp hr).2.1.not_ge ((mem_filter.mp hp).2 r hq)
    rw [indicator,ite_eq_left h,one_mul]
    exact le_rfl
  · intro p _ _
    unfold indicator V04.mark
    split_ifs <;> norm_num

private theorem project (N : ℕ) (a : ℝ) (hk : 0 < k) :
    charge N a k ≤ ∑ q ∈ band N a (endAt k),
      ticket k (size N q) * V04.restricted N 0.105 (fun _ => 1) q := by
  refine le_trans ?_ (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hits N q)
    (show 0 ≤ ticket k (size N q) from le_max_left _ _))
  unfold charge
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  let T := (N-p).primeFactors.filter fun q => a ≤ size N q ∧ size N q < endAt k
  have sub : T ⊆ (band N a (endAt k)).filter fun q => q ∣ N-p := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hv : p ∈ Sift.pool N := (mem_filter.mp hp).1
    have hm := mem_filter.mp hv
    have hpr := (mem_filter.mp hm.1).2
    have hlt := mem_range.mp (mem_filter.mp hm.1).1
    exact mem_filter.mpr ⟨mem_band.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt
        (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)),pr⟩,F11.not_dvd_of_hit hv pr hd,h1,h2⟩,hd⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_left _ _)
  unfold T paid
  rw [sum_filter]
  refine sum_le_sum fun q _ => ?_
  by_cases ht : a ≤ size N q
  · rw [ite_eq_left ht]
    split
    · exact le_rfl
    · rename_i h
      have hl := (div_le_iff₀ hk).mp (show endAt k ≤ size N q from
        le_of_not_gt fun hh => h ⟨ht,hh⟩)
      exact max_le le_rfl (by linarith only [hl,le_max_left (0:ℝ) (y-size N q)])
  · simp [ht]
private theorem factor {d : ℕ} (hn : threshold ≤ N) (hl : 0.21 ≤ size N d) (hu : size N d ≤ 0.39) :
    Kernel53.factor true N 0.105 (rad N d) ≤
      (3.56214521 * 0.105) / (0.499899 - size N d) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.105 (rad N d)) / log (Core53.z N 0.105) =
      (0.499899-size N d)/0.105 := by
    rw [Kernel53.level,Core53.z,Article169.A77N01.radius,Article169.A77N01.e,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899-size N d by linarith only [hu])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have hx : 0 < (0.499899-size N d)/0.105 := div_pos (by linarith only [hu]) (by norm_num)
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hx ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hl])),
    div_div_eq_mul_div]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right BP15.constant_upper (by norm_num : (0:ℝ) ≤ 0.105))
    (by linarith only [hu] : 0 ≤ 0.499899-size N d)) he).trans ?_
  rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ (by linarith only [hu] : 0 < 0.499899-size N d)]
  linarith only [hl]

private theorem scalar (hn : threshold ≤ N) (he : Even N) (pr : q.Prime)
    (hl : 0.21 ≤ size N q) (hu : size N q < 0.39) :
    Ideal53.price true N q 0.105 (rad N q) (T09.X N) ≤
      (4.000001/(expo-size N q) * H N) * Article169.A77N01.w q := by
  have hp : 0 < 0.499899 - size N q := by linarith only [hu]
  have hh := (P13.hpos (above hn)).le
  have h0 : 0 ≤ T09.X N * Q11.density (small N 0.105) :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le
  rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,div_mul_eq_mul_div,
    Article169.A77N01.w,mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (factor hn hl hu.le) h0).trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  unfold Article169.A77N01.e
  exact div_le_div_of_nonneg_right (by linarith only [Article169.A78N02.scale hn he,hh]) hp.le

private theorem panel (hn : threshold ≤ N) (he : Even N) {M : ℝ}
    (ha : 0.21 ≤ a) (hk : 0 < k) (hab : a ≤ endAt k) (hb : endAt k ≤ 0.39)
    (hm : 0 ≤ M) (hw : ∀ x : ℝ, a ≤ x → x < endAt k → ticket k x ≤ M) :
    charge N a k ≤ 4.000001 * H N * quote N k a (endAt k) + M * (0.000186108 * H N) := by
  refine (project N a hk).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (corrected hn he ha hab hb) hm))
  unfold Article169.A77N01.price
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,l,u⟩ := Article169.BG11.facts hq
  have h := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) q (rad N q)).2.trans
    (sub_le_iff_le_add'.mp (le_abs_self
      (Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
        Ideal53.price true N q 0.105 (rad N q) (T09.X N))))
  have ht : 0 ≤ ticket k (size N q) := le_max_left _ _
  refine (mul_le_mul_of_nonneg_left h ht).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hw _ l u) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (scalar hn he pr (ha.trans l) (u.trans_le hb)) ht).trans_eq ?_
  ring

theorem peak (hn : threshold ≤ N) (he : Even N) :
    charge N 0.2945 (178/107) ≤ 0.322714747 * H N := by
  have h := panel (a:=0.2945) (k:=(178/107)) (M:=0.12393458) hn he (by norm_num) (by norm_num)
    (by norm_num [Article169.A77N01.stop]) (by norm_num [Article169.A77N01.stop]) (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
  have hp := (P13.hpos (above hn)).le
  linarith only [h,hp,mul_le_mul_of_nonneg_left (Article169.A77N01.peakRight hn) hp]

theorem tip (hn : threshold ≤ N) (he : Even N) :
    charge N 0.32 4.55 ≤ 0.112646002 * H N := by
  have h := panel (a:=0.32) (k:=4.55) (M:=0.12) hn he (by norm_num) (by norm_num)
    (by norm_num [Article169.A77N01.stop]) (by norm_num [Article169.A77N01.stop]) (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
  have hp := (P13.hpos (above hn)).le
  linarith only [h,hp,mul_le_mul_of_nonneg_left (Article169.A77N01.tipRight hn) hp]

/-! Exact charging on the true support. Discarded charges are credited
also on the thin rows, including those having a side of label 1 or 2. -/
open A85N11 (adjusted)

def uncovered (N : ℕ) (a k : ℝ) :=
  (B86N11.thin N).filter fun p => paid N p a k < adjusted N p

def remainder (N : ℕ) (a k : ℝ) :=
  ∑ p ∈ uncovered N a k, (adjusted N p - paid N p a k)

def surplus (N : ℕ) (a k : ℝ) :=
  (∑ p ∈ A78N01.broad N \ B86N11.thin N, paid N p a k) +
  ∑ p ∈ B86N11.thin N, max 0 (paid N p a k - adjusted N p)

theorem paid_nn (N p : ℕ) (a k : ℝ) : 0 ≤ paid N p a k := by
  refine sum_nonneg fun _ _ => ?_
  split
  · exact le_max_left _ _
  exact le_rfl

theorem surplus_nn (N : ℕ) (a k : ℝ) : 0 ≤ surplus N a k :=
  add_nonneg (sum_nonneg fun _ _ => paid_nn _ _ _ _) (sum_nonneg fun _ _ => le_max_left _ _)

theorem account (hn : threshold ≤ N) (a k : ℝ) :
    B86N11.due N + surplus N a k = remainder N a k + charge N a k := by
  rw [B86N11.due,surplus,charge,← sum_sdiff (broad hn),remainder,uncovered,sum_filter]
  rw [← add_assoc,add_right_comm,add_comm (∑ _ ∈ _ \ _, _),← add_assoc]
  refine congrArg (· + _) ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  split
  · rename_i h; rw [max_eq_left (sub_nonpos.mpr h.le)]; ring
  rename_i h
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_gt h))]; ring

theorem zero_band (hn : threshold ≤ N) (hp : p ∈ B86N11.thin N) (hb : Base60.b N p = 0) :
    p ∈ BG11.active N ∧ adjusted N p ≤ score N p := by
  have hr := eligible hn hp
  have h3 := (Cover78.geometry hn hr).2.2.2.1
  have hs := (Cover78.geometry hn hr).2.2.2.2.2.2.1
  have hlen : (N-p).primeFactorsList.length = 3 := by omega
  have hw := Article169.A79N07.bare_le hn (mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hlen⟩,hb⟩)
  obtain ⟨hf,ha⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hh : adjusted N p = Balance78.weight N p := by
    rcases (A85N11.active hn hf ha).2 with h|h|h
    · exact h.2
    · have := h.1; omega
    · have := h.1; omega
  have hx := hh.le.trans hw
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hf).1,hlen⟩,ha.trans_le hx⟩,hx⟩

theorem covered_zero (hn : threshold ≤ N) (hp : p ∈ B86N11.thin N) (hb : Base60.b N p = 0)
    (ha : ∀ q ∈ (N-p).primeFactors, a ≤ size N q) (hk : 0 ≤ k) :
    adjusted N p ≤ paid N p a k := by
  obtain ⟨ht,hs⟩ := zero_band hn hp hb
  refine hs.trans ((Article169.B76N01.distribute ht hk).trans_eq ?_)
  exact sum_congr rfl fun q hq => (ite_eq_left (ha q hq)).symm

theorem locate (hn : threshold ≤ N) (hp : p ∈ uncovered N a k) (hk : 0 ≤ k) :
    (Base60.b N p = 1 ∧ A81N07.u N p = 0) ∨
    (Base60.b N p = 0 ∧ (N-p).primeFactorsList.length = 3 ∧
      ∃ q ∈ (N-p).primeFactors, 0.1345 ≤ size N q ∧ size N q < a) := by
  obtain ⟨ht,hu⟩ := mem_filter.mp hp
  have hm := (mem_filter.mp ht).2
  by_cases hb : Base60.b N p = 0
  · have ha := (zero_band hn ht hb).1
    have hq : ¬ ∀ q ∈ (N-p).primeFactors, a ≤ size N q :=
      fun h => hu.not_ge (covered_zero hn ht hb h hk)
    push Not at hq
    obtain ⟨q,hmem,hlt⟩ := hq
    refine Or.inr ⟨hb,(mem_filter.mp (mem_filter.mp ha).1).2,q,hmem,?_,hlt⟩
    have hv := (mem_inter.mp (Support77.clean hn (mem_filter.mp (eligible hn ht)).1)).1
    have h0 := (Cover78.geometry hn (eligible hn ht)).2.2.2.2.1 q hmem
    have hl : 1 ≤ Tables.level N q :=
      (V18.le_level_iff (by decide : 1 ≤ 1) (by decide)).mpr
        (by norm_num [Tables.edges,List.getD]; unfold V04.size at h0; linarith only [h0])
    have h3 : 3 ≤ Tables.level N q := by
      by_contra! h
      have h1 : Tables.level N q < 16 := by omega
      have h2 : Tables.level N q ∈ V20.low N (N-p) := by
        refine List.mem_filter.mpr ⟨?_,decide_eq_true h1⟩
        rw [Tables.marks,List.mem_insertionSort]
        exact List.mem_map.mpr ⟨q,List.mem_dedup.mpr
          (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hmem),rfl⟩
      have hcnt := List.count_pos_iff.mpr h2
      rw [← BN01.band_card hv h1] at hcnt
      change 0 < BQ16.countAt N p (Tables.level N q) at hcnt
      rcases (show Tables.level N q = 1 ∨ Tables.level N q = 2 by omega) with h|h <;>
        rw [h] at hcnt <;> rw [Article169.BQ16.side_eq hv] at hb <;> omega
    have hx := (V18.le_level_iff (by decide : 1 ≤ 3) (by decide)).mp h3
    norm_num [Tables.edges,List.getD] at hx
    unfold V04.size
    linarith only [hx]
  left
  constructor <;> omega

def reduced (N : ℕ) (a k : ℝ) : ℝ :=
  remainder N a k - surplus N a k - B86N11.refund N -
  0.178 * ((Band59.short N).card + retained N)

theorem cut_peak (hn : threshold ≤ N) (he : Even N) :
    0.008952851 * H N + 0.9900791898 * (H N / log N) <
      reduced N 0.2945 (178/107) + 0.178 * excessCount N := by
  unfold reduced
  linarith only [thin hn he,peak hn he,account hn 0.2945 (178/107)]

theorem cut_tip (hn : threshold ≤ N) (he : Even N) :
    0.219021596 * H N + 0.9900791898 * (H N / log N) <
      reduced N 0.32 4.55 + 0.178 * excessCount N := by
  unfold reduced
  linarith only [thin hn he,tip hn he,account hn 0.32 4.55]

/-! Independent use of the original anchor account. The non-free
side-pair refund is kept disjoint from the repeated-anchor credit. -/
section Anchor
open Anchor57 Base59
open private Article169.B76N16.sides Article169.B76N16.js
  Article169.B76N16.bounds from B76N16
open private Article169.A85N01.majorant from A85N01
open private Article169.B81N14.excess_row from B81N14
open private Article169.A79N03.first Article169.A79N03.pair_loss Article169.A79N03.triple_loss
  Article169.A79N03.mixed_upper from A79N03
open private Article169.Next75A17.fee Article169.Next75A17.base_id from Next75A17
open private Article169.A77N17.new01 Article169.A77N17.new02 from A77N17
open private Article169.R70A16.loss from R70A16
open private Article169.R70A15.budget from R70A15
local notation "sideSet" => Article169.B76N16.sides

private lemma schedule {i j b : ℕ} (hi : 2 ≤ i) (hb : b ≤ j)
    (hu : 100*i + 120*j ≤ 1148) :
    0.629604757 * ((i:ℝ) * b) + B81N14.demand true i j ≤
      (i:ℝ) * (i-2:ℝ) + 0.629604757*i*j + ((i-1).choose 3:ℝ) +
      0.3948 * ((i.choose 2:ℝ)*b) := by
  by_cases hh : 5 ≤ i
  · have h : 0.629604757 * (i:ℝ) ≤ 0.3948 * (i.choose 2:ℝ) := by
      have hi' : i ≤ 11 := by omega
      interval_cases i <;> norm_num [Nat.choose]
    linarith only [B81N14.schedule true hi hu,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) b)]
  have h : (b:ℝ) ≤ j := by exact_mod_cast hb
  have hu' : i ≤ 4 := by omega
  interval_cases i <;> norm_num [B81N14.demand,B81N14.third,B81N14.fourth,B81N14.side,Nat.choose] <;>
    linarith only [h]

theorem repeated_row (hn : threshold ≤ N) (hp : p ∈ B81N14.rows N) :
    0.629604757 * ((Base60.a N p:ℝ) * Base60.b N p) ≤
    0.3948 * (((Base60.a N p).choose 2:ℝ)*Base60.b N p) +
    (R66A11.slack N p + B81N14.deposit N p + B81N14.anchor N p -
      B81N14.demand true (start N p).card (sideSet N p).card) := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  have h1 : (start N p).card ≠ 1 := fun h => hs (mem_filter.mpr ⟨hc,h⟩)
  by_cases hi : 2 ≤ (start N p).card
  · have hu := (Article169.B76N16.bounds hn hv).1
    have hm : Base60.b N p ≤ (sideSet N p).card := by rw [Article169.B76N16.js hv]; omega
    have hr := B81N14.revenue hp
    dsimp only at hr
    unfold Base60.a B81N14.anchor
    linarith only [hr,schedule hi hm hu]
  have h0 : (start N p).card = 0 := by omega
  simpa only [Base60.a,h0,Nat.choose,Nat.cast_zero,zero_mul,mul_zero,zero_add] using
    Article169.B81N14.excess_row true hn hp

def lowMass (N : ℕ) := ∑ p ∈ single N, (Base60.b N p:ℝ)

theorem low_moment (hn : threshold ≤ N) :
    0.629604757 * Base60.mixed N ≤ 0.629604757 * lowMass N +
      0.3948 * Base60.missed N + B81N14.excess true N + 160 * (H N / 10^150) := by
  let f := fun p => (Base60.a N p:ℝ) * Base60.b N p
  have hu : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have hs : single N ⊆ Base57.clean N := filter_subset _ _
  have hsub : B81N14.rows N ⊆ V20.survivors N := sdiff_subset.trans hu
  have hbad : (∑ p ∈ V20.survivors N \ Base57.clean N, f p) ≤ 242 * (H N / 10^150) := by
    have h : (∑ p ∈ V20.survivors N \ Base57.clean N, f p) ≤
        ∑ _p ∈ V20.survivors N \ Base57.clean N, (121:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have h := Article169.R70A15.budget (mem_sdiff.mp hp).1
      have ha : (Base60.a N p:ℝ) ≤ 11 := by exact_mod_cast (show (start N p).card ≤ 11 by omega)
      have hb : (Base60.b N p:ℝ) ≤ 11 := by exact_mod_cast (show Base60.b N p ≤ 11 by omega)
      exact (mul_le_mul ha hb (Nat.cast_nonneg _) (by norm_num)).trans (by norm_num)
    rw [sum_const,nsmul_eq_mul] at h
    linarith only [h,BN09.exceptional_card hn]
  have hx : (∑ p ∈ single N, f p) = lowMass N := by
    refine sum_congr rfl fun p hp => ?_
    rw [show f p = (Base60.a N p:ℝ)*Base60.b N p from rfl,Base60.a,
      (mem_filter.mp hp).2,Nat.cast_one,one_mul]
  have hr := sum_le_sum (s := B81N14.rows N) fun p hp => repeated_row hn hp
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hr
  have hm : (∑ p ∈ B81N14.rows N, ((Base60.a N p).choose 2:ℝ) * Base60.b N p) ≤
      Base60.missed N := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have heq : Base60.mixed N = (∑ p ∈ V20.survivors N \ Base57.clean N, f p) +
      ((∑ p ∈ B81N14.rows N, f p) + lowMass N) := by
    rw [← hx,B81N14.rows,sum_sdiff hs,sum_sdiff hu]
    rfl
  rw [heq]
  unfold B81N14.excess
  dsimp only [f] at hbad ⊢
  linarith only [hbad,hr,hm,P13.hpos (above hn)]

theorem side_payment (N : ℕ) :
    A85N01.budget N + 0.629604757 * lowMass N ≤ (single N).card + 1.9004 * A85N11.returned N := by
  have sub : single N ⊆ V20.survivors N \ Unified77.free N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp hp).1).1,?_⟩
    intro hf
    have hz : (start N p).card = 0 := (mem_filter.mp hf).2
    exact Nat.zero_ne_one (hz.symm.trans (mem_filter.mp hp).2)
  have h := sum_le_sum (s := single N) fun p _ => Article169.A85N01.majorant (Base60.b N p)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h
  have hc : 0.1559 * (∑ p ∈ single N, ((Base60.b N p).choose 2:ℝ)) ≤ A85N11.returned N := by
    rw [mul_sum,A85N11.returned]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by
      unfold A85N11.pair Balance78.fee; positivity)
    refine sum_le_sum fun p hp => ?_
    rw [A85N11.paid_pair (mem_sdiff.mp (sub hp)).1]
    exact le_add_of_nonneg_right (by positivity)
  unfold lowMass A85N01.budget
  linarith only [h,hc,A85N11.returned_nn N]

def reserve (N : ℕ) := 2 * B76N17.singleErr N + Next75A17.pairErr N +
  3 * (A80N17.wideErr N - Next75A17.pairErr N) + 4 * A78N17.plus00 N +
  0.664004020 * (H N / Real.log N)

open private Article169.A85N04.widened from A85N04

theorem reserve_nn (hn : threshold ≤ N) : 0 ≤ reserve N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 ≤ Next75A17.pairErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold reserve
  linarith only [hs,hp,Article169.A85N04.widened N,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem anchor_net (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + A85N01.leftOver N + reserve N ≤
      1.769627712 * H N + B81N14.excess true N + 1.9004 * A85N11.returned N := by
  have hm := low_moment hn
  rw [BQ16.mixed_eq] at hm
  have hp := P13.hpos (above hn)
  have ht := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at ht
  have hf (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ => abs_nonneg _
  have hl (f : ℕ → Prop) [DecidablePred f] : 0 ≤ Article169.R70A16.loss N f :=
    sum_nonneg fun _ _ => ite_nonneg (abs_nonneg _) le_rfl
  have hd := A78N17.price00 hn he
  rw [show BQ16.diag N 0 = (∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ)) by rfl] at hd
  unfold reserve
  linarith only [hm,side_payment N,A85N01.budget_lower N,Window59.isolate hn,
    Article169.Next75A17.base_id N,Article169.A79N03.first hn he,hp,hd,
    Article169.A77N17.new01 hn he,Article169.A77N17.new02 hn he,ht,
    Article169.A79N03.pair_loss N,Article169.A79N03.triple_loss N,
    hf 1,hf 4,hf 16,hf 17,hl (fun k => 8 ≤ k ∧ k ≤ 9),hl (fun k => 4 ≤ k ∧ k ≤ 6),
    A85N04.error_budget hn he,R71A08.base_tight hn he,Article169.A79N03.mixed_upper hn he,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

open A85N12 (saved rankCredit)
open B81N14 (carry singles)
open A81N14 (shortfall)
open private Article169.A77N16.shared_nn from A77N16

theorem excess_kept (hn : threshold ≤ N) (he : Even N) :
    B81N14.excess true N ≤ Rank86.kept N := by
  have hr := B81N14.rent_nn N
  unfold B81N14.rent at hr
  have ht : 0 ≤ A81N14.returned N := sum_nonneg fun _ _ => le_max_left _ _
  have hb : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ shortfall N :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hj : 0 ≤ Next75A15.singlePairs N := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ho : B81N20.margin N ≤ B81N20.recovered N := by
    unfold B81N20.recovered
    have hm := le_max_left (B81N20.margin N + (500/89) * A81N04.retainedRebate N)
      (A80N04.extra N - Window79.extra N + B81N20.delta N + (500/89) * A81N04.rebate N)
    linarith only [hm,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N,
      A81N04.retainedRebate_nonneg N]
  unfold Rank86.kept saved rankCredit B81N14.common carry Window79.extra singles
  linarith only [ht,hj,A79N16.orient_nn N,A79N08.early_nn N,hb,hs,
    A78N03.credit_nonneg N 0.222,A79N08.choice_nonneg N,A79N13.returned_nonneg N,
    A79N13.anchorErr_nonneg N,A79N13.gain_nonneg N,hr,A79N04.Estimate.fee_nonneg N,
    A80N13.uplift_nonneg hn he,Nat.cast_nonneg (α:=ℝ) (Side75A15.collisions N).card,
    B81N14.free_nn N,B81N14.excess_nn true hn,Article169.A77N16.shared_nn N,A81N18.Reserve.third_nn N,
    ho]

theorem paid_anchor (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N - Rank86.kept N - 1.9004 * A85N11.returned N ≤
      1.769627712 * H N := by
  linarith only [anchor_net hn he,excess_kept hn he,A85N01.leftOver_nn N,reserve_nn hn]

end Anchor
#print axioms error
#print axioms triples
#print axioms retained_nn
#print axioms joint
#print axioms thin
#print axioms corrected
#print axioms eligible
#print axioms broad
#print axioms peak
#print axioms tip
#print axioms paid_nn
#print axioms surplus_nn
#print axioms account
#print axioms zero_band
#print axioms covered_zero
#print axioms locate
#print axioms cut_peak
#print axioms cut_tip
#print axioms repeated_row
#print axioms low_moment
#print axioms side_payment
#print axioms reserve_nn
#print axioms anchor_net
#print axioms excess_kept
#print axioms paid_anchor
end Article169.C86N18
