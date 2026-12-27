import Rank86
import B86N11
import B86N18

/-! One-sided sieve on [0.105,0.1345), with two affine upper bounds.
The price of a side is shared with repeated-side and mixed rows before
subtracting the signed returns. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.C86N08
open Finset Real Sift Charge55 BQ16
open GoldbachBelowTwo.Sieve
open A81N07 (left stage u)
open A85N11 (adjusted live returned)
open V04 (size)
open private Article169.A81N07.facts Article169.A81N07.stage_eq
  Article169.A81N07.free_sub Article169.A81N07.side_cnt Article169.A81N07.cnt
  Article169.A81N07.small_price Article169.A81N07.rank_price
  Article169.A81N07.rad from A81N07
open private Article169.A85N11.Shift.corrected from A85N11
open private Article169.A78N02.scale from A78N02
open private Article169.B86N11.left_upper from B86N11
open private Article169.BN05.start from Route58.N05
open private Article169.BE15.anchor Article169.BE15.panelBound Article169.BE15.upper from Route56.E15
variable {N p q : ℕ}
local notation "rad" => Article169.A81N07.rad
local notation "facts" => Article169.A81N07.facts
attribute [local irreducible] Mertens52.eps

section Endpoints

private theorem grid (j : ℕ) (hj : j < 10) (s v : ℚ)
    (hs : Article169.BN05.start 0 j = s) (hv : A78N13.Grid.panelBound 0 j ≤ v) :
    buchstabF cBuchstab (s:ℝ) ≤ (v:ℝ) := by
  rw [← hs]
  exact (A78N13.Grid.upper (by decide : 0 < 10) hj).trans (by exact_mod_cast hv)

private theorem f105 :
    buchstabF cBuchstab ((0.499899-0.105)/0.105) ≤ 1.03717 := by
  have ha := grid 0 (by decide) 3.74383951 1.038456 (by decide +kernel) (by decide +kernel)
  have hb := Article169.BE15.upper (by decide : 6 < 17)
  have he : Article169.BE15.anchor 6 = 3.82788201 := by decide +kernel
  have hu : Article169.BE15.panelBound 6 ≤ 1.032065 := by decide +kernel
  have hh := hb.trans (Rat.cast_le (K:=ℝ) |>.mpr hu)
  rw [he] at hh
  push_cast at ha hh
  exact le_trans (BE15.secant (u:=0.076) (v:=1.322988)
    (a:=3.74383951) (b:=3.82788201) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [ha]) (by linarith only [hh])) (by norm_num)

private theorem f119 :
    buchstabF cBuchstab ((0.499899-0.1195)/0.105) ≤ 1.05017 := by
  have ha := grid 2 (by decide) 3.60632951 1.051886 (by decide +kernel) (by decide +kernel)
  have hb := grid 1 (by decide) 3.67526951 1.044681 (by decide +kernel) (by decide +kernel)
  push_cast at ha hb
  exact le_trans (BE15.secant (u:=0.1045) (v:=1.428748)
    (a:=3.60632951) (b:=3.67526951) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [ha]) (by linarith only [hb])) (by norm_num)

private theorem f134 :
    buchstabF cBuchstab ((0.499899-0.1345)/0.105) ≤ 1.068047 := by
  have h := grid 4 (by decide) 3.47993951 1.068047 (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact (buchstabF_antitoneOn cBuchstab_pos
    (by norm_num : (3.47993951:ℝ) ∈ Set.Ioi 0)
    (by norm_num : ((0.499899-0.1345)/0.105:ℝ) ∈ Set.Ioi 0) (by norm_num)).trans h

private theorem support (hn : threshold ≤ N) (hq : q ∈ left N) :
    (q:ℝ) * Kernel53.level N 0.105 (rad N q) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  obtain ⟨pr,_,_,hu⟩ := facts hn hq
  have hq' : (N:ℝ)^size N q = q := by
    rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
      exp_log (by exact_mod_cast pr.pos)]
  rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show 0.105 ≤ 0.499899 - size N q by linarith only [hu]))]
  calc
    _ = (N:ℝ)^size N q * (N:ℝ)^(0.499899 - size N q) := by rw [hq']
    _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]

private theorem chord (hn : threshold ≤ N) {a b v m : ℝ} (hm : 0 ≤ m)
    (hb : b ≤ 0.1345) (hl : a ≤ size N q) (hu : size N q ≤ b)
    (h₁ : buchstabF cBuchstab ((0.499899-a)/0.105) ≤ v)
    (h₂ : buchstabF cBuchstab ((0.499899-b)/0.105) ≤ v + m * (b-a)) :
    Kernel53.factor true N 0.105 (rad N q) ≤ (v+1/10^12) + m * (size N q-a) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.105 (rad N q)) / log (Core53.z N 0.105) =
      (0.499899-size N q)/0.105 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899-size N q by linarith only [hu,hb])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  have hc (x : ℝ) : v+m*(0.499899-a)-0.105*m*((0.499899-x)/0.105) = v + m*(x-a) := by
    field_simp
    ring
  have hx := BE15.secant (u:=0.105*m) (v:=v+m*(0.499899-a))
    (a:=(0.499899-b)/0.105) (b:=(0.499899-a)/0.105) (s:=(0.499899-size N q)/0.105)
    (by positivity) (by rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.105)]; linarith only [hb])
    (div_le_div_of_nonneg_right (sub_le_sub_left hu _) (by norm_num))
    (div_le_div_of_nonneg_right (sub_le_sub_left hl _) (by norm_num))
    (by rw [hc]; exact h₂) (by rw [hc]; simpa using h₁)
  rw [hc] at hx
  simp only [Kernel53.factor,ite_true,hs]
  linarith only [hx,he]

end Endpoints

open Base57 Duo55
open private Article169.A86N11.split_interval from A86N11
open private Article169.Next75A19.strip from Next75A19
open private Article169.A78N02.one Article169.A78N02.twoData Article169.A78N02.mass0
 Article169.A78N02.mass1 Article169.A78N02.shift from A78N02
open private Article169.BQ16.side_eq from Route60.Q16

private theorem rho (hn : threshold ≤ N) (hq : q ∈ left N) :
    1/(q.totient:ℝ) = Z13.a q := by
  have pr := (facts hn hq).1
  rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
  rfl

private theorem mass (hn : threshold ≤ N) :
    (∑ q ∈ left N, 1/(q.totient:ℝ)) ≤ 1 := by
  have h : (∑ q ∈ left N, 1/(q.totient:ℝ)) = ∑ q ∈ left N, Z13.a q :=
    sum_congr rfl fun _ hq => rho hn hq
  rw [h]
  linarith only [Article169.B86N11.left_upper hn]

private def err (N m : ℕ) := |Kernel53.test true N m 0.105 (rad N m) (Kernel53.realAP N) -
    Ideal53.price true N m 0.105 (rad N m) (T09.X N)|

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ left N, err N q) ≤ 0.00018611 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hb := a.cost
  have hp := P13.hpos (above hn)
  have hf : ∀ m ∈ left N, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.105 := by
    intro m hm
    obtain ⟨pr,hc,hl,_⟩ := facts hn hm
    exact ⟨pr.pos,hc,V04.coprime_small pr hl⟩
  have hs : ∀ m ∈ left N, (m:ℝ) * Kernel53.level N 0.105 (rad N m) ≤
      (N:ℝ)^(0.499899:ℝ) := fun _ hm => support hn hm
  unfold err
  rcases a.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    refine (A76N02.Triangle.shared_error_at hn (by norm_num : (0:ℝ) < 0.105)
      (by norm_num : (0:ℝ) ≤ 0.000001) _ (rad N) ?_ hf hs).trans ?_
    · exact fun _ _ => A81N07.small_beta hn he (by norm_num) (by norm_num) true _
    linarith only [ht,hp]
  refine (Article169.A85N11.Shift.corrected hn he hm true _ (rad N) hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.105)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)
  linarith only [hb,hp,mul_le_of_le_one_right hk (mass hn),
    Article169.A78N02.scale hn he]

private def factor (N q : ℕ) := Kernel53.factor true N 0.105 (rad N q) * Z13.a q

private theorem band1 (hn : threshold ≤ N) :
    (∑ q ∈ J12a.band N 1, factor N q) ≤ 1.037171*0.129356022+0.897*0.000917617901 := by
  obtain ⟨_,loc,pos,h0,h1⟩ := Article169.A78N02.one hn
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ) ≤ 1.037171))
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 0.897)))
  unfold Article169.A78N02.mass0 Article169.A78N02.mass1
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hl,hu⟩ := loc q hq
  have h := chord hn (m:=0.897) (by norm_num) (by norm_num : (0.1195:ℝ) ≤ 0.1345) hl hu f105
    (by linarith only [f119])
  unfold factor Article169.A78N02.shift
  linarith only [mul_le_mul_of_nonneg_right h (pos q hq),pos q hq]

private theorem band2 (hn : threshold ≤ N) :
    (∑ q ∈ J12a.band N 2, factor N q) ≤ 1.050171*0.118247828+1.192*0.000869384795 := by
  obtain ⟨_,loc,pos,h0,h1⟩ := Article169.A78N02.twoData hn
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ) ≤ 1.050171))
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 1.192)))
  unfold Article169.A78N02.mass0 Article169.A78N02.mass1
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hl,hu⟩ := loc q hq
  have h := chord hn (m:=1.192) (by norm_num) (by norm_num : (0.1345:ℝ) ≤ 0.1345) hl hu f119
    (by linarith only [f134])
  unfold factor Article169.A78N02.shift
  linarith only [mul_le_mul_of_nonneg_right h (pos q hq),pos q hq]

private theorem surface (hn : threshold ≤ N) : (∑ q ∈ left N, factor N q) ≤ 0.260204165 := by
  have eq := Article169.A86N11.split_interval hn
    (by norm_num : (0.105:ℝ) ≤ 0.1195) (by norm_num : (0.1195:ℝ) ≤ 0.1345)
  rw [left,eq.1,sum_union eq.2]
  have h1 := band1 hn
  have h2 := band2 hn
  rw [BD11.band_eq hn (by decide : 1 < 16)] at h1
  rw [BD11.band_eq hn (by decide : 2 < 16)] at h2
  norm_num [Range52.edge,Tables.edges,List.getD] at h1 h2
  norm_num [Article169.Next75A19.strip]
  linarith only [h1,h2]

def singles (N : ℕ) := ∑ p ∈ stage N, (Base60.b N p:ℝ)

theorem transpose (hn : threshold ≤ N) :
    singles N = ∑ q ∈ left N, V04.restricted N 0.105 (fun _ => 1) q := by
  have h (m : ℕ) : V04.restricted N 0.105 (fun _ => 1) m =
      ∑ p ∈ stage N, if m ∣ N-p then (1:ℝ) else 0 := by
    rw [← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  simp only [h]
  rw [sum_comm,singles]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact congrArg (Nat.cast (R:=ℝ)) (Article169.A81N07.side_cnt hn (mem_filter.mp hp).1).symm

theorem singles_upper (hn : threshold ≤ N) (he : Even N) : singles N ≤ 2.7829312 * H N := by
  rw [transpose hn]
  have ht : ∀ q ∈ left N, V04.restricted N 0.105 (fun _ => 1) q ≤
      T09.X N * Q11.density (small N 0.105) * factor N q + err N q := by
    intro q hq
    have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) q (rad N q)).2
    have hi' := sub_le_iff_le_add'.mp (le_abs_self
      (Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
       Ideal53.price true N q 0.105 (rad N q) (T09.X N)))
    refine (hi.trans hi').trans (add_le_add ?_ le_rfl)
    unfold Ideal53.price factor
    rw [← rho hn hq]
    exact le_of_eq (by ring)
  have h := sum_le_sum ht
  rw [sum_add_distrib,← mul_sum] at h
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le
  have hm := mul_le_mul_of_nonneg_left (surface hn) hx
  linarith only [h,hm,discrepancy hn he,Article169.A78N02.scale hn he,P13.hpos (above hn)]

#print axioms singles_upper

open private Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open private Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.A85N06.mixed_loss from A85N06

/-- Lower price all three side-pair labels with a single error budget. -/
theorem pairs_lower (hn : threshold ≤ N) (he : Even N) :
    0.324132908 * H N ≤ A86N11.countPairs N := by
  have hf : (∑ k ∈ ({2,5,8} : Finset ℕ), Article169.Next75A17.fee N k) ≤
      Next75A17.pairErr N := by
    unfold Article169.Next75A17.fee Next75A17.pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  norm_num [sum_insert] at hf
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hx : 0 ≤ B81N10.extraErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A86N11.countPairs
  linarith only [hf,hs,ht,hx,Article169.A85N06.mixed_loss hn he,
    Article169.A77N17.new11 hn he,Article169.A77N17.new12 hn he,
    Article169.A77N17.new22 hn he,Article169.Next75A17.base_id N,R71A08.base_tight hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms pairs_lower

/-- Keep the signed contribution on rows without a side prime. -/
def zeroTerm (N p : ℕ) := if Base60.b N p = 0 then adjusted N p else 0
def zeroBill (N : ℕ) := ∑ p ∈ Unified77.free N, zeroTerm N p

private theorem table : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 1 ≤ b →
    17800 + 6641*(b*t) ≤ 17800*b + 12775*t ∨
    117800 + 6641*(b*t) ≤ 17800*b + 10500*b + 29450*t := by decide +kernel

private theorem jointTable : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 1 ≤ b →
    17800 + 4467*(b*t) + 3205*b.choose 2 ≤ 17800*b + 12775*t ∨
    117800 + 4467*(b*t) + 3205*b.choose 2 ≤ 17800*b + 10500*b + 29450*t := by decide +kernel

/-- Surplus on marked rows after paying all pairs, pure 222 and mixed marks. -/
def saving (N p : ℕ) :=
  if Base60.b N p = 0 then (0 : ℝ)
  else max (0.03205 * ((Base60.b N p).choose 2:ℝ) - 0.02174 * A81N07.hits N p)
    (max (0.178 * ((Base60.b N p:ℝ)-1) + 0.12775 * u N p - 0.06641 * A81N07.hits N p) 0)

theorem charge (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    adjusted N p + 0.1559 * (Base60.b N p).choose 2 + 0.0115 * (countAt N p 2).choose 3 +
      0.02766 * A81N07.hits N p + saving N p ≤
      0.178 * Base60.b N p + zeroTerm N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hh : Base60.b N p + u N p ≤ 11 := by
    rw [Article169.BQ16.side_eq hs,u]
    have := Clip76.cap hs
    omega
  by_cases hb : Base60.b N p = 0
  · have hy : countAt N p 2 = 0 := by have := Article169.BQ16.side_eq hs; omega
    simp [zeroTerm,saving,A81N07.hits,hb,hy]
  have ht := table (Base60.b N p) (mem_range.mpr (by omega))
    (u N p) (mem_range.mpr (by omega)) hh (by omega)
  rw [zeroTerm,saving,ite_eq_right hb,ite_eq_right hb,A85N11.adjusted_eq hf hn,A81N07.hits,add_max]
  refine max_le ?_ ?_
  · have hj := jointTable (Base60.b N p) (mem_range.mpr (by omega))
      (u N p) (mem_range.mpr (by omega)) hh (by omega)
    rcases hj with hj|hj
    · have h := (Nat.cast_le (α:=ℝ)).mpr hj
      push_cast at h
      linarith only [h,Article169.A81N07.small_price hn hf]
    have h := (Nat.cast_le (α:=ℝ)).mpr hj
    push_cast at h
    have eq := congrArg (Nat.cast (R:=ℝ)) (Article169.BQ16.side_eq hs)
    push_cast at eq
    linarith only [h,eq,Article169.A81N07.rank_price hn hf,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]
  rw [add_max]
  refine max_le (by linarith only [Article169.A81N07.small_price hn hf]) ?_
  rcases ht with ht|ht
  · have h := (Nat.cast_le (α:=ℝ)).mpr ht
    push_cast at h
    linarith only [h,Article169.A81N07.small_price hn hf]
  have h := (Nat.cast_le (α:=ℝ)).mpr ht
  push_cast at h
  have eq := congrArg (Nat.cast (R:=ℝ)) (Article169.BQ16.side_eq hs)
  push_cast at eq
  linarith only [h,eq,Article169.A81N07.rank_price hn hf,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

#print axioms charge

private theorem subset (hn : threshold ≤ N) : Unified77.free N ⊆ stage N :=
  fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1

def credit (N : ℕ) :=
  0.178 * (∑ p ∈ stage N \ Unified77.free N, (Base60.b N p:ℝ)) +
  (∑ p ∈ Unified77.free N, saving N p) +
  0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N

theorem credit_nn (N : ℕ) : 0 ≤ credit N := by
  have hs (p : ℕ) : 0 ≤ saving N p := by
    unfold saving
    split
    · exact le_rfl
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hp := A78N17.plus_nonneg N
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (sum_nonneg fun p _ => hs p))
    (mul_nonneg (by norm_num) hc)) (mul_nonneg (by norm_num) hp)

/-- Signed accounting includes both the negative part on free rows
and the full pair fee on survivors outside those rows. -/
theorem compensated (hn : threshold ≤ N) :
    Rank86.openCost N + credit N + 0.1559 * A86N11.countPairs N +
      0.02766 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
    0.178 * singles N + zeroBill N := by
  have hs : Unified77.free N ⊆ V20.survivors N := fun _ hf =>
    (mem_inter.mp (Support77.clean hn hf)).1
  have ha : A85N11.rest N = (∑ p ∈ Unified77.free N, adjusted N p) +
      ∑ p ∈ Unified77.free N, max (-adjusted N p) 0 := by
    rw [A85N11.rest,live,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split
    · next h => rw [max_eq_right (by linarith only [h]),add_zero]
    next h => rw [max_eq_left (by linarith only [h]),add_neg_cancel]
  have hm : (∑ p ∈ V20.survivors N \ Unified77.free N,
      (A85N11.pair N p + Balance78.fee N p)) =
      ∑ p ∈ V20.survivors N \ Unified77.free N,
        (0.1559 * ((Base60.b N p).choose 2:ℝ) + 0.0115 * ((countAt N p 2).choose 3:ℝ)) :=
    sum_congr rfl fun _ hp => A85N11.paid_pair (mem_sdiff.mp hp).1
  have h := sum_le_sum fun p (hp : p ∈ Unified77.free N) => charge hn hp
  rw [Rank86.openCost,ha,returned,hm,credit,singles,zeroBill,A86N11.pair_count,Fine66.cube]
  simp only [← sum_sdiff hs,← sum_sdiff (subset hn)]
  simp only [sum_add_distrib,← mul_sum] at h ⊢
  linarith only [h]

theorem open_bound (hn : threshold ≤ N) (he : Even N) :
    Rank86.openCost N + credit N ≤ 0.440607857 * H N + zeroBill N := by
  linarith only [compensated hn,singles_upper hn he,pairs_lower hn he,
    A86N11.incidence hn he,P13.hpos (above hn)]

#print axioms open_bound

open B86N11 (due refund spare overlap paired receipt)
open A81N07 (box d)
open private Article169.B86N11.wt from B86N11

private theorem double_exact (hn : threshold ≤ N) :
    paired N + A86N11.unused N 0.0221 = 0.0221 * A86N11.countPairs N := by
  have heq : (∑ p ∈ A86N11.doubles N, max (0.0221 - adjusted N p) 0) =
      ((A86N11.doubles N).card:ℝ) * 0.0221 - paired N := by
    rw [paired,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => max_eq_left (sub_nonneg.mpr ?_)
    obtain ⟨hl,hb⟩ := mem_filter.mp hp
    obtain ⟨hf,ha⟩ := mem_filter.mp hl
    rcases (A85N11.active hn hf ha).2 with h|h|h
    · omega
    · omega
    exact h.2.2
  rw [A86N11.unused,heq]
  ring

theorem refund_exact (hn : threshold ≤ N) :
    B86N11.due N - refund N + 0.0221 * A86N11.countPairs N +
    (∑ p ∈ stage N, receipt N p) = Rank86.openCost N := by
  unfold Rank86.openCost refund spare
  linarith only [double_exact hn,B86N11.partition hn]

private theorem receipt_lower (hn : threshold ≤ N) :
    0.05675 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤ ∑ p ∈ stage N, receipt N p := by
  have hu : (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤ A81N07.actual N :=
    sum_le_sum_of_subset_of_nonneg (subset hn) (fun _ _ _ => by unfold A81N07.hits; positivity)
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 0.05675)).trans ?_
  rw [A81N07.transpose hn]
  unfold receipt
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun x hx => ?_
  have h : V04.restricted N 0.105 (fun _ => 1) (d x) =
      ∑ p ∈ stage N, if d x ∣ N-p then (1:ℝ) else 0 := by
    rw [← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  rw [h,mul_sum]
  refine sum_le_sum fun p _ => ?_
  split
  · unfold Article169.B86N11.wt
    linarith only [(facts hn (mem_product.mp hx).2).2.2.1]
  exact (mul_zero _).le

theorem thin_bound (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N - refund N + credit N ≤ 0.424783114 * H N + zeroBill N := by
  linarith only [compensated hn,refund_exact hn,receipt_lower hn,singles_upper hn he,
    pairs_lower hn he,A86N11.incidence hn he,P13.hpos (above hn)]

#print axioms refund_exact
#print axioms thin_bound

open private Article169.Side75A17.side_explicit_local from Side75A17
open private Article169.R70A16.loss from R70A16

def stagePairs (N : ℕ) := ∑ p ∈ stage N, ((Base60.b N p).choose 2 : ℝ)

private theorem excluded (N : ℕ) : A86N11.countPairs N ≤ stagePairs N + BQ14.sideTriples N := by
  rw [A86N11.pair_count,stagePairs,stage,sum_filter,BQ14.sideTriples,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  change _ ≤ _ + (countAt N p 0:ℝ) * ((Base60.b N p).choose 2:ℝ)
  split
  · exact le_add_of_nonneg_right (by positivity)
  next h =>
    rw [zero_add]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

theorem stage_lower (hn : threshold ≤ N) (he : Even N) :
    0.184517233 * H N ≤ stagePairs N := by
  have hl : Article169.R70A16.loss N (fun k => 4 ≤ k ∧ k ≤ 6) ≤ Next75A17.tripleErr N := by
    unfold Article169.R70A16.loss Next75A17.tripleErr
    refine sum_le_sum fun t _ => ?_
    split
    · exact le_rfl
    exact abs_nonneg _
  have hexc := excluded N
  unfold A86N11.countPairs at hexc
  have hf : (∑ k ∈ ({2,5,8} : Finset ℕ), Article169.Next75A17.fee N k) ≤
      Next75A17.pairErr N := by
    unfold Article169.Next75A17.fee Next75A17.pairErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  norm_num [sum_insert] at hf
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hx : 0 ≤ B81N10.extraErr N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [hexc,hl,Article169.Side75A17.side_explicit_local hn he,hf,hs,ht,hx,Article169.A85N06.mixed_loss hn he,
    Article169.A77N17.new11 hn he,Article169.A77N17.new12 hn he,
    Article169.A77N17.new22 hn he,Article169.Next75A17.base_id N,R71A08.base_tight hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The part of the actual thin bill with exactly one small side. -/
def solo (N : ℕ) := (B86N11.thin N).filter fun p => Base60.b N p = 1 ∧ u N p = 0
def soloBill (N : ℕ) := ∑ p ∈ solo N, adjusted N p

private theorem counts : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 →
    (if b = 1 ∧ t = 0 then 10 else 0) + 2*b.choose 2 + b*t ≤ 10*b := by decide +kernel

theorem solo_estimate (hn : threshold ≤ N) :
    soloBill N + 0.0356 * stagePairs N + 0.0178 * A81N07.actual N ≤ 0.178 * singles N := by
  have sub : solo N ⊆ stage N :=
    fun _ hp => subset hn (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have e : soloBill N = ∑ p ∈ stage N, if p ∈ solo N then adjusted N p else 0 := by
    rw [← sum_filter,show (stage N).filter (· ∈ solo N) = solo N by
      ext p; simp only [mem_filter,and_iff_right_of_imp (fun h => sub h)]]
    rfl
  rw [e,stagePairs,A81N07.actual,singles,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hs := (mem_filter.mp hp).1
  have hh : Base60.b N p + u N p ≤ 11 := by
    rw [Article169.BQ16.side_eq hs,u]
    have := Clip76.cap hs
    omega
  have h := (Nat.cast_le (α:=ℝ)).mpr (counts (Base60.b N p) (mem_range.mpr (by omega))
    (u N p) (mem_range.mpr (by omega)) hh)
  push_cast at h
  unfold A81N07.hits
  split
  next hc =>
    obtain ⟨ht,hb,hu⟩ := mem_filter.mp hc
    have hf := (mem_filter.mp (mem_filter.mp ht).1).1
    rw [A85N11.adjusted_eq hf hn,A81N07.hits]
    have hbnd := Article169.A81N07.small_price hn hf
    simp only [hb,hu,Nat.cast_zero,Nat.cast_one,mul_zero,add_zero] at hbnd ⊢
    linarith only [hbnd,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3),
      Nat.cast_nonneg (α:=ℝ) ((1:ℕ).choose 2)]
  by_cases hh' : Base60.b N p = 1 ∧ u N p = 0
  · norm_num [hh'.1,hh'.2,Nat.choose]
  rw [ite_eq_right hh'] at h
  linarith only [h]

theorem solo_upper (hn : threshold ≤ N) (he : Even N) : soloBill N ≤ 0.486076235 * H N := by
  have hu : (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤ A81N07.actual N :=
    sum_le_sum_of_subset_of_nonneg (subset hn) (fun _ _ _ => by unfold A81N07.hits; positivity)
  linarith only [solo_estimate hn,hu,A86N11.incidence hn he,stage_lower hn he,
    singles_upper hn he,P13.hpos (above hn)]

#print axioms stage_lower
#print axioms solo_upper

theorem credit_lower (hn : threshold ≤ N) :
    0.03205 * stagePairs N + 0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N ≤
    credit N + 0.02174 * (∑ p ∈ Unified77.free N, A81N07.hits N p) := by
  have hf : ∀ p ∈ Unified77.free N,
      0.03205 * ((Base60.b N p).choose 2:ℝ) ≤ saving N p + 0.02174 * A81N07.hits N p := by
    intro p _
    by_cases h : Base60.b N p = 0
    · simp [saving,h,A81N07.hits]
    rw [saving,ite_eq_right h]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  have hm : ∀ p ∈ stage N \ Unified77.free N,
      0.03205 * ((Base60.b N p).choose 2:ℝ) ≤ 0.178 * (Base60.b N p:ℝ) := by
    intro p hp
    have hs := (mem_filter.mp (mem_sdiff.mp hp).1).1
    have hh : Base60.b N p ≤ 11 := by
      rw [Article169.BQ16.side_eq hs]
      have := Clip76.cap hs
      omega
    have hc : ∀ b ∈ range 12, 3205*b.choose 2 ≤ 17800*b := by decide +kernel
    have h := (Nat.cast_le (α:=ℝ)).mpr (hc _ (mem_range.mpr (by omega : Base60.b N p < 12)))
    push_cast at h
    linarith only [h]
  have a := sum_le_sum hf
  have b := sum_le_sum hm
  simp only [sum_add_distrib,← mul_sum] at a b
  rw [stagePairs,← sum_sdiff (subset hn),credit]
  linarith only [a,b]

theorem joint_open (hn : threshold ≤ N) (he : Even N) :
    Rank86.openCost N + 0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N ≤
    0.438012123 * H N + zeroBill N := by
  linarith only [compensated hn,credit_lower hn,singles_upper hn he,pairs_lower hn he,
    stage_lower hn he,A86N11.incidence hn he,P13.hpos (above hn)]

theorem joint_thin (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N - refund N + 0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N ≤
    0.422187380 * H N + zeroBill N := by
  linarith only [joint_open hn he,refund_exact hn,receipt_lower hn,pairs_lower hn he,
    A86N11.incidence hn he,P13.hpos (above hn)]

#print axioms joint_open
#print axioms joint_thin
end Article169.C86N08
