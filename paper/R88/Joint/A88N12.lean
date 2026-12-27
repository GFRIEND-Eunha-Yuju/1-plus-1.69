import Close87
import C86N12
import A86N07
import A86N14
import A86N02

/-! A common Page amplitude for the direct count, with no loss from
assigning the whole distribution error to several different layers. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 450000
open scoped Classical
namespace Article169.A88N12
open Finset Real Sift Charge55 A85N12
variable {N : ℕ}

private theorem nine (hn : threshold ≤ N) {m : ℕ} (hm : A77N12.cutoff N 0.000001 < m) :
    9 ≤ m := by
  have hL := A86N12.after_cut hn hm
  have hm0 := Real.log_le_self (Nat.cast_nonneg (α:=ℝ) m)
  exact_mod_cast (show (9:ℝ) ≤ m by linarith only [hm0,hL,Sector.at_tower hn])

private theorem small_value {β σ : ℝ} (hn : threshold ≤ N)
    (hl : 1/2 ≤ β) (hu : β ≤ 1) (hz : |σ| ≤ 1) :
    |Modal79.amplitude N (Modal79.cut N (Power79.value β σ))| ≤ T09.X N := by
  apply Modal79.amplitude_le hn
  intro m hmem
  unfold Modal79.cut
  split
  · rename_i hm
    have h := (Power79.profile hl hu hz N).size m (Abel54.cut_bounds hmem).2
    rw [Power79.uncut hl hu (nine hn hm)] at h
    exact h
  rw [abs_zero]
  exact Nat.cast_nonneg _

private theorem assemble (hn : threshold ≤ N) (he : Even N)
    {M : Choice81.Model} {d : ℕ} {β σ : ℝ} (hm : Choice81.Valid N M)
    (hb : M.b = d) (hf : M.f = Power79.value β σ)
    (hl : 1/2 ≤ β) (hu : β ≤ 1) (hz : |σ| ≤ 1) :
    ∃ Y, |Y| ≤ T09.X N ∧ Bias79.error N d Y ≤ 0.00000087100000000003 * H N := by
  have h := A86N12.bias hn he hm
  rw [hb,hf] at h
  exact ⟨_,small_value hn hl hu hz,h⟩

private theorem candidate (hn : threshold ≤ N) (he : Even N)
    {p : A80N05.Pair} {z : ℂ} (hc : Page81.Candidate N p z) :
    ∃ Y, |Y| ≤ T09.X N ∧ Bias79.error N p.1 Y ≤ 0.00000087100000000003 * H N := by
  obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hz : |-(p.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (p.2.norm_le_one _)
  have hm : Choice81.Valid N (Choice81.adjusted N p z) := Or.inr ⟨p,z,hc,rfl⟩
  exact assemble (β:=z.re) (σ:= -(p.2 N).re) hn he hm rfl rfl hl.le hu.le hz

private theorem plain (hn : threshold ≤ N) (he : Even N)
    (h : ¬ ∃ p z, Page81.Candidate N p z) :
    Bias79.error N (modulus ∅) 0 ≤ 0.00000087100000000003 * H N := by
  have hb := A86N12.bias hn he (M:=Choice81.plain) (Or.inl ⟨h,rfl⟩)
  have hz : Modal79.amplitude N (Modal79.cut N Choice81.plain.f) = 0 := by
    simp [Modal79.amplitude,Modal79.cut,Choice81.plain]
  rw [hz] at hb
  rw [show modulus ∅ = 1 by simp [modulus]]
  exact hb

private theorem package (hn : threshold ≤ N) (he : Even N) {ε : ℝ}
    (hu : ε ≤ 0.000186)
    (h0 : (¬ ∃ p z, Page81.Candidate N p z) → Bias79.error N (modulus ∅) 0 ≤ ε * H N)
    (h1 : ∀ {p z}, Page81.Candidate N p z →
       ∃ Y, |Y| ≤ T09.X N ∧ Bias79.error N p.1 Y ≤ ε * H N) :
    ∃ a : Account N, Bias79.error N (modulus a.B) a.Y ≤ ε * H N := by
  have hl := mul_le_mul_of_nonneg_right hu (P13.hpos (above hn)).le
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := h1 hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hq : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hd
    have hs := small_conductor hn hc
    have hlrg : 10^100 ≤ modulus p.1.primeFactors := hq.symm ▸ Page81.large hn hc
    have h20 : 10^20 ≤ modulus p.1.primeFactors := le_trans (by norm_num) hlrg
    have Hm : Bias79.Model N p.1.primeFactors Y :=
      ⟨hs.trans (U09.small_mono N (by norm_num [ordinary])),h20,hy⟩
    have hu' : Bias79.error N (modulus p.1.primeFactors) Y ≤ ε * H N := by rwa [hq]
    exact ⟨⟨_,Y,hs,Or.inr ⟨Hm,hlrg⟩,hu'.trans hl⟩,hu'⟩
  exact ⟨⟨∅,0,empty_subset _,Or.inl rfl,(h0 h).trans hl⟩,h0 h⟩

theorem account (hn : threshold ≤ N) (he : Even N) :
    ∃ a : Account N, Bias79.error N (modulus a.B) a.Y ≤ 0.00000087100000000003 * H N :=
  package hn he (by norm_num) (plain hn he) (candidate hn he)

#print axioms account

open C86N12 (retained retained_nn)
def recovered (N : ℕ) :=
  0.178 * retained N + 0.178 * (2.854462295816931 * H N - (OffDiagonal.count N:ℝ)) +
  0.03875 * ((∑ p ∈ Unified77.free N, A81N07.hits N p) - 0.152623892813 * H N)

theorem recovered_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ recovered N := by
  unfold recovered
  linarith only [retained_nn hn he,Product86.off_diagonal hn he,A86N11.incidence hn he]

theorem shared_price (a : Account N) (hn : threshold ≤ N) (he : Even N)
    (ha : Bias79.error N (modulus a.B) a.Y ≤ 0.00000087100000000003 * H N) :
    0.178 * (1.00000000000001 * (full a + (A85N12.fee a 1 + A85N12.fee a 2 +
      A85N12.fee a 3)) - hard a + Base58.triples N) +
      (∑ p ∈ V20.survivors N, A85N11.pair N p) ≤
      (0.040305054130980795 + 0.178 * (0.020758821589176 + 0.000001742025) +
        0.000000000000606) * H N := by
  have h := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at h
  have ht := (le_max_left _ _).trans (A85N15.triples_le hn (A86N07.schedule a hn he))
  have hb := A86N14.pair_price a hn he
  have hx (i : ℕ) : 0 ≤ net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A86N14.pad at hb
  unfold A86N07.f A85N12.fee at ht
  unfold full A85N12.fee
  linarith only [h,(Next75A17.pure_bounds hn he).2,ht,hb,ha,hx 1,hx 2,hx 4,
    split_marked a,split_net a,R71A10.scale_sharp hn he,P13.hpos (above hn)]

theorem sharp (hn : threshold ≤ N) (he : Even N) :
    0.4107194994536 * H N + recovered N + 0.990079189835159 * (H N / log N) <
      Rank86.openCost N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  obtain ⟨a,ha⟩ := account hn he
  have hp := P13.hpos (above hn)
  unfold recovered retained Rank86.openCost B81N20.margin
  linarith only [hp,div_nonneg hp.le (log_natCast_nonneg N),shared_price a hn he ha,
    balance a hn he,A79N04.book hn,Balance78.separate hn,A85N11.account hn]

theorem sharp_thin (hn : threshold ≤ N) (he : Even N) :
    0.3317613224536 * H N + recovered N + 0.990079189835159 * (H N / log N) <
      B86N11.due N - B86N11.refund N +
      0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := sharp hn he
  unfold Rank86.openCost at h
  linarith only [h,B86N11.net_cap hn he]

#print axioms shared_price
#print axioms recovered_nn
#print axioms sharp
#print axioms sharp_thin

section Untruncated
open Abel54 (cuts diff cut_bounds)
open private Article169.A77N12.cn from A77N12

/-- Changing only the first seven Abel coefficients suffices for the
amplitude condition. Its effect is bounded over the full modulus slice. -/
private def dropSmall (f : ℕ → ℝ) (m : ℕ) := if 9 ≤ m then f m else 0

private theorem amplitude_move {f : ℕ → ℝ}
    (h : ∀ m ∈ cuts N, m < 9 → |f m| ≤ 16) :
    |Modal79.amplitude N (dropSmall f) - Modal79.amplitude N f| ≤ 32 := by
  unfold Modal79.amplitude
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hi (m : ℕ) (hm : m ∈ cuts N) :
      |diff N m * dropSmall f m - diff N m * f m| ≤ diff N m * 16 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Abel54.pos hm)]
    refine mul_le_mul_of_nonneg_left ?_ (Abel54.pos hm)
    unfold dropSmall
    split
    · simp
    rename_i hm'
    rw [zero_sub,abs_neg]
    exact h m hm (lt_of_not_ge hm')
  refine (sum_le_sum hi).trans ?_
  rw [← sum_mul]
  linarith only [Abel54.small_mass N]

private theorem absorb (hn : threshold ≤ N) : 32 * (0.324021 * log N) ≤ 1e-64 * H N := by
  have hL := Grid80.tall hn
  have hl : 0 < log N := by linarith only [hL]
  have h0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (by have := above hn; omega)
  have ht := pow_div_factorial_le_exp (log N) hl.le 5
  rw [exp_log h0] at ht
  norm_num [Nat.factorial] at ht
  have hv : (10:ℝ)^80 ≤ log N ^ 2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^40) hL 2
  have hh := mul_le_mul_of_nonneg_right hv (show 0 ≤ log N ^ 3 by positivity)
  have hc := mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) h0.le
  rw [H,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hc,ht,hh,show 0 ≤ log N ^ 3 by positivity]

theorem shift_error (hn : threshold ≤ N) (he : Even N) (b : ℕ) {Y Z : ℝ}
    (hy : |Y - Z| ≤ 32) :
    Bias79.error N b Y ≤ Bias79.error N b Z + 1e-64 * H N := by
  have hh := mul_le_mul_of_nonneg_left (A77N12.phi_sum hn he) (by norm_num : (0:ℝ) ≤ 32)
  refine le_trans ?_ (add_le_add le_rfl (hh.trans (absorb hn)))
  unfold Bias79.error
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  unfold Bias79.rest
  refine (abs_sub_le _ (Bias79.bias b Z m) _).trans (add_le_add le_rfl ?_)
  unfold Bias79.bias
  split
  · rw [abs_sub_comm,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m.totient),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  rw [sub_self,abs_zero]
  positivity

private theorem amp_cut (hn : threshold ≤ N) {β σ : ℝ} (hl : 1/2 ≤ β)
    (hu : β ≤ 1) (hz : |σ| ≤ 1) :
    |Modal79.amplitude N (dropSmall (Power79.value β σ))| ≤ T09.X N ∧
    |Modal79.amplitude N (dropSmall (Power79.value β σ)) -
      Modal79.amplitude N (Power79.value β σ)| ≤ 32 := by
  constructor
  · apply Modal79.amplitude_le hn
    intro m hm
    unfold dropSmall
    split
    · rename_i h9
      have h := (Power79.profile hl hu hz N).size m (cut_bounds hm).2
      rw [Power79.uncut hl hu h9] at h
      exact h
    rw [abs_zero]; exact Nat.cast_nonneg _
  apply amplitude_move
  intro m hm h9
  have h0 : 0 < β := by linarith only [hl]
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := (cut_bounds hm).1; omega)
  have hm8 : (m:ℝ) ≤ 8 := by exact_mod_cast (show m ≤ 8 by omega)
  rw [Power79.value,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^β / β)]
  refine (mul_le_of_le_one_left (by positivity) hz).trans ((div_le_iff₀ h0).mpr ?_)
  have hv := rpow_le_rpow_of_exponent_le hm1 hu
  rw [Real.rpow_one] at hv
  linarith only [hv,hl,hm8]

private theorem full_model (hn : threshold ≤ N) (he : Even N)
    {M : Choice81.Model} {d : ℕ} {β σ : ℝ} (hm : Choice81.Valid N M)
    (hb : M.b = d) (hf : M.f = Power79.value β σ)
    (hl : 1/2 ≤ β) (hu : β ≤ 1) (hz : |σ| ≤ 1) :
    ∃ Y, |Y| ≤ T09.X N ∧ Bias79.error N d Y ≤ 1.011e-61 * H N := by
  have h := A86N02.integrated hn he hm
  rw [hb,hf] at h
  obtain ⟨h1,h2⟩ := amp_cut hn hl hu hz
  exact ⟨_,h1,(shift_error hn he d h2).trans ((add_le_add h le_rfl).trans_eq (by ring))⟩

theorem full_account (hn : threshold ≤ N) (he : Even N) :
    ∃ a : Account N, Bias79.error N (modulus a.B) a.Y ≤ 1.011e-61 * H N := by
  apply package hn he (by norm_num)
  · intro h
    have hb := A86N02.integrated hn he (M:=Choice81.plain) (Or.inl ⟨h,rfl⟩)
    have hz : Modal79.amplitude N Choice81.plain.f = 0 := by
      simp [Modal79.amplitude,Choice81.plain]
    rw [hz] at hb
    rw [show modulus ∅ = 1 by simp [modulus]]
    exact hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)
  intro p z hc
  obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hz : |-(p.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (p.2.norm_le_one _)
  have hm : Choice81.Valid N (Choice81.adjusted N p z) := Or.inr ⟨p,z,hc,rfl⟩
  exact full_model (β:=z.re) (σ:= -(p.2 N).re) hn he hm rfl rfl hl.le hu.le hz

#print axioms shift_error
#print axioms full_account
end Untruncated

/-- Keep the recovered fourth layer distinct from the first three fees.
The only non-negligible distribution losses left here are the fixed pads. -/
theorem tight_account (a : Account N) (hn : threshold ≤ N) (he : Even N)
    (ha : Bias79.error N (modulus a.B) a.Y ≤ 1.011e-61 * H N) :
    1.00000000000001 * (full a + (A85N12.fee a 1 + A85N12.fee a 2 +
      A85N12.fee a 3)) - hard a + Base58.triples N ≤ 0.020758821613682 * H N := by
  have h := (le_max_right _ _).trans (Next75A17.pure_bounds hn he).1
  unfold Next75A17.cap at h
  have ht := (le_max_left _ _).trans (A85N15.triples_le hn (A86N07.schedule a hn he))
  have hx (i : ℕ) : 0 ≤ net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A86N07.f A85N12.fee at ht
  unfold full A85N12.fee
  linarith only [h,(Next75A17.pure_bounds hn he).2,ht,ha,hx 1,hx 2,hx 4,
    split_marked a,split_net a,R71A10.scale_sharp hn he,P13.hpos (above hn)]

open Close86 (gap)

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.44511068781487078 * H N + Balance87.credit N <
      Balance78.charge N - Balance78.rebate N - 0.356 * A78N17.plus00 N +
        0.178 * gap N := by
  obtain ⟨a,ha⟩ := full_account hn he
  have hp := P13.hpos (above hn)
  unfold Balance87.credit Balance87.productSlack C86N18.retained B81N20.margin gap
  linarith only [tight_account a hn he ha,A85N12.balance a hn he,
    A79N04.book hn,Balance78.separate hn,hp,div_nonneg hp.le (log_natCast_nonneg N)]

open BQ16 Base57 Duo55
open private Article169.BQ16.diag_eq Article169.BQ16.cross_eq from Route60.Q16
open private Article169.A78N13.pair_debits Article169.A78N13.debit
  Article169.A78N13.same Article169.A78N13.mixed Article169.A78N13.sieve from A78N13

private theorem layer_two (a : Account N)
    (ha : Bias79.error N (modulus a.B) a.Y ≤ 1.011e-61 * H N) :
    net a 2 ≤ 1.011e-61 * H N := by
  have hx (i : ℕ) : 0 ≤ net a i := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [ha,split_net a,hx 1,hx 3,hx 4]

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, A85N11.pair N p) ≤ 0.040305054131587 * H N := by
  obtain ⟨a,ha⟩ := full_account hn he
  have hb := A86N14.pair_price a hn he
  unfold A86N14.pad at hb
  linarith only [hb,layer_two a ha,P13.hpos (above hn)]

theorem pair_count (hn : threshold ≤ N) (he : Even N) :
    A86N11.countPairs N ≤ 0.470666730429 * H N := by
  have hd (i : ℕ) (hi : i < 3) : BQ16.diag N i ≤
      (∑ t ∈ Article169.A78N13.same N i, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.same N i) := by
    rw [Article169.BQ16.diag_eq N hi]
    exact Article169.A78N13.sieve hn he _
  have h2 : cross N 1 2 ≤ (∑ t ∈ Article169.A78N13.mixed N, BG17.main N t) +
      Article169.A78N13.debit N (Article169.A78N13.mixed N) := by
    rw [Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide)]
    exact Article169.A78N13.sieve hn he _
  have h1 := hd 1 (by decide)
  have h3 := hd 2 (by decide)
  obtain ⟨u,v,w⟩ := A81N13.values hn he
  obtain ⟨a,ha⟩ := full_account hn he
  have hb := A86N14.debit_upper a hn he
  unfold A86N14.pad at hb
  unfold A86N11.countPairs
  linarith only [h1,h2,h3,u,v,w,P13.hpos (above hn),hb,layer_two a ha,
    Article169.A78N13.pair_debits N]

#print axioms tight_account
#print axioms direct
#print axioms pair_price
#print axioms pair_count

section Grid
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (box d right stage)
open private Article169.A81N07.facts Article169.A81N07.region Article169.A81N07.inj
  Article169.A81N07.X Article169.A81N07.rad Article169.A81N07.stage_eq from A81N07
open private Article169.A85N11.Shift.corrected Article169.A85N11.Shift.rectangle_cost from A85N11
open private Article169.A78N02.scale from A78N02
open private Article169.C86N02.cost Article169.C86N02.jointErr Article169.C86N02.joint_point
  Article169.C86N02.boundAt Article169.C86N02.stageAct Article169.C86N02.surface
  Article169.C86N02.price from C86N02
local notation "rad" => Article169.A81N07.rad
local notation "X₀" => Article169.A81N07.X
attribute [local irreducible] Mertens52.eps

/-- Common discrepancy bound for the prime strip and the product rectangle,
even if the model has a nonempty exceptional support. -/
private theorem grid_error (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ)
    (h : ∀ m ∈ S, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.105 ∧
      size N m ≤ 0.394899)
    (hc : (∑ m ∈ S, (1:ℝ)/m.totient) ≤ 1) :
    (∑ m ∈ S, Article169.C86N02.jointErr N m) ≤ 0.000000107 * H N := by
  obtain ⟨a,hb⟩ := full_account hn he
  have hp := P13.hpos (above hn)
  have hf : ∀ m ∈ S, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.105 := by
    intro m hm
    obtain ⟨h1,h2,h3,_⟩ := h m hm
    exact ⟨h1,h2,h3⟩
  have hs : ∀ m ∈ S, (m:ℝ) * Kernel53.level N 0.105 (rad N m) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro m hm
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    obtain ⟨h1,_,_,hu⟩ := h m hm
    have hq : (N:ℝ)^size N m = m := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast h1)]
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899 - size N m by linarith only [hu]))]
    calc
      _ = (N:ℝ)^size N m * (N:ℝ)^(0.499899 - size N m) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]
  unfold Article169.C86N02.jointErr
  rcases a.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 1.011e-61 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    refine (A76N02.Triangle.shared_error_at hn (by norm_num : (0:ℝ) < 0.105)
      (by norm_num : (0:ℝ) ≤ 0.000001) _ (rad N) ?_ hf hs).trans ?_
    · exact fun _ _ => A81N07.small_beta hn he (by norm_num) (by norm_num) true _
    linarith only [ht,hp]
  refine (Article169.A85N11.Shift.corrected hn he hm true _ (rad N) hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.105)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)
  linarith only [hb,hp,mul_le_of_le_one_right hk hc,Article169.A78N02.scale hn he]

private theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    (∑ m ∈ right N, Article169.C86N02.jointErr N m) ≤ 0.000000107 * H N := by
  refine grid_error hn he _ ?_ (Article169.C86N02.cost hn)
  intro m hm
  obtain ⟨pr,hc,hs,hu⟩ := Article169.A81N07.facts hn hm
  exact ⟨pr.pos,hc,V04.coprime_small pr (by linarith only [hs] : 0.105 ≤ size N m),
    by linarith only [hu]⟩

open C86N02 (debit marks rate)
theorem stage_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, debit N p) ≤ 0.085026100077 * H N := by
  have h : (∑ p ∈ stage N, debit N p) = ∑ q ∈ right N, rate N q * Article169.C86N02.stageAct N q := by
    simp only [debit,marks,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [Article169.C86N02.stageAct,← V04.sift_mark,expand _ _ _ (is_prime _ _),mul_sum,Article169.A81N07.stage_eq,
      A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  have ht := sum_le_sum fun q hq => Article169.C86N02.joint_point hn he (q:=q) hq
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX : 0 ≤ X₀ N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hv : (∑ q ∈ right N, Article169.C86N02.boundAt N q) ≤ 0.490221 * 0.00995712 + 0.425670001 * 0.007210482 := by
    simp only [Article169.C86N02.boundAt,sum_add_distrib,← mul_sum]
    linarith only [Article169.C86N02.surface hn,Article169.C86N02.price hn]
  have hm := mul_le_mul_of_nonneg_left hv hX
  unfold Article169.A81N07.X at ht hm
  rw [h]
  linarith only [ht,hm,Article169.A78N02.scale hn he,joint_error hn he,P13.hpos (above hn)]

open private Article169.B86N11.err Article169.B86N11.act from B86N11
open private Article169.C86N13.wt Article169.C86N13.point Article169.C86N13.surface from C86N13

private theorem rectangle_error (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ A81N07.box N, Article169.B86N11.err N (d x)) ≤ 0.000000107 * H N := by
  rw [← sum_image (Article169.A81N07.inj hn)]
  refine grid_error hn he _ ?_ (Article169.A85N11.Shift.rectangle_cost hn)
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hp,hc,hs,_,_,hu⟩ := Article169.A81N07.region hn hx
  exact ⟨hp,hc,hs,by linarith only [hu]⟩

private theorem mixed_price (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ A81N07.box N, Article169.C86N13.wt N x * Article169.B86N11.act N x) ≤ 0.031672877873 * H N := by
  have ht := sum_le_sum fun x hx => Article169.C86N13.point hn he (x:=x) hx
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX : 0 ≤ X₀ N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hm := mul_le_mul_of_nonneg_left (Article169.C86N13.surface hn) hX
  unfold Article169.A81N07.X at ht hm
  linarith only [ht,hm,Article169.A78N02.scale hn he,
    rectangle_error hn he,P13.hpos (above hn)]

theorem cancelled (hn : threshold ≤ N) (he : Even N) :
    B86N11.overlap N + B86N11.spare N ≤ 0.031672877874 * H N +
      0.03875 * ∑ p ∈ Unified77.free N, A81N07.hits N p := by
  linarith only [C86N13.shift hn,C86N13.actual_le hn,mixed_price hn he,P13.hpos (above hn)]

#print axioms stage_upper
#print axioms cancelled
end Grid

open private Article169.C86N02.paired_exact from C86N02

theorem thin_bound (hn : threshold ≤ N) (he : Even N) :
    0.36273102106680288 * H N < Balance87.thinNet N + 0.178 * gap N := by
  unfold Balance87.thinNet B86N11.refund
  linarith only [direct hn he,A85N11.account hn,B86N11.partition hn,
    Article169.C86N02.paired_exact hn,pair_count hn he,cancelled hn he,pair_price hn he]

theorem left_bound (hn : threshold ≤ N) (he : Even N) :
    0.30937779886380288 * H N < Close87.left N + 0.178 * gap N := by
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  unfold Close87.left Panel87.credit
  linarith only [direct hn he,hs,C86N02.net_identity hn,stage_upper hn he,
    pair_price hn he,pair_count hn he]

#print axioms thin_bound
#print axioms left_bound

section Three
open C86N10 (leftSet block core)
open V04 (size)
open Next75A03 (interval)
open private Article169.A85N10.pos_interval from A85N10
open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.A76N05.moment from A76N05
variable {a b : ℝ}

/-- Integrate the inner prime against its actual logarithmic size.
The triangle bound pays for the distance to the right endpoint. -/
theorem trapezoid (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ r ∈ interval N a b, (r:ℝ)⁻¹) ≤
      ((b-a+1/10^12) + (b-a+2/10^12)^2/(2*a))/b := by
  have hm : (∑ r ∈ interval N a b, (r:ℝ)⁻¹ * size N r) ≤ b-a+1/10^12 := by
    refine le_trans (sum_le_sum fun r hr => ?_) (Article169.A76N05.moment hn ha hab)
    obtain ⟨pr,hl,_⟩ := Article169.A85N10.pos_interval hn hr
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by linarith) (sub_pos.mpr (by exact_mod_cast pr.one_lt))
      (sub_le_self _ zero_le_one)
  have ht := C86N10.triangle (S:=interval N a b) hn ha hab (by
    intro r hr
    obtain ⟨pr,h1,h2⟩ := Article169.A85N10.pos_interval hn hr
    exact ⟨pr,h1,h2.le⟩)
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at ht
  rw [le_div_iff₀ (by linarith : 0 < b)]
  linarith only [ht,hm]

private def area (a b : ℝ) :=
  (b-a+2/10^12) * (2*a*((1-3*a)/2+1/10^12) + ((1-3*a)/2+2/10^12)^2) /
    (a^2*(1-a))

private theorem area_bound (hn : threshold ≤ N) (ha : 0.2945 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    ∑ m ∈ leftSet N a b, (m:ℝ)⁻¹ ≤ area a b := by
  have ha' : 0.01 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < 1-a := by linarith
  let S := interval N a b
  have hs : ∀ r ∈ S, r.Prime ∧ a ≤ size N r ∧ size N r ≤ b := by
    intro r hr
    obtain ⟨pr,h1,h2⟩ := Article169.A85N10.pos_interval hn hr
    exact ⟨pr,h1,h2.le⟩
  let T := interval N a ((1-a)/2)
  refine (sum_le_sum_of_subset_of_nonneg (show leftSet N a b ⊆ S.biUnion (block N)
    from filter_subset _ _) (fun _ _ _ => by positivity)).trans ((C86N10.union_mass S N).trans ?_)
  refine le_trans (b:=(∑ r ∈ S, (r:ℝ)⁻¹) * (∑ s ∈ T, (s:ℝ)⁻¹)) ?_ ?_
  · rw [sum_mul]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨pr,hl,_⟩ := hs r hr
    rw [block,sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left pr.pos h)]
    simp only [Nat.cast_mul,mul_inv_rev,← sum_mul]
    rw [mul_comm _ (∑ s ∈ T, (s:ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => by positivity)) (by positivity)
    intro s hs'
    obtain ⟨ps,h1,h2⟩ := Article169.A85N10.pos_interval hn hs'
    exact Article169.Next75A03.mem_interval hn ps (hl.trans h1) (by linarith only [hl,h2])
  refine (mul_le_mul (C86N10.harm hn ha' hab hs) (trapezoid hn ha'
    (show a ≤ (1-a)/2 by linarith)) (by positivity) (div_nonneg (by linarith) ha0.le)).trans_eq ?_
  unfold area
  field_simp
  ring


/-- The third prime has range up to N/(r*s), with size(r*s) ≤ (1+b)/2.
Use its actual logarithmic denominator before applying the switch bound. -/
private def shrink (b : ℝ) := 1 - 0.472 * (1-3*b)

private theorem shrink_pos (ha : 0.2945 ≤ b) : 0 < shrink b := by
  unfold shrink
  linarith

private theorem per_row (hn : threshold ≤ N) (ha : 0.2945 ≤ b) (hb : b ≤ 1/3)
    {r : ℕ} (hr : r ∈ leftSet N a b) :
    (C86N10.partners N r).card * log N ≤
      (3.000061 * shrink b) * N * (r:ℝ)⁻¹ := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  obtain ⟨x,hx,hblock⟩ := mem_biUnion.mp (mem_filter.mp hr).1
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hblock
  obtain ⟨px,_,hu⟩ := Article169.A85N10.pos_interval hn hx
  obtain ⟨py,_,hv⟩ := Article169.A85N10.pos_interval hn hy
  have hxp : 0 < (x:ℝ) := Nat.cast_pos.mpr px.pos
  have hyp : 0 < (y:ℝ) := Nat.cast_pos.mpr py.pos
  have hr0 : 0 < ((x*y:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos px.pos py.pos)
  have hlog : (1-b)/2 * log N ≤ log ((N:ℝ)/(↑(x*y:ℕ))) := by
    have hs := (div_lt_iff₀ hL).mp hu
    have ht := (div_lt_iff₀ hL).mp hv
    unfold size at ht
    rw [div_mul_eq_mul_div,sub_mul,div_mul_cancel₀ _ hL.ne'] at ht
    rw [log_div hN.ne' hr0.ne',Nat.cast_mul,log_mul hxp.ne' hyp.ne']
    linarith only [hs,ht]
  have hh : 10^38 ≤ log ((N:ℝ)/(↑(x*y:ℕ))) := by
    linarith only [Grid80.tall hn,hlog,mul_le_mul_of_nonneg_right hb hL.le]
  have hp := A86N16.prime_count (x := (N:ℝ)/(↑(x*y:ℕ)))
    (by linarith only [hh,log_le_sub_one_of_pos (div_pos hN hr0)])
    hh (C86N10.partners N (x*y)) (by
      intro i hi
      obtain ⟨hi,hri⟩ := mem_filter.mp hi
      refine ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(le_div_iff₀ hr0).mpr ?_⟩
      rw [mul_comm]
      exact_mod_cast hri)
  have hw : 1.00002 ≤ 3.000061 * shrink b * ((1-b)/2) := by
    unfold shrink
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),ha,hb]
  have h0 := shrink_pos ha
  have m := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg
    (α:=ℝ) (C86N10.partners N (x*y)).card)).trans hp
  rw [div_eq_mul_inv (N:ℝ)] at m
  have hb' := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ (N:ℝ) * ((x*y:ℕ):ℝ)⁻¹ by positivity)
  apply (mul_le_mul_iff_left₀ (show 0 < (1-b)/2 by linarith)).mp
  linarith only [m,hb']

section Switch
open Wider51 LeanLab.PNTPort BV
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open Product85 (payment)
open A86N09 (weight)
open C86N10 (Good largeSurvivors region partners dominates prime_eq switch_bound)
private theorem sieve (hn : threshold ≤ N) (he : Even N)
    (ha : 0.2945 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    ((largeSurvivors N (leftSet N a b)).card:ℝ) ≤
      (24.00535 * shrink b) * H N * (∑ r ∈ leftSet N a b, (r:ℝ)⁻¹) + H N / 10^241 := by
  have hS := C86N10.good_left (b:=b) hn (a:=a) (by linarith)
  have eq : ((region N (leftSet N a b)).card:ℝ) = ∑ r ∈ leftSet N a b, ((partners N r).card:ℝ) := by
    rw [region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have h := sum_le_sum (s:=leftSet N a b) (fun r hr =>
    per_row hn (ha.trans hab) hb hr)
  rw [← sum_mul,← mul_sum,← eq] at h
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have e : ((largeSurvivors N (leftSet N a b)).card:ℝ) =
      ∑ t ∈ largeSurvivors N (leftSet N a b), payment N (weight N) t := by
    unfold largeSurvivors
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun t ht =>
      prime_eq hn (mem_filter.mp ht).1 (mem_filter.mp ht).2)]
    simp
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg
    (show largeSurvivors N (leftSet N a b) ⊆ region N (leftSet N a b) from fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1)
    (fun t ht _ => le_trans (by unfold siftInd; split <;> norm_num) (dominates hn ht))).trans
    ((switch_bound hn he hS).trans (add_le_add ?_ le_rfl))
  have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mpr h)
    (show 0 ≤ 8.001618 * CN N / log N by positivity)
  refine h1.trans ?_
  rw [show (8.001618 * CN N / log N) * ((3.000061 * shrink b) * N * (∑ r ∈ leftSet N a b, (r:ℝ)⁻¹) / log N)
    = (8.001618 * (3.000061 * shrink b)) * H N * (∑ r ∈ leftSet N a b, (r:ℝ)⁻¹) by unfold H; ring]
  have hs : 0 ≤ ∑ r ∈ leftSet N a b, (r:ℝ)⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le) hs
  linarith only [shrink_pos (ha.trans hab)]
end Switch

private theorem band (hn : threshold ≤ N) (he : Even N) (ha : 0.2945 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1/3) :
    C86N10.bill N a - C86N10.bill N b ≤
      (24.00535 * shrink b * 0.178 * area a b + 1/10^30) * H N := by
  have hs := shrink_pos (ha.trans hab)
  have h := (card_le_card (C86N10.cover hn a b)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le card_image_le))
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hp := (P13.hpos (above hn)).le
  have harea := mul_le_mul_of_nonneg_left (area_bound hn ha hab hb)
    (show 0 ≤ (24.00535 * shrink b) * H N by positivity)
  rw [C86N10.bill,C86N10.bill,← sum_sdiff_eq_sub (C86N10.core_mono N hab)]
  refine (sum_le_sum (fun i hi => (C86N10.price hn hi).trans (min_le_left _ _))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [hp,h',Product86.cutoff_small hn,sieve hn he ha hab hb,harea]

/-- Discrete primitive on the mesh t = 1 - 3a. -/
private def prim (t : ℝ) := 6.4095 * (0.000001*t + 1.00001*t^2/2 +
  0.77803*t^3/3 + 1.2851*t^4/4 + 1.4278*t^5/5 + 2.13*t^6/6)

set_option maxHeartbeats 1800000 in
private theorem step {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.1165) :
    24.00535 * shrink ((1-t)/3) * 0.178 * area ((1-(t+0.000001))/3) ((1-t)/3) + 1/10^30 ≤
    prim (t+0.000001) - prim t := by
  have ha : 0 < (1-(t+0.000001))/3 := by linarith
  have hb : 0 < 1-(1-(t+0.000001))/3 := by linarith
  unfold area prim shrink
  rw [← le_sub_iff_add_le, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h6 := mul_le_mul_of_nonneg_right hu (pow_nonneg ht 5)
  ring_nf
  linarith only [ht,pow_nonneg ht 2,pow_nonneg ht 3,pow_nonneg ht 4,
    pow_nonneg ht 5,h6,pow_nonneg ht 7,pow_nonneg ht 8]

private theorem sweep (hn : threshold ≤ N) (he : Even N) (k : ℕ) (hk : k ≤ 116500) :
    C86N10.bill N ((1-(k:ℝ)/10^6)/3) ≤ prim ((k:ℝ)/10^6) * H N := by
  induction k with
  | zero => norm_num [prim,C86N10.end_bill hn]
  | succ k ih =>
    have h : (k:ℝ)+1 ≤ 116500 := by exact_mod_cast hk
    have ht : 0 ≤ (k:ℝ)/10^6 := by positivity
    have hu : (k:ℝ)/10^6 ≤ 0.1165 := by linarith
    have hd := band (a:= (1-((k:ℝ)/10^6+0.000001))/3) (b:= (1-(k:ℝ)/10^6)/3)
      hn he (by linarith only [h]) (by linarith) (by linarith only [ht])
    have hp := mul_le_mul_of_nonneg_right (step ht hu) (P13.hpos (above hn)).le
    rw [Nat.cast_succ,show ((k:ℝ)+1)/10^6 = (k:ℝ)/10^6 + 0.000001 by ring]
    linarith only [hd,hp,ih (by omega)]

theorem closed_slice (hn : threshold ≤ N) (he : Even N) :
    C86N10.bill N 0.2945 ≤ 0.046549449 * H N := by
  have h := sweep hn he 116500 le_rfl
  rw [show ((1-((116500:ℕ):ℝ)/10^6)/3) = 0.2945 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [prim]) (P13.hpos (above hn)).le)

#print axioms trapezoid
#print axioms closed_slice
end Three

open Cut87 (bill cut tailRows)
open Panel87 (middle remaining)

/-- Actual removed rows are charged just once, even when strips overlap. -/
theorem removed (hn : threshold ≤ N) (he : Even N) :
    C86N02.rest N ≤ bill N (remaining N) + 0.0792748848864 * H N := by
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h1 : C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := cut N (Cut87.plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have hs : C86N04.peak N ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hc : bill N (C86N04.peak N) ≤ 0.00994 * H N := C86N04.peak_bound hn he
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by
    norm_num; exact h
  have h3 : C86N02.rest N ≤ bill N (tailRows N 39000) + 0.0224828218864 * H N := by
    unfold tailRows
    linarith only [h1,h2,cut N (Cut87.strip N 39000) _ hs,hc]
  have hf : C86N01.first N 0.16675 0.16935 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h4 : bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have h5 : bill N (C86N10.core N 0.2945) ≤ 0.046549449 * H N := closed_slice hn he
  have hx : bill N (tailRows N 39000) ≤ bill N (middle N) + bill N (C86N01.first N 0.16675 0.16935) :=
    cut N _ _ hf
  unfold remaining
  linarith only [h3,h4,h5,hx,cut N (middle N) (C86N10.core N 0.2945) (filter_subset _ _)]

theorem budget (hn : threshold ≤ N) (he : Even N) :
    0.23010291397740288 * H N < Close87.net N + 0.178 * gap N := by
  have hl := left_bound hn he
  unfold Close87.left at hl
  unfold Close87.net
  linarith only [hl,removed hn he]

theorem density (hn : threshold ≤ N) (he : Even N) :
    1.29271299987304 * H N + (500/89)*Panel87.credit N <
      ((remaining N).card:ℝ) + gap N := by
  have h := budget hn he
  unfold Close87.net at h
  linarith only [h,Panel87.cap hn,P13.hpos (above hn)]

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : Close87.net N ≤ 0.23010291397740288 * H N ∨
      Close87.left N ≤ 0.30937779886380288 * H N ∨
      Balance87.thinNet N ≤ 0.36273102106680288 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply sub_pos.mp
  change 0 < gap N
  rcases h with h|h|h
  · linarith only [h,budget hn he]
  · linarith only [h,left_bound hn he]
  linarith only [h,thin_bound hn he]

#print axioms removed
#print axioms budget
#print axioms density
#print axioms point
end Article169.A88N12
