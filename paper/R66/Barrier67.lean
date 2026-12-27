import R66A05
import R66A06

/-! A ceiling for the direct ideal lower price of row [2,4].
Even an arbitrary subfamily of eligible pairs with its own choice of radii
cannot pay the row in the independent calculation. This places no upper
bound on the actual observation of the row. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Barrier67
open Finset Real Tables Sift Book52 Charge55 GoldbachBelowTwo.Sieve
open MeasureTheory intervalIntegral
open private Article169.BM06.facts from Route57.M06
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.BP15.location Article169.BP15.edge from Route59.P15
attribute [local irreducible] Mertens52.eps

variable {N p q i : ℕ}

open R66A05 (row)

private def pack (z : ℕ × ℕ) : Finset ℕ := {z.1,z.2}

private theorem ne (hp : p ∈ J12a.band N 2) (hq : q ∈ J12a.band N 4) : p ≠ q := by
  rintro rfl
  exact (by decide : 2 ≠ 4) ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

private def invPhi (p : ℕ) : ℝ := 1 / ((p:ℝ) - 1)

private theorem prime (hp : p ∈ J12a.band N i) : p.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

private theorem pos (hp : p ∈ J12a.band N i) : 0 ≤ invPhi p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (prime hp).one_le))

private theorem left (hn : threshold ≤ N) (hp : p ∈ J12a.band N 2) :
    0.1195 ≤ V04.size N p ∧ V04.size N p ≤ 0.1345 := by
  have h := Article169.BP15.location hn (by decide : 2 < 16) hp
  norm_num [edges,List.getD,Article169.BP15.edge] at h
  constructor <;> linarith only [h.1,h.2]

private theorem right (hn : threshold ≤ N) (hq : q ∈ J12a.band N 4) :
    0.14275 ≤ V04.size N q ∧ V04.size N q ≤ 0.15175 := by
  have h := Article169.BP15.location hn (by decide : 4 < 16) hq
  norm_num [edges,List.getD,Article169.BP15.edge] at h
  constructor <;> linarith only [h.1,h.2]

private def box (N : ℕ) := J12a.band N 2 ×ˢ J12a.band N 4
private def bag (N : ℕ) := (box N).image pack

private theorem inj (N : ℕ) : Set.InjOn pack ↑(box N) := by
  rintro ⟨p,q⟩ hx ⟨r,s⟩ hy h
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp hy
  change ({p,q} : Finset ℕ) = {r,s} at h
  have hp' : p ∈ ({r,s} : Finset ℕ) := h ▸ mem_insert_self p _
  have hq' : q ∈ ({r,s} : Finset ℕ) := h ▸ mem_insert_of_mem (mem_singleton_self q)
  simp only [mem_insert,mem_singleton] at hp' hq'
  exact Prod.ext (hp'.resolve_right (ne hp hs)) (hq'.resolve_left (ne hr hq).symm)

def directCredit (N : ℕ) (R : Finset ℕ → ℝ) : ℝ :=
  ∑ t ∈ Scheme53.eligible N row.key,
    max 0 (Ideal53.price false N (modulus t) ordinary (R t) (T09.X N))

private def base (N : ℕ) := T09.X N * Q11.density (small N ordinary)

private theorem base_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ base N :=
  le_trans (mul_nonneg (by norm_num) (P13.hpos (above hn)).le) (BG08.base_lower hn he)

private theorem factorize (hp : p ∈ J12a.band N 2) (hq : q ∈ J12a.band N 4) (R : ℝ) :
    Ideal53.price false N (modulus {p,q}) ordinary R (T09.X N) =
      base N * (invPhi p * (invPhi q * Kernel53.factor false N ordinary R)) := by
  rw [Ideal53.price,modulus,prod_pair (ne hp hq),
    Nat.totient_mul ((Nat.coprime_primes (prime hp) (prime hq)).mpr (ne hp hq)),
    Nat.totient_prime (prime hp),Nat.totient_prime (prime hq),Nat.cast_mul,
    Nat.cast_sub (prime hp).one_le,Nat.cast_sub (prime hq).one_le,Nat.cast_one]
  unfold invPhi base
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem value_bound : buchstabf cBuchstab 2.731 ≤ 0.719 := by
  have hl : log (2.731-1) ≤ 0.551 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2.731-1)
      (by norm_num : (2.731:ℝ)-1 ≤ 1.00551^100)
    rw [log_pow] at h
    norm_num at h ⊢
    linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.00551)]
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num),div_le_iff₀ (by norm_num)]
  exact le_trans (mul_le_mul BP15.constant_upper hl (log_nonneg (by norm_num))
    (by norm_num)) (by norm_num)

private theorem upper_factor (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 2) (hq : q ∈ J12a.band N 4) {R : ℝ}
    (hr : (modulus {p,q}:ℝ) * R ≤ (N:ℝ)^(0.4999:ℝ)) :
    Kernel53.factor false N ordinary R ≤ 0.719 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (prime hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (prime hq).pos
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  have hd : Kernel53.level N ordinary R ≤
      (N:ℝ)^(0.4999 - (V04.size N p + V04.size N q)) := by
    apply max_le
    · apply rpow_le_rpow_of_exponent_le hN.le
      unfold ordinary
      linarith only [(left hn hp).2,(right hn hq).2]
    · rw [V04.size,V04.size,rpow_sub h0,rpow_add h0,rpow_def_of_pos h0 (log p/log N),
        rpow_def_of_pos h0 (log q/log N),mul_div_cancel₀ _ hL.ne',mul_div_cancel₀ _ hL.ne',
        exp_log hp',exp_log hq',le_div_iff₀ (by positivity),mul_comm]
      rwa [modulus,prod_pair (ne hp hq),Nat.cast_mul] at hr
  have hs : log (Kernel53.level N ordinary R) / log (Core53.z N ordinary) ≤ 2.731 := by
    rw [div_le_iff₀ (log_pos hz)]
    refine le_trans (log_le_log ((zero_lt_one.trans hz).trans_le (le_max_left _ _)) hd) ?_
    rw [Core53.z,log_rpow h0,log_rpow h0,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hL.le
    unfold ordinary
    linarith only [(left hn hp).1,(right hn hq).1]
  have hs0 := div_nonneg (log_nonneg (hz.le.trans (le_max_left _ R))) (log_pos hz).le
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false]
  refine le_trans (sub_le_self _ (mul_nonneg (by norm_num) Mertens52.eps_nonneg)) ?_
  exact (buchstabf_monotoneOn_zero cBuchstab_pos (Set.mem_Ici.mpr hs0)
    (Set.mem_Ici.mpr (hs0.trans hs)) hs).trans value_bound

private theorem weighted (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 2, ∑ q ∈ J12a.band N 4,
      invPhi p * (invPhi q * 0.719)) ≤ 0.118247828 * (0.061139582 * 0.719) := by
  simp only [← mul_sum,← sum_mul]
  have hp := BL09.band_numeric hn (by decide : 2 < 16)
  have hq := BL09.band_numeric hn (by decide : 4 < 16)
  norm_num [BL09.width,List.getD] at hp hq
  refine mul_le_mul (by norm_num [invPhi]; exact hp)
    (mul_le_mul_of_nonneg_right (by norm_num [invPhi]; exact hq) (by norm_num))
    (mul_nonneg (sum_nonneg fun _ h ↦ pos h) (by norm_num)) (by norm_num)

theorem direct_ceiling (hn : threshold ≤ N) (he : Even N) (R : Finset ℕ → ℝ)
    (hr : ∀ t ∈ Scheme53.eligible N [2,4], (modulus t:ℝ) * R t ≤ (N:ℝ)^(0.4999:ℝ)) :
    directCredit N R ≤ 0.067067706 * H N := by
  have hb := base_nonneg hn he
  have hx : base N ≤ 12.902353 * H N := Integrated56.product hn he
  have eq : bag N = Scheme53.eligible N [2,4] := R66A05.box_eq hn
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (weighted hn) hb) ?_)
  · rw [directCredit,show row.key = [2,4] from rfl,← eq,
      bag,sum_image (inj N),box,sum_product]
    simp only [mul_sum,pack]
    refine sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ ?_
    have hf : pack (p,q) ∈ Scheme53.eligible N [2,4] := by
      rw [← eq]
      exact mem_image_of_mem pack (mem_product.mpr ⟨hp,hq⟩)
    have hl := upper_factor hn hp hq (hr _ hf)
    have hu : (0:ℝ) ≤ 0.719 := by norm_num
    rw [factorize hp hq]
    exact max_le (mul_nonneg hb (mul_nonneg (pos hp) (mul_nonneg (pos hq) hu)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl (pos hq)) (pos hp)) hb)
  · linarith only [hx,P13.hpos (above hn)]

theorem direct_gap (hn : threshold ≤ N) (he : Even N) (R : Finset ℕ → ℝ)
    (hr : ∀ t ∈ Scheme53.eligible N [2,4], (modulus t:ℝ) * R t ≤ (N:ℝ)^(0.4999:ℝ)) :
    directCredit N R + 0.02274339 * H N < (R64A15.basic row : ℝ) * (H N / Budget.den) := by
  have ht : (R64A15.basic row : ℝ) * (H N / Budget.den) = 0.08981109635221 * H N := by
    norm_num [R64A15.basic,row,Budget.den]
    ring
  rw [ht]
  linarith only [direct_ceiling hn he R hr,P13.hpos (above hn)]

/-- An arbitrary subfamily cannot evade the gap by omitting unfavorable pairs.
The level condition is only needed on the selected pairs. -/
theorem selected_gap (hn : threshold ≤ N) (he : Even N)
    (S : Finset (Finset ℕ)) (hs : S ⊆ Scheme53.eligible N [2,4]) (R : Finset ℕ → ℝ)
    (hr : ∀ t ∈ S, (modulus t:ℝ) * R t ≤ (N:ℝ)^(0.4999:ℝ)) :
    (∑ t ∈ S, Ideal53.price false N (modulus t) ordinary (R t) (T09.X N)) +
      0.02274339 * H N < (R64A15.basic row : ℝ) * (H N / Budget.den) := by
  let R' (t : Finset ℕ) := if t ∈ S then R t else 0
  have hr' (t : Finset ℕ) (_ : t ∈ Scheme53.eligible N [2,4]) :
      (modulus t:ℝ) * R' t ≤ (N:ℝ)^(0.4999:ℝ) := by
    unfold R'
    split
    · exact hr t ‹_›
    · rw [mul_zero]; positivity
  refine lt_of_le_of_lt (add_le_add ?_ le_rfl) (direct_gap hn he R' hr')
  rw [directCredit,show row.key = [2,4] from rfl]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ le_max_left _ _))
  refine sum_le_sum fun t ht ↦ ?_
  rw [show R' t = R t from ite_eq_left ht]
  exact le_max_right _ _

#print axioms direct_ceiling
#print axioms direct_gap
#print axioms selected_gap
end Article169.Barrier67
