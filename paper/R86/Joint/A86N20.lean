import Close85

/-! Low conductors in the product distribution. The pointwise estimate is
used only off a prescribed finite set. No estimate on the exceptional
twists is required for the ordinary bill. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000
open scoped Classical
namespace Article169.A86N20
open Finset Real Wider51 Product85
open A80N05 (Pair active low atMod)
variable {N q z : ℕ} {T : Finset Pair} {a : ℕ → ℝ}

/-- Absolute cost at one primitive pair, outside the retained set. -/
def ordinary (N : ℕ) (T : Finset Pair) (p : Pair) : ℝ :=
  if U N < p.1 then 0 else if p ∈ T then 0 else ‖twist N p.2‖

def fee (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, ordinary N T p

lemma ordinary_nn (N : ℕ) (T : Finset Pair) (p : Pair) : 0 ≤ ordinary N T p := by
  unfold ordinary
  split_ifs <;> positivity

lemma fee_nn (N : ℕ) (T : Finset Pair) (q : ℕ) : 0 ≤ fee N T q :=
  mul_nonneg (by positivity) (sum_nonneg fun p _ => ordinary_nn N T p)

/-- The primitive weight is at most one half of the *linear* cutoff.
In particular there is no second factor of U from counting characters. -/
theorem primitive (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ p ∈ active N, ordinary N T p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have hu : 0 ≤ U N := (by unfold U; have := log_natCast_nonneg N; positivity)
  have hw : ∑ p ∈ low N N, (p.1.totient:ℝ)⁻¹ ≤ U N / 2 :=
    (A80N05.low_weight he N).trans (div_le_div_of_nonneg_right
      (Nat.floor_le hu) (by norm_num))
  have hlow : low N N ⊆ active N := filter_subset _ _
  rw [← sum_subset hlow (f := fun p : Pair => ordinary N T p / p.1.totient)
    (fun p hp hnot => by
      have hhi : U N < p.1 := lt_of_not_ge fun hc => hnot (mem_filter.mpr ⟨hp,hc⟩)
      simp [ordinary,hhi])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold ordinary
  split_ifs with _ ht
  · positivity
  · positivity
  exact h p hp ht

/-- All moduli of the original slice, including those later excluded
by the smoothness restriction. -/
theorem ordinary_sharp (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee N T q ≤ 0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (A80N05.weight_sum hn he (ordinary N T) (ordinary_nn N T)).trans
    ((mul_le_mul_of_nonneg_left (primitive he h) (by positivity)).trans_eq ?_)
  unfold U
  field_simp
  ring

private theorem log_large (hn : threshold ≤ N) : 10^140 ≤ log N := by
  have h : 10^140 ≤ E 6 14000 := by
    refine le_trans ?_ ((P20.steps 14000 (by decide)).monotone (show 1 ≤ 6 by decide))
    change 10^140 ≤ E (0+1) 14000
    rw [E_step]
    exact Nat.pow_le_pow_right (by decide) (show 140 ≤ 14000 by decide)
  exact (show (10:ℝ)^140 ≤ E 6 14000 by exact_mod_cast h).trans (Level79.tower hn)

theorem ordinary_total (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee N T q ≤ (N:ℝ) / (10^102 * log N ^ 3) := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (ordinary_sharp hn he h).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (log_large hn) (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- Only the exact projections from the prescribed exceptional set remain. -/
def row (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  ∑ p ∈ low N N ∩ T, if p.1 ∣ q then proj N p else 0

def corrected (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  ((region N).card + row N T q) / (q.totient:ℝ)

theorem row_eq (hq : q ∈ slice N) (T : Finset Pair) :
    row N T q = ∑ p ∈ atMod (capN N) q,
      if U N < p.1 then 0 else if p ∈ T then proj N p else 0 := by
  have hs : ((low N N ∩ T).filter fun p => p.1 ∣ q) =
      (atMod (capN N) q).filter fun p => ¬ U N < p.1 ∧ p ∈ T := by
    ext p
    simp only [mem_filter,mem_inter,atMod,low,active,not_lt,U]
    exact ⟨fun ⟨⟨⟨⟨hp,_⟩,hs⟩,ht⟩,hd⟩ => ⟨⟨hp,hd⟩,hs,ht⟩,
      fun ⟨⟨hp,hd⟩,hs,ht⟩ => ⟨⟨⟨⟨hp,Nat.Coprime.of_dvd_left hd
        (mem_filter.mp hq).2⟩,hs⟩,ht⟩,hd⟩⟩
  rw [row,← sum_filter,hs,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : U N < p.1 <;> simp [hp]

theorem row_error (hq : q ∈ slice N) (T : Finset Pair) :
    |model N q - corrected N T q| ≤ fee N T q := by
  rw [model,corrected,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),
    add_sub_add_left_eq_sub,small,row_eq hq,← sum_sub_distrib,fee,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  unfold ordinary
  by_cases hu : U N < p.1
  · simp [hu]
  by_cases ht : p ∈ T
  · simp [hu,ht]
  simp only [ite_eq_right hu,ite_eq_right ht,sub_zero]
  unfold proj raw
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)

theorem model_error (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ moduli N, |model N q - corrected N T q| ≤
      0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  refine (sum_le_sum (fun q hq => row_error (mem_filter.mp hq).1 T)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun q _ _ => fee_nn N T q)).trans (ordinary_sharp hn he h)

private theorem combine (hn : threshold ≤ N) :
    (N:ℝ) / (10^25 * log N ^ 4) + 0.1620105 * 10^38 * N / log N ^ 4 ≤
      (N:ℝ) / (10^102 * log N ^ 3) := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (log_large hn) (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- This includes the entire high-conductor error as well. -/
theorem distribution (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ moduli N, |((onAP N q).card:ℝ) - corrected N T q| ≤
      (N:ℝ) / (10^102 * log N ^ 3) := by
  refine le_trans ?_ ((add_le_add (Product85.distribution hn he)
    (model_error hn he h)).trans (combine hn))
  rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => abs_sub_le _ _ _

/-- The signed sum on multiples of d is taken before charging a character. -/
def coefficient (N : ℕ) (a : ℕ → ℝ) (d : ℕ) :=
  ∑ q ∈ moduli N, if d ∣ q then a q / (q.totient:ℝ) else 0

def retained (N : ℕ) (T : Finset Pair) (a : ℕ → ℝ) :=
  ∑ p ∈ low N N ∩ T, coefficient N a p.1 * proj N p

theorem collect (N : ℕ) (T : Finset Pair) (a : ℕ → ℝ) :
    (∑ q ∈ moduli N, a q * corrected N T q) =
      coefficient N a 1 * (region N).card + retained N T a := by
  unfold retained coefficient
  simp only [one_dvd,ite_true,sum_mul]
  rw [sum_comm (s := low N N ∩ T),← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [corrected,row,mul_div_assoc',mul_comm (a q) _,mul_div_assoc,
    add_mul,sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun p _ => by split <;> ring

theorem main_error (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    |mainCost N a - (coefficient N a 1 * (region N).card + retained N T a)| ≤
      0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  rw [← collect,mainCost,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (model_error hn he h))
  refine sum_le_sum fun q hq => ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha q hq)

theorem price_upper (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12)
    (z : ℕ) :
    price N z a ≤ (z:ℝ) + 1 + (coefficient N a 1 * (region N).card +
      retained N T a + (N:ℝ) / (10^102 * log N ^ 3)) / 2 := by
  unfold price
  linarith only [(abs_le.mp (main_error hn he ha h)).2,combine hn]

theorem sieve (hn : threshold ≤ N) (he : Even N) (ha : Upper N z a)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    (OffDiagonal.count N:ℝ) ≤ (z:ℝ) + 1 + (coefficient N a 1 * (region N).card +
      retained N T a + (N:ℝ) / (10^102 * log N ^ 3)) / 2 :=
  (Product85.sieve hn he ha).trans (price_upper hn he ha.unit h z)

open private Article169.A77N12.cn from A77N12

theorem error_H (hn : threshold ≤ N) :
    (N:ℝ) / (10^102 * log N ^ 3) ≤ H N / 10^241 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hcn := Article169.A77N12.cn N
  have hc : 0 ≤ CN N := by linarith only [hcn]
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul hcn (log_large hn) (by norm_num) hc) (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- The only terms left out of the pointwise hypothesis in the Page version. -/
def exceptional (N : ℕ) := (low N N).filter fun p => ∃ w, Page81.Candidate N p w

theorem exceptional_eq (hn : threshold ≤ N) {r : Pair} {w : ℂ}
    (hc : Page81.Candidate N r w) : exceptional N = {r} := by
  ext p
  rw [exceptional,mem_filter,mem_singleton]
  constructor
  · rintro ⟨_,v,hv⟩
    exact (Page81.unique hn hv hc).1
  rintro rfl
  exact ⟨(mem_filter.mp hc.1).1,w,hc⟩

theorem retained_single (hn : threshold ≤ N) {r : Pair} {w : ℂ}
    (hc : Page81.Candidate N r w) :
    retained N (exceptional N) a = coefficient N a r.1 * proj N r := by
  have hr : r ∈ low N N := (mem_filter.mp hc.1).1
  simp [retained,exceptional_eq hn hc,hr]

theorem retained_empty (hc : ¬ ∃ r w, Page81.Candidate N r w) :
    retained N (exceptional N) a = 0 := by
  have ht : exceptional N = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun p hp => hc ⟨p,(mem_filter.mp hp).2⟩
  simp [retained,ht]

theorem page_ordinary (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ low N N, (¬ ∃ w, Page81.Candidate N p w) →
      ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee N (exceptional N) q ≤ (N:ℝ) / (10^102 * log N ^ 3) :=
  ordinary_total hn he fun p hp ht => h p hp (fun hc => ht (mem_filter.mpr ⟨hp,hc⟩))

theorem page_price (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1)
    (h : ∀ p ∈ low N N, (¬ ∃ w, Page81.Candidate N p w) →
      ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) (z : ℕ) :
    price N z a ≤ (z:ℝ) + 1 + (coefficient N a 1 * (region N).card +
      retained N (exceptional N) a + H N / 10^241) / 2 := by
  have hv := price_upper hn he ha (T := exceptional N)
    (fun p hp ht => h p hp (fun hc => ht (mem_filter.mpr ⟨hp,hc⟩))) z
  linarith only [hv,error_H hn]

/-- No pointwise twist hypothesis enters the exceptional coefficient. -/
theorem coefficient_le (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1) {d : ℕ} (hd : 0 < d) :
    |coefficient N a d| ≤ 0.324021 * log N / d.totient := by
  have hs : (moduli N).filter (fun q => d ∣ q) ⊆ A76N12.multiples N d := by
    intro q hq
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,hdq⟩
  rw [coefficient,← sum_filter,div_eq_mul_inv]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (A78N12.multiple_phi hn he hd))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun q hq => ?_
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (ha q (mem_filter.mp hq).1)

theorem exceptional_bound (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1) {r : Pair} {w : ℂ}
    (hc : Page81.Candidate N r w) :
    |retained N (exceptional N) a| ≤
      0.324021 * log N / r.1.totient * (region N).card := by
  have hd : 0 < r.1 := lt_of_lt_of_le (by norm_num) (Page81.large hn hc)
  rw [retained_single hn hc,abs_mul]
  refine mul_le_mul (coefficient_le hn he ha hd) ?_ (abs_nonneg _)
    ((abs_nonneg _).trans (coefficient_le hn he ha hd))
  unfold proj raw
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (r.2.norm_le_one _)).trans ?_
  unfold twist
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => r.2.norm_le_one _)).trans_eq
    (by simp))

section ProductSize

/- The exceptional projection needs no estimate for twisted sums if the
totient is large. We first bound the size of the actual product region. -/
private theorem pi_upper {X : ℝ} (hx : 2 ≤ X) (hy : 10^38 ≤ log X) :
    ((⌊X⌋₊).primesLE.card:ℝ) * log X ≤ 1.000000000002 * X := by
  have hx0 : 0 < X := by linarith only [hx]
  have hl : 0 < log X := by linarith only [hy]
  let B := exp (0.999999999999 * log X)
  have hb : 0 < B := exp_pos _
  have hsmall : B * log X ≤ X / 10^13 := by
    have hc : 10^13 * log X ≤ exp (0.000000000001 * log X) := by
      rw [show 0.000000000001 * log X = 0.0000000000005 * log X + 0.0000000000005 * log X by ring,
        exp_add,← sq]
      have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 0.0000000000005 * log X + 1)
        (add_one_le_exp _) 2
      linarith only [ht, mul_le_mul_of_nonneg_right hy hl.le,hl]
    have ht := mul_le_mul_of_nonneg_left hc hb.le
    unfold B at ht ⊢
    rw [← exp_add,show 0.999999999999 * log X + 0.000000000001 * log X = log X by ring,
      exp_log hx0] at ht
    linarith only [ht]
  have ht : Chebyshev.theta X ≤ X + X / 10^13 := by
    have hp : (2:ℝ)*10^13 ≤ log X ^ 14 := by
      exact le_trans (by norm_num : (2:ℝ)*10^13 ≤ (10^38:ℝ)^14)
        (pow_le_pow_left₀ (by norm_num) hy 14)
    have h : 2 * X / log X ^ 14 ≤ X / 10^13 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left hp hx0.le]
    linarith only [h,(abs_le.mp (A81N11.theta_fourteen hx hy)).2]
  let s := (⌊X⌋₊).primesLE
  have hs : ((s.filter fun p : ℕ => (p:ℝ) ≤ B).card:ℝ) ≤ B := by
    refine le_trans (b := ((Icc 1 ⌊B⌋₊).card:ℝ)) (Nat.cast_le.mpr (card_le_card ?_)) ?_
    · intro p hp
      obtain ⟨hp,hle⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,Nat.le_floor hle⟩
    · rw [Nat.card_Icc,Nat.add_sub_cancel]
      exact Nat.floor_le hb.le
  have hg : (s.card:ℝ) * (0.999999999999 * log X) ≤
      Chebyshev.theta X + ((s.filter fun p : ℕ => (p:ℝ) ≤ B).card:ℝ) * log X := by
    rw [Chebyshev.theta_eq_sum_primesLE,← nsmul_eq_mul,← sum_const,
      ← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    split
    · linarith only [log_natCast_nonneg p,hl]
    · rename_i hp'
      have hlog := log_le_log hb (le_of_not_ge hp')
      unfold B at hlog
      rw [log_exp] at hlog
      simpa using hlog
  change (s.card:ℝ) * log X ≤ _
  linarith only [hg,ht,hsmall,mul_le_mul_of_nonneg_right hs hl.le,hx0]

private def support (N : ℕ) := (OffDiagonal.outer N).filter
  fun r : ℕ => log r ≤ 0.58825 * log N

private def band (N : ℕ) (a b : ℝ) := (OffDiagonal.outer N).filter
  fun r : ℕ => a * log N < log r ∧ log r ≤ b * log N

private theorem first_moment (hn : threshold ≤ N) {a b : ℝ}
    (ha : 0.4 ≤ a) (hab : a ≤ b) :
    (∑ r ∈ band N a b, log r / ((r:ℝ)-1)) ≤ (b - a + 1/10^30) * log N := by
  have hl := Grid80.tall hn
  have h0 : 0 ≤ log N := by linarith only [hl]
  let L := ⌊exp (a * log N)⌋₊
  let R := ⌊exp (b * log N)⌋₊
  have hs : 2 ≤ L := Nat.le_floor (by
    push_cast
    linarith only [hl,mul_le_mul_of_nonneg_right ha h0,add_one_le_exp (a * log N)])
  have hle : L ≤ R := Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab h0))
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hq : (0:ℝ) < R := hp.trans_le (Nat.cast_le.mpr hle)
  have hh := log_le_log hq (Nat.floor_le (exp_pos _).le :
    (R:ℝ) ≤ exp (b * log N))
  have ht : exp (a * log N) ≤ 2 * (L:ℝ) := by
    have hv : exp (a * log N) < (L:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hv,(show (2:ℝ) ≤ L by exact_mod_cast hs)]
  have hm := log_le_log (exp_pos _) ht
  rw [log_exp,log_mul (by norm_num) hp.ne'] at hm
  rw [log_exp] at hh
  have hsub : band N a b ⊆ R.primesLE \ L.primesLE := by
    intro r hr
    obtain ⟨hr,hlo,hu⟩ := mem_filter.mp hr
    obtain ⟨hr,_⟩ := mem_filter.mp hr
    have pr := (mem_filter.mp hr).2
    have hpos : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor
      ((log_le_iff_le_exp hpos).mp hu),pr⟩,?_⟩
    intro hr'
    have hb : (r:ℝ) ≤ exp (a * log N) := le_trans
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hr')) (Nat.floor_le (exp_pos _).le)
    exact hlo.not_ge ((log_le_iff_le_exp hpos).mpr hb)
  refine le_trans (b := Window.B R - Window.B L) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hle)]
    refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    have hu : (1:ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).one_le
    exact div_nonneg (log_natCast_nonneg p) (sub_nonneg.mpr hu)
  linarith only [hm,hh,hl,log_two_lt_d9,(Window.bracket hs).1,(Window.bracket (hs.trans hle)).2]

private def side (N r : ℕ) :=
  (OffDiagonal.outer N).filter fun s => r*s ≤ N

private theorem card_sum (N : ℕ) :
    ((region N).card:ℝ) = ∑ r ∈ support N, ((side N r).card:ℝ) := by
  have hc : ((region N).card:ℝ) = ∑ r ∈ OffDiagonal.outer N, ((side N r).card:ℝ) := by
    simp only [region,side,← sum_boole,sum_product]
  rw [hc]
  symm
  refine sum_subset (filter_subset _ _) fun r hr hnot => ?_
  have he : side N r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨hs,hh⟩ := mem_filter.mp hs
    have pr := (mem_filter.mp (mem_filter.mp hr).1).2
    have ps := (mem_filter.mp (mem_filter.mp hs).1).2
    have hprod := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos))
      (Nat.cast_le.mpr hh)
    rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr pr.ne_zero)
      (Nat.cast_ne_zero.mpr ps.ne_zero)] at hprod
    exact hnot (mem_filter.mpr ⟨hr,by linarith only [hprod,(mem_filter.mp hs).2]⟩)
  simp [he]

private theorem side_bound (hn : threshold ≤ N) {a b : ℝ}
    (ha : 0.4 ≤ a) (hb : b ≤ 0.6) {r : ℕ} (hr : r ∈ band N a b) :
    ((side N r).card:ℝ) * log N ^ 2 * (a * (1-b)) ≤ 1.000000000002 * N * (log r / ((r:ℝ)-1)) := by
  obtain ⟨hr,hl,hu⟩ := mem_filter.mp hr
  obtain ⟨hr,_⟩ := mem_filter.mp hr
  have pr := (mem_filter.mp hr).2
  have hr1 : (1:ℝ) < r := by exact_mod_cast pr.one_lt
  have hr0 : (0:ℝ) < r := by linarith only [hr1]
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  let X := (N:ℝ) / r
  have hx0 : 0 < X := div_pos hn0 hr0
  have hlog : log X = log N - log r := log_div hn0.ne' hr0.ne'
  have hl0 := log_natCast_nonneg N
  have ht : 10^38 ≤ log X := by
    linarith only [Grid80.tall hn,hu,hlog,mul_le_mul_of_nonneg_right hb hl0]
  have hx : 2 ≤ X := by linarith only [ht,log_le_sub_one_of_pos hx0]
  have hsub : side N r ⊆ (⌊X⌋₊).primesLE := by
    intro s hs
    obtain ⟨hs,hm⟩ := mem_filter.mp hs
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ((le_div_iff₀ hr0).mpr ?_),
      (mem_filter.mp (mem_filter.mp hs).1).2⟩
    rw [mul_comm]
    exact_mod_cast hm
  have hpi := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub))
    (by linarith only [ht] : 0 ≤ log X)).trans (pi_upper hx ht)
  have ht' : log N ^ 2 * (a * (1-b)) ≤ log X * log r := by
    rw [show log N ^ 2 * (a * (1-b)) = ((1-b) * log N) * (a * log N) by ring]
    exact mul_le_mul (by linarith only [hlog,hu]) hl.le
      (mul_nonneg (by linarith only [ha]) hl0) (by linarith only [ht])
  have hi := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α:=ℝ) (side N r).card)
  have hj := mul_le_mul_of_nonneg_right hpi (log_natCast_nonneg r)
  refine le_trans (b := 1.000000000002 * X * log r) (by linarith only [hi,hj]) ?_
  unfold X
  rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by have := log_natCast_nonneg r; positivity)
    (by linarith only [hr1]) (by linarith only [hr1])

private def G (x : ℝ) := log x - log (1-x)

/-- Lower Riemann estimate for the exact primitive. -/
private theorem slope {a b : ℝ} (ha : 0.4 ≤ a) (hb : b ≤ 0.6)
    (hd : b - a = 0.0000000000001) :
    1.000000000002 * (b-a+1/10^30) ≤ 1.000000000004 * (G b - G a) * (a * (1-b)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hac : 0 < 1-a := by linarith
  have hbc : 0 < 1-b := by linarith
  have h1 := log_le_sub_one_of_pos (div_pos ha0 hb0)
  have h2 := log_le_sub_one_of_pos (div_pos hbc hac)
  rw [log_div ha0.ne' hb0.ne'] at h1
  rw [log_div hbc.ne' hac.ne'] at h2
  have hi : 0.0000000000001 / b + 0.0000000000001 / (1-a) ≤ G b - G a := by
    rw [← hd,sub_div,sub_div,div_self hb0.ne',
      show b / (1-a) - a / (1-a) = 1 - (1-b) / (1-a) by field_simp; ring]
    unfold G
    linarith only [h1,h2]
  have hl : 0.9999999999997 * b ≤ a := by linarith
  have hr : 0.9999999999997 * (1-a) ≤ 1-b := by linarith
  have h3 := mul_le_mul hi (mul_le_mul hl hr (by positivity) ha0.le)
    (by positivity) ((by positivity : 0 ≤ 0.0000000000001 / b + 0.0000000000001 / (1-a)).trans hi)
  rw [show (0.0000000000001 / b + 0.0000000000001 / (1-a)) *
      (0.9999999999997 * b * (0.9999999999997 * (1-a))) =
      0.0000000000001 * 0.9999999999997^2 * (1 + (b-a)) by field_simp; ring] at h3
  linarith only [h3,hd]

private theorem local_card (hn : threshold ≤ N) {a b : ℝ} (ha : 0.4 ≤ a)
    (hb : b ≤ 0.6) (hd : b - a = 0.0000000000001) :
    (∑ r ∈ band N a b, ((side N r).card:ℝ)) * log N ≤
      1.000000000004 * N * (G b - G a) := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h := sum_le_sum (s := band N a b) fun _ hr => side_bound hn ha hb hr
  rw [← sum_mul,← sum_mul,← mul_sum] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (first_moment hn ha (by linarith only [hd] : a ≤ b)) (by positivity))
  have ht := mul_le_mul_of_nonneg_right (slope ha hb hd)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hl.le)
  have hp : 0 < log N * (a * (1-b)) :=
    mul_pos hl (mul_pos (by linarith only [ha]) (by linarith only [hb]))
  apply le_of_mul_le_mul_right _ hp
  linarith only [h',ht]

private def front (N : ℕ) (x : ℝ) := (OffDiagonal.outer N).filter
  fun r : ℕ => log r ≤ x * log N

private def node (i : ℕ) : ℝ := 0.41175 + i * 0.0000000000001

/-- Telescope without expanding a finite grid into individual terms. -/
private theorem sweep (hn : threshold ≤ N) (k : ℕ) (hk : node k ≤ 0.6) :
    (∑ r ∈ front N (node k), ((side N r).card:ℝ)) * log N ≤
      1.000000000004 * N * (G (node k) - G 0.41175) := by
  induction k with
  | zero =>
    have hem : front N 0.41175 = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ hr => (mem_filter.mp (mem_filter.mp hr).1).2.not_ge (mem_filter.mp hr).2
    simp [show node 0 = 0.41175 by norm_num [node],hem]
  | succ k ih =>
    have hd : node (k+1) - node k = 0.0000000000001 := by
      unfold node
      push_cast
      ring
    have ha : 0.4 ≤ node k := by unfold node; linarith only [Nat.cast_nonneg (α:=ℝ) k]
    have hm : node k * log N ≤ node (k+1) * log N :=
      mul_le_mul_of_nonneg_right (by linarith only [hd]) (log_natCast_nonneg N)
    have hsplit : front N (node (k+1)) = front N (node k) ∪ band N (node k) (node (k+1)) := by
      ext r
      simp only [front,band,mem_union,mem_filter]
      exact ⟨fun ⟨hr,hu⟩ => (le_or_gt (log r) (node k * log N)).imp
        (fun hl => ⟨hr,hl⟩) (fun hl => ⟨hr,hl,hu⟩),
        fun h => h.elim (fun h => ⟨h.1,h.2.trans hm⟩) fun h => ⟨h.1,h.2.2⟩⟩
    have hdis : Disjoint (front N (node k)) (band N (node k) (node (k+1))) :=
      disjoint_left.mpr fun _ hl hu => (mem_filter.mp hu).2.1.not_ge (mem_filter.mp hl).2
    rw [hsplit,sum_union hdis,add_mul]
    linarith only [ih (by linarith only [hk,hd]),local_card hn ha hk hd]

/-- Upper bound for the actual ordered prime-product region. -/
theorem region_card (hn : threshold ≤ N) :
    ((region N).card:ℝ) ≤ 0.71347131711 * N / log N := by
  have he : node 1765000000000 = 0.58825 := by norm_num [node]
  have ht := sweep hn 1765000000000 (by rw [he]; norm_num)
  rw [he] at ht
  have hb : log (0.58825 / 0.41175) ≤ 0.356735658551 := by
    refine (log_le_iff_le_exp (by norm_num)).mpr
      (le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 14))
    norm_num [sum_range_succ,Nat.factorial]
  rw [log_div (by norm_num) (by norm_num)] at hb
  have hg : G 0.58825 - G 0.41175 ≤ 0.713471317102 := by
    unfold G
    rw [show (1:ℝ) - 0.58825 = 0.41175 by norm_num,
      show (1:ℝ) - 0.41175 = 0.58825 by norm_num]
    linarith only [hb]
  rw [le_div_iff₀ (by linarith only [Grid80.tall hn] : 0 < log N),card_sum]
  change (∑ r ∈ front N 0.58825, ((side N r).card:ℝ)) * log N ≤ _
  linarith only [ht,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

end ProductSize

/-- Above the totient cutoff from Range83 the full exceptional projection
is affordable even with the absolute values of all its modulus weights. -/
theorem large_exception (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1) {r : Pair} {w : ℂ}
    (hc : Page81.Candidate N r w) (hd : 10000 * log N ^ 2 ≤ (r.1.totient:ℝ)) :
    |retained N (exceptional N) a| ≤ 0.000035025103 * H N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 0.324021 * log N)
    (by positivity) hd
  refine (exceptional_bound hn he ha hc).trans
    ((mul_le_mul h1 (region_card hn) (by positivity) (by positivity)).trans ?_)
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N)
    (Nat.cast_nonneg (α:=ℝ) N),Nat.cast_nonneg (α:=ℝ) N]

/-- Every signed modulus coefficient is collected first, so a weight
vanishing on multiples of the exceptional conductor costs nothing there. -/
def load (N : ℕ) (a : ℕ → ℝ) :=
  max 0 (coefficient N a 1 + ∑ p ∈ exceptional N, |coefficient N a p.1|)

theorem load_bound (N : ℕ) (a : ℕ → ℝ) :
    coefficient N a 1 * (region N).card + retained N (exceptional N) a ≤
      load N a * (region N).card := by
  have hs : low N N ∩ exceptional N = exceptional N :=
    inter_eq_right.mpr (filter_subset _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  rw [retained,hs,add_mul,sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun p _ => ?_)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold proj raw
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)).trans ?_
  unfold twist
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun _ _ => p.2.norm_le_one _)).trans_eq
    (by simp))

/-- Only one or two scalar coefficients remain. The second is a sum
over multiples of the unique Page conductor and can cancel exactly. -/
def quote (N z : ℕ) (a : ℕ → ℝ) :=
  (z:ℝ) + 1 + 0.356735658555 * load N a * ((N:ℝ) / log N) + H N / 10^241

theorem price_coeff (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1)
    (h : ∀ p ∈ low N N, (¬ ∃ w, Page81.Candidate N p w) →
      ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) (z : ℕ) :
    price N z a ≤ quote N z a := by
  have h0 : 0 ≤ load N a := le_max_left _ _
  have hb := (load_bound N a).trans (mul_le_mul_of_nonneg_left (region_card hn) h0)
  rw [mul_div_assoc] at hb
  unfold quote
  linarith only [hb,page_price hn he ha h z,P13.hpos (above hn)]

theorem product (hn : threshold ≤ N) (he : Even N)
    (ha : Upper N z a)
    (h : ∀ p ∈ low N N, (¬ ∃ w, Page81.Candidate N p w) →
      ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    Close83.rowBill N ≤ A85N05.other N + 18 * min (A85N05.limit N) (quote N z a) :=
  (Close85.product hn he ha).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (price_coeff hn he ha.unit h z)) (by norm_num)))

/-- A failure of the principal-only pricing with the stated allowance
forces a specific small-totient character and a strictly positive signed bill. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (ha : ∀ q ∈ moduli N, |a q| ≤ 1)
    (h : ∀ p ∈ low N N, (¬ ∃ w, Page81.Candidate N p w) →
      ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12)
    (hf : (z:ℝ) + 1 + coefficient N a 1 * (region N).card / 2 +
      0.000017512552 * H N < price N z a) :
    ∃! t : Pair × ℂ, Page81.Candidate N t.1 t.2 ∧
      (t.1.1.totient:ℝ) < 10000 * log N ^ 2 ∧
      0.000035025103 * H N < coefficient N a t.1.1 * proj N t.1 := by
  have hp := P13.hpos (above hn)
  have ht : 0.000035025103 * H N < retained N (exceptional N) a := by
    linarith only [hf,page_price hn he ha h z,hp]
  by_cases hc : ∃ p w, Page81.Candidate N p w
  · obtain ⟨r,w,hc⟩ := hc
    have hd : (r.1.totient:ℝ) < 10000 * log N ^ 2 := lt_of_not_ge fun hd =>
      ht.not_ge ((le_abs_self _).trans (large_exception hn he ha hc hd))
    rw [retained_single hn hc] at ht
    refine ⟨⟨r,w⟩,⟨hc,hd,ht⟩,?_⟩
    rintro ⟨p,v⟩ hv
    exact Prod.ext (Page81.unique hn hv.1 hc).1 (Page81.unique hn hv.1 hc).2
  rw [retained_empty hc] at ht
  linarith only [ht,hp]

#print axioms ordinary_sharp
#print axioms ordinary_total
#print axioms distribution
#print axioms main_error
#print axioms sieve
#print axioms page_ordinary
#print axioms page_price
#print axioms region_card
#print axioms large_exception
#print axioms price_coeff
#print axioms product
#print axioms obstruction
end Article169.A86N20
