import Decay79

/-! Finite, signed descent of the character expansion to primitive conductors.
The error of induction is paid once per modulus. The retained real projections
can be summed before taking an absolute value, including at a chosen character. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.A80N05
open Finset Real Wider51 LeanLab.PNTPort
variable {N m q Q d : ℕ}

abbrev Pair := (d : ℕ) × DirichletCharacter ℂ d
def packet (Q : ℕ) : Finset Pair := (BV.primSigma Q).filter fun p => 2 ≤ p.1
def atMod (Q q : ℕ) := (packet Q).filter fun p => p.1 ∣ q
def desc {q : ℕ} (χ : DirichletCharacter ℂ q) : Pair :=
  ⟨χ.conductor,χ.primitiveCharacter⟩

theorem in_packet {p : Pair} :
    p ∈ packet Q ↔ 2 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive := by
  rw [packet,mem_filter,BV.primSigma,mem_sigma,mem_Icc,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.1.2,h.1.2.2⟩,fun h =>
    ⟨⟨⟨le_trans (by decide) h.1,h.2.1⟩,mem_univ _,h.2.2⟩,h.1⟩⟩

private theorem same_lift [NeZero q] {p r : Pair}
    (hp : p.1 ∣ q) (hr : r.1 ∣ q) (h : p.1 = r.1)
    (e : DirichletCharacter.changeLevel hp p.2 = DirichletCharacter.changeLevel hr r.2) :
    p = r := by
  rcases p with ⟨a,χ⟩
  rcases r with ⟨b,η⟩
  change a = b at h
  subst b
  exact congrArg (fun z : DirichletCharacter ℂ a => (⟨a,z⟩ : Pair))
    (DirichletCharacter.changeLevel_injective hp e)

theorem desc_lift [NeZero q] {p : Pair} (hp : p.2.IsPrimitive) (h : p.1 ∣ q) :
    desc (DirichletCharacter.changeLevel h p.2) = p := by
  apply same_lift (DirichletCharacter.conductor_dvd_level _) h
  · exact (DirichletCharacter.conductor_changeLevel p.2 h).trans hp
  exact DirichletCharacter.changeLevel_primitiveCharacter _

/-- Exact reindexing, valid also for signed summands. -/
theorem reindex [NeZero q] (hq : q ≤ Q) {A : Type} [AddCommMonoid A] (F : Pair → A) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, F (desc χ) =
    ∑ p ∈ atMod Q q, F p := by
  refine sum_bij (fun χ _ => desc χ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro χ hχ
    have hn : χ.conductor ≠ 1 := mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
      (mem_erase.mp hχ).1
    have hz := χ.conductor_ne_zero
    have hv := χ.conductor_dvd_level
    exact mem_filter.mpr ⟨in_packet.mpr ⟨show 2 ≤ χ.conductor by omega,
      (Nat.le_of_dvd (NeZero.pos q) hv).trans hq,χ.primitiveCharacter_isPrimitive⟩,hv⟩
  · intro χ _ η _ e
    let raise := fun p : Pair => if h : p.1 ∣ q then
      DirichletCharacter.changeLevel h p.2 else 1
    have hr (ξ : DirichletCharacter ℂ q) : raise (desc ξ) = ξ := by
      simp only [raise,desc,dite_eq_left ξ.conductor_dvd_level,ξ.changeLevel_primitiveCharacter]
    exact (hr χ).symm.trans ((congrArg raise e).trans (hr η))
  · intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨h2,_,hpr⟩ := in_packet.mp hp
    have : NeZero p.1 := ⟨by omega⟩
    refine ⟨DirichletCharacter.changeLevel hd p.2,
      mem_erase.mpr ⟨?_,mem_univ _⟩,desc_lift hpr hd⟩
    exact mt (DirichletCharacter.changeLevel_eq_one_iff hd).mp (BV.ne_one_of_isPrimitive h2 hpr)

def proj (x : ℝ) (a : ℕ) (p : Pair) : ℝ :=
  ((starRingEnd ℂ) (p.2 a) * BV.psiChi x p.2).re

theorem abs_proj (x : ℝ) (a : ℕ) (p : Pair) : |proj x a p| ≤ ‖BV.psiChi x p.2‖ := by
  unfold proj
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)

private def raw {q : ℕ} (x : ℝ) (a : ℕ) (χ : DirichletCharacter ℂ q) :=
  ((starRingEnd ℂ) (χ a) * BV.psiChi x χ).re

private theorem replace [NeZero q] (x : ℝ) {a : ℕ} (ha : a.Coprime q)
    (χ : DirichletCharacter ℂ q) :
    |raw x a χ - proj x a (desc χ)| ≤ BV.psiBad x q := by
  have h := χ.primitiveCharacter_apply_of_isCoprime (a := (a:ℤ)) ha.isCoprime
  simp only [Int.cast_natCast] at h
  change |raw x a χ - raw x a χ.primitiveCharacter| ≤ _
  rw [raw,raw,h,← Complex.sub_re,← mul_sub]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    (BV.norm_psiChi_sub_primitive x χ)

#print axioms reindex

/-- The principal term and every induced twist are replaced simultaneously.
The right side contains no factor φ(q) after division. -/
theorem signed [NeZero q] (hq : q ≤ Q) (x : ℝ) {a : ℕ} (ha : a.Coprime q) :
    |F20.psiAP x q a - (Chebyshev.psi x + ∑ p ∈ atMod Q q, proj x a p) / q.totient| ≤
      BV.psiBad x q := by
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  have ht' : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr ht
  let s := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  have hi : F20.psiAP x q a * q.totient =
      raw x a (1 : DirichletCharacter ℂ q) + ∑ χ ∈ s, raw x a χ := by
    have h := congrArg Complex.re (BV.psi_orth x ha)
    rw [Complex.re_sum] at h
    rw [add_comm,show s = univ.erase 1 from rfl,sum_erase_add _ _ (mem_univ _)]
    simpa only [raw,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using! h
  have h1 : |raw x a (1 : DirichletCharacter ℂ q) - Chebyshev.psi x| ≤ BV.psiBad x q := by
    have hu : IsUnit (a : ZMod q) := (BV.isUnit_natCast_iff a).mpr ha
    rw [raw,MulChar.one_apply hu,map_one,one_mul]
    exact (Complex.abs_re_le_norm (BV.psiChi x (1 : DirichletCharacter ℂ q) -
      (Chebyshev.psi x:ℂ))).trans (BV.norm_psiChi_one_sub x)
  have hc : (s.card:ℝ) = q.totient - 1 := by
    rw [show s = univ.erase 1 from rfl,card_erase_of_mem (mem_univ _),card_univ,
      ← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.cast_sub ht,Nat.cast_one]
  have hs : |∑ χ ∈ s, (raw x a χ - proj x a (desc χ))| ≤
      ((q.totient:ℝ)-1) * BV.psiBad x q := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun χ _ => replace x ha χ)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,hc]
  rw [← reindex hq (proj x a),← mul_div_cancel_right₀ (F20.psiAP x q a) ht'.ne',
    ← sub_div,abs_div,abs_of_pos ht',div_le_iff₀ ht',hi]
  rw [sum_sub_distrib] at hs
  change |raw x a (1 : DirichletCharacter ℂ q) + (∑ χ ∈ s, raw x a χ) -
    (Chebyshev.psi x + ∑ χ ∈ s, proj x a (desc χ))| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add h1 hs).trans_eq (by ring))

#print axioms signed

/-- The cumulative induction error is negligible already at this threshold. -/
theorem induction_fee (hn : threshold ≤ N) {x : ℝ} (hx : x ≤ N) :
    ∑ q ∈ slice N, BV.psiBad x q ≤ (N:ℝ) / (1+log N)^136 := by
  have hl := log_natCast_nonneg N
  have hcard : (slice N).card ≤ capN N := by
    refine (card_le_card (show slice N ⊆ Icc 1 (capN N) from filter_subset _ _)).trans ?_
    rw [Nat.card_Icc]; omega
  have h0 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) (above hn))
  have h1 : 0 < (N:ℝ) := by linarith
  have hl2 : 0 < log 2 := by linarith only [log_two_gt_d9]
  have hlt : log N / log 2 ≤ 6 * √(N:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h1)
    rw [Real.log_sqrt h1.le] at h
    rw [div_le_iff₀ hl2]
    linarith only [h, mul_le_mul_of_nonneg_left log_two_gt_d9.le (sqrt_nonneg (N:ℝ)),
      sqrt_nonneg (N:ℝ)]
  have hq (q : ℕ) (hq : q ∈ slice N) : BV.psiBad x q ≤ 6 * √(N:ℝ) * log N := by
    by_cases hx' : 1 ≤ x
    · obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_filter.mp hq).1
      have hqN : (q:ℝ) ≤ N := (Nat.cast_le.mpr hhi).trans
        ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.4999:ℝ))).trans
          (rpow_le_self_of_one_le h0 (by norm_num)))
      exact (BV.psiBad_le hx' hlo).trans (mul_le_mul
        ((div_le_div_of_nonneg_right (log_le_log (by positivity) hqN) hl2.le).trans hlt)
        (log_le_log (by linarith) hx) (log_nonneg hx') (by positivity))
    have hf : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (not_le.mp hx')
    simp [BV.psiBad,hf]
    positivity
  refine (sum_le_sum hq).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans
    (B76N12.power_cost hn)

def active (N : ℕ) := (packet (capN N)).filter fun p => p.1.Coprime N

/-- Only conductors coprime to N occur, with the exact local weighting before
bounding it by the uniform coefficient 0.324021. -/
theorem weight_sum (hn : threshold ≤ N) (he : Even N) (F : Pair → ℝ)
    (hF : ∀ p, 0 ≤ F p) :
    (∑ q ∈ slice N, (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, F p) ≤
      (0.324021 * log N) * ∑ p ∈ active N, F p / p.1.totient := by
  have hid (q : ℕ) (hq : q ∈ slice N) : atMod (capN N) q =
      (packet (capN N)).filter fun p => p.1.Coprime N ∧ p.1 ∣ q := by
    ext p
    simp only [atMod,mem_filter]
    exact ⟨fun h => ⟨h.1,Nat.Coprime.of_dvd_left h.2 (mem_filter.mp hq).2,h.2⟩,
      fun h => ⟨h.1,h.2.2⟩⟩
  refine le_trans (le_of_eq (sum_congr rfl fun q hq =>
    congrArg (fun t : Finset Pair => (q.totient:ℝ)⁻¹ * ∑ p ∈ t, F p) (hid q hq))) ?_
  rw [BV.sum_swap_filter (slice N) (packet (capN N)) (fun p => p.1.Coprime N)
    (fun p q => p.1 ∣ q) (fun q => (q.totient:ℝ)⁻¹) F, mul_sum]
  apply sum_le_sum
  intro p hp
  have hd : 0 < p.1 := lt_of_lt_of_le (by decide) (in_packet.mp (mem_filter.mp hp).1).1
  exact (mul_le_mul_of_nonneg_left (A78N12.multiple_phi hn he hd) (hF p)).trans_eq
    (by rw [div_eq_mul_inv]; ring)

#print axioms induction_fee
#print axioms weight_sum

def model (N : ℕ) (x : ℝ) (f : Pair → ℝ) (q : ℕ) :=
  x / q.totient + (∑ p ∈ atMod (capN N) q, f p) / q.totient

def loss (N : ℕ) (x : ℝ) (f : Pair → ℝ) :=
  ∑ q ∈ slice N, |F20.psiAP x q N - model N x f q|

def mean (N : ℕ) (x : ℝ) (f : Pair → ℝ) :=
  ∑ p ∈ active N, |proj x N p - f p| / p.1.totient

/-- Subtract any signed primitive contributions before taking absolute values. -/
theorem transfer (hn : threshold ≤ N) (he : Even N) {x : ℝ} (hx : x ≤ N)
    (f : Pair → ℝ) :
    loss N x f ≤ (N:ℝ)/(1+log N)^136 +
      0.324021 * log N * (|Chebyshev.psi x - x| + mean N x f) := by
  let g := fun p : Pair => |proj x N p - f p|
  have point (q : ℕ) (hq : q ∈ slice N) :
      |F20.psiAP x q N - model N x f q| ≤ BV.psiBad x q +
      ((q.totient:ℝ)⁻¹ * |Chebyshev.psi x - x| +
       (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, g p) := by
    obtain ⟨h,ha⟩ := mem_filter.mp hq
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    have : NeZero q := ⟨by omega⟩
    refine (abs_sub_le _ _ _).trans (add_le_add (signed h2 x ha.symm) ?_)
    rw [model,← add_div,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),
      add_sub_add_comm,← sum_sub_distrib,div_eq_inv_mul,← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add le_rfl (abs_sum_le_sum_abs _ _))) (by positivity)
  have hp : ∑ q ∈ slice N, (q.totient:ℝ)⁻¹ ≤ 0.324021 * log N := by
    simpa [A76N12.multiples] using A78N12.multiple_phi hn he (by decide : 0 < 1)
  unfold loss
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,mul_add (0.324021 * log N)]
  exact add_le_add (induction_fee hn hx) (add_le_add
    (mul_le_mul_of_nonneg_right hp (abs_nonneg _)) (weight_sum hn he g (fun _ => abs_nonneg _)))

#print axioms transfer

/-- Large conductors above 10^30 * log x ^ 7, with the same factor in the level denominator. -/
def large (x : ℝ) :=
  ∑ p ∈ (BV.primSigma ⌊√x / (10^30 * log x ^ 7)⌋₊).filter (fun p => (10^30 * log x ^ 7) < p.1),
    ‖BV.psiChi x p.2‖ / p.1.totient

def low (N : ℕ) (x : ℝ) :=
  (active N).filter fun p => (p.1:ℝ) ≤ (10^30 * log x ^ 7)

def small (N : ℕ) (x : ℝ) (f : Pair → ℝ) :=
  ∑ p ∈ low N x, |proj x N p - f p| / p.1.totient

theorem split_mean {x : ℝ} (hQ : capN N ≤ ⌊√x / (10^30 * log x ^ 7)⌋₊)
    {f : Pair → ℝ} (hf : ∀ p ∈ active N, (10^30 * log x ^ 7) < p.1 → f p = 0) :
    mean N x f ≤ small N x f + large x := by
  unfold mean
  rw [← sum_filter_add_sum_filter_not (active N) (fun p => (p.1:ℝ) ≤ (10^30 * log x ^ 7))]
  refine add_le_add le_rfl ?_
  let s := (active N).filter (fun p => ¬ (p.1:ℝ) ≤ (10^30 * log x ^ 7))
  have hs : s ⊆ (BV.primSigma ⌊√x / (10^30 * log x ^ 7)⌋₊).filter
      (fun p => (10^30 * log x ^ 7) < p.1) := by
    intro p hp
    obtain ⟨ha,hh⟩ := mem_filter.mp hp
    obtain ⟨h1,h2,h3⟩ := in_packet.mp (mem_filter.mp ha).1
    exact mem_filter.mpr ⟨(mem_filter.mp (in_packet.mpr
      ⟨h1,h2.trans hQ,h3⟩ : p ∈ packet ⌊√x / (10^30 * log x ^ 7)⌋₊)).1,lt_of_not_ge hh⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun p : Pair => ‖BV.psiChi x p.2‖ / p.1.totient) hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun p hp => ?_
  rw [hf p (mem_filter.mp hp).1 (lt_of_not_ge (mem_filter.mp hp).2),sub_zero]
  exact div_le_div_of_nonneg_right (abs_proj x N p) (Nat.cast_nonneg _)

def spike (r : Pair) (y : ℝ) (p : Pair) : ℝ := if p = r then y else 0

/-- The sign of the singled-out primitive twist is retained at every lift. -/
theorem single_loss {r : Pair} (hr : r ∈ packet (capN N)) (f : ℕ → ℝ) (m : ℕ) :
    loss N m (spike r (f m)) = Modal79.discrepancy N r.1 f m := by
  apply sum_congr rfl
  intro q _
  have h : ∑ p ∈ atMod (capN N) q, spike r (f m) p = if r.1 ∣ q then f m else 0 := by
    simp only [spike,sum_ite_eq' _ r (fun _ => f m),atMod,mem_filter,hr,true_and]
  rw [model,h,Modal79.target,Bias79.bias]
  split <;> simp

theorem small_spike {x : ℝ} {r : Pair} (hr : r ∈ low N x) (y : ℝ) :
    small N x (spike r y) = |proj x N r - y| / r.1.totient +
      ∑ p ∈ (low N x).erase r, |proj x N p| / p.1.totient := by
  rw [small,← add_sum_erase _ _ hr]
  refine congrArg₂ (· + ·) (by simp [spike]) (sum_congr rfl fun p hp => ?_)
  simp [spike,(mem_erase.mp hp).1]

#print axioms split_mean
#print axioms single_loss
#print axioms small_spike

open A78N12 (node mesh)
variable {k : ℕ}

/-- The shortest nonzero mesh point still has almost the full logarithm. -/
theorem node_log (hn : threshold ≤ N) (hk : k ≠ 0) :
    0.99999 * log N ≤ log (node N k) := by
  have hL := Sector.at_tower hn
  have hl : 0 < log N := by linarith
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hm : (9:ℝ) ≤ node N k := by exact_mod_cast Power79.node_large hn hk
  have hp : 0 < (node N k:ℝ) := by linarith
  have hz : 0 < mesh N := by unfold mesh; positivity
  have hh : mesh N ^ 2 ≤ 2 * node N k := by
    rcases min_choice (N-2) ⌊((k:ℝ) * mesh N)^2⌋₊ with h|h
    · change node N k = N-2 at h
      have ht : N ≤ node N k + 2 := by omega
      have ht' : (N:ℝ) ≤ node N k + 2 := by exact_mod_cast ht
      have hs : mesh N ≤ √(N:ℝ) :=
        div_le_self (sqrt_nonneg _) (by linarith only [hL] : 1 ≤ 4096 * log N)
      exact (pow_le_pow_left₀ hz.le hs 2).trans (by rw [Real.sq_sqrt hN.le]; linarith)
    · change node N k = ⌊((k:ℝ) * mesh N)^2⌋₊ at h
      have ht := Nat.lt_floor_add_one (((k:ℝ) * mesh N)^2)
      rw [← h] at ht
      have hr : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      exact (pow_le_pow_left₀ hz.le (le_mul_of_one_le_left hz.le hr) 2).trans (by linarith)
  have h := log_le_log (pow_pos hz 2) hh
  rw [log_pow,mesh,log_div (by positivity) (by positivity),log_sqrt hN.le,
    log_mul (by norm_num) hl.ne',log_mul (by norm_num) hp.ne'] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,hL,Sector.log_cut hL,log_le_log hl (show log N ≤ 1+log N by linarith),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4096), log_two_lt_d9]

theorem coverage (hn : threshold ≤ N) {x : ℝ} (hx : x ≤ N)
    (hx0 : 0 < x) (hlog : 0.99999 * log N ≤ log x) :
    capN N ≤ ⌊√x / (10^30 * log x ^ 7)⌋₊ := by
  have hl := Sector.at_tower hn
  have hN := hx0.trans_le hx
  have hx1 : 0 < log x := by linarith only [hlog,hl]
  apply Nat.floor_mono
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hN,
    log_div (by positivity) (by positivity),log_sqrt hx0.le,
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  norm_num only [Nat.cast_ofNat]
  have h1 := log_le_log hx1 ((log_le_log hx0 hx).trans (show log N ≤ 1+log N by linarith))
  linarith only [h1,hl,hlog,Sector.log_cut hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

theorem node_coverage (hn : threshold ≤ N) (hk : k ≠ 0) :
    capN N ≤ ⌊√(node N k:ℝ) / (10^30 * log (node N k) ^ 7)⌋₊ :=
  coverage hn (Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _)))
    (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (Power79.node_large hn hk))) (node_log hn hk)

#print axioms node_coverage

/-- Uniform estimate for all positive nodes. The two character means and the
ordinary prime number theorem error are exposed rather than assumed small. -/
theorem node_loss (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    {f : Pair → ℝ} (hf : ∀ p ∈ active N, (10^30 * log (node N k) ^ 7) < p.1 → f p = 0) :
    loss N (node N k) f ≤ (N:ℝ)/(1+log N)^136 + 0.324021 * log N *
      (|Chebyshev.psi (node N k) - node N k| + small N (node N k) f + large (node N k)) := by
  have hm : node N k ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  refine (transfer hn he (Nat.cast_le.mpr hm) f).trans (add_le_add le_rfl ?_)
  rw [add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (split_mean (node_coverage hn hk) hf))
    (mul_nonneg (by norm_num) (log_natCast_nonneg N))

private theorem settle (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0)
    {f : Pair → ℝ} (hf : ∀ p ∈ active N, (10^30 * log (node N k) ^ 7) < p.1 → f p = 0)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 1/10^30 + 0.324021*b / (0.99999)^2 ≤ c)
    (h : |Chebyshev.psi (node N k) - node N k| + small N (node N k) f + large (node N k) ≤
      b * node N k / log (node N k) ^ 2) :
    loss N (node N k) f ≤ c * N / log N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hm : node N k ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  have hs := h.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hb) (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (node_log hn hk) 2)))
  have ht : (N:ℝ)/(1+log N)^136 ≤ (1/10^30:ℝ)*N/log N := by
    have ht := A79N05.tiny hn
    unfold A79N05.remainder at ht
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ht
  refine (node_loss hn he hk hf).trans ((add_le_add ht
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 0.324021 * log N))).trans ?_)
  calc
    _ = (1/10^30 + 0.324021*b / (0.99999)^2) * N / log N := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)) hl.le

/-- A sufficient effective BV budget in terms of the actual three sums. -/
theorem pooled (hn : threshold ≤ N) (he : Even N)
    (h : ∀ k ∈ Nodes78.indices N, k ≠ 0 →
      |Chebyshev.psi (node N k) - node N k| + small N (node N k) (fun _ => 0) +
        large (node N k) ≤ 0.08795 * node N k / log (node N k) ^ 2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  apply Decay79.zero (d:=1) hn he
  intro k hk
  by_cases h0 : k = 0
  · subst k
    simp [Modal79.discrepancy,Modal79.target,node,F20.psiAP,Bias79.bias]
    exact div_nonneg (by positivity) (log_natCast_nonneg N)
  have hh := settle hn he h0 (f:=fun _ => 0) (fun _ _ _ => rfl)
    (by norm_num : (0:ℝ) ≤ 0.08795) (by norm_num : _ ≤ (0.0285:ℝ)) (h k hk h0)
  simpa only [loss,model,Modal79.discrepancy,Modal79.target,Bias79.bias,
    sum_const_zero,zero_div,ite_self] using hh

/-- One primitive character is isolated, regardless of its order. For the
selected term only the signed error relative to the power profile is paid. -/
theorem pooled_spike (hn : threshold ≤ N) (he : Even N)
    {r : Pair} (hr : r ∈ packet (capN N)) {β σ : ℝ}
    (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    (hc : (Squarefree r.1 ∧ 10^20 ≤ r.1) ∨ ¬ r.1.Coprime N ∨ Decay79.Decays N r.1 β)
    (ht : ∀ k ∈ Nodes78.indices N, k ≠ 0 → (r.1:ℝ) ≤ (10^30 * log (node N k) ^ 7))
    (h : ∀ k ∈ Nodes78.indices N, k ≠ 0 →
      |Chebyshev.psi (node N k) - node N k| +
        small N (node N k) (spike r (Power79.value β σ (node N k))) + large (node N k) ≤
          0.08775 * node N k / log (node N k) ^ 2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hd : 0 < r.1 := lt_of_lt_of_le (by decide) (in_packet.mp hr).1
  apply Decay79.pooled hn he hd hβ hb hs hc
  intro k hk
  by_cases h0 : k = 0
  · subst k
    have hb' : 0 < β := by linarith
    simp [Modal79.discrepancy,Modal79.target,node,F20.psiAP,Bias79.bias,
      Power79.value,Real.zero_rpow hb'.ne']
    exact div_nonneg (by positivity) (log_natCast_nonneg N)
  rw [← single_loss hr]
  refine settle hn he h0 ?_ (by norm_num : (0:ℝ) ≤ 0.08775) (by norm_num) (h k hk h0)
  intro p _ hp
  have hn' : p ≠ r := by rintro rfl; exact (not_lt.mpr (ht k hk h0)) hp
  simp [spike,hn']

#print axioms node_loss
#print axioms pooled
#print axioms pooled_spike

/-! Small conductors. Quadratic twists can be given a separate, much weaker
pointwise budget. All these bounds apply after deleting any chosen exceptions. -/

def quadratics (d : ℕ) [NeZero d] :=
  (univ : Finset (DirichletCharacter ℂ d)).filter fun χ => χ ^ 2 = 1

private theorem quad_count (d : ℕ) [NeZero d] :
    (quadratics d).card = ((univ : Finset (ZMod d)).filter fun a => a^2 = 1).card := by
  have hχ (χ : DirichletCharacter ℂ d) :
      (∑ a : ZMod d, χ (a^2)) = if χ^2 = 1 then (d.totient:ℂ) else 0 := by
    have h (a : ZMod d) : χ (a^2) = (χ^2) a := by
      rw [map_pow,MulChar.pow_apply' χ (by decide : 2 ≠ 0)]
    simp_rw [h]
    split
    · next he =>
        rw [he,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
    · next he => exact MulChar.sum_eq_zero_of_ne_one he
  have he := sum_comm (s:= (univ : Finset (DirichletCharacter ℂ d)))
    (t:= (univ : Finset (ZMod d))) (f:=fun χ a => χ (a^2))
  simp_rw [hχ,DirichletCharacter.sum_characters_eq ℂ] at he
  rw [← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at he
  have hφ : (d.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  exact Nat.cast_injective (R:=ℂ) (mul_right_cancel₀ hφ he)

private theorem root_conditions [NeZero d] (ho : d.Coprime 2) (hd : 2 ≤ d)
    {a : ZMod d} (ha : a^2 = 1) :
    let g := d.gcd (a.val+1)
    g.Coprime (d/g) ∧ a.val ≡ 1 [MOD d/g] := by
  let g := d.gcd (a.val+1)
  have hdg : g ∣ d := Nat.gcd_dvd_left _ _
  have hag : g ∣ a.val+1 := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos d)
  have hv : 1 ≤ a.val := by
    have : Fact (1 < d) := ⟨hd⟩
    by_contra! hh
    have h0 : a = 0 := by rw [← ZMod.natCast_zmod_val a,show a.val = 0 by omega,Nat.cast_zero]
    simp [h0] at ha
  have hdiv : d ∣ (a.val+1)*(a.val-1) := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub hv,Nat.cast_one,ZMod.natCast_zmod_val]
    linear_combination ha
  have h' : d/g ∣ (a.val+1)/g * (a.val-1) := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [Nat.mul_div_cancel' hdg,← mul_assoc,Nat.mul_div_cancel' hag]
    exact hdiv
  have hc : d/g ∣ a.val - 1 := (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left h'
  have hh : g.Coprime (d/g) := by
    have h1 := Nat.gcd_dvd_left g (d/g)
    have h2 := Nat.gcd_dvd_right g (d/g)
    have h3 := Nat.dvd_sub (h1.trans hag) (h2.trans hc)
    rw [show a.val+1-(a.val-1) = 2 by omega] at h3
    exact Nat.dvd_one.mp (by
      rw [← ho.gcd_eq_one]
      exact Nat.dvd_gcd (h1.trans hdg) h3)
  exact ⟨hh,((Nat.modEq_iff_dvd' hv).mpr hc).symm⟩

def realPrim (d : ℕ) := (univ : Finset (DirichletCharacter ℂ d)).filter
  fun χ => χ.IsPrimitive ∧ χ^2 = 1

private theorem sum_realPrim (d : ℕ) [NeZero d] :
    (quadratics d).card = ∑ n ∈ d.divisors, (realPrim n).card := by
  rw [← card_sigma]
  have quad (χ : DirichletCharacter ℂ d) : χ^2 = 1 ↔ χ.primitiveCharacter^2 = 1 := by
    rw [← DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level
      (χ:=χ.primitiveCharacter^2),map_pow,χ.changeLevel_primitiveCharacter]
  let raise := fun p : Pair => if h : p.1 ∣ d then
    DirichletCharacter.changeLevel h p.2 else 1
  have hr (χ : DirichletCharacter ℂ d) : raise (desc χ) = χ := by
    simp only [raise,desc,dite_eq_left χ.conductor_dvd_level,χ.changeLevel_primitiveCharacter]
  refine card_bij (fun χ _ => desc χ) ?_ ?_ ?_
  · intro χ hχ
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne d⟩,
      mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive,(quad χ).mp (mem_filter.mp hχ).2⟩⟩
  · intro χ _ η _ e
    exact (hr χ).symm.trans ((congrArg raise e).trans (hr η))
  · intro p hp
    obtain ⟨hv,hχ⟩ := mem_sigma.mp hp
    have h := (Nat.mem_divisors.mp hv).1
    obtain ⟨hpr,h2⟩ := (mem_filter.mp hχ).2
    refine ⟨DirichletCharacter.changeLevel h p.2,mem_filter.mpr ⟨mem_univ _,?_⟩,desc_lift hpr h⟩
    rw [← map_pow,h2,map_one]

private theorem unitary_dvd {a b : ℕ} (ha : a ∣ d) (hb : b ∣ d) (hd : 0 < d)
    (hc : b.Coprime (d/b)) (he : a.primeFactors = b.primeFactors) : a ∣ b := by
  have hh : a.Coprime (d/b) := by
    apply Nat.coprime_of_dvd
    intro p hp hpa
    have hv : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp,hpa,(Nat.pos_of_dvd_of_pos ha hd).ne'⟩
    rw [he] at hv
    exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (Nat.mem_primeFactors.mp hv).2.1 hc)
  exact hh.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' hb]; exact ha)

private theorem real_upper [NeZero d] (ho : d.Coprime 2) (hd : 2 ≤ d) :
    (quadratics d).card ≤ (d.divisors.filter Squarefree).card := by
  rw [quad_count]
  let g := fun a : ZMod d => d.gcd (a.val+1)
  refine card_le_card_of_injOn (fun a => ∏ p ∈ (g a).primeFactors, p) ?_ ?_
  · intro a _
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.prod_primeFactors_dvd (g a)).trans
      (Nat.gcd_dvd_left _ _),NeZero.ne d⟩,Nat.squarefree_prod_primeFactors _⟩
  intro a ha b hb e
  have hf := congrArg Nat.primeFactors e
  simp only [Nat.primeFactors_prod_primeFactors] at hf
  have h := root_conditions ho hd (mem_filter.mp ha).2
  have h' := root_conditions ho hd (mem_filter.mp hb).2
  have hab : g a = g b := Nat.dvd_antisymm
    (unitary_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) (NeZero.pos d) h'.1 hf)
    (unitary_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) (NeZero.pos d) h.1 hf.symm)
  unfold g at hab
  dsimp only at h h'
  rw [← hab] at h'
  have h1 := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right d (a.val+1))
  have h2 := Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right d (b.val+1))
  rw [← hab] at h2
  have hh := (Nat.modEq_and_modEq_iff_modEq_mul h.1).mp
    ⟨Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (h1.trans h2.symm),h.2.trans h'.2.symm⟩
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh
  exact ZMod.val_injective d (hh.eq_of_lt_of_lt a.val_lt b.val_lt)

theorem quadratic_card [NeZero d] (ho : d.Coprime 2) (hd : 2 ≤ d) :
    (quadratics d).card ≤ d.divisors.card :=
  (real_upper ho hd).trans (card_filter_le _ _)

#print axioms quadratic_card

/-- For squarefree odd modulus every choice of local signs occurs. -/
private theorem real_lower [NeZero d] (ho : d.Coprime 2) (hs : Squarefree d) :
    d.divisors.card ≤ (quadratics d).card := by
  rw [quad_count]
  apply card_le_card_of_surjOn (fun a : ZMod d => d.gcd (a.val+1))
  intro n hn
  have hv := (Nat.mem_divisors.mp hn).1
  have hn0 := Nat.pos_of_dvd_of_pos hv (NeZero.pos d)
  have hm0 := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hv) hn0
  have hc : n.Coprime (d/n) :=
    Nat.coprime_of_squarefree_mul (by rw [Nat.mul_div_cancel' hv]; exact hs)
  let w := Nat.chineseRemainder hc (n-1) 1
  let k := w.val
  have hk : k < d := by
    have h := Nat.chineseRemainder_lt_mul hc (n-1) 1 hn0.ne' hm0.ne'
    rwa [Nat.mul_div_cancel' hv] at h
  have ha : k+1 ≡ 0 [MOD n] := by
    have h := w.property.1.add_right 1
    rw [Nat.sub_add_cancel hn0] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl n))
  have hb : k+1 ≡ 2 [MOD d/n] := w.property.2.add_right 1
  refine ⟨(k : ZMod d),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · have h : k^2 ≡ 1 [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
      have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha
      rw [Nat.cast_add,Nat.cast_one,Nat.cast_zero] at hh
      rw [eq_neg_of_add_eq_zero_left hh,neg_sq,one_pow]
    have h' : k^2 ≡ 1 [MOD d/n] := by simpa only [one_pow] using w.property.2.pow 2
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h,h'⟩
    rw [Nat.mul_div_cancel' hv,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at hh
    exact hh
  · have hcop : (d/n).Coprime (k+1) := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,hb.gcd_eq,Nat.gcd_comm]
      exact (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hv) ho).gcd_eq_one
    dsimp only
    rw [ZMod.val_natCast_of_lt hk]
    have hh := Nat.gcd_mul_of_coprime_of_dvd hcop (Nat.modEq_zero_iff_dvd.mp ha)
    rwa [Nat.div_mul_cancel hv] at hh

/-- Exact primitive quadratic multiplicity, including conductor 1. -/
theorem realPrim_card (d : ℕ) (ho : d.Coprime 2) :
    (realPrim d).card = if Squarefree d then 1 else 0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hd : 0 < d := by
      by_contra! h
      simp [show d = 0 by omega] at ho
    have : NeZero d := ⟨hd.ne'⟩
    have hit := Nat.mem_divisors_self d hd.ne'
    have h1 := sum_realPrim d
    have h2 : (d.divisors.filter Squarefree).card =
        ∑ n ∈ d.divisors, if Squarefree n then 1 else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [← sum_erase_add _ _ hit] at h1 h2
    have hx : ∑ n ∈ d.divisors.erase d, (realPrim n).card =
        ∑ n ∈ d.divisors.erase d, if Squarefree n then 1 else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have hv := (Nat.mem_divisors.mp (mem_erase.mp hn).2).1
      exact ih n (lt_of_le_of_ne (Nat.le_of_dvd hd hv) (mem_erase.mp hn).1)
        (Nat.Coprime.of_dvd_left hv ho)
    rw [hx] at h1
    have hle : (quadratics d).card ≤ (d.divisors.filter Squarefree).card := by
      by_cases hh : d = 1
      · subst d
        rw [quad_count]
        have he : ∀ a : ZMod 1, a^2 = 1 := fun _ => Subsingleton.elim _ _
        simp [he]
        exact ⟨1,mem_filter.mpr ⟨mem_singleton_self _,squarefree_one⟩⟩
      exact real_upper ho (by omega)
    by_cases hs : Squarefree d
    · have hr := (card_filter_le d.divisors Squarefree).trans (real_lower ho hs)
      omega
    simp only [hs,ite_false] at h2 ⊢
    omega

theorem active_real {p : Pair} (he : Even N) (hp : p ∈ active N) (hq : p.2^2 = 1) :
    Squarefree p.1 ∧ ∀ η : DirichletCharacter ℂ p.1, η.IsPrimitive → η^2 = 1 → η = p.2 := by
  obtain ⟨h,hc⟩ := mem_filter.mp hp
  have hm : p.2 ∈ realPrim p.1 :=
    mem_filter.mpr ⟨mem_univ _,(in_packet.mp h).2.2,hq⟩
  have hh := realPrim_card p.1 (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he) hc)
  have hs : Squarefree p.1 := by
    by_contra hn
    rw [ite_eq_right hn] at hh
    exact (card_pos.mpr ⟨_,hm⟩).ne' hh
  rw [ite_eq_left hs] at hh
  obtain ⟨χ,hχ⟩ := card_eq_one.mp hh
  refine ⟨hs,fun η hη hη' => ?_⟩
  have h' : η ∈ realPrim p.1 := mem_filter.mpr ⟨mem_univ _,hη,hη'⟩
  rw [hχ,mem_singleton] at hm h'
  exact h'.trans hm.symm

#print axioms realPrim_card
#print axioms active_real

private theorem phi_sum (Q : ℕ) :
    ∑ d ∈ Icc 1 Q, (d.totient:ℝ)⁻¹ ≤ 4 * (1 + log Q) := by
  have h := BV.sum_divisors_le_mul Q (fun j => BV.sqfTot j / j) (fun k => (k:ℝ)⁻¹)
    (fun j => div_nonneg (BV.sqfTot_nonneg j) (Nat.cast_nonneg j)) (fun _ => by positivity)
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (h.trans (mul_le_mul
    (BV.sum_inv_mul_totient_le Q) (Y09.harmonic_bound Q) (sum_nonneg fun _ _ => by positivity)
    (by norm_num)))
  intro m hm
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hm).1
  rw [← one_div,BV.inv_totient_eq hm0,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [one_div,div_eq_mul_inv,mul_assoc,← mul_inv,← Nat.cast_mul,
    Nat.mul_div_cancel' (Nat.mem_divisors.mp hj).1,mul_comm]

def lowReal (N : ℕ) (x : ℝ) := (low N x).filter fun p => p.2 ^ 2 = 1

/-- Primitive real twists have logarithmic total weight in the small cutoff. -/
theorem low_real_weight (he : Even N) (x : ℝ) :
    ∑ p ∈ lowReal N x, (p.1.totient:ℝ)⁻¹ ≤
      4 * (1 + log ⌊(10^30 * log x ^ 7)⌋₊) := by
  let S := lowReal N x
  have inj : Set.InjOn (fun p : Pair => p.1) ↑S := by
    rintro ⟨d,χ⟩ ha ⟨e,η⟩ hb h
    change d = e at h
    subst e
    obtain ⟨ha,hχ⟩ := mem_filter.mp ha
    obtain ⟨hb,hη⟩ := mem_filter.mp hb
    have hp := (in_packet.mp (mem_filter.mp (mem_filter.mp hb).1).1).2.2
    have heq : η = χ := (active_real he (mem_filter.mp ha).1 hχ).2 η hp hη
    rw [heq]
  have hsub : S.image (fun p : Pair => p.1) ⊆ Icc 1 ⌊(10^30 * log x ^ 7)⌋₊ := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨ha,hc⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨le_trans (by decide) (in_packet.mp (mem_filter.mp ha).1).1,Nat.le_floor hc⟩
  have h := (sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (d.totient:ℝ)⁻¹) hsub
    (fun _ _ _ => by positivity)).trans (phi_sum _)
  rw [sum_image inj] at h
  exact h

#print axioms low_real_weight

/-- All nonprincipal characters in the low range, exploiting odd conductors. -/
theorem low_weight (he : Even N) (x : ℝ) :
    ∑ p ∈ low N x, (p.1.totient:ℝ)⁻¹ ≤ (⌊(10^30 * log x ^ 7)⌋₊:ℝ) / 2 := by
  let D := ⌊(10^30 * log x ^ 7)⌋₊
  let s := (Icc 2 D).filter fun d => d.Coprime 2
  have hs : low N x ⊆ s.sigma (fun d => (univ : Finset (DirichletCharacter ℂ d))) := by
    intro p hp
    obtain ⟨ha,hd⟩ := mem_filter.mp hp
    obtain ⟨hb,hc⟩ := mem_filter.mp ha
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(in_packet.mp hb).1,Nat.le_floor hd⟩,
      Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he) hc⟩,mem_univ _⟩
  have hcard : s.card ≤ D/2 := by
    have hc : s.card ≤ (Icc 1 (D/2)).card := by
      apply card_le_card_of_injOn (fun a => a/2)
      · intro a ha
        obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp ha).1
        change a/2 ∈ Icc 1 (D/2)
        exact mem_Icc.mpr ⟨by omega,Nat.div_le_div_right h2⟩
      intro a ha b hb hab
      obtain ⟨i,hi⟩ := Nat.coprime_two_right.mp (mem_filter.mp ha).2
      obtain ⟨j,hj⟩ := Nat.coprime_two_right.mp (mem_filter.mp hb).2
      change a/2 = b/2 at hab
      omega
    rwa [Nat.card_Icc,Nat.add_sub_cancel] at hc
  refine (sum_le_sum_of_subset_of_nonneg (f := fun p : Pair => (p.1.totient:ℝ)⁻¹) hs
    (fun _ _ _ => by positivity)).trans ?_
  rw [sum_sigma]
  have hc : (s.card:ℝ) ≤ (D:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show s.card * 2 ≤ D by omega)
  refine le_trans (b := ∑ _ ∈ s, (1:ℝ)) (sum_le_sum ?_) (by simpa using hc)
  intro d hd
  have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
  have : NeZero d := ⟨by omega⟩
  have ht : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  change (∑ _ : DirichletCharacter ℂ d, (d.totient:ℝ)⁻¹) ≤ 1
  rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact (mul_inv_cancel₀ ht.ne').le

#print axioms low_weight

/-- Any exceptional finite list is kept with its exact projected error. The
remaining real and nonreal characters can be estimated at different scales. -/
theorem small_isolate (he : Even N) {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (T : Finset Pair) (f : Pair → ℝ)
    (ha : ∀ p ∈ low N x, p ∉ T → p.2^2 ≠ 1 → |proj x N p - f p| ≤ A)
    (hb : ∀ p ∈ low N x, p ∉ T → p.2^2 = 1 → |proj x N p - f p| ≤ B) :
    small N x f ≤
      (∑ p ∈ low N x ∩ T, |proj x N p - f p| / p.1.totient) +
      (A * ((⌊(10^30 * log x ^ 7)⌋₊:ℝ) / 2) +
       B * (4 * (1 + log ⌊(10^30 * log x ^ 7)⌋₊))) := by
  have h : low N x ∩ T ⊆ low N x := inter_subset_left
  rw [small,← sum_sdiff h,add_comm]
  apply add_le_add le_rfl
  let s := low N x \ (low N x ∩ T)
  let P := fun p : Pair => p.2^2 = 1
  rw [← sum_filter_add_sum_filter_not s P,add_comm]
  apply add_le_add
  · let a := s.filter fun p => ¬ P p
    have hu : a ⊆ low N x := (filter_subset _ _).trans sdiff_subset
    have hw := (sum_le_sum_of_subset_of_nonneg (f := fun p : Pair => (p.1.totient:ℝ)⁻¹)
      hu (fun _ _ _ => by positivity)).trans (low_weight he x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hA)
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hs,hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hs
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (ha p hl (fun h => hn (mem_inter.mpr ⟨hl,h⟩)) hp')
      (by positivity)
  · have hu : s.filter P ⊆ lowReal N x := by
      intro p hp
      obtain ⟨hs,hp'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_sdiff.mp hs).1,hp'⟩
    have hw := (sum_le_sum_of_subset_of_nonneg (f := fun p : Pair => (p.1.totient:ℝ)⁻¹)
      hu (fun _ _ _ => by positivity)).trans (low_real_weight he x)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hB)
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hs,hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hs
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hb p hl (fun h => hn (mem_inter.mpr ⟨hl,h⟩)) hp')
      (by positivity)

#print axioms small_isolate

/-- The plus sign compensates a negative real secondary term in the twist.
Projection onto the actual residue class recovers its sign at N. -/
theorem compensated {x : ℝ} {r : Pair} (hr : r ∈ low N x) (t : ℝ) :
    small N x (spike r (-(r.2 N).re * t)) ≤
      ‖BV.psiChi x r.2 + (t:ℂ)‖ / r.1.totient +
        ∑ p ∈ (low N x).erase r, ‖BV.psiChi x p.2‖ / p.1.totient := by
  rw [small_spike hr]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (sum_le_sum (fun p _ => div_le_div_of_nonneg_right (abs_proj x N p) (Nat.cast_nonneg _)))
  have hid : proj x N r - -(r.2 N).re * t =
      ((starRingEnd ℂ) (r.2 N) * (BV.psiChi x r.2 + (t:ℂ))).re := by
    rw [mul_add,Complex.add_re,Complex.mul_re _ (t:ℂ),Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.conj_re,neg_mul,sub_neg_eq_add]
    rfl
  rw [hid]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (r.2.norm_le_one _)

/-- A sufficient test with one compensated quadratic twist. No zero, exceptional
character, prime number estimate or mean value estimate is postulated here. -/
theorem pooled_real (hn : threshold ≤ N) (he : Even N)
    {r : Pair} (hr : r ∈ active N) (hr2 : r.2^2 = 1)
    {β : ℝ} (hβ : 1/2 ≤ β) (hb : β ≤ 1)
    (hc : 10^20 ≤ r.1 ∨ Decay79.Decays N r.1 β)
    (ht : (r.1:ℝ) ≤ 10^30 * (0.99999 * log N)^7)
    (h : ∀ k ∈ Nodes78.indices N, k ≠ 0 →
      let x : ℝ := node N k
      |Chebyshev.psi x - x| + (‖BV.psiChi x r.2 + ((x^β/β:ℝ):ℂ)‖ / r.1.totient +
        ∑ p ∈ (low N x).erase r, ‖BV.psiChi x p.2‖ / p.1.totient) + large x ≤
          0.08775 * x / log x ^ 2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hs : |-(r.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (r.2.norm_le_one _)
  have hc' : (Squarefree r.1 ∧ 10^20 ≤ r.1) ∨ ¬ r.1.Coprime N ∨ Decay79.Decays N r.1 β := by
    rcases hc with h|h
    · exact Or.inl ⟨(active_real he hr hr2).1,h⟩
    exact Or.inr (Or.inr h)
  have hcut (k : ℕ) (hk : k ≠ 0) : (r.1:ℝ) ≤ 10^30 * log (node N k) ^ 7 :=
    ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (by norm_num) (log_natCast_nonneg N)) (node_log hn hk) 7) (by positivity))
  refine pooled_spike hn he (mem_filter.mp hr).1 hβ hb hs hc' (fun k _ => hcut k) ?_
  intro k hk hk0
  have hr' : r ∈ low N (node N k) := mem_filter.mpr ⟨hr,hcut k hk0⟩
  exact (add_le_add (add_le_add le_rfl (compensated hr' _)) le_rfl).trans (h k hk hk0)

#print axioms compensated
#print axioms pooled_real

#print axioms in_packet
#print axioms desc_lift
#print axioms abs_proj
#print axioms node_log
#print axioms coverage

end Article169.A80N05
