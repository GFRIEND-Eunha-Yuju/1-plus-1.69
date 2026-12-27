import Single80

/-! A common secondary term survives the same single-residue reduction.
The zeta transform of a point mass at b is the indicator of b dividing
the modulus. Subtract it before applying absolute values. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000
open scoped Classical
namespace Article169.Correct80
open Real Finset Wider51 Invert80 LeanLab.PNTPort
open A80N05 (Pair atMod proj)
open Residue80 (tail_nn)
variable {N q d b m k : ℕ} {x y U E : ℝ}

def adjust (N : ℕ) (x : ℝ) (b : ℕ) (y : ℝ) (d : ℕ) :=
  block N x d - if d = b then y else 0

def correction (b : ℕ) (y : ℝ) (q : ℕ) := if b ∣ q then y else 0

def localFee (N : ℕ) (x : ℝ) (b : ℕ) (y : ℝ) (q : ℕ) :=
  |F20.psiAP x q N - (x + correction b y q) / q.totient| + BV.psiBad x q

theorem complete (hq : q ∈ slice N) (x : ℝ) (b : ℕ) (y : ℝ) :
    ∑ d ∈ q.divisors, adjust N x b y d = Chebyshev.psi x - x +
      (∑ p ∈ atMod (capN N) q, proj x N p) - correction b y q := by
  have h0 : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hq).1).1
  simp only [adjust,sum_sub_distrib,full hq x,sum_ite_eq',Nat.mem_divisors,h0,ne_eq,
    not_false_eq_true,and_true,correction]

theorem truncated_shift (hb : b ∈ lower N x) (hq : q ∈ slice N) (hL : 1 ≤ Large80.bound x) :
    ∑ d ∈ (lower N x).filter (fun d => d ∣ q), adjust N x b y d =
      cut N x q - correction b y q := by
  simp only [adjust,sum_sub_distrib,truncated hq hL,sum_ite_eq',mem_filter,hb,true_and,correction]

theorem modulus (hq : q ∈ slice N) (x : ℝ) (b : ℕ) (y : ℝ) :
    |∑ d ∈ q.divisors, adjust N x b y d| ≤ q.totient * localFee N x b y q := by
  obtain ⟨hh,ha⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp hh
  have : NeZero q := ⟨by omega⟩
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h1)
  rw [complete hq x b y,sub_add_eq_add_sub,sub_sub,mul_comm,← div_le_iff₀ ht,
    ← abs_of_pos ht,← abs_div,sub_div]
  unfold localFee
  rw [add_comm |F20.psiAP x q N - (x + correction b y q) / q.totient|]
  have hs := A80N05.signed h2 x ha.symm
  rw [abs_sub_comm] at hs
  exact (abs_sub_le _ (F20.psiAP x q N) _).trans (add_le_add hs le_rfl)

theorem inverted (hd : d ∈ lower N x)
    (h : ∀ q ∈ lower N x, localFee N x b y q ≤ E) : |adjust N x b y d| ≤ d * E := by
  have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=adjust N x b y)
    (g:=fun q => ∑ j ∈ q.divisors, adjust N x b y j)).mp (fun _ _ => rfl) d hd0
  rw [← hi,Nat.sum_divisorsAntidiagonal' (fun a u =>
      (ArithmeticFunction.moebius a:ℝ) * ∑ j ∈ u.divisors, adjust N x b y j)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (d:ℝ)*E = ∑ b ∈ d.divisors, (b.totient:ℝ) * E := by
    rw [← sum_mul,← Nat.cast_sum,Nat.sum_totient]
  rw [he]
  refine sum_le_sum fun j hj => ?_
  have hq := down hd (Nat.mem_divisors.mp hj).1
  rw [abs_mul]
  have hu : |(ArithmeticFunction.moebius (d/j):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d/j))
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans
    ((modulus (mem_filter.mp hq).1 x b y).trans
      (mul_le_mul_of_nonneg_left (h j hq) (Nat.cast_nonneg _)))

theorem low (hb : b ∈ lower N x) (hn : threshold ≤ N) (he : Even N) (hL : 1 ≤ Large80.bound x)
    (hu : 0 ≤ U) (h : ∀ q ∈ lower N x, localFee N x b y q ≤ U) :
    ∑ q ∈ slice N, (q.totient:ℝ)⁻¹ * |cut N x q - correction b y q| ≤
      0.324021 * log N * (4 * Large80.bound x * U) := by
  let T := lower N x
  have hi : T ⊆ Icc 1 ⌊Large80.bound x⌋₊ := by
    intro d hd
    obtain ⟨ha,hb⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ha).1).1,Nat.le_floor hb⟩
  have hw : ∑ d ∈ T, (d:ℝ)*(d.totient:ℝ)⁻¹ ≤ 4 * Large80.bound x :=
    ((sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (d:ℝ)*(d.totient:ℝ)⁻¹)
      hi (by intros; positivity)).trans (Weight80.mean _)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
  let g := fun q : ℕ => (q.totient:ℝ)⁻¹
  have hl := log_natCast_nonneg N
  refine le_trans (b:=∑ q ∈ slice N, g q * ∑ d ∈ T with True ∧ d ∣ q, (d:ℝ)*U) ?_ ?_
  · refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← truncated_shift hb hq hL]
    simp only [true_and]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
      inverted (mem_filter.mp hd).1 h)
  rw [BV.sum_swap_filter (slice N) T (fun _ => True) (fun d q => d ∣ q)
    g (fun d => (d:ℝ)*U),filter_true]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw hu) (by positivity))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd1 := (mem_Icc.mp (hi hd)).1
  exact (mul_le_mul_of_nonneg_left (A78N12.multiple_phi hn he hd1)
    (by positivity : 0 ≤ (d:ℝ)*U)).trans_eq (by ring)

theorem point (hq : q ∈ slice N) (x : ℝ) (b : ℕ) (y : ℝ) :
    |F20.psiAP x q N - (x + correction b y q) / q.totient| ≤ BV.psiBad x q +
      ((q.totient:ℝ)⁻¹ * |cut N x q - correction b y q| + (q.totient:ℝ)⁻¹ *
        ∑ p ∈ atMod (capN N) q, Residue80.tail N x p) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  have : NeZero q := ⟨by omega⟩
  refine (abs_sub_le _ _ _).trans (add_le_add (A80N05.signed h2 x hb.symm) ?_)
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),div_eq_inv_mul,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let s := atMod (capN N) q
  let P := fun p : Pair => (p.1:ℝ) ≤ Large80.bound x
  rw [← sum_filter_add_sum_filter_not s P (proj x N),← sum_filter_add_sum_filter_not s P (Residue80.tail N x)]
  have hz : ∑ p ∈ s.filter P, Residue80.tail N x p = 0 :=
    sum_eq_zero fun _ hp => ite_eq_left (mem_filter.mp hp).2
  rw [hz,zero_add]
  have key (a t v w : ℝ) : a + (t + v) - (x + w) = (a - x + t - w) + v := by ring
  rw [key]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun p hp =>
    (ite_eq_right (mem_filter.mp hp).2).symm)

theorem transfer {f : ℕ → ℝ} (hb : b ∈ lower N m) (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N)
    (hQ : capN N ≤ Large80.level m) (hL : 1 ≤ Large80.bound m)
    (hu : 0 ≤ U) (h : ∀ q ∈ lower N m, localFee N m b (f m) q ≤ U) :
    Modal79.discrepancy N b f m ≤ (N:ℝ)/(1+log N)^136 +
      0.324021 * log N * (4 * Large80.bound m * U + A80N05.large m) := by
  have hl := log_natCast_nonneg N
  unfold Modal79.discrepancy
  have key (q : ℕ) : Modal79.target b f m q =
      ((m:ℝ) + correction b (f m) q) / q.totient := by
    unfold Modal79.target Bias79.bias correction
    split <;> simp [add_div]
  simp only [key]
  refine (sum_le_sum (fun q hq => point hq m b (f m))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,mul_add (0.324021 * log N)]
  exact add_le_add (A80N05.induction_fee hn (Nat.cast_le.mpr hm))
    (add_le_add (low hb hn he hL hu h) ((A80N05.weight_sum hn he _ (tail_nn N m)).trans
      (mul_le_mul_of_nonneg_left (Residue80.high hQ) (by positivity))))

open A78N12 (node)
def dist (N b : ℕ) (f : ℕ → ℝ) (m q : ℕ) :=
  |F20.psiAP m q N - ((m:ℝ) + correction b (f m) q) / q.totient|
def tolerance (m : ℕ) := 0.0218 * m / (10^30 * log m ^ 9)
def Test (N b : ℕ) (f : ℕ → ℝ) : Prop := ∀ k ∈ Nodes78.indices N, k ≠ 0 →
  ∀ q ∈ lower N (node N k), dist N b f (node N k) q ≤ tolerance (node N k)

theorem price {f : ℕ → ℝ} (hn : threshold ≤ N) (hk : k ≠ 0) (hq : q ∈ lower N (node N k))
    (h : dist N b f (node N k) q ≤ tolerance (node N k)) :
    localFee N (node N k) b (f (node N k)) q ≤ 0.0219 * node N k / (10^30 * log (node N k) ^ 9) := by
  have hl := (Small80.at_node hn hk).2.1
  have hl0 : 0 < log (node N k) := by linarith
  have hx := (Small80.at_node hn hk).1
  have hx0 : (0:ℝ) < node N k := by linarith
  refine (add_le_add h (Single80.bad hn hk (mem_filter.mp hq).1)).trans ?_
  unfold tolerance
  field_simp
  linarith only [hl]

theorem sample {f : ℕ → ℝ} (hn : threshold ≤ N) (he : Even N) (hk : k ∈ Nodes78.indices N)
    (hh : b ∈ slice N) (hcut : (b:ℝ) ≤ 10^30 * (0.99999 * log N)^7)
    (hf : f 0 = 0) (h : Test N b f) :
    Modal79.discrepancy N b f (node N k) ≤ 0.028435 * N / log N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  by_cases hz : k = 0
  · subst k
    simp [node,Modal79.discrepancy,Modal79.target,F20.psiAP,Bias79.bias,hf]
    exact div_nonneg (by positivity) hl.le
  let m := node N k
  have hm : m ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  obtain ⟨hx,ht,ha⟩ := Small80.at_node hn hz
  have hp : 0 < log m := by unfold m; linarith only [ht]
  have hb : 1 ≤ Large80.bound m := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (show 1 ≤ log m by unfold m; linarith only [ht]))
  let U := 0.0219 * (m:ℝ) / (10^30 * log m ^ 9)
  have hU : 0 ≤ U := by unfold U; positivity
  have hlow : 4 * Large80.bound m * U = 0.0876 * m / log m ^ 2 := by
    unfold Large80.bound U
    field_simp
    ring
  have hg : 4 * Large80.bound m * U + A80N05.large m ≤ 0.08760005 * N / (0.99999 * log N)^2 := by
    rw [hlow]
    refine (add_le_add le_rfl ha).trans ?_
    refine le_trans (b:=0.08760005 * m / log m ^ 2) (le_of_eq (by unfold m; ring)) ?_
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num)) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (A80N05.node_log hn hz) 2))
  have hbase : (N:ℝ)/(1+log N)^136 ≤ (1/10^30:ℝ)*N/log N := by
    have ha' := A79N05.tiny hn
    unfold A79N05.remainder at ha'
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ha'
  have hlo : b ∈ lower N m := mem_filter.mpr ⟨hh,hcut.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (A80N05.node_log hn hz) 7) (by positivity))⟩
  refine (transfer (f:=f) hlo hn he hm (A80N05.node_coverage hn hz) hb hU
    (fun q hq => price hn hz hq (h k hk hz q hq))).trans
    ((add_le_add hbase (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 0.324021 * log N))).trans ?_)
  have hpN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le (above hn))
  field_simp
  linarith

theorem pooled (hn : threshold ≤ N) (he : Even N) (hh : b ∈ slice N)
    (ht : (b:ℝ) ≤ 10^30 * (0.99999 * log N)^7)
    {β σ : ℝ} (hβ : 1/2 ≤ β) (hu : β ≤ 1) (hs : |σ| ≤ 1)
    (hc : (Squarefree b ∧ 10^20 ≤ b) ∨ Decay79.Decays N b β)
    (h : Test N b (Power79.value β σ)) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hb := (mem_Icc.mp (mem_filter.mp hh).1).1
  apply Decay79.pooled hn he hb hβ hu hs (hc.imp_right Or.inr)
  have h0 : 0 < β := by linarith
  exact fun _ hk => sample hn he hk hh ht (by
    simp [Power79.value,Real.zero_rpow h0.ne']) h

theorem real_character (hn : threshold ≤ N) (he : Even N) {r : A80N05.Pair}
    (hr : r ∈ A80N05.active N) (hr2 : r.2^2 = 1)
    (ht : (r.1:ℝ) ≤ 10^30 * (0.99999 * log N)^7)
    {β : ℝ} (hβ : 1/2 ≤ β) (hu : β ≤ 1)
    (hc : 10^20 ≤ r.1 ∨ Decay79.Decays N r.1 β)
    (h : Test N r.1 (Power79.value β (-(r.2 N).re))) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp := A80N05.in_packet.mp (mem_filter.mp hr).1
  have hh : r.1 ∈ slice N := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_trans (by decide) hp.1,hp.2.1⟩,(mem_filter.mp hr).2⟩
  have hs : |-(r.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (r.2.norm_le_one _)
  exact pooled hn he hh ht hβ hu hs (hc.imp_left fun h' =>
    ⟨(A80N05.active_real he hr hr2).1,h'⟩) h

/-- A fixed, very small zero gap suffices below the conductor cutoff.
The gap itself is a hypothesis. -/
theorem decay (hn : threshold ≤ N) (hb : 0 < b) {β : ℝ}
    (hgap : 1 / 10^100 ≤ 1 - β) : Decay79.Decays N b β := by
  have ht : 10^220 ≤ Article169.E 6 14000 := by
    refine le_trans ?_ ((P20.steps 14000 (by decide)).monotone (show 1 ≤ 6 by decide))
    change 10^220 ≤ Article169.E (0+1) 14000
    rw [E_step]
    exact Nat.pow_le_pow_right (by decide) (show 220 ≤ 14000 by decide)
  have hl : (10:ℝ)^220 ≤ log N := (show (10:ℝ)^220 ≤ Article169.E 6 14000 by
    exact_mod_cast ht).trans (Level79.tower hn)
  have hp : 0 < log N := by linarith
  have h1 : (1:ℝ) ≤ b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  have hφ : 0 < (b.totient:ℝ) := by linarith
  have hsq : 10^110 ≤ √(log N) := (Real.le_sqrt (by norm_num) hp.le).mpr
    (by rw [← pow_mul];exact hl)
  have hr := Real.log_le_rpow_div hp.le (show (0:ℝ)<1/2 by norm_num)
  rw [← sqrt_eq_rpow] at hr
  unfold Decay79.Decays
  rw [log_div (by positivity) hφ.ne',log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [hl,hr,log_nonneg h1,
    log_le_sub_one_of_pos (show (0:ℝ) < 10000 by norm_num),
    mul_le_mul_of_nonneg_right hsq (sqrt_nonneg (log N)),sq_sqrt hp.le,
    mul_le_mul_of_nonneg_right hgap hp.le]

theorem fixed_gap (hn : threshold ≤ N) (he : Even N) {r : A80N05.Pair}
    (hr : r ∈ A80N05.active N) (hr2 : r.2^2 = 1)
    (ht : (r.1:ℝ) ≤ 10^30 * (0.99999 * log N)^7)
    {β : ℝ} (hβ : 1/2 ≤ β) (hu : β ≤ 1)
    (hc : r.1 < 10^20 → 1 / 10^100 ≤ 1 - β)
    (h : Test N r.1 (Power79.value β (-(r.2 N).re))) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  apply real_character hn he hr hr2 ht hβ hu _ h
  rcases le_or_gt (10^20) r.1 with hg|hg
  · exact Or.inl hg
  have hp := (A80N05.in_packet.mp (mem_filter.mp hr).1).1
  exact Or.inr (decay hn (lt_of_lt_of_le (by decide) hp) (hc hg))

#print axioms complete
#print axioms truncated_shift
#print axioms modulus
#print axioms inverted
#print axioms low
#print axioms point
#print axioms transfer
#print axioms price
#print axioms sample
#print axioms pooled
#print axioms real_character
#print axioms decay
#print axioms fixed_gap
end Article169.Correct80
