import Choice81
import A81N11

/-! From primitive twists to the low-modulus AP test at the sparse nodes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.B81N12
open Real Finset Wider51 LeanLab.PNTPort
open A80N05 (Pair atMod proj active packet low lowReal in_packet)
open Choice81 (Model Valid plain adjusted)
open A78N12 (node)
variable {N q k m : ℕ} {p r : Pair} {M : Model} {B E : ℝ}

/-- The conductor and reality test in the projected explicit formula. -/
def main (M : Model) (m : ℕ) (p : Pair) :=
  if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0

theorem price_floor (hv : Valid N M) : 0.0149 ≤ M.price := by
  rcases hv with ⟨_,rfl⟩ | ⟨r,z,_,rfl⟩
  · norm_num [plain]
  simp only [adjusted]
  split <;> norm_num

theorem conductor_mem (hn : threshold ≤ N) (hv : Valid N M) : M.b ∈ slice N := by
  rcases hv with ⟨_,rfl⟩ | ⟨r,z,hr,rfl⟩
  · have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    change 1 ∈ slice N
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have ha := (mem_filter.mp (mem_filter.mp hr.1).1).1
  obtain ⟨h1,h2,_⟩ := in_packet.mp (mem_filter.mp ha).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans (by decide) h1,h2⟩,(mem_filter.mp ha).2⟩

private theorem same (he : Even N) (hp : p ∈ packet (capN N)) (hr : r ∈ active N)
    (hr2 : r.2^2 = 1) : (p.1 = r.1 ∧ p.2^2 = 1) ↔ p = r := by
  constructor
  · rcases r with ⟨d,χ⟩
    rcases p with ⟨e,η⟩
    rintro ⟨hd,hη⟩
    change e = d at hd
    subst e
    have hi : η = χ := (A80N05.active_real he hr hr2).2 η (in_packet.mp hp).2.2 hη
    rw [hi]
  rintro rfl
  exact ⟨rfl,hr2⟩

/-- On primitive nonprincipal twists the given predicate selects exactly
the possible Page exception, even if the packet extends beyond the cutoff. -/
theorem bad_iff (hn : threshold ≤ N) (he : Even N) (hv : Valid N M)
    (hp : p ∈ packet (capN N)) :
    p ∈ A81N05.bad N ↔ p.1 = M.b ∧ p.2^2 = 1 := by
  rcases hv with ⟨hno,rfl⟩ | ⟨r,z,hr,rfl⟩
  · constructor
    · intro h
      obtain ⟨ha,w,hw,hbox⟩ := mem_filter.mp h
      exact (hno ⟨p,w,ha,hw,hbox⟩).elim
    · rintro ⟨h1,_⟩
      change p.1 = 1 at h1
      have h2 := (in_packet.mp hp).1
      omega
  have hrb : r ∈ A81N05.bad N := mem_filter.mpr ⟨hr.1,z,hr.2⟩
  obtain ⟨ha,h2⟩ := mem_filter.mp hr.1
  rw [show (adjusted N r z).b = r.1 from rfl,same he hp (mem_filter.mp ha).1 h2]
  exact ⟨fun h => card_le_one.mp (A81N05.bad_card hn) p h r hrb,fun e => e.symm ▸ hrb⟩

/-- All nonprincipal lifts together contribute just one secondary term
when the exceptional conductor divides q. -/
theorem main_sum (hn : threshold ≤ N) (he : Even N) (hv : Valid N M) (q m : ℕ) :
    ∑ p ∈ atMod (capN N) q, main M m p = Correct80.correction M.b (M.f m) q := by
  have hc : (∑ p ∈ atMod (capN N) q, main M m p) =
      ∑ p ∈ atMod (capN N) q, if p ∈ A81N05.bad N then M.f m else 0 := by
    refine sum_congr rfl fun p hp => ?_
    simp only [main,bad_iff hn he hv (mem_filter.mp hp).1]
  rw [hc]
  rcases hv with ⟨_,rfl⟩ | ⟨r,z,hr,rfl⟩
  · simp [plain,Correct80.correction]
  have hrb : r ∈ A81N05.bad N := mem_filter.mpr ⟨hr.1,z,hr.2⟩
  have hbr (p : Pair) : p ∈ A81N05.bad N ↔ p = r :=
    ⟨fun h => card_le_one.mp (A81N05.bad_card hn) p h r hrb,fun e => e.symm ▸ hrb⟩
  have hp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hr.1).1).1).1
  simp only [hbr]
  rw [sum_ite_eq' _ r (fun _ => (adjusted N r z).f m)]
  by_cases hd : r.1 ∣ q <;> simp [atMod,hp,Correct80.correction,adjusted,hd]

theorem packet_card [NeZero q] (hq : q ≤ capN N) :
    ((atMod (capN N) q).card:ℝ) = (q.totient:ℝ) - 1 := by
  have hc := A80N05.reindex hq (fun _ => (1:ℝ))
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  rw [sum_const,nsmul_eq_mul,mul_one,sum_const,nsmul_eq_mul,mul_one,
    card_erase_of_mem (mem_univ _),card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    Nat.cast_sub ht,Nat.cast_one] at hc
  exact hc.symm

theorem packet_low (hq : q ∈ slice N) (hb : (q:ℝ) ≤ 10^30 * log N^7) :
    atMod (capN N) q ⊆ low N N := by
  intro p hp
  obtain ⟨ha,hd⟩ := mem_filter.mp hp
  obtain ⟨hh,hc⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,Nat.Coprime.of_dvd_left hd hc⟩,
    (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp hh).1 hd)).trans hb⟩

#print axioms bad_iff
#print axioms main_sum
#print axioms packet_card

/-- Signed residual of the nonprincipal characters lifting to a given modulus. -/
def residual (N : ℕ) (M : Model) (m q : ℕ) : ℝ :=
  ∑ p ∈ atMod (capN N) q, (proj m N p - main M m p)

/-- The full signed average before bounding individual primitive twists. -/
theorem ap_signed (hn : threshold ≤ N) (he : Even N) (hv : Valid N M)
    (hq : q ∈ slice N) (m : ℕ) :
    Correct80.dist N M.b M.f m q ≤ BV.psiBad m q +
      |Chebyshev.psi m - m + residual N M m q| / q.totient := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  have : NeZero q := ⟨by omega⟩
  unfold Correct80.dist
  refine (abs_sub_le _ _ _).trans (add_le_add (A80N05.signed h2 m hc.symm) ?_)
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),
    add_sub_add_comm,residual,sum_sub_distrib,main_sum hn he hv]

/- The induction cost in Single80.bad also fits the fourteenth power
at the printed threshold, uniformly over the full slice. -/
private theorem small_powers {x : ℝ} (hx : 2 ≤ x) (hl : 10^38 ≤ log x) :
    4 * log x ^ 2 ≤ x / log x ^ 14 := by
  have hp : 0 < log x := by linarith
  have h := Real.log_le_rpow_div (show 0 ≤ x by linarith)
    (show (0:ℝ) < 1/17 by norm_num)
  have ht := pow_le_pow_left₀ hp.le h 17
  rw [div_pow,← rpow_mul_natCast (by linarith : 0 ≤ x)] at ht
  norm_num at ht
  rw [le_div_iff₀ (by positivity)]
  rw [div_eq_mul_inv,one_div,inv_inv] at ht
  linarith only [ht,hx,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ log x ^ 16)]

theorem induction_error (hn : threshold ≤ N) (hk : k ≠ 0) (hq : q ∈ slice N) :
    BV.psiBad (node N k) q ≤ (node N k:ℝ) / log (node N k) ^ 14 := by
  obtain ⟨hx,hl,_⟩ := Small80.at_node hn hk
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have h3 : (q:ℝ) ≤ N := (Nat.cast_le.mpr h2).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ) ^ (0.4999:ℝ))).trans
      (rpow_le_self_of_one_le hn1 (by norm_num)))
  have h4 := log_le_log (Nat.cast_pos.mpr h1) h3
  have hl0 : 0 < log (node N k) := by linarith
  have hd : 0 < log 2 := by linarith only [log_two_gt_d9]
  have h5 : log q / log 2 ≤ 4 * log (node N k) := by
    rw [div_le_iff₀ hd]
    linarith only [h4,A80N05.node_log hn hk,hl0,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le hl0.le]
  refine (BV.psiBad_le (by linarith : (1:ℝ) ≤ node N k) h1).trans ?_
  exact (mul_le_mul_of_nonneg_right h5 hl0.le).trans
    (by rw [mul_assoc,← sq]; exact small_powers hx hl)

/-- Only a bound on the signed sum for each q is needed. -/
theorem ap_average (hn : threshold ≤ N) (he : Even N) (hv : Valid N M)
    (hk : k ≠ 0) (hq : q ∈ slice N)
    (h0 : (node N k:ℝ) / log (node N k)^14 ≤ E)
    (h : |residual N M (node N k) q| ≤ ((q.totient:ℝ)-1)*E) :
    Correct80.dist N M.b M.f (node N k) q ≤ (node N k:ℝ)/log (node N k)^14 + E := by
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp hq).1).1)
  refine (ap_signed hn he hv hq _).trans (add_le_add (induction_error hn hk hq) ?_)
  rw [div_le_iff₀ ht]
  exact (abs_add_le _ _).trans ((add_le_add ((A81N11.psi_node hn hk).trans h0) h).trans_eq
    (by ring))

theorem sum_bound (hq : q ∈ slice N)
    (h : ∀ p ∈ atMod (capN N) q, |proj m N p - main M m p| ≤ E) :
    |residual N M m q| ≤ ((q.totient:ℝ)-1)*E := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have : NeZero q := ⟨by omega⟩
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,packet_card h2]

/-- The principal character fills the last slot of the totient average.
There is no conductor count or totient loss. -/
theorem ap (hn : threshold ≤ N) (he : Even N) (hv : Valid N M)
    (hk : k ≠ 0) (hq : q ∈ slice N) (hb : (q:ℝ) ≤ 10^30 * log N^7)
    (h : ∀ p ∈ low N N, |proj (node N k) N p - main M (node N k) p| ≤
      (node N k:ℝ) / log (node N k)^14) :
    Correct80.dist N M.b M.f (node N k) q ≤
      (node N k:ℝ)/log (node N k)^14 + (node N k:ℝ)/log (node N k)^14 :=
  ap_average hn he hv hk hq le_rfl (sum_bound hq fun p hp => h p (packet_low hq hb hp))

#print axioms ap_signed
#print axioms ap

/-- A weaker projection estimate suffices. Internal nodes use two fewer
powers of the logarithm because of their smaller Abel weight. -/
def allowance (N m : ℕ) := (m:ℝ) / log m ^ (if m = N-2 then 9 else 7 : ℕ)

theorem fourteen_le (hn : threshold ≤ N) (hk : k ≠ 0) :
    (node N k:ℝ)/log (node N k)^14 ≤ allowance N (node N k) := by
  have hp : 1 ≤ log (node N k) := by linarith only [(Small80.at_node hn hk).2.1]
  have ha : 0 < log (node N k) := by linarith
  unfold allowance
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hp (by split <;> decide))

private theorem within (hn : threshold ≤ N) (hk : k ≠ 0) :
    A81N12.limit N (node N k) ≤ 10^30 * log N ^ 7 := by
  have hm : node N k ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  obtain ⟨hx,ht,_⟩ := Small80.at_node hn hk
  have hl := log_le_log (by linarith : 0 < (node N k:ℝ)) (Nat.cast_le.mpr hm)
  have h0 : 1 ≤ log (node N k) := by linarith
  have h1 : 0 ≤ log (node N k) := by linarith
  have h2 := pow_le_pow_left₀ h1 hl 7
  unfold A81N12.limit
  split <;> exact mul_le_mul (by norm_num)
    ((pow_le_pow_right₀ h0 (by decide)).trans h2) (by positivity) (by positivity)

private theorem end_fee (hn : threshold ≤ N) (hk : k ≠ 0) (hv : Valid N M) :
    (node N k:ℝ)/log (node N k)^9 + (node N k:ℝ)/log (node N k)^9 ≤
      M.price * node N k / (10^6 * log (node N k)^8) := by
  obtain ⟨hx,ht,_⟩ := Small80.at_node hn hk
  have h0 : 0 < (node N k:ℝ) := by linarith
  have h1 : 0 < log (node N k) := by linarith
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_right (price_floor hv) h1.le]

private theorem inner_fee (hn : threshold ≤ N) (hk : k ≠ 0) :
    (node N k:ℝ)/log (node N k)^7 + (node N k:ℝ)/log (node N k)^7 ≤
      0.00025 * node N k / (10^8 * log (node N k)^6) := by
  obtain ⟨hx,ht,_⟩ := Small80.at_node hn hk
  have h0 : 0 < (node N k:ℝ) := by linarith
  have h1 : 0 < log (node N k) := by linarith
  field_simp
  linarith only [ht]

/-- A test of the signed averages, restricted to the two actual windows. -/
theorem test_of_average (hn : threshold ≤ N) (he : Even N) (hv : Valid N M)
    (h : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 →
      ∀ q ∈ A81N12.lower N (A81N12.limit N (node N k)),
        |residual N M (node N k) q| ≤ ((q.totient:ℝ)-1)*allowance N (node N k)) :
    A81N12.Test N M.b M.f M.price := by
  intro k hk hk0
  dsimp only
  have h1 := fourteen_le hn hk0
  have h2 (q : ℕ) (hq : q ∈ A81N12.lower N (A81N12.limit N (node N k))) :
      Correct80.dist N M.b M.f (node N k) q ≤
        allowance N (node N k) + allowance N (node N k) :=
    (ap_average hn he hv hk0 (mem_filter.mp hq).1 h1 (h k hk hk0 q hq)).trans
      (add_le_add h1 le_rfl)
  have hy : 0 < log (node N k) := by linarith only [(Small80.at_node hn hk0).2.1]
  have ht : 0 < M.price := by linarith only [price_floor hv]
  split
  · rename_i hend
    simp only [allowance,A81N12.limit,hend,ite_true] at h2
    apply A81N12.of_pointwise (by positivity) (by positivity)
    intro q hq
    have h3 := end_fee hn hk0 hv
    rw [← hend] at h2
    exact (h2 q hq).trans h3
  · rename_i hinner
    simp only [allowance,A81N12.limit,hinner,ite_false] at h2
    exact A81N12.of_pointwise (by positivity) (by positivity)
      (fun q hq => (h2 q hq).trans (inner_fee hn hk0))

#print axioms induction_error
#print axioms test_of_average

/-- Test only the conductors that can actually divide a tested modulus.
The bounds are X/y^9 at the endpoint and X/y^7 in the interior. -/
theorem test_window (hn : threshold ≤ N) (he : Even N) (hv : Valid N M)
    (h : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 → ∀ p ∈ low N N,
      (p.1:ℝ) ≤ A81N12.limit N (node N k) →
      |proj (node N k) N p - main M (node N k) p| ≤ allowance N (node N k)) :
    A81N12.Test N M.b M.f M.price := by
  refine test_of_average hn he hv fun k hk hk0 q hq => ?_
  obtain ⟨ha,hb⟩ := mem_filter.mp hq
  refine sum_bound ha fun p hp => h k hk hk0 p
    (packet_low ha (hb.trans (within hn hk0)) hp) ?_
  have hq0 := (mem_Icc.mp (mem_filter.mp ha).1).1
  exact (Nat.cast_le.mpr (Nat.le_of_dvd hq0 (mem_filter.mp hp).2)).trans hb

/-- The original conductor predicate is sufficient, without selecting a
dependent pair as an additional hypothesis. -/
theorem test (hn : threshold ≤ N) (he : Even N) (hv : Valid N M)
    (h : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 → ∀ p ∈ low N N,
      |proj (node N k) N p - (if p.1 = M.b ∧ p.2^2 = 1 then M.f (node N k) else 0)| ≤
        (node N k:ℝ) / log (node N k)^14) :
    A81N12.Test N M.b M.f M.price :=
  test_window hn he hv fun k hk hk0 p hp _ => (h k hk hk0 p hp).trans (fourteen_le hn hk0)

theorem pooled (hn : threshold ≤ N) (he : Even N) (hv : Valid N M)
    (h : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 → ∀ p ∈ low N N,
      |proj (node N k) N p - (if p.1 = M.b ∧ p.2^2 = 1 then M.f (node N k) else 0)| ≤
        (node N k:ℝ) / log (node N k)^14) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 :=
  Choice81.pooled hn he hv (test hn he hv h)

#print axioms test_window
#print axioms test
#print axioms pooled

/- Local contour versus the one model used on the entire grid. -/
open Page81 (Candidate)
open A81N05 (Root cutoff)
variable {z : ℂ}

def w (X : ℝ) := 1 / (2 * 10^7 * (100 * log (log X)))

def Near (X : ℝ) (p : Pair) (z : ℂ) :=
  Root p z ∧ |z.im| ≤ (log X)^40 ∧ 1 - w X < z.re

/-- Enough room for shifts as far as twice the proposed width. -/
theorem width_le (hn : threshold ≤ N) (hk : k ≠ 0) :
    2 * w (node N k) ≤ Region81.width N (log (node N k)^40) := by
  let y := log (node N k)
  have hy : 10^38 ≤ y := (Small80.at_node hn hk).2.1
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hl : 20 ≤ log y := by
    have h := log_le_log (show (0:ℝ) < 10^38 by positivity) hy
    rw [log_pow] at h
    push_cast at h
    linarith only [h,log_two_gt_d9,log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≤ 10)]
  have hn0 : 0 < log N := by linarith only [Grid80.tall hn]
  have hn1 : log N ≤ 2*y := by
    have ht : 0.99999 * log N ≤ y := A80N05.node_log hn hk
    linarith only [hn0,ht]
  have hQ : 0 < cutoff N := zero_lt_one.trans_le (A81N05.cutoff_ge hn)
  have hq : log (cutoff N) ≤ 30 * log y := by
    have h := log_le_log hn0 hn1
    rw [log_mul (by norm_num) hy0.ne'] at h
    rw [cutoff,log_mul (by norm_num) (by positivity),log_pow,log_pow]
    push_cast
    linarith only [h,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht : log (y^40+3) ≤ 3 + 40 * log y := by
    have h := log_le_log (by positivity : 0 < y^40+3)
      (show y^40+3 ≤ 4*y^40 by linarith only [one_le_pow₀ (n:=40) hy1])
    rw [log_mul (by norm_num) (by positivity),log_pow] at h
    push_cast at h
    linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hh : Region81.height N (y^40) ≤ 100 * log y := by
    apply max_le
    · rw [log_mul (by norm_num) (by positivity),log_pow]
      push_cast
      linarith only [hl,hq,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18)]
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hQ.ne']
    linarith only [hl,hq,ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have hpos : 0 < Region81.height N (y^40) :=
    (Region81.positive hn).trans_le (le_max_left _ _)
  have hlog : 0 < log y := by linarith
  change 2 * (1 / (2 * 10^7 * (100 * log y))) ≤ 1 / (5200000 * Region81.height N (y^40))
  field_simp
  linarith only [hh,hlog]

theorem candidate_of_near (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N)
    (h : Near (node N k) p z) : Candidate N p z := by
  apply Region81.strip hn hp h.1 h.2.1
  have hl : 0 < log (log (node N k)) :=
    log_pos (by linarith only [(Small80.at_node hn hk).2.1])
  have hw : 0 < w (node N k) := by unfold w; positivity
  linarith only [hw,width_le hn hk,h.2.2]

/-- A true Page exception lying to the left of the local contour contributes
less than X/log(X)^14, even after division by its real zero. -/
theorem far {X β : ℝ} (hx : 2 ≤ X) (hy : 10^38 ≤ log X)
    (hb : 1/2 ≤ β) (h : β ≤ 1 - w X) :
    X^β / β ≤ X / log X^14 := by
  let y := log X
  have hy' : 10^38 ≤ y := hy
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < X := by linarith
  have hb0 : 0 < β := by linarith
  have hl : 0 < log y := log_pos (by linarith)
  have hs : (10:ℝ)^19 ≤ √y := Real.le_sqrt_of_sq_le (by linarith only [hy'])
  have h1 := log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hy0))
  rw [log_sqrt (Real.sqrt_nonneg _),log_sqrt hy0.le] at h1
  have h2 := pow_le_pow_left₀ hl.le (show log y ≤ 4*√(√y) by linarith only [h1]) 2
  rw [mul_pow,sq_sqrt (Real.sqrt_nonneg _)] at h2
  have h3 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg y)
  rw [Real.mul_self_sqrt hy0.le] at h3
  have h4 : 15 * log y ≤ w X * y := by
    change 15 * log y ≤ 1 / (2 * 10^7 * (100 * log y)) * y
    field_simp
    linarith only [h2,h3,Real.sqrt_nonneg y]
  have h5 : X^β ≤ X/y^15 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hx0,
      log_div hx0.ne' (by positivity),log_pow]
    push_cast
    change β*y ≤ y - 15*log y
    linarith only [h4,mul_le_mul_of_nonneg_right h hy0.le]
  refine (div_le_div_of_nonneg_right h5 hb0.le).trans ?_
  change X / y^15 / β ≤ X / y^14
  field_simp
  linarith only [hy',mul_le_mul_of_nonneg_right hb hy0.le]

#print axioms width_le
#print axioms candidate_of_near
#print axioms far

/-- Direct input from the contour. Use the residue only when the zero lies
strictly to the right of the local line, with the sign of -L'/L. -/
def LocalBound (X : ℝ) (p : Pair) : Prop :=
  ((¬ ∃ z, Near X p z) → ‖BV.psiChi X p.2‖ ≤ X/log X^10) ∧
    ∀ z, Near X p z → ‖BV.psiChi X p.2 + (X:ℂ)^z/z‖ ≤ X/log X^10

theorem main_of_candidate (hn : threshold ≤ N) (hv : Valid N M) (hc : Candidate N p z)
    (m : ℕ) :
    main M m p = -(p.2 N).re * ((m:ℝ)^z.re/z.re) := by
  rcases hv with ⟨hno,_⟩ | ⟨r,v,hr,rfl⟩
  · exact (hno ⟨p,z,hc⟩).elim
  obtain ⟨rfl,rfl⟩ := Page81.unique hn hc hr
  have hs := (mem_filter.mp hc.1).2
  simp [main,adjusted,hs,Power79.value]

theorem project_residue (hn : threshold ≤ N) (hv : Valid N M) (hc : Candidate N p z)
    (m : ℕ) : |proj m N p - main M m p| ≤
      ‖BV.psiChi m p.2 + ((m:ℝ):ℂ)^z/z‖ := by
  have hi := (A81N05.real_box hn hc.1 hc.2.1 hc.2.2).1
  have he : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hi]
  have hz : ((m:ℝ):ℂ)^z/z = (((m:ℝ)^z.re/z.re:ℝ):ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_cpow (Nat.cast_nonneg m),he]
  let a := (starRingEnd ℂ) (p.2 N)
  let b := BV.psiChi m p.2 + ((m:ℝ):ℂ)^z/z
  have h : proj m N p - main M m p = (a*b).re := by
    rw [main_of_candidate hn hv hc]
    unfold a b proj
    rw [hz,mul_add,Complex.add_re]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re]
    ring
  rw [h]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    unfold a
    rw [Complex.norm_conj]
    exact p.2.norm_le_one _)

/-- In particular, a zero exactly on the boundary is safely covered by
the far-zero estimate if the unshifted norm estimate is available. -/
theorem project_local (hn : threshold ≤ N) (he : Even N) (hv : Valid N M)
    (hk : k ≠ 0) (hp : p ∈ low N N) (h : LocalBound (node N k) p) :
    |proj (node N k) N p - main M (node N k) p| ≤
      (node N k:ℝ)/log (node N k)^10 + (node N k:ℝ)/log (node N k)^14 := by
  by_cases hnear : ∃ z, Near (node N k) p z
  · obtain ⟨z,hz⟩ := hnear
    exact ((project_residue hn hv (candidate_of_near hn hk hp hz) _).trans
      (h.2 z hz)).trans (le_add_of_nonneg_right (by positivity))
  refine (abs_sub _ _).trans (add_le_add
    ((A80N05.abs_proj _ _ _).trans (h.1 hnear)) ?_)
  by_cases hb : p ∈ A81N05.bad N
  · obtain ⟨hr,z,hz,hbox⟩ := mem_filter.mp hb
    have hc : Candidate N p z := ⟨hr,hz,hbox⟩
    obtain ⟨hi,hz0,_⟩ := A81N05.real_box hn hr hz hbox
    have hz1 : z.re ≤ 1 - w (node N k) := le_of_not_gt fun hgt =>
      hnear ⟨z,hz,by rw [hi,abs_zero]; positivity,hgt⟩
    have hz2 : 0 < z.re := by linarith
    obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
    rw [main_of_candidate hn hv hc,abs_mul,abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ (node N k:ℝ)^z.re/z.re)]
    exact (mul_le_of_le_one_left (by positivity)
      ((Complex.abs_re_le_norm _).trans (p.2.norm_le_one _))).trans (far hx hy hz0.le hz1)
  have ha := (mem_filter.mp (mem_filter.mp hp).1).1
  rw [main,ite_eq_right (mt (bad_iff hn he hv ha).mpr hb),abs_zero]
  positivity

theorem local_allowance (hn : threshold ≤ N) (hk : k ≠ 0) :
    (node N k:ℝ)/log (node N k)^10 + (node N k:ℝ)/log (node N k)^14 ≤
      allowance N (node N k) := by
  obtain ⟨hx,hy,_⟩ := Small80.at_node hn hk
  have h1 : 1 ≤ log (node N k) := by linarith
  have hp : 0 < log (node N k) := by linarith
  have h0 : 0 < (node N k:ℝ) := by linarith
  have h : (node N k:ℝ)/log (node N k)^14 ≤ (node N k:ℝ)/log (node N k)^10 :=
    div_le_div_of_nonneg_left h0.le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  refine (add_le_add le_rfl h).trans (le_trans (b:=(node N k:ℝ)/log (node N k)^9) ?_ ?_)
  · field_simp
    linarith only [hy]
  unfold allowance
  exact div_le_div_of_nonneg_left h0.le (by positivity)
    (pow_le_pow_right₀ h1 (by split <;> decide))

/-- No input about the global model is required in the local formulation. -/
theorem pooled_of_local (hn : threshold ≤ N) (he : Even N)
    (h : ∀ k ∈ A80N12.sparse N 12, k ≠ 0 → ∀ p ∈ low N N,
      (p.1:ℝ) ≤ A81N12.limit N (node N k) → LocalBound (node N k) p) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  obtain ⟨M,hv,_⟩ := Choice81.canonical hn
  apply Choice81.pooled hn he hv
  refine test_window hn he hv fun k hk hk0 p hp hb => ?_
  exact (project_local hn he hv hk0 hp (h k hk hk0 p hp hb)).trans (local_allowance hn hk0)

#print axioms project_residue
#print axioms project_local
#print axioms pooled_of_local
end Article169.B81N12
