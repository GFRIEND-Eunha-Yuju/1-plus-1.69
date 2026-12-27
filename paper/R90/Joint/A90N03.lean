import Fine89
import Tight89
import B89N09
import A86N10

/-! R90 task 03. On the product region of B89N05 use a lower linear sieve
on the FULL set of its test primes, after tagging a larger prime divisor.
Wide adapts B89N05.distribution at a larger modulus exponent. The tagged
calculation adapts B89N09 to this region and uses 99 separate depths.
We bound the error separately in every segment. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 500000
open scoped Classical
namespace Article169.A90N03

namespace Wide
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair active low packet atMod in_packet)
open Product85 (U w mask region twist onAP proj smooth survivors)
open Product86 (exceptionSet)
variable {N q d : ℕ}

def Q (N : ℕ) := ⌊(N:ℝ)^(0.499999999999:ℝ)⌋₊
def moduli (N : ℕ) := ((Icc 1 (Q N)).filter (fun q => q.Coprime N)).filter (smooth N)
def conductors (N : ℕ) := (packet (Q N)).filter fun p => p.1.Coprime N

theorem limits (hn : threshold ≤ N) :
    U N ≤ (capN N:ℝ) ∧ capN N ≤ Q N ∧ Q N ≤ capN (N^2) ∧ (Q N:ℝ) ≤ √N / U N := by
  have hL := Sector.at_tower hn
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hn0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hu := Product85.sizeU hn
  have hu0 := zero_lt_one.trans_le hu
  have h : log (U N) ≤ 0.0000000000009 * log N := by
    have hx := log_le_sub_one_of_pos (show 0 < log N / 10^14 by positivity)
    rw [log_div hl.ne' (by positivity),log_pow] at hx
    unfold U
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat] at hx ⊢
    linarith only [hx,hL,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have hq : 2 * U N ≤ (N:ℝ)^(0.4999:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) hu0.ne',log_rpow hn0]
    linarith only [h,hL,log_two_lt_d9]
  refine ⟨?_,Nat.floor_mono (rpow_le_rpow_of_exponent_le hN.le (by norm_num)),?_,?_⟩
  · unfold capN
    linarith only [hq,hu,Nat.lt_floor_add_one ((N:ℝ)^(0.4999:ℝ))]
  · apply Nat.floor_mono
    rw [Nat.cast_pow,← rpow_natCast_mul hn0.le]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  refine (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.499999999999:ℝ))).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow hn0,
    log_div (by positivity) hu0.ne',log_sqrt hn0.le]
  linarith only [h,hl]

/-- The old estimate at N^2 is applied only to a positive totient sum. -/
theorem divisor_cost (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) :
    ∑ q ∈ (moduli N).filter (fun q => d ∣ q), (q.totient:ℝ)⁻¹ ≤
      log N * (d.totient:ℝ)⁻¹ := by
  have hsub : (moduli N).filter (fun q => d ∣ q) ⊆ A76N12.multiples (N^2) d := by
    intro q hq
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    obtain ⟨hq,hc⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨h1,h2⟩ := mem_Icc.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨h1,h2.trans (limits hn).2.2.1⟩,hc.pow_right 2⟩,hdq⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((A78N12.multiple_phi (hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) N))
      (he.pow_of_ne_zero (by decide)) hd).trans ?_)
  rw [Nat.cast_pow,log_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  norm_num
  linarith only [log_natCast_nonneg N]

theorem weights (hn : threshold ≤ N) (he : Even N) (F : Pair → ℝ) (hF : ∀ p, 0 ≤ F p) :
    (∑ q ∈ moduli N, (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, F p) ≤
      log N * ∑ p ∈ conductors N, F p / p.1.totient := by
  have hid (q : ℕ) (hq : q ∈ moduli N) : atMod (Q N) q =
      (packet (Q N)).filter fun p => p.1.Coprime N ∧ p.1 ∣ q := by
    ext p
    simp only [atMod,mem_filter]
    exact ⟨fun h => ⟨h.1,Nat.Coprime.of_dvd_left h.2 (mem_filter.mp (mem_filter.mp hq).1).2,h.2⟩,
      fun h => ⟨h.1,h.2.2⟩⟩
  refine le_trans (le_of_eq (sum_congr rfl fun q hq =>
    congrArg (fun t : Finset Pair => (q.totient:ℝ)⁻¹ * ∑ p ∈ t, F p) (hid q hq))) ?_
  rw [BV.sum_swap_filter (moduli N) (packet (Q N)) (fun p => p.1.Coprime N)
    (fun p q => p.1 ∣ q) (fun q => (q.totient:ℝ)⁻¹) F,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hd : 0 < p.1 := lt_of_lt_of_le (by decide) (in_packet.mp (mem_filter.mp hp).1).1
  exact (mul_le_mul_of_nonneg_left (divisor_cost hn he hd) (hF p)).trans_eq
    (by rw [div_eq_mul_inv]; ring)

theorem low_eq (hn : threshold ≤ N) :
    (conductors N).filter (fun p => (p.1:ℝ) ≤ U N) = low N N := by
  ext p
  unfold conductors low active
  rw [mem_filter,mem_filter,in_packet,mem_filter,mem_filter,in_packet]
  obtain ⟨hl,hu,_⟩ := limits hn
  exact ⟨fun ⟨⟨⟨h,_,i⟩,c⟩,b⟩ => ⟨⟨⟨h,Nat.cast_le.mp (b.trans hl),i⟩,c⟩,b⟩,
    fun ⟨⟨⟨h,h',i⟩,c⟩,b⟩ => ⟨⟨⟨h,h'.trans hu,i⟩,c⟩,b⟩⟩

theorem high (hn : threshold ≤ N) :
    ∑ p ∈ conductors N, (if U N < p.1 then ‖twist N p.2‖ else 0) / (p.1.totient:ℝ) ≤
      50000 * log N ^ 2 * ((N:ℝ)/U N) := by
  have hm : ∀ r, ‖mask N r‖ ≤ 1 := by intro r; unfold mask; split <;> simp
  have hN : (2:ℝ) ≤ N := by exact_mod_cast above hn
  have hw : log N * U N ≤ √(w N) :=
    (le_sqrt (mul_nonneg (log_natCast_nonneg N) (zero_le_one.trans (Product85.sizeU hn)))
      (by positivity)).mpr (Nat.le_ceil _)
  refine le_trans ?_ (Product85.large _ _ hm hm hN (by linarith only [Sector.at_tower hn])
    (Product85.sizeU hn) hw (limits hn).2.2.2)
  have hs : conductors N ⊆ primSigma (Q N) := (filter_subset _ _).trans (filter_subset _ _)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split <;> positivity)).trans_eq ?_
  rw [Product85.tail,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [Product85.exact_twist hn]
  split <;> simp




open A86N20 (ordinary row corrected)
open private Article169.A86N20.log_large from A86N20

theorem ordinary_cost (hn : threshold ≤ N) (he : Even N) :
    ∑ p ∈ conductors N, ordinary N (exceptionSet N) p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have sub : low N N ⊆ conductors N := by rw [← low_eq hn]; exact filter_subset _ _
  rw [← sum_subset sub (f:=fun p : Pair => ordinary N (exceptionSet N) p / p.1.totient)
    (fun p hp hnot => by
      rw [← low_eq hn] at hnot
      have hhi : U N < p.1 := lt_of_not_ge fun hc => hnot (mem_filter.mpr ⟨hp,hc⟩)
      simp [ordinary,hhi])]
  refine le_trans ?_ (A86N20.primitive (T:=exceptionSet N) he
    (fun _ hp h => Product86.character hn hp h))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
    div_nonneg (A86N20.ordinary_nn _ _ _) (by positivity))

theorem projection (hq : q ∈ moduli N) :
    ((onAP N q).card:ℝ) * q.totient =
    (region N).card + ∑ p ∈ atMod (Q N) q, proj N p := by
  obtain ⟨hq,hs⟩ := mem_filter.mp hq
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have h := congrArg Complex.re (Product85.orth ha.symm)
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), add_comm,
    Product85.principal ha.symm hs, Complex.add_re,Complex.re_sum] at h
  rw [← A80N05.reindex hq2 (proj N)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  refine h.trans ?_
  exact congrArg (_ + ·) (sum_congr rfl fun χ _ =>
    congrArg Complex.re (Product85.lift ha.symm hs χ))

def fee (N : ℕ) (p : Pair) : ℝ :=
  (if U N < p.1 then ‖twist N p.2‖ else 0) + ordinary N (exceptionSet N) p

theorem discrepancy (hn : threshold ≤ N) (hq : q ∈ moduli N) :
    |((onAP N q).card:ℝ) - corrected N (exceptionSet N) q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, fee N p := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
  have hs : ((low N N ∩ exceptionSet N).filter fun p => p.1 ∣ q) =
      (atMod (Q N) q).filter fun p => ¬ U N < p.1 ∧ p ∈ exceptionSet N := by
    rw [← low_eq hn]
    ext p
    simp only [mem_filter,mem_inter,atMod,conductors,not_lt]
    exact ⟨fun ⟨⟨⟨⟨hp,_⟩,hs⟩,ht⟩,hd⟩ => ⟨⟨hp,hd⟩,hs,ht⟩,
      fun ⟨⟨hp,hd⟩,hs,ht⟩ => ⟨⟨⟨⟨hp,Nat.Coprime.of_dvd_left hd
        (mem_filter.mp (mem_filter.mp hq).1).2⟩,hs⟩,ht⟩,hd⟩⟩
  rw [corrected,row,← sum_filter,hs,sum_filter,
    ← mul_div_cancel_right₀ ((onAP N q).card:ℝ) hp.ne', ← sub_div, abs_div,
    abs_of_pos hp, inv_mul_eq_div, projection hq,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have he : |proj N p| ≤ ‖twist N p.2‖ := by
    unfold proj Product85.raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  by_cases h : U N < p.1
  · simpa [fee,ordinary,h] using he
  by_cases ht : p ∈ exceptionSet N
  · simp [fee,ordinary,h,ht]
  simpa [fee,ordinary,h,ht] using he

theorem distribution (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ moduli N, |((onAP N q).card:ℝ) - corrected N (exceptionSet N) q| ≤ H N / 10^241 := by
  have hf : ∀ p, 0 ≤ fee N p := by
    intro p
    exact add_nonneg (by split <;> positivity) (A86N20.ordinary_nn _ _ _)
  have hL := Article169.A86N20.log_large hn
  have hl : 0 < log N := by linarith only [hL]
  refine (sum_le_sum (fun q hq => discrepancy hn hq)).trans
    ((weights hn he _ hf).trans (le_trans ?_ (A86N20.error_H hn)))
  simp only [fee,add_div,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (high hn) (ordinary_cost hn he)) hl.le).trans ?_
  unfold U
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

end Wide
open Finset Real Sift Charge55 Wider51
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open Product86 (exceptionSet)

open Product85 (region onAP proj survivors)
open A86N20 (corrected)
open C86N05 (rem)
open private Article169.A86N10.pre from A86N10
open V04 (size)
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N d q n m : ℕ}


def edge (i : ℕ) : ℝ := 0.166666 + 0.00000002 * i
def u (i : ℕ) : ℝ := 0.00000011999 * (99 - (i:ℝ))
def tags (N : ℕ) := small N 0.16666798 \ small N 0.166666
def band (N i : ℕ) := small N (edge (i+1)) \ small N (edge i)
def depth (N i : ℕ) := (N:ℝ) ^ (0.166666 * (2 + u i))
variable {i : ℕ}

theorem bounds (hi : i < 99) :
    0.166666 ≤ edge i ∧ edge i < edge (i+1) ∧ edge (i+1) ≤ 0.16666798 ∧
    0.00000011999 ≤ u i ∧ u i ≤ 0.000012 ∧
    edge (i+1) + (0.00000000000000000001 + 0.166666 * (2 + u i)) ≤ 0.499999999999 := by
  have h : (i:ℝ) ≤ 98 := by exact_mod_cast (show i ≤ 98 by omega)
  unfold edge u
  push_cast
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) i]
def base (N : ℕ) := small N 0.166666
def delta (N : ℕ) := (29/10^15) * Q11.density (base N)
def hits (N n : ℕ) := ∑ d ∈ tags N, if d ∣ n then siftInd (base N) n else 0

def pieces (N i n : ℕ) := ∑ d ∈ band N i, if d ∣ n then siftInd (base N) n else 0

theorem band_size (hd : d ∈ band N i) : edge i ≤ size N d ∧ size N d < edge (i+1) := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hd
  obtain ⟨hp,hu,hc⟩ := mem_filter.mp ha
  exact ⟨le_of_not_gt fun hl => hb (mem_filter.mpr ⟨hp,hl,hc⟩),hu⟩
def wt (N i : ℕ) := Kernel53.coeff false N 0.166666 (depth N i)
def supp (N i : ℕ) := (modulus (base N)).divisors.filter fun q => wt N i q ≠ 0
def rho (N i : ℕ) := wDensity (base N) Decomp.gShift (wt N i)
def mass (N i : ℕ) := ∑ d ∈ band N i, (d.totient:ℝ)⁻¹
theorem tag (h : d ∈ band N i) :
    d.Prime ∧ 0.166666 ≤ size N d ∧ size N d < (edge (i+1)) ∧ ¬ d ∣ N := by
  obtain ⟨hd,hx⟩ := mem_sdiff.mp h
  obtain ⟨hp,hu,hc⟩ := mem_filter.mp hd
  exact ⟨(mem_filter.mp hp).2, (show 0.166666 ≤ edge i by unfold edge; exact le_add_of_nonneg_right (by positivity)).trans (band_size h).1,hu,hc⟩

theorem sub (hq : q ∈ supp N i) : q.primeFactors ⊆ base N := by
  obtain ⟨hd,h⟩ := Nat.mem_divisors.mp (mem_filter.mp hq).1
  have ht := Nat.primeFactors_mono hd h
  rwa [show (modulus (base N)).primeFactors = base N from Nat.primeFactors_prod
    (is_prime N 0.166666)] at ht

theorem disj (hd : d ∈ band N i) (hq : q ∈ supp N i) : d.Coprime q := by
  obtain ⟨pd,hl,_⟩ := tag hd
  refine pd.coprime_iff_not_dvd.mpr fun h => ?_
  have hu : size N d < 0.166666 := (mem_filter.mp (sub hq (Nat.mem_primeFactors.mpr
    ⟨pd,h,(Nat.pos_of_mem_divisors (mem_filter.mp hq).1).ne'⟩))).2.1
  linarith

theorem inj (N : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => x.1*x.2) (↑(band N i ×ˢ supp N i)) := by
  rintro ⟨d,q⟩ h ⟨e,u⟩ h' he
  obtain ⟨hd,hq⟩ := mem_product.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp h'
  change d*q=e*u at he
  have hh : d ∣ e := (disj hd hv).dvd_of_dvd_mul_right (he ▸ dvd_mul_right d q : d ∣ e*u)
  have eq := (Nat.prime_dvd_prime_iff_eq (tag hd).1 (tag hu).1).mp hh
  change d = e at eq
  subst e
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (tag hd).1.pos he)

theorem lev (hi : i < 99) (hn : threshold ≤ N) : Kernel53.level N 0.166666 (depth N i) = depth N i :=
  max_eq_right (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans (by decide : 1 ≤ 2) (above hn)) : (1:ℝ) ≤ N)
    (by linarith only [(bounds hi).2.2.2.1] : (0.166666:ℝ) ≤ 0.166666 * (2 + u i)))

theorem fit (hi : i < 99) (hn : threshold ≤ N) (hd : d ∈ band N i) (hq : q ∈ supp N i) :
    d*q ∈ Wide.moduli N := by
  have hp := A88N09.npos hn
  have hl := A88N09.ln hn
  obtain ⟨pd,_,hu,hc⟩ := tag hd
  have hw := (mem_filter.mp hq).2
  obtain ⟨_,_,h1,h2⟩ := T05.coeff_support hw
  have hd' : (d:ℝ) < (N:ℝ)^((edge (i+1)):ℝ) := S10.small_lt_z hn (mem_sdiff.mp hd).1
  have hq' := T05.coeff_level hn (by norm_num : (0:ℝ)<0.166666) hw
  change (q:ℝ) < T17.pre N 0.166666 * Kernel53.level N 0.166666 (depth N i) at hq'
  rw [lev hi hn,depth] at hq'
  have hlim : ((d*q:ℕ):ℝ) < (N:ℝ)^(0.499999999999:ℝ) := by
    rw [Nat.cast_mul]
    refine (mul_lt_mul_of_pos_right hd' (Nat.cast_pos.mpr h1)).trans_le ?_
    refine (mul_le_mul_of_nonneg_left
      (hq'.le.trans (mul_le_mul_of_nonneg_right (Article169.A86N10.pre hn 0.166666) (by positivity)))
      (by positivity)).trans ?_
    rw [← rpow_add hp,← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans (by decide : 1 ≤ 2) (above hn))) (bounds hi).2.2.2.2.2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pd.pos h1,Nat.le_floor hlim.le⟩,
    Nat.coprime_mul_iff_left.mpr ⟨pd.coprime_iff_not_dvd.mpr hc,h2⟩⟩,?_⟩
  apply Product85.smooth_of_factors
  intro p pp hpq
  rcases pp.dvd_mul.mp hpq with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq pp pd).mp h]
    linarith only [(div_lt_iff₀ hl).mp (hu.trans_le (bounds hi).2.2.1),hl]
  have h' : size N p < 0.166666 := (mem_filter.mp (sub hq
    (Nat.mem_primeFactors.mpr ⟨pp,h,h1.ne'⟩))).2.1
  linarith only [(div_lt_iff₀ hl).mp h',hl]


def test (N m q : ℕ) : ℝ := if q ∣ N-m then 1 else 0
def full (N q : ℕ) : ℝ := (onAP N q).card

theorem exact_ap (N q : ℕ) :
    full N q = ∑ x ∈ region N, test N (x.1*x.2) q := by
  unfold full onAP test
  rw [sum_boole]
  apply congrArg (fun t : Finset (ℕ × ℕ) => (t.card:ℝ))
  apply filter_congr
  intro x hx
  rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

open Decomp (gShift)

theorem lower (hi : i < 99) (hn : threshold ≤ N) (n : ℕ) :
    wSum (base N) (wt N i) n ≤ siftInd (base N) n := by
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ)<0.166666)
  have hle : Core53.z N 0.166666 ≤ Kernel53.level N 0.166666 (depth N i) := le_max_left _ _
  have hsq : Core53.z N 0.166666 ^ 2 ≤ Kernel53.level N 0.166666 (depth N i) := by
    rw [lev hi hn,depth,Core53.z,sq,← rpow_add (A88N09.npos hn)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans
      (by decide : 1 ≤ 2) (above hn))) (by linarith only [(bounds hi).2.2.2.1])
  simp only [wt,Kernel53.coeff,Bool.false_eq_true,ite_false,lamPreLowerGen,ite_eq_left hsq]
  exact (lowerWeights_riLam_split (primeSplit_filter (is_prime N 0.166666) Mertens52.start)
    (filter_union_split Mertens52.start) (hz.trans_le hle)
    (fun p h => (S10.small_lt_z hn (mem_filter.mp h).1).trans_le hle)).lower n

theorem prune (N : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ supp N i, wt N i q * f q =
      ∑ q ∈ (modulus (base N)).divisors, wt N i q * f q := by
  exact sum_subset (filter_subset _ _) fun q h h' => by
    have hz : wt N i q = 0 := by_contra fun ht => h' (mem_filter.mpr ⟨h,ht⟩)
    rw [hz,zero_mul]

theorem main_eq (N : ℕ) : ∑ q ∈ supp N i, wt N i q * (q.totient:ℝ)⁻¹ = rho N i := by
  unfold rho wDensity
  change _ = ∑ q ∈ (modulus (base N)).divisors, wt N i q * gMul gShift q
  rw [← prune (i:=i) N (gMul gShift)]
  refine sum_congr rfl fun q hq => ?_
  rw [S09.gMul_gShift (T05.coeff_support (mem_filter.mp hq).2).2.1,one_div]

theorem row_bound (hn : threshold ≤ N) (he : Even N) (hd : d ∈ band N i) :
    |∑ q ∈ supp N i, wt N i q * (q.totient:ℝ)⁻¹ * A86N20.row N (exceptionSet N) (d*q)| ≤
      delta N * (region N).card := by
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · have h0 : 0 ≤ delta N * (region N).card := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 29/10^15) (positive_density he 0.166666).le) (Nat.cast_nonneg _)
    simpa [A86N20.row,h] using h0
  obtain ⟨hp,z,hz⟩ := mem_filter.mp h
  have hs := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hz.1).1).1
    (mem_filter.mp hz.1).2).1
  have hb := (A85N12.small_conductor hn hz).trans (U09.small_mono N (by norm_num : (0.079899:ℝ) ≤ 0.166666))
  have hrec : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hs
  have hb' : 10^100 ≤ modulus p.1.primeFactors := hrec.symm ▸ Page81.large hn hz
  have hc : d.Coprime p.1 := by
    obtain ⟨pd,ld,_⟩ := tag hd
    refine pd.coprime_iff_not_dvd.mpr fun hdp => ?_
    have hh : size N d < 0.166666 := (mem_filter.mp (hb
      (Nat.mem_primeFactors.mpr ⟨pd,hdp,hs.ne_zero⟩))).2.1
    linarith
  have hx : ∑ q ∈ supp N i, wt N i q * (q.totient:ℝ)⁻¹ * A86N20.row N (exceptionSet N) (d*q) =
      Moment79.response (base N) p.1.primeFactors gShift (wt N i) * proj N p := by
    unfold Moment79.response
    rw [← prune (i:=i) N (fun q => if p.1.primeFactors ⊆ q.primeFactors then gMul gShift q else 0),
      sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have hsq := (T05.coeff_support (mem_filter.mp hq).2).2.1
    have hi : p.1 ∣ d*q ↔ p.1.primeFactors ⊆ q.primeFactors := by
      refine ⟨fun hdq => Nat.primeFactors_mono (hc.symm.dvd_of_dvd_mul_left hdq) hsq.ne_zero,fun ht => ?_⟩
      have hv := prod_dvd_prod_of_subset _ _ (fun a : ℕ => a) ht
      rw [Nat.prod_primeFactors_of_squarefree hs,Nat.prod_primeFactors_of_squarefree hsq] at hv
      exact dvd_mul_of_dvd_right hv _
    rw [A86N20.row,Product86.single hn hz,inter_eq_right.mpr (singleton_subset_iff.mpr hp),
      sum_singleton,S09.gMul_gShift hsq,one_div]
    simp only [hi]
    split <;> simp
  rw [hx,abs_mul]
  exact mul_le_mul (A85N12.response_bound hn he (by norm_num) hb hb' false (depth N i))
    (A86N16.proj_le N p) (abs_nonneg _) (mul_nonneg (by norm_num) (positive_density he _).le)

theorem corr (hn : threshold ≤ N) (he : Even N) (hd : d ∈ band N i) :
    (d.totient:ℝ)⁻¹ * ((rho N i - delta N) * (region N).card) ≤
      ∑ q ∈ supp N i, wt N i q * corrected N (exceptionSet N) (d*q) := by
  refine le_trans (b := (d.totient:ℝ)⁻¹ * (rho N i * (region N).card +
    ∑ q ∈ supp N i, wt N i q * (q.totient:ℝ)⁻¹ * A86N20.row N (exceptionSet N) (d*q))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [(abs_le.mp (row_bound hn he hd)).1]
  rw [← main_eq (i:=i), sum_mul,← sum_add_distrib,mul_sum]
  refine le_of_eq (sum_congr rfl fun q hq => ?_)
  rw [corrected,Nat.totient_mul (disj hd hq),Nat.cast_mul,div_eq_mul_inv,mul_inv]
  ring

def cost (N v : ℕ) :=
  |full N v - corrected N (exceptionSet N) v|

theorem single (hi : i < 99) (hn : threshold ≤ N) (he : Even N) (hd : d ∈ band N i) :
    (d.totient:ℝ)⁻¹ * ((rho N i - delta N) * (region N).card) ≤
      (∑ x ∈ region N, if d ∣ rem N x then siftInd (base N) (rem N x) else 0) +
      ∑ q ∈ supp N i, cost N (d*q) := by
  refine (corr hn he hd).trans ?_
  refine le_trans (b := (∑ q ∈ supp N i, wt N i q * full N (d*q)) +
      ∑ q ∈ supp N i, cost N (d*q)) ?_ (add_le_add ?_ le_rfl)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have hw : |wt N i q| ≤ 1 := T05.coeff_abs _ _ _ _ _
    have h := mul_le_of_le_one_left (abs_nonneg (full N (d*q) -
      corrected N (exceptionSet N) (d*q))) hw
    rw [← abs_mul,mul_sub] at h
    unfold cost
    linarith only [(abs_le.mp h).1]
  have eq : ∑ q ∈ supp N i, wt N i q * full N (d*q) =
      ∑ x ∈ region N, ∑ q ∈ supp N i, wt N i q * test N (x.1*x.2) (d*q) := by
    rw [sum_comm (s:=region N)]
    exact sum_congr rfl fun q hq => by rw [exact_ap N (d*q),mul_sum]
  rw [eq]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : d ∣ rem N x
  · rw [ite_eq_left hx]
    refine le_trans ?_ (lower hi hn _)
    unfold wSum
    rw [sum_filter]
    change _ ≤ ∑ q ∈ (modulus (base N)).divisors, if q ∣ rem N x then wt N i q else 0
    have hh : ∀ q : ℕ, (if q ∣ rem N x then wt N i q else 0) = wt N i q * (if q ∣ rem N x then (1:ℝ) else 0) := fun q => by split <;> simp
    simp_rw [hh]
    rw [← prune (i:=i) N (fun q => if q ∣ rem N x then 1 else 0)]
    refine le_of_eq (sum_congr rfl fun q hq => ?_)
    have hi : d*q ∣ rem N x ↔ q ∣ rem N x :=
      ⟨fun h => dvd_of_mul_left_dvd h, (disj hd hq).mul_dvd_of_dvd_of_dvd hx⟩
    unfold rem at hi ⊢
    simp [test,hi]
  rw [ite_eq_right hx]
  refine le_of_eq (sum_eq_zero fun q _ => ?_)
  have hh : ¬ d*q ∣ N-x.1*x.2 := fun h => hx (dvd_of_mul_right_dvd h)
  simp [test,hh]

theorem counted (hi : i < 99) (hn : threshold ≤ N) (he : Even N) :
    mass N i * (rho N i - delta N) * (region N).card ≤
      (∑ x ∈ region N, pieces N i (rem N x)) + H N / 10^241 := by
  have h := sum_le_sum fun d (hd : d ∈ band N i) => single hi hn he hd
  rw [← sum_mul,sum_add_distrib,sum_comm (s:=band N i) (t:=region N)] at h
  rw [mass,mul_assoc]
  refine h.trans (add_le_add le_rfl ?_)
  rw [← sum_product' (f:=fun d q => cost N (d*q))]
  let f := fun x : ℕ × ℕ => x.1*x.2
  have sub' : (band N i ×ˢ supp N i).image f ⊆ Wide.moduli N := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact fit hi hn (mem_product.mp hx).1 (mem_product.mp hx).2
  have hb := sum_le_sum_of_subset_of_nonneg (f:=cost N) sub' (fun _ _ _ => abs_nonneg _)
  rw [sum_image (inj (i:=i) N)] at hb
  exact hb.trans (Wide.distribution hn he)

open private Article169.BG08.constant_lower from Route57.G08
open private Article169.A81N07.facts from A81N07


theorem factor (hi : i < 99) (hn : threshold ≤ N) :
    1.78 * u i ≤ Kernel53.factor false N 0.166666 (depth N i) := by
  obtain ⟨_,_,_,hl,hu,_⟩ := bounds hi
  have hp := A88N09.npos hn
  have hL := A88N09.ln hn
  have h0 : 0 < u i := by linarith only [hl]
  have hs : log (Kernel53.level N 0.166666 (depth N i)) / log (Core53.z N 0.166666) =
      2 + u i := by
    rw [lev hi hn,depth,Core53.z,log_rpow hp,log_rpow hp,mul_div_mul_right _ _ hL.ne']
    ring
  have hlog : 0.99998 * u i ≤ log (2 + u i - 1) := by
    have ht : 0 < 2 + u i - 1 := by linarith only [h0]
    have h := log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [log_inv] at h
    have h' : (2 + u i - 1)⁻¹ ≤ 1 - 0.99998 * u i := by
      rw [inv_le_iff_one_le_mul₀ ht]
      linarith only [mul_le_mul_of_nonneg_right hu h0.le,h0]
    linarith only [h,h']
  have h := mul_le_mul Article169.BG08.constant_lower hlog (by positivity) cBuchstab_pos.le
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hs]
  rw [buchstabf_eq_on_2_4 _ (by linarith only [hl]) (by linarith only [hu])]
  rw [le_sub_iff_add_le,le_div_iff₀ (by linarith only [hl])]
  have herr : 25000 * Mertens52.eps ≤ 1 / 10^16 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 9995))

  have h' := mul_le_mul_of_nonneg_right herr (by linarith only [hl] : 0 ≤ 2 + u i)
  linarith only [h,h',hl,hu,mul_le_mul_of_nonneg_right hu h0.le]

theorem density (hi : i < 99) (hn : threshold ≤ N) (he : Even N) :
    (0.00000142 * (99 - (i:ℝ))) * CN N / log N ≤ rho N i - delta N := by
  have h := BE03.density hn he
  have hc : Q11.density (small N ordinary) * (100 / 1149) ≤
      (1 + Mertens52.eps) * (Q11.density (small N 0.166666) * 0.166666) :=
    S17.density_compare hn (a := ordinary) (c := 0.166666)
      (by norm_num [ordinary]) (by norm_num [ordinary])
  have hs := (positive_density he 0.166666).le
  have hl := mul_le_mul_of_nonneg_right Positive54.eps_small hs

  have hv : 6.71 * (CN N / log N) ≤ Q11.density (small N 0.166666) := by
    rw [mul_div_assoc] at h
    linarith only [h,hc,hs,hl]
  have hx := (mul_le_mul_of_nonneg_left (factor hi hn) hs).trans
    (BL05.lower_density hn he (by norm_num) (depth N i)).1
  change _ ≤ rho N i at hx
  have hu := (bounds hi).2.2.2.1
  have h0 : 0 ≤ CN N / log N := div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg N)
  have ht := mul_le_mul_of_nonneg_left hv (by linarith only [hu] : 0 ≤ 1.78 * u i - 29/10^15)
  have he' : 0.00000142 * (99 - (i:ℝ)) ≤ (1.78 * u i - 29/10^15) * 6.71 := by
    unfold u at hu ⊢
    linarith only [hu]
  unfold delta base
  rw [mul_div_assoc]
  linarith only [ht,hx,mul_le_mul_of_nonneg_right he' h0]

theorem mass_lower (hi : i < 99) (hn : threshold ≤ N) : 0.00000011999 ≤ mass N i := by
  obtain ⟨ha,hb,hc,_⟩ := bounds hi
  have hl : 0.00000011999 + 2/10^12 ≤ log (edge (i+1)/edge i) := by
    refine le_trans (b:=log 1.000000119998) ?_ (log_le_log (by norm_num) ?_)
    · let x : ℝ := 0.000000119998 / 2.000000119998
      have h := Real.sum_range_le_log_div (by norm_num [x] : 0 ≤ x) (by norm_num [x]) 1
      rw [show (1+x)/(1-x) = 1.000000119998 by norm_num [x]] at h
      norm_num [sum_range_succ,x] at h ⊢
      linarith only [h]
    rw [le_div_iff₀ (by linarith only [ha])]
    unfold edge at hc ⊢
    push_cast at hc ⊢
    linarith only [hc]
  have hx := BD11.interval_lower hn (by linarith only [ha] : (0.01:ℝ) ≤ edge i)
    hb.le (by linarith only [hc])
  refine le_trans (by linarith only [hl]) (hx.trans ?_)
  let T := (primes (Cut.z N (edge (i+1))) \ primes (Cut.z N (edge i))).filter (fun p => ¬p ∣ N)
  have ht : T ⊆ band N i := by
    intro p hp
    obtain ⟨pr,hcop,h1,h2⟩ := Article169.A81N07.facts hn hp
    have hpn : p < N := by
      have hl' := A88N09.ln hn
      exact Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr pr.pos) (A88N09.npos hn)).mp
        (by linarith only [(div_lt_iff₀ hl').mp (h2.trans_le hc),hl']))
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hpn,pr⟩,h2,
        pr.coprime_iff_not_dvd.mp hcop⟩,fun h => h1.not_gt (mem_filter.mp h).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun p => (p.totient:ℝ)⁻¹) ht (fun _ _ _ => by positivity))
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  have hp' := (tag (ht hp)).1
  rw [Nat.totient_prime hp',Nat.cast_sub hp'.one_le,Nat.cast_one,one_div]



/-- The telescoping identity makes the endpoints exact even for primes
on a boundary. There is no loss and no repeated tag across cells. -/
theorem segment_sum (N n k : ℕ) :
    (∑ j ∈ range k, pieces N j n) =
      (∑ d ∈ small N (edge k), if d ∣ n then siftInd (base N) n else 0) -
      (∑ d ∈ small N 0.166666, if d ∣ n then siftInd (base N) n else 0) := by
  induction k with
  | zero => simp [edge]
  | succ k ih =>
    have hf : edge k ≤ edge (k+1) := by unfold edge; push_cast; linarith
    rw [sum_range_succ, ih, pieces, band, sum_sdiff_eq_sub (U09.small_mono N hf)]
    ring

theorem all_segments (N n : ℕ) :
    (∑ i ∈ range 99, pieces N i n) = hits N n := by
  rw [segment_sum, show edge 99 = 0.16666798 by norm_num [edge], hits,tags,
    sum_sdiff_eq_sub (U09.small_mono N (by norm_num : (0.166666:ℝ) ≤ 0.16666798))]

theorem staircase (k : ℕ) :
    (∑ i ∈ range k, (99 - (i:ℝ))) = 99 * (k:ℝ) - (k:ℝ) * ((k:ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

def rate : ℝ := 0.00000011999 * 0.00000142 * 0.713471317099444319910899332010271343574

theorem segment_floor (hi : i < 99) (hn : threshold ≤ N) (he : Even N) :
    (99 - (i:ℝ)) * (rate * H N) ≤
    (∑ x ∈ region N, pieces N i (rem N x)) + H N / 10^241 := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hj : 0 ≤ 99 - (i:ℝ) := sub_nonneg.mpr (by exact_mod_cast hi.le)
  have ha := mul_le_mul (mass_lower hi hn) (density hi hn he) (by positivity)
    ((by norm_num : (0:ℝ) ≤ 0.00000011999).trans (mass_lower hi hn))
  have hb := mul_le_mul ha (A86N05.region_floor hn) (by positivity)
    ((by positivity : 0 ≤ 0.00000011999 * (0.00000142 * (99 - (i:ℝ)) * CN N / log N)).trans ha)
  refine le_trans ?_ (hb.trans (counted hi hn he))
  exact le_of_eq (by unfold rate H; ring)

theorem gross (hn : threshold ≤ N) (he : Even N) :
    0.00000000060174 * H N ≤ ∑ x ∈ region N, hits N (rem N x) := by
  have h := sum_le_sum fun i (hi : i ∈ range 99) => segment_floor (mem_range.mp hi) hn he
  rw [← sum_mul, staircase, sum_add_distrib, sum_comm (s:=range 99) (t:=region N),
    sum_const, card_range, nsmul_eq_mul] at h
  simp_rw [all_segments] at h
  unfold rate at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,P13.hpos (above hn)]

theorem global_tag (h : d ∈ tags N) :
    d.Prime ∧ 0.166666 ≤ size N d ∧ size N d < 0.16666798 ∧ ¬ d ∣ N := by
  obtain ⟨hd,hx⟩ := mem_sdiff.mp h
  obtain ⟨hp,hu,hc⟩ := mem_filter.mp hd
  exact ⟨(mem_filter.mp hp).2, le_of_not_gt fun hl => hx (mem_filter.mpr ⟨hp,hl,hc⟩),hu,hc⟩

def marked (N n : ℕ) := (tags N).filter fun d => d ∣ n

theorem hits_eq (N n : ℕ) : hits N n = ((marked N n).card:ℝ) * siftInd (base N) n := by
  rw [hits,← sum_filter,sum_const,nsmul_eq_mul,marked]

theorem hits_nn (N n : ℕ) : 0 ≤ hits N n := by
  rw [hits_eq]
  exact mul_nonneg (Nat.cast_nonneg _) (by unfold siftInd;split <;> norm_num)

theorem prime_hits (hp : n.Prime) :
    hits N n ≤ if n ∈ tags N then (1:ℝ) else 0 := by
  have he : marked N n ⊆ {n} := by
    intro p h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq (global_tag h).1 hp).mp h')
  rw [hits_eq]
  split
  · have hc : (marked N n).card ≤ 1 := (card_le_card he).trans_eq (card_singleton _)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by unfold siftInd; split <;> norm_num)).trans (by exact_mod_cast hc)
  next h =>
    have hem : marked N n = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp' =>
      h ((mem_singleton.mp (he hp')) ▸ (mem_filter.mp hp').1)
    simp [hem]

theorem max_tags (hn : threshold ≤ N) (h0 : 0 < n) (hu : n ≤ N) :
    (marked N n).card ≤ 6 := by
  have hs : marked N n ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(global_tag (mem_filter.mp hp).1).1,(mem_filter.mp hp).2,h0.ne'⟩
  have h := (sum_le_sum (s:=marked N n) fun p hp => (global_tag (mem_filter.mp hp).1).2.1).trans
    ((sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
      div_nonneg (log_natCast_nonneg p) (log_natCast_nonneg N))).trans (BG02.sum_size (above hn) hu))
  rw [sum_const,nsmul_eq_mul] at h
  by_contra! he
  have hc : (7:ℝ) ≤ (marked N n).card := by exact_mod_cast (show 7 ≤ (marked N n).card from he)
  linarith only [hc,h]

theorem rem_pos (hn : threshold ≤ N) (he : Even N) {x : ℕ × ℕ}
    (hx : x ∈ region N) : 0 < rem N x := by
  obtain ⟨hx,hle⟩ := mem_filter.mp hx
  obtain ⟨hr,ht⟩ := mem_product.mp hx
  have odd (p : ℕ) (hp : p ∈ OffDiagonal.outer N) : ¬ 2 ∣ p := by
    intro hd
    have h := (mem_filter.mp hp).2
    rw [← (Nat.prime_dvd_prime_iff_eq Nat.prime_two (mem_filter.mp (mem_filter.mp hp).1).2).mp hd] at h
    norm_num at h
    linarith only [h,Real.log_two_lt_d9,Grid80.tall hn]
  refine Nat.sub_pos_of_lt (lt_of_le_of_ne hle ?_)
  intro heq
  have hd := he.two_dvd
  rw [← heq] at hd
  exact (Nat.prime_two.dvd_mul.mp hd).elim (odd _ hr) (odd _ ht)

def bound (N : ℕ) := ⌊(N:ℝ)^(1/4:ℝ)⌋₊

theorem tiny (hn : threshold ≤ N) :
    ((Product85.tiny N (bound N)).card:ℝ) ≤ 4 * (H N / 10^100) := by
  have hN : 1 ≤ N := le_trans (by norm_num) (above hn)
  have hr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.le_sqrt.mpr (by simpa using hN)
  have hq : (N:ℝ)^(1/4:ℝ) ≤ H N / 10^100 :=
    (le_mul_of_one_le_left (by positivity) hs).trans (X06.sqrt_mul_quarter hn)
  have hz : (bound N:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := Nat.floor_le (by positivity)
  have ht : ((Product85.tiny N (bound N)).card:ℝ) ≤ 2 * ((bound N:ℝ)+1) := by
    exact_mod_cast Product85.tiny_le N (bound N)
  linarith only [hz,hq,ht,one_le_rpow hr (show (0:ℝ) ≤ 1/4 by norm_num)]

def rejected (N : ℕ) := (B89N05.composites N).filter fun x => 0 < hits N (rem N x)

theorem point (hn : threshold ≤ N) (he : Even N) {x : ℕ × ℕ} (hx : x ∈ region N) :
    hits N (rem N x) ≤ (if x ∈ rejected N then (6:ℝ) else 0) +
      (if rem N x ≤ bound N then (1:ℝ) else 0) := by
  have h0 := rem_pos hn he hx
  have ht : (0:ℝ) ≤ if rem N x ≤ bound N then 1 else 0 := by split <;> norm_num
  by_cases h : 0 < hits N (rem N x)
  · by_cases hp : (rem N x).Prime
    · refine (prime_hits hp).trans ?_
      split
      next hd =>
        have hu : (rem N x:ℝ) < (N:ℝ)^(0.16666798:ℝ) :=
          S10.small_lt_z hn (mem_sdiff.mp hd).1
        have he' : rem N x ≤ bound N := Nat.le_floor (hu.le.trans
          (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from
            Nat.le_trans (by decide : 1 ≤ 2) (above hn))) (by norm_num)))
        rw [ite_eq_left he']
        split <;> norm_num
      split <;> linarith only [ht]
    have hh := h
    rw [hits_eq] at hh
    have hs : ∀ p ∈ base N, ¬p ∣ rem N x := by
      by_contra hz
      simp [siftInd,hz] at hh
    have h1 : 1 < rem N x := by
      have hnz : (marked N (rem N x)).Nonempty := by
        by_contra hz
        rw [not_nonempty_iff_eq_empty.mp hz] at hh
        simp at hh
      obtain ⟨d,hd⟩ := hnz
      exact (global_tag (mem_filter.mp hd).1).1.one_lt.trans_le (Nat.le_of_dvd h0 (mem_filter.mp hd).2)
    have hi : x ∈ rejected N := mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hx,fun h' => hp (mem_filter.mp h').2⟩,h1,hs⟩,h⟩
    rw [ite_eq_left hi,hits_eq]
    have hc : ((marked N (rem N x)).card:ℝ) ≤ 6 := by
      exact_mod_cast max_tags hn h0 (Nat.sub_le N (x.1*x.2))
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by unfold siftInd; split <;> norm_num)).trans (hc.trans (le_add_of_nonneg_right ht))
  split <;> linarith only [not_lt.mp h,ht]

theorem collect (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region N, hits N (rem N x)) ≤ 6 * ((rejected N).card:ℝ) + 4 * (H N / 10^100) := by
  have h := sum_le_sum fun x (hx : x ∈ region N) => point hn he hx
  have hs : rejected N ⊆ region N := Subset.trans (filter_subset _ _)
    (Subset.trans (filter_subset _ _) sdiff_subset)
  have hf : (region N).filter (· ∈ rejected N) = rejected N := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hs h,h⟩⟩
  rw [sum_add_distrib, ← sum_filter, hf, sum_const, nsmul_eq_mul, mul_comm _ (6:ℝ),
    sum_boole] at h
  exact h.trans (add_le_add le_rfl (tiny hn))

theorem rejected_floor (hn : threshold ≤ N) (he : Even N) :
    0.00000000010028 * H N ≤ ((rejected N).card:ℝ) := by
  linarith only [gross hn he,collect hn he,P13.hpos (above hn)]

theorem composites_floor (hn : threshold ≤ N) (he : Even N) :
    0.00000000010028 * H N ≤ ((B89N05.composites N).card:ℝ) :=
  (rejected_floor hn he).trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

theorem waste_floor (hn : threshold ≤ N) (he : Even N) :
    0.00000000010028 * H N ≤ B89N05.waste N :=
  (composites_floor hn he).trans (B89N05.paid_composites hn)

theorem off (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 2.85389711094986 * H N := by
  linarith only [B89N05.off_with_refund hn he,waste_floor hn he]

theorem credit (hn : threshold ≤ N) (he : Even N) :
    0.000239587130228638 * H N ≤ Balance87.credit N := by
  linarith only [B89N05.credit_floor hn he,waste_floor hn he]

/-- Leave the unmarked rows, exterior, and the original margin available. -/
theorem receipts (hn : threshold ≤ N) (he : Even N) :
    0.000239587130228638 * H N + Tight89.margin N + B89N15.unmarked N +
      A88N19.exterior N + A88N14.unusedError N + Tight89.extra N ≤ Tight89.receipts N := by
  unfold Tight89.receipts Tight89.credit B89N15.retained
  have h : 0 ≤ ∑ p ∈ A81N07.stage N \ Unified77.free N, (Base60.b N p:ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [credit hn he,h]

/-- This is a ceiling on the specified two terms, not on the total receipts. -/
theorem limitation (hn : threshold ≤ N) (he : Even N) :
    0.000239587121303718 * H N + 0.089 * B89N05.waste N +
      0.178 * OffDiagonal.count N + 0.051946731006183143 * H N ≤
      0.560180003885486861 * H N := by
  linarith only [B89N05.off_with_refund hn he]


/-! Reprice the off-diagonal product at the larger distribution level.
The old payment and this payment are alternative estimates on the same
set. The credit below will take the better of the two, never their sum.
The upper-sieve transfer follows B89N05, with the response estimate of
A85N12 applied directly on the new cut. -/
namespace Wide
open A80N05 (Pair low)
open Decomp (gShift)
open A86N20 (row)
open Product85 (smooth_of_factors)
variable {x : ℕ × ℕ}

def payment (N : ℕ) (a : ℕ → ℝ) (p : ℕ × ℕ) :=
  ∑ q ∈ moduli N, if (N : ZMod q) = ((p.1*p.2:ℕ):ZMod q) then a q else 0
def cutPrimes (N : ℕ) := Sift.small N 0.166666666666
def z (N : ℕ) := ⌊Core53.z N 0.166666666666⌋₊
def radius (N : ℕ) : ℝ := (N:ℝ) ^ (0.499999999998:ℝ)
def weight (N : ℕ) := Kernel53.coeff true N 0.166666666666 (radius N)
def factors (N : ℕ) := (Sift.modulus (cutPrimes N)).divisors

private theorem large (hn : threshold ≤ N) : (1:ℝ) < N := by
  exact_mod_cast (show 1 < N from above hn)

theorem level_eq (hn : threshold ≤ N) :
    Kernel53.level N 0.166666666666 (radius N) = radius N :=
  max_eq_right (rpow_le_rpow_of_exponent_le (large hn).le
    (by norm_num : (0.166666666666:ℝ) ≤ 0.499999999998))

theorem unit (N q : ℕ) : |weight N q| ≤ 1 := T05.coeff_abs _ _ _ _ _

theorem support (hn : threshold ≤ N) (hw : weight N q ≠ 0) :
    q ∈ moduli N ∧ Squarefree q ∧ q.primeFactors ⊆ cutPrimes N ∧
      (q:ℝ) < (N:ℝ)^(0.499999999999:ℝ) := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  obtain ⟨hm,hs,hq,hc⟩ := T05.coeff_support hw
  have hd := Nat.mem_divisors.mp hm
  have hsub : q.primeFactors ⊆ cutPrimes N := by
    have ht := Nat.primeFactors_mono hd.1 hd.2
    rw [show (Sift.modulus (Sift.small N 0.166666666666)).primeFactors = Sift.small N 0.166666666666 from
      Nat.primeFactors_prod (Sift.is_prime N 0.166666666666)] at ht
    exact ht
  have hlim : (q:ℝ) < (N:ℝ)^(0.499999999999:ℝ) := by
    have hw' := T05.coeff_level hn (by norm_num : (0:ℝ) < 0.166666666666) hw
    change (q:ℝ) < T17.pre N 0.166666666666 * Kernel53.level N 0.166666666666 (radius N) at hw'
    rw [level_eq hn,radius] at hw'
    refine hw'.trans_le ((mul_le_mul_of_nonneg_right
      (Article169.A86N10.pre hn 0.166666666666) (by positivity)).trans ?_)
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le (large hn).le (by norm_num)
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hlim.le⟩,hc⟩,?_⟩,
    hs,hsub,hlim⟩
  apply smooth_of_factors
  intro d hd hdq
  have hd' := hsub (Nat.mem_primeFactors.mpr ⟨hd,hdq,hq.ne'⟩)
  have h := (div_lt_iff₀ hl).mp (mem_filter.mp hd').2.1
  linarith only [h,hl]

theorem transfer (hn : threshold ≤ N) (f : ℕ → ℝ) (hz : ∀ q, weight N q = 0 → f q = 0) :
    ∑ q ∈ moduli N, f q = ∑ q ∈ factors N, f q := by
  let s := (factors N).filter fun q ↦ weight N q ≠ 0
  have hl : s ⊆ moduli N := fun q h ↦ (support hn (mem_filter.mp h).2).1
  have hr : s ⊆ factors N := filter_subset _ _
  have ht : ∀ q, q ∉ s → f q = 0 := fun q h ↦ hz q (by
    by_contra hw
    exact h (mem_filter.mpr ⟨(T05.coeff_support hw).1,hw⟩))
  exact (sum_subset hl (fun q _ ↦ ht q)).symm.trans (sum_subset hr (fun q _ ↦ ht q))

theorem payment_eq (hn : threshold ≤ N) (hx : x ∈ region N) :
    payment N (weight N) x = wSum (cutPrimes N) (weight N) (N - x.1*x.2) := by
  unfold payment
  rw [transfer hn _ (fun q h ↦ by simp [h]),wSum,sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  have he : (N : ZMod q) = (↑(x.1*x.2:ℕ) : ZMod q) ↔ q ∣ N - x.1*x.2 := by
    rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2]
    exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
  simp only [he]

theorem dominates (hn : threshold ≤ N) (hx : x ∈ region N) :
    siftInd (cutPrimes N) (N - x.1*x.2) ≤ payment N (weight N) x := by
  rw [payment_eq hn hx]
  have hD : 1 < Kernel53.level N 0.166666666666 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166666666666)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166666666666) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _

theorem prime_eq (hn : threshold ≤ N) (hx : x ∈ survivors N)
    (hz : z N < N - x.1*x.2) : payment N (weight N) x = 1 := by
  obtain ⟨hr,hp⟩ := mem_filter.mp hx
  have h1 : weight N 1 = 1 := T06.coeff_upper_one _ _ _
  have hm := (support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold payment
  rw [sum_eq_single_of_mem 1 hm,ite_eq_left (Subsingleton.elim _ _),h1]
  intro q hq hne
  split
  · rename_i he
    rw [ZMod.natCast_eq_natCast_iff] at he
    have hd := (Q10.dvd_sub_iff_modEq (mem_filter.mp hr).2).mpr he.symm
    have eq := (Nat.dvd_prime hp).mp hd
    have heq := eq.resolve_left hne
    subst q
    by_contra hw
    have hs := (support hn hw).2.2.1
    have hmem := hs (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩)
    exact hz.not_ge (Nat.le_floor (S10.small_lt_z hn hmem).le)
  · rfl

def mass (N : ℕ) := ∑ q ∈ moduli N, weight N q / (q.totient:ℝ)

theorem mass_eq (hn : threshold ≤ N) :
    mass N = wDensity (cutPrimes N) Decomp.gShift (weight N) := by
  unfold mass
  rw [transfer hn _ (fun q h ↦ by rw [h,zero_div]),wDensity]
  refine sum_congr rfl fun q hq ↦ ?_
  by_cases hw : weight N q = 0
  · rw [hw,zero_div,zero_mul]
  rw [S09.gMul_gShift (support hn hw).2.1,one_div,div_eq_mul_inv]

theorem factor_le (hn : threshold ≤ N) :
    Kernel53.factor true N 0.166666666666 (radius N) ≤ 3.562145200001 / 3 := by
  have hp := zero_lt_one.trans (large hn)
  have hl := log_pos (large hn)
  have hs : log (Kernel53.level N 0.166666666666 (radius N)) / log (Core53.z N 0.166666666666) = 3 := by
    rw [level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp, mul_div_mul_right _ _ hl.ne']
    norm_num
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error]
  have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^14)
    (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 9995))
  exact (add_le_add (div_le_div_of_nonneg_right BP15.constant_upper (by norm_num)) heps).trans
    (by norm_num)

theorem mass_bound (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 8.00000121 * CN N / log N := by
  rw [mass_eq hn]
  have hl := log_pos (large hn)
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.166666666666) (by norm_num))
  refine (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.166666666666) (radius N)).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (factor_le hn) (Sift.positive_density he _).le).trans
    ((mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 3.562145200001 / 3)).trans ?_)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [Sector.cn N]

def response (N d : ℕ) :=
  ∑ q ∈ moduli N, if d ∣ q then weight N q / (q.totient:ℝ) else 0

theorem cutoff_small (hn : threshold ≤ N) : (z N:ℝ) + 1 ≤ 2 * (H N / 10^100) := by
  have hN : 1 ≤ N := le_trans (by norm_num) (above hn)
  have hr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.le_sqrt.mpr (by simpa using hN)
  have hq : (N:ℝ)^(1/4:ℝ) ≤ H N / 10^100 :=
    (le_mul_of_one_le_left (by positivity) hs).trans (X06.sqrt_mul_quarter hn)
  have hz : (z N:ℝ) ≤ (N:ℝ)^(1/4:ℝ) :=
    (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.166666666666:ℝ) by positivity)).trans
      (rpow_le_rpow_of_exponent_le hr (by norm_num))

  linarith only [hz,hq,one_le_rpow hr (show (0:ℝ) ≤ 1/4 by norm_num)]

def retained (N : ℕ) :=
  ∑ p ∈ low N N ∩ exceptionSet N, response N p.1 * proj N p

theorem collect (N : ℕ) :
    (∑ q ∈ moduli N, weight N q * corrected N (exceptionSet N) q) =
      mass N * (region N).card + retained N := by
  unfold retained response mass
  simp only [sum_mul]
  rw [sum_comm (s := low N N ∩ exceptionSet N),← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [corrected,row,mul_div_assoc',mul_comm (weight N q) _,mul_div_assoc,
    add_mul,sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun p _ => by split <;> ring

theorem conductor {p : Pair} {t : ℂ} (hn : threshold ≤ N) (he : Even N)
    (ht : Page81.Candidate N p t) : |response N p.1| ≤ (1/10^12) * CN N / log N := by
  have hs := (A80N05.active_real he (mem_filter.mp (mem_filter.mp ht.1).1).1
    (mem_filter.mp ht.1).2).1
  have hb := (A85N12.small_conductor hn ht).trans (U09.small_mono N
    (by norm_num : (0.079899:ℝ) ≤ 0.166666666666))
  have hrec : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hs
  have hb' : 10^100 ≤ modulus p.1.primeFactors := hrec.symm ▸ Page81.large hn ht
  have hr : response N p.1 =
      Moment79.response (cutPrimes N) p.1.primeFactors gShift (weight N) := by
    rw [response,transfer hn _ (fun q h => by simp [h]),Moment79.response]
    refine sum_congr rfl fun q hq => ?_
    by_cases hw : weight N q = 0
    · simp [hw]
    have hsq := (support hn hw).2.1
    have hi : p.1 ∣ q ↔ p.1.primeFactors ⊆ q.primeFactors := by
      refine ⟨fun hdq => Nat.primeFactors_mono hdq hsq.ne_zero,fun hu => ?_⟩
      have hv := prod_dvd_prod_of_subset _ _ (fun a : ℕ => a) hu
      rwa [Nat.prod_primeFactors_of_squarefree hs,Nat.prod_primeFactors_of_squarefree hsq] at hv
    simp only [hi,S09.gMul_gShift hsq,one_div]
    split <;> simp [div_eq_mul_inv]
  have hm : |response N p.1| ≤ (1/10^12) * CN N / log N := by
    rw [hr]
    have hl' := log_pos (large hn)
    have hd := (le_div_iff₀ hl').mpr (BD10.density_upper hn he
      (by norm_num : (0.01:ℝ) ≤ 0.166666666666) (by norm_num))
    refine (A85N12.response_bound hn he (by norm_num) hb hb' true (radius N)).trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 29/10^15)).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hl'.le
    linarith only [Sector.cn N]
  exact hm

theorem exceptional_cost (hn : threshold ≤ N) (he : Even N) :
    retained N ≤ ((1/10^12) * CN N / log N) * (region N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · simp only [retained,h,inter_empty,sum_empty]; positivity
  obtain ⟨hp,t,ht⟩ := mem_filter.mp h
  rw [retained,Product86.single hn ht,inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton]

  have hm := conductor hn he ht
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hm (A86N16.proj_le N p) (abs_nonneg _) (by positivity)

theorem switched (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ region N, payment N (weight N) p) ≤
      ((8.00000121 + (1/10^12)) * CN N / log N) * (region N).card +
      H N / 10^241 := by
  have h : (∑ p ∈ region N, payment N (weight N) p) ≤
      (∑ q ∈ moduli N, weight N q * corrected N (exceptionSet N) q) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (distribution hn he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((onAP N q).card:ℝ) * weight N q ≤ _
    have hc := mul_le_of_le_one_left (abs_nonneg (((onAP N q).card:ℝ) -
      corrected N (exceptionSet N) q)) (unit N q)
    rw [← abs_mul] at hc
    linarith only [(le_abs_self _).trans hc]
  rw [collect] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [add_mul,add_div,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mass_bound hn he) (Nat.cast_nonneg _))
    (exceptional_cost hn he)

def waste (N : ℕ) := ∑ x ∈ region N \ survivors N, payment N (weight N) x
def composites (N : ℕ) := (region N \ survivors N).filter fun x =>
  1 < N - x.1*x.2 ∧ ∀ p ∈ cutPrimes N, ¬ p ∣ N - x.1*x.2

theorem waste_nn (hn : threshold ≤ N) : 0 ≤ waste N :=
  sum_nonneg fun _ hx =>
    le_trans (by unfold siftInd; split <;> norm_num)
      (dominates hn (mem_sdiff.mp hx).1)

theorem off_with_refund (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + waste N / 2 ≤ 2.85388570005 * H N := by
  have h : ((survivors N).card:ℝ) ≤ (Product85.tiny N (z N)).card +
      ∑ p ∈ survivors N, payment N (weight N) p := by
    have sub : (survivors N).filter (fun x => N - x.1*x.2 ≤ z N) ⊆ Product85.tiny N (z N) :=
      fun x hx => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    refine le_trans ?_ (add_le_add (Nat.cast_le.mpr (card_le_card sub)) le_rfl)
    rw [← sum_boole,← sum_add_distrib,← mul_one ((survivors N).card:ℝ),
      ← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    split
    · exact le_add_of_nonneg_right (le_trans (by unfold siftInd; split <;> norm_num)
        (dominates hn (mem_filter.mp hx).1))
    · rename_i hz
      rw [zero_add,prime_eq hn hx (lt_of_not_ge hz)]
  have hpay := sum_sdiff (f:=payment N (weight N))
    (show survivors N ⊆ region N from filter_subset _ _)
  have ht : ((Product85.tiny N (z N)).card:ℝ) ≤ 2 * ((z N:ℝ)+1) := by
    exact_mod_cast Product85.tiny_le N (z N)
  have hd : 2 * (OffDiagonal.count N:ℝ) ≤ (survivors N).card := by
    exact_mod_cast Product85.twice N
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hm : ((8.00000121 + (1/10^12)) * CN N / log N) *
      (region N).card ≤ (8.00000121 + (1/10^12)) *
        0.713471317099444319910899332010271343575 * H N := by
    refine (mul_le_mul_of_nonneg_left (A86N05.region_card hn) (by positivity)).trans_eq ?_
    unfold H; ring
  unfold waste
  linarith only [h,hpay,ht,hd,hm,switched hn he,cutoff_small hn,P13.hpos (above hn)]

theorem off_diagonal (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 2.85388570005 * H N := by
  linarith only [off_with_refund hn he,waste_nn hn]


end Wide


/-! Apply the improved upper bound on the narrower excluded band as
well. The Chen input here is exactly Fine89.chen. -/
namespace Wide
open LeanLab.PNTPort BV
open A80N05 (Pair low atMod)
open Product85 (U w)
open private Article169.A86N20.log_large from A86N20
namespace Flex
open C86N05 (first rem)
open A88N05 (PrimeBand)
variable (S B : Finset ℕ)

def Compatible (N : ℕ) : Prop :=
  ∀ q, weight N q ≠ 0 → (∀ m ∈ S, m.Coprime q) ∧ (∀ t ∈ B, t.Coprime q)
theorem high (hn : threshold ≤ N) (hb : PrimeBand B N) (hr : S ⊆ Ioc (w N) N) :
    ∑ p ∈ conductors N, (if U N < p.1 then ‖A88N05.twist S B N p.2‖ else 0) / (p.1.totient:ℝ) ≤
      50000 * log N ^ 2 * ((N:ℝ)/U N) := by
  have hm : ∀ r, ‖first B r‖ ≤ 1 := by intro r; unfold first; split <;> simp
  have hf : ∀ r, ‖first S r‖ ≤ 1 := by intro r; unfold first; split <;> simp
  have hN : (2:ℝ) ≤ N := by exact_mod_cast above hn
  have hw : log N * U N ≤ √(w N) :=
    (le_sqrt (mul_nonneg (log_natCast_nonneg N) (zero_le_one.trans (Product85.sizeU hn)))
      (by positivity)).mpr (Nat.le_ceil _)
  refine le_trans ?_ (Product85.large _ _ hf hm hN (by linarith only [Sector.at_tower hn])
    (Product85.sizeU hn) hw (limits hn).2.2.2)
  have hs : conductors N ⊆ primSigma (Q N) := (filter_subset _ _).trans (filter_subset _ _)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split <;> positivity)).trans_eq ?_
  rw [Product85.tail,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [A88N05.exact_twist S B hn hb hr]
  split <;> simp

theorem ordinary_cost (hn : threshold ≤ N) (hb : PrimeBand B N) (hr : S ⊆ Ioc (w N) N) (he : Even N) :
    ∑ p ∈ conductors N, A88N05.ordinary S B N (exceptionSet N) p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have sub : low N N ⊆ conductors N := by rw [← low_eq hn]; exact filter_subset _ _
  rw [← sum_subset sub (f:=fun p : Pair => A88N05.ordinary S B N (exceptionSet N) p / p.1.totient)
    (fun p hp hnot => by
      rw [← low_eq hn] at hnot
      have hhi : U N < p.1 := lt_of_not_ge fun hc => hnot (mem_filter.mpr ⟨hp,hc⟩)
      simp [A88N05.ordinary,hhi])]
  refine le_trans ?_ (A88N05.primitive S B (T:=exceptionSet N) he
    (fun _ hp h => A88N05.character S B hn hb hr _ hp h))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
    div_nonneg (A88N05.ordinary_nn S B _ _ _) (by positivity))

theorem projection (hc : Compatible S B N) (hw : weight N q ≠ 0) (hq : q ∈ moduli N) :
    ((A88N05.onAP S B N q).card:ℝ) * q.totient =
    (A88N05.region S B N).card + ∑ p ∈ atMod (Q N) q, A88N05.proj S B N p := by
  obtain ⟨hq,hs⟩ := mem_filter.mp hq
  have hsm : A88N05.smooth S B N q := ⟨hs,hc q hw⟩
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have h := congrArg Complex.re (A88N05.orth S B ha.symm)
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), add_comm,
    A88N05.principal S B ha.symm hsm, Complex.add_re,Complex.re_sum] at h
  rw [← A80N05.reindex hq2 (A88N05.proj S B N)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  refine h.trans ?_
  exact congrArg (_ + ·) (sum_congr rfl fun χ _ =>
    congrArg Complex.re (A88N05.lift S B ha.symm hsm χ))

def fee (N : ℕ) (p : Pair) : ℝ :=
  (if U N < p.1 then ‖A88N05.twist S B N p.2‖ else 0) + A88N05.ordinary S B N (exceptionSet N) p

theorem discrepancy (hn : threshold ≤ N) (hc : Compatible S B N) (hw : weight N q ≠ 0) (hq : q ∈ moduli N) :
    |((A88N05.onAP S B N q).card:ℝ) - A88N05.corrected S B N (exceptionSet N) q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, fee S B N p := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
  have hs : ((low N N ∩ exceptionSet N).filter fun p => p.1 ∣ q) =
      (atMod (Q N) q).filter fun p => ¬ U N < p.1 ∧ p ∈ exceptionSet N := by
    rw [← low_eq hn]
    ext p
    simp only [mem_filter,mem_inter,atMod,conductors,not_lt]
    exact ⟨fun ⟨⟨⟨⟨hp,_⟩,hs⟩,ht⟩,hd⟩ => ⟨⟨hp,hd⟩,hs,ht⟩,
      fun ⟨⟨hp,hd⟩,hs,ht⟩ => ⟨⟨⟨⟨hp,Nat.Coprime.of_dvd_left hd
        (mem_filter.mp (mem_filter.mp hq).1).2⟩,hs⟩,ht⟩,hd⟩⟩
  rw [A88N05.corrected,A88N05.row,← sum_filter,hs,sum_filter,
    ← mul_div_cancel_right₀ ((A88N05.onAP S B N q).card:ℝ) hp.ne', ← sub_div, abs_div,
    abs_of_pos hp, inv_mul_eq_div, projection S B hc hw hq,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have he : |A88N05.proj S B N p| ≤ ‖A88N05.twist S B N p.2‖ := by
    unfold A88N05.proj A88N05.raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  by_cases h : U N < p.1
  · simpa [fee,A88N05.ordinary,h] using he
  by_cases ht : p ∈ exceptionSet N
  · simp [fee,A88N05.ordinary,h,ht]
  simpa [fee,A88N05.ordinary,h,ht] using he

theorem distribution (hn : threshold ≤ N) (hb : PrimeBand B N) (hr : S ⊆ Ioc (w N) N) (hc : Compatible S B N) (he : Even N) :
    ∑ q ∈ moduli N, |weight N q| * |((A88N05.onAP S B N q).card:ℝ) - A88N05.corrected S B N (exceptionSet N) q| ≤ H N / 10^241 := by
  have hf : ∀ p, 0 ≤ fee S B N p := by
    intro p
    exact add_nonneg (by split <;> positivity) (A88N05.ordinary_nn S B _ _ _)
  have hL := Article169.A86N20.log_large hn
  have hl : 0 < log N := by linarith only [hL]
  refine (sum_le_sum (g:=fun q : ℕ => (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, fee S B N p) ?_).trans
    ((weights hn he _ hf).trans (le_trans ?_ (A86N20.error_H hn)))
  · intro q hq
    by_cases hw : weight N q = 0
    · rw [hw,abs_zero,zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit N q)).trans (discrepancy S B hn hc hw hq)
  simp only [fee,add_div,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (high S B hn hb hr) (ordinary_cost S B hn hb hr he)) hl.le).trans ?_
  unfold U
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

def retained (N : ℕ) :=
  ∑ p ∈ low N N ∩ exceptionSet N, response N p.1 * A88N05.proj S B N p

theorem collect (N : ℕ) :
    (∑ q ∈ moduli N, weight N q * A88N05.corrected S B N (exceptionSet N) q) =
      mass N * (A88N05.region S B N).card + retained S B N := by
  unfold retained response mass
  simp only [sum_mul]
  rw [sum_comm (s := low N N ∩ exceptionSet N),← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [A88N05.corrected,A88N05.row,mul_div_assoc',mul_comm (weight N q) _,mul_div_assoc,
    add_mul,sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun p _ => by split <;> ring

theorem exceptional_cost (hn : threshold ≤ N) (he : Even N) :
    retained S B N ≤ ((1/10^12) * CN N / log N) * (A88N05.region S B N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · simp only [retained,h,inter_empty,sum_empty]; positivity
  obtain ⟨hp,t,ht⟩ := mem_filter.mp h
  rw [retained,Product86.single hn ht,inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (conductor hn he ht) (A88N05.proj_le S B N p)
    (abs_nonneg _) (by positivity)



theorem switched (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hr : S ⊆ Ioc (w N) N) (hc : Compatible S B N) :
    (∑ p ∈ A88N05.region S B N, payment N (weight N) p) ≤
      ((8.00000121 + (1/10^12)) * CN N / log N) * (A88N05.region S B N).card +
      H N / 10^241 := by
  have h : (∑ p ∈ A88N05.region S B N, payment N (weight N) p) ≤
      (∑ q ∈ moduli N, weight N q * A88N05.corrected S B N (exceptionSet N) q) + H N / 10^241 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl (distribution S B hn hb hr hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change ((A88N05.onAP S B N q).card:ℝ) * weight N q ≤ _
    rw [← abs_mul]
    linarith only [le_abs_self (weight N q * (((A88N05.onAP S B N q).card:ℝ) -
      A88N05.corrected S B N (exceptionSet N) q))]
  rw [collect] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [add_mul,add_div,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mass_bound hn he) (Nat.cast_nonneg _))
    (exceptional_cost S B hn he)

variable {x : ℕ × ℕ}
theorem payment_eq (hn : threshold ≤ N) (hx : x ∈ A88N05.region S B N) :
    payment N (weight N) x = wSum (cutPrimes N) (weight N) (N - x.1*x.2) := by
  unfold payment
  rw [transfer hn _ (fun q h ↦ by simp [h]),wSum,sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  have he : (N : ZMod q) = (↑(x.1*x.2:ℕ) : ZMod q) ↔ q ∣ N - x.1*x.2 := by
    rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2]
    exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
  simp only [he]

theorem dominates (hn : threshold ≤ N) (hx : x ∈ A88N05.region S B N) :
    siftInd (cutPrimes N) (N - x.1*x.2) ≤ payment N (weight N) x := by
  rw [payment_eq S B hn hx]
  have hD : 1 < Kernel53.level N 0.166666666666 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166666666666)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166666666666) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _

theorem prime_eq (hn : threshold ≤ N) (hx : x ∈ A88N05.survivors S B N)
    (hz : z N < N - x.1*x.2) : payment N (weight N) x = 1 := by
  obtain ⟨hr,hp⟩ := mem_filter.mp hx
  have h1 : weight N 1 = 1 := T06.coeff_upper_one _ _ _
  have hm := (support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold payment
  rw [sum_eq_single_of_mem 1 hm,ite_eq_left (Subsingleton.elim _ _),h1]
  intro q hq hne
  split
  · rename_i he
    rw [ZMod.natCast_eq_natCast_iff] at he
    have hd := (Q10.dvd_sub_iff_modEq (mem_filter.mp hr).2).mpr he.symm
    have eq := (Nat.dvd_prime hp).mp hd
    have heq := eq.resolve_left hne
    subst q
    by_contra hw
    have hs := (support hn hw).2.2.1
    have hmem := hs (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩)
    exact hz.not_ge (Nat.le_floor (S10.small_lt_z hn hmem).le)
  · rfl

private lemma small_pairs (hn : threshold ≤ N) (hr : S ⊆ Ioc (w N) N) (hb : PrimeBand B N) :
    (((A88N05.survivors S B N).filter fun x => rem N x ≤ z N).card:ℝ) ≤
      4 * (H N / 10^100) := by
  let F := (A88N05.survivors S B N).filter fun x => rem N x ≤ z N
  let code (x : ℕ × ℕ) := (rem N x, min x.1 x.2, decide (x.1 ≤ x.2))
  have fact {x : ℕ × ℕ} (hx : x ∈ F) :
      0 < x.1 ∧ 0 < x.2 ∧ x.1*x.2 ≤ N ∧ rem N x ≤ z N := by
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    obtain ⟨hx,hu⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨ha,hb'⟩ := mem_product.mp hx
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (hr ha)).1,
      (hb.point _ hb').1.pos,hu,hz⟩
  have hc : F.card ≤ ((range (z N+1)) ×ˢ (Icc 1 (Nat.sqrt N) ×ˢ (univ : Finset Bool))).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      obtain ⟨ha,hb',hu,hz⟩ := fact hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hz),mem_product.mpr
        ⟨mem_Icc.mpr ⟨le_min ha hb',Nat.le_sqrt.mpr
          ((Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans hu)⟩,mem_univ _⟩⟩
    intro x hx y hy e
    obtain ⟨ha,hb',hu,_⟩ := fact hx
    obtain ⟨_,_,hv,_⟩ := fact hy
    simp only [code,Prod.mk.injEq,rem,decide_eq_decide] at e
    have heq : x.1*x.2 = y.1*y.2 := by omega
    have em := e.2.1
    by_cases h : x.1 ≤ x.2
    · rw [min_eq_left h,min_eq_left (e.2.2.mp h)] at em
      rw [← em] at heq
      exact Prod.ext em (Nat.mul_left_cancel ha heq)
    rw [min_eq_right (by omega : x.2 ≤ x.1),min_eq_right (by omega : y.2 ≤ y.1)] at em
    rw [← em] at heq
    exact Prod.ext (Nat.mul_right_cancel hb' heq) em
  simp only [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel,card_univ,
    Fintype.card_bool] at hc
  have h := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at h
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hz : (z N:ℝ) ≤ (N:ℝ)^(1/4:ℝ) :=
    (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.166666666666:ℝ) by positivity)).trans
      (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have h1 := one_le_rpow hN (show (0:ℝ) ≤ 1/4 by norm_num)
  change (F.card:ℝ) ≤ _
  linarith only [h,X06.sqrt_mul_quarter hn,
    mul_le_mul_of_nonneg_left (add_le_add hz h1) (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt N))]

theorem switch_pairs (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hr : S ⊆ Ioc (w N) N) (hc : Compatible S B N) :
    ((A88N05.survivors S B N).card:ℝ) ≤
      (8.000001211 * CN N / log N) * (A88N05.region S B N).card + H N / 10^99 := by
  let good := (A88N05.survivors S B N).filter fun x => ¬ rem N x ≤ z N
  have hg : (good.card:ℝ) ≤ ∑ x ∈ A88N05.region S B N, payment N (weight N) x := by
    rw [← mul_one (good.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=payment N (weight N)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (Subset.trans (filter_subset _ _) (filter_subset _ _))
        fun _ hx _ => le_trans (by unfold siftInd; split <;> norm_num) (dominates S B hn hx))
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    exact (prime_eq S B hn hx (lt_of_not_ge hz)).ge
  have eq := card_filter_add_card_filter_not (s := A88N05.survivors S B N) (fun x => rem N x ≤ z N)
  rw [← eq,Nat.cast_add]
  change _ + (good.card:ℝ) ≤ _
  have hn0 : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hu : (8.00000121 + (1/10^12)) * CN N / log N ≤
      8.000001211 * CN N / log N :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn0) hl
  have ht := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (A88N05.region S B N).card)
  linarith only [small_pairs S B hn hr hb,hg,switched S B hn he hb hr hc,P13.hpos (above hn),ht]


lemma eligible (hn : threshold ≤ N) {r : ℕ} (hr : r.Prime)
    (hl : 0.166666666666 * log N ≤ log r) :
    w N < r ∧ ∀ q, weight N q ≠ 0 → r.Coprime q := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  constructor
  · by_contra! h
    have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr.pos
    linarith only [hl, log_le_log hp (Nat.cast_le.mpr h), Product85.w_upper hn, hL]
  intro q hw
  apply (Nat.Prime.coprime_iff_not_dvd hr).mpr
  intro hd
  have hs := support hn hw
  have hq := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hs.1).1).1).1
  have ht := hs.2.2.1 (Nat.mem_primeFactors.mpr ⟨hr,hd, (show 0 < q from hq).ne'⟩)
  have h := (div_lt_iff₀ hL).mp (mem_filter.mp ht).2.1
  linarith only [h,hl]


def Rough (N : ℕ) : Prop :=
  ∀ m ∈ S, 1 < m ∧ ∀ p ∈ m.primeFactors, (N:ℝ) ^ (0.166666666666:ℝ) ≤ (p:ℝ)
structure Ready (N : ℕ) : Prop where
  range : S ⊆ Ioc (w N) N
  units : ∀ m ∈ S, ∀ q, weight N q ≠ 0 → m.Coprime q
lemma rough_ready (hn : threshold ≤ N) (hs : Rough S N) :
    Ready (S.filter fun m => m ≤ N) N := by
  have hN : 0 < (N:ℝ) := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have elig {m : ℕ} (hm : m ∈ S) {p : ℕ} (hp : p ∈ m.primeFactors) :
      w N < p ∧ ∀ q, weight N q ≠ 0 → p.Coprime q := by
    have h := log_le_log (rpow_pos_of_pos hN _) ((hs m hm).2 p hp)
    rw [log_rpow hN] at h
    exact eligible hn (Nat.mem_primeFactors.mp hp).1 h
  constructor
  · intro m hm
    obtain ⟨hm,hu⟩ := mem_filter.mp hm
    have h1 := (hs m hm).1
    have hp := Nat.minFac_prime h1.ne'
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd m,by omega⟩
    exact mem_Ioc.mpr ⟨(elig hm hmem).1.trans_le
      (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)),hu⟩
  intro m hm d hd
  have h := (mem_filter.mp hm).1
  have h1 := (hs m h).1
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hdiv := Nat.minFac_dvd (m.gcd d)
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,dvd_trans hdiv (Nat.gcd_dvd_left m d),by omega⟩
  exact (hp.coprime_iff_not_dvd.mp ((elig h hmem).2 d hd))
    (dvd_trans hdiv (Nat.gcd_dvd_right m d))


theorem switch_pairs_rough (hn : threshold ≤ N) (he : Even N) (hb : PrimeBand B N)
    (hs : Rough S N) (hl : ∀ t ∈ B, 0.166666666666 * log N ≤ log t) :
    ((A88N05.survivors S B N).card:ℝ) ≤
      (8.000001211 * CN N / log N) * (A88N05.region S B N).card + H N / 10^99 := by
  have hr := rough_ready S hn hs
  have hc : Compatible (S.filter fun m => m ≤ N) B N := fun q hq =>
    ⟨fun m hm => hr.units m hm q hq,fun t ht => (eligible hn (hb.point t ht).1 (hl t ht)).2 q hq⟩
  simpa only [A88N05.survivors,A88N05.clip S B hb] using switch_pairs _ B hn he hb hr.range hc


end Flex


end Wide

namespace Narrow
open A88N05 (abovePrimes)
theorem prime_cut (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a)
    {p : ℕ} (hp : p ∈ abovePrimes N a) :
    (N:ℝ)^(0.166666666666:ℝ) ≤ p := by
  have hl : (1:ℝ) < N := by exact_mod_cast (above hn)
  exact (rpow_le_rpow_of_exponent_le hl.le (by linarith only [ha] : (0.166666666666:ℝ) ≤ a)).trans
    (mem_filter.mp hp).2.2.le

theorem rough (hn : threshold ≤ N) {a : ℝ} (ha : 0.41175 ≤ a) :
    Wide.Flex.Rough (abovePrimes N a) N := by
  intro m hm
  have pr := (mem_filter.mp hm).2.1
  refine ⟨pr.one_lt,?_⟩
  intro p hp
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [(Nat.prime_dvd_prime_iff_eq pp pr).mp hd]
  exact prime_cut hn ha hm

theorem pairs (hn : threshold ≤ N) (he : Even N) {a : ℝ} (ha : 0.41175 ≤ a) (hb : a ≤ 0.5) :
    ((A88N05.survivors (abovePrimes N a) (abovePrimes N a) N).card:ℝ) ≤
      (8.000001211 * (2 * log ((1-a)/a) + 90/log N) + 1/10^99) * H N := by
  have hl : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := log_pos hl
  have ht : ∀ t ∈ abovePrimes N a, 0.166666666666 * log N ≤ log t := by
    intro t ht
    have hN := zero_lt_one.trans hl
    have h := log_le_log (rpow_pos_of_pos hN _) (prime_cut hn ha ht)
    rwa [log_rpow hN] at h
  refine (Wide.Flex.switch_pairs_rough _ _ hn he
    (A88N05.band_above hn (by linarith only [ha])) (rough hn ha) ht).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (C89N05.region_card hn ha hb)
    (by positivity : 0 ≤ 8.000001211 * CN N / log N)) (le_refl (H N / 10^99))).trans_eq ?_
  unfold H
  ring

theorem excluded (hn : threshold ≤ N) (he : Even N) {a b c : ℝ}
    (hb : 0 ≤ b) (ha : 0.41175 ≤ a) (ha' : a ≤ 0.5)
    (hcut : (1+b) * a ≤ b * (1 - 1 / 10^236))
    (hc : log ((1-a)/a) ≤ c) :
    (B b N:ℝ) ≤ (8.000001211 * c + 1/10^37) * H N := by
  have hu : 90 / log N ≤ 90 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hp := P13.hpos (above hn)
  linarith only [D89N06.bridge_finer hn hb hcut,pairs hn he ha ha',hp,
    mul_le_mul_of_nonneg_right hu hp.le,mul_le_mul_of_nonneg_right hc hp.le]

theorem log_cut :
    log ((1-0.4777028319453554344)/0.4777028319453554344) ≤ 0.0892478646901076401 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.4777028319453554344) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.0000034392580607 * H N < (D 0.91461884376018 N:ℝ) := by
  have h := Fine89.chen hn he
  rw [P01.split 0.91461884376018, Nat.cast_add] at h
  have h' := excluded hn he (b:=0.91461884376018) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) log_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.91461884376018 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn)]

theorem one_plus_1p91461884376018 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.91461884376018 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count hn he)


end Narrow

/-- Both upper sieves charge the same off-diagonal set. Use the larger
of their rebates, translating the old one to the new baseline first. -/
def bonus (N : ℕ) :=
  max (0.089 * Wide.waste N) (0.089 * B89N05.waste N - 0.0000020311491 * H N)

theorem bonus_nn (hn : threshold ≤ N) : 0 ≤ bonus N :=
  le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.089) (Wide.waste_nn hn)) (le_max_left _ _)

theorem credit_best (hn : threshold ≤ N) (he : Even N) :
    0.000241618270403718 * H N + bonus N ≤ Balance87.credit N := by
  rw [bonus,add_max,max_le_iff]
  constructor
  · have h := A88N14.credit hn
    unfold A88N14.reserve Balance87.productSlack at h
    linarith only [h,Wide.off_with_refund hn he,A88N14.saved_nn hn he,
      A79N13.anchorErr_nonneg N,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]
  linarith only [B89N05.credit_floor hn he]

def remaining (N : ℕ) :=
  bonus N + Tight89.margin N + B89N15.unmarked N + A88N19.exterior N +
    0.089 * (∑ p ∈ A81N07.stage N \ Unified77.free N, (Base60.b N p:ℝ)) +
    A88N14.unusedError N + Tight89.extra N

theorem receipts_best (hn : threshold ≤ N) (he : Even N) :
    0.000241618270403718 * H N + remaining N ≤ Tight89.receipts N := by
  unfold Tight89.receipts Tight89.credit B89N15.retained remaining
  linarith only [credit_best hn he]

theorem deficit (hn : threshold ≤ N) (he : Even N) :
    remaining N < 0.559938385615083143 * H N + 0.178 * Close86.gap N := by
  linarith only [receipts_best hn he,Tight89.refund hn he]

def due (N : ℕ) :=
  500 * (Tight89.extra N + bonus N) / 89 + 2 * A78N17.plus00 N

theorem survivor_density (hn : threshold ≤ N) (he : Even N) :
    0.516378117187087089 * H N + due N <
      ((Reduce88.survivor N).card:ℝ) + Close86.gap N ∧
    0.950585245191032123 * H N + due N <
      ((A88N04.three N).card:ℝ) + Close86.gap N := by
  have hs : A88N04.three N ⊆ Panel87.remaining N := filter_subset _ _
  have ht : Reduce88.survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset hs
  have h := Tight89.triples hn he
  have h' := Tight89.survivor hn he
  unfold Bill88.net at h h'
  unfold due
  constructor
  · linarith only [h',Bill88.floor hn he,credit_best hn he,
      Reduce88.subset_price hn ht,P13.hpos (above hn)]
  · linarith only [h,Bill88.floor hn he,credit_best hn he,
      Reduce88.subset_price hn hs,P13.hpos (above hn)]


/-- A direct constant floor on the receipts with the nonnegative
components suppressed. -/
theorem remaining_nn (hn : threshold ≤ N) : 0 ≤ remaining N := by
  have hu : 0 ≤ B89N15.unmarked N := sum_nonneg fun _ _ => le_max_right _ _
  have hx : 0 ≤ A88N19.exterior N := add_nonneg (A88N08.outside_nn hn)
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))
  have hz : 0 ≤ ∑ p ∈ A81N07.stage N \ Unified77.free N, (Base60.b N p:ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold remaining
  linarith only [hu,hx,hz,bonus_nn hn,Tight89.margin_nn N,A88N14.unused_nn N,Tight89.extra_nn N]

theorem receipts_floor (hn : threshold ≤ N) (he : Even N) :
    0.000241618270403718 * H N ≤ Tight89.receipts N :=
  (le_add_of_nonneg_right (remaining_nn hn)).trans (receipts_best hn he)

/- A smaller exponent is possible if the required count is only 10^(-14) H.
The original-scale count is given separately in Narrow.explicit_count. -/
namespace Narrow

theorem log_positive_cut :
    log ((1-0.47770272468229117336)/0.47770272468229117336) ≤ 0.08924829459730581573 := by
  have h := Real.sum_range_sub_log_div_le (x := 1-2*0.47770272468229117336) (by norm_num) 9
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem positive_count (hn : threshold ≤ N) (he : Even N) :
    0.00000000000001 * H N < (D 0.91461845055904 N:ℝ) := by
  have h := Fine89.chen hn he
  rw [P01.split 0.91461845055904, Nat.cast_add] at h
  have h' := excluded hn he (b:=0.91461845055904) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) log_positive_cut
  linarith only [h,h',P13.hpos (above hn)]

theorem one_plus_1p91461845055904 (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) : GoldbachBelowTwo.LiLiu 0.91461845055904 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (positive_count hn he)

end Narrow
#print axioms receipts_floor
#print axioms Narrow.one_plus_1p91461845055904
#print axioms waste_floor
#print axioms Narrow.explicit_count
end Article169.A90N03
