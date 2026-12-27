import Nodes78
import A78N09

/-! Upper prefix transport for the switched sieve.  The distance on the
far side of N/r is essential: natural subtraction alone would turn all
those differences into zero. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.A79N09
open Finset Real Filter Sift U15 A76N09 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open private Article169.A76N09.sub Article169.A76N09.active_sub from A76N09
open private Article169.A77N09.compare from A77N09
open private Article169.A78N09.included from A78N09
open private Article169.R64A08.ends from R64A08
open private Article169.A77N12.cn from A77N12
open private Article169.BG06.large Article169.BG06.separated Article169.BG06.solution from Route57.G06
open private Article169.BQ06.lam Article169.BQ06.radius Article169.BQ06.u
  Article169.BQ06.range_u Article169.BQ06.bv from Route60.Q06
open private Article169.R64A08.y Article169.R64A08.logs Article169.R64A08.logbounds
  Article169.R64A08.logpos Article169.R64A08.cost_eq Article169.R64A08.density
  Article169.R64A08.support from R64A08
open private Article169.A77N09.mean from A77N09
open private Article169.A78N09.unit_sum Article169.A78N09.unit_nn
  Article169.A78N09.normalize from A78N09
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N r d q x k : ℕ}
local notation "Y" => Article169.R64A08.y
local notation "U" => Article169.BQ06.u
local notation "τ" => B76N09.level
local notation "κ" => B76N09.factor
local notation "Λ₀" => Article169.BQ06.lam B76N09.level
local notation "μ₀" => Article169.A77N09.mean

def base (N : ℕ) := modulus (BG06.sieving N)
def label (N r : ℕ) := BG06.residue N r (base N)

theorem label_coprime (N r : ℕ) : (label N r).Coprime (base N) :=
  BG06.reduced _ _ _

private theorem base_pos (N : ℕ) : 0 < base N :=
  prod_pos fun p hp ↦ (is_prime N 0.1249 p hp).pos

private theorem base_coprime (N : ℕ) : N.Coprime (base N) :=
  Sift.coprime (mem_powerset.mpr (Subset.refl _))

private def gap (N r q : ℕ) := if r*q ≤ N then N-r*q else r*q-N

private theorem gap_iff (hn : threshold ≤ N) (hr : r ∈ rows N) (hd : d ∈ BG06.moduli N) :
    d ∣ gap N r q ↔ q ≡ label N r [MOD d] := by
  have hdv : d ∣ base N := (Nat.mem_divisors.mp hd).1
  have hc := Article169.BG06.separated hn hr
  have hs : r * label N r ≡ N [MOD d] :=
    (Article169.BG06.solution (base_pos N) hc (base_coprime N)).of_dvd hdv
  have hg : d ∣ gap N r q ↔ r*q ≡ N [MOD d] := by
    unfold gap
    split
    · next h => exact Q10.dvd_sub_iff_modEq h
    · next h => rw [Q10.dvd_sub_iff_modEq (le_of_not_ge h),Nat.ModEq.comm]
  rw [hg]
  exact ⟨fun h ↦ Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.of_dvd_right hdv hc).symm (h.trans hs.symm),fun h ↦ (h.mul_left r).trans hs⟩

private def term (t : ℝ) (N r q : ℕ) :=
  vonMangoldt q * wSum (BG06.sieving N) (Article169.BQ06.lam t N r) (gap N r q)

private theorem term_nn (t : ℝ) (hn : threshold ≤ N) (r q : ℕ) : 0 ≤ term t N r q := by
  have hD : 1 < Kernel53.level N 0.1249 (Article169.BQ06.radius t N r) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.1249)).trans_le (le_max_left _ _)
  have h : siftInd (BG06.sieving N) (gap N r q) ≤ wSum (BG06.sieving N) (Article169.BQ06.lam t N r) (gap N r q) :=
    (upperWeights_riLam_split (primeSplit_filter (is_prime N 0.1249) Mertens52.start)
      (filter_union_split Mertens52.start) hD).upper _
  exact mul_nonneg vonMangoldt_nonneg (le_trans (by unfold siftInd; split <;> norm_num) h)

def mass (t : ℝ) (N r x : ℕ) :=
  ∑ d ∈ BG06.moduli N, Article169.BQ06.lam t N r d * F20.psiAP (x:ℝ) d (label N r)

private theorem mass_eq (t : ℝ) (hn : threshold ≤ N) (hr : r ∈ rows N) (x : ℕ) :
    (∑ q ∈ Icc 1 x, term t N r q) = mass t N r x := by
  simp only [mass,term,wSum,sum_filter,mul_sum,F20.psiAP,Nat.floor_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ sum_congr rfl fun q _ ↦ ?_
  simp only [gap_iff hn hr hd]
  split <;> simp [mul_comm]

theorem mass_mono (t : ℝ) (hn : threshold ≤ N) (hr : r ∈ rows N) : Monotone (mass t N r) := by
  intro a b hab
  rw [← mass_eq t hn hr,← mass_eq t hn hr]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hab) fun q _ _ ↦ term_nn t hn r q

theorem original (hn : threshold ≤ N) (hr : r ∈ rows N) :
    A78N09.discrepancy N r (N/r) = mass τ N r (N/r) - (↑(N/r:ℕ):ℝ) * μ₀ N r := by
  rw [← mass_eq τ hn hr,A78N09.discrepancy]
  congr 1
  symm
  simp only [term,wSum,sum_filter,mul_sum,F20.psiAP,Nat.floor_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ sum_congr rfl fun q hq ↦ ?_
  have h := (mem_Icc.mp hq).2
  simp only [gap,ite_eq_left ((Nat.mul_le_mul_left r h).trans (Nat.mul_div_le N r)),
    BG06.switch_iff hn hr hd h]
  split <;> simp [mul_comm]

/-- Only one endpoint per log-bin on [N^.5,N^.58825]. -/
def index (N r : ℕ) := ⌊45000 * (log ((N:ℝ)/r) - log N / 2)⌋₊ + 1
def node (N k : ℕ) := ⌊exp (log N / 2 + (k:ℝ)/45000)⌋₊ + 1
def endpoint (N r : ℕ) := node N (index N r)
def exponent : ℝ := τ + 0.0000000000000000001

private theorem log_range (hn : threshold ≤ N) (hr : r ∈ rows N) :
    log N / 2 ≤ log ((N:ℝ)/r) ∧ log ((N:ℝ)/r) ≤ 0.58825 * log N := by
  rw [(Article169.R64A08.logs hn hr).2]
  have hp := (log_pos (Article169.BG06.large hn)).le
  obtain ⟨hl,hu⟩ := Article169.BQ06.range_u hn hr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl hp]
  · exact mul_le_mul_of_nonneg_right hu hp

theorem index_mem (hn : threshold ≤ N) (hr : r ∈ rows N) :
    index N r ∈ Nodes78.indices N := by
  have h := Nat.floor_mono (show 45000 * (log ((N:ℝ)/r) - log N / 2) ≤ 4096 * log N by
    linarith only [(log_range hn hr).2,log_natCast_nonneg N])
  rw [Nodes78.indices,mem_range,index]
  omega

private theorem exp_bound : exp (1/45000) ≤ 1.0000225 := by
  have h := add_one_le_exp (-(1/45000))
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at h
  linarith only [h]

private theorem long_row (hn : threshold ≤ N) (hr : r ∈ rows N) :
    (10000000:ℝ) ≤ (N:ℝ)/r := by
  linarith only [K15.huge hn,(log_range hn hr).1,
    log_le_self (show 0 ≤ (N:ℝ)/r by positivity)]

theorem transport (hn : threshold ≤ N) (hr : r ∈ rows N) :
    N/r + 1 ≤ endpoint N r ∧ (N:ℝ)/r ≤ endpoint N r ∧
    (endpoint N r:ℝ) ≤ 1.000023 * ((N:ℝ)/r) ∧
    (endpoint N r:ℝ) - ↑(N/r:ℕ) ≤ 0.0000231 * ((N:ℝ)/r) := by
  let M := (N:ℝ)/r
  let t := 45000 * (log M - log N / 2)
  let z := log N / 2 + (index N r:ℝ) / 45000
  have hM : 10000000 ≤ M := long_row hn hr
  have hpos : 0 < M := by linarith only [hM]
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (sub_nonneg.mpr (log_range hn hr).1)
  have hi : (index N r:ℝ) = ↑⌊t⌋₊ + (1:ℝ) := by rw [index,Nat.cast_add,Nat.cast_one]
  have hl : M ≤ exp z := by
    rw [← log_le_iff_le_exp hpos]
    unfold z
    rw [hi]
    linarith only [show 45000 * (log M - log N / 2) < ↑⌊t⌋₊ + (1:ℝ) from Nat.lt_floor_add_one t]
  have hu : exp z ≤ M * 1.0000225 := by
    have ht' : (↑⌊t⌋₊:ℝ) ≤ 45000 * (log M - log N / 2) := Nat.floor_le ht
    have hz : z ≤ log M + 1/45000 := by unfold z; rw [hi]; linarith only [ht']
    refine (exp_le_exp.mpr hz).trans ?_
    rw [exp_add,exp_log hpos]
    exact mul_le_mul_of_nonneg_left exp_bound hpos.le
  have hx : (endpoint N r:ℝ) = ↑⌊exp z⌋₊ + (1:ℝ) := by
    rw [endpoint,node,Nat.cast_add,Nat.cast_one]
  have hi' := Nat.floor_mono hl
  unfold M at hi'
  rw [Nat.floor_div_eq_div] at hi'
  have htop : (endpoint N r:ℝ) ≤ 1.000023 * M := by
    rw [hx]
    linarith only [Nat.floor_le (exp_pos z).le,hu,hM]
  refine ⟨Nat.succ_le_succ hi',?_,htop,?_⟩
  · rw [hx]
    exact hl.trans (Nat.lt_floor_add_one _).le
  · have hh := Nat.lt_floor_add_one ((N:ℝ)/r)
    rw [Nat.floor_div_eq_div] at hh
    change M < _ at hh
    change _ ≤ 0.0000231 * M
    linarith only [htop,hh,hM]

theorem node_bounds (hn : threshold ≤ N) (hk : k ∈ Nodes78.indices N) :
    log N / 2 ≤ log (node N k) ∧ log (node N k) ≤ 0.6 * log N := by
  let z := log N / 2 + (k:ℝ)/45000
  have hp : 0 < (node N k:ℝ) := by unfold node; positivity
  have hx : (node N k:ℝ) = ↑⌊exp z⌋₊ + (1:ℝ) := by rw [node,Nat.cast_add,Nat.cast_one]
  have hz : 0 ≤ z := add_nonneg (div_nonneg (log_natCast_nonneg N) (by norm_num)) (by positivity)
  have hj : (k:ℝ) ≤ 4096 * log N + 2 := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hk).le
    rw [Nat.cast_add,Nat.cast_ofNat] at h
    exact h.trans (add_le_add (Nat.floor_le (mul_nonneg (by norm_num) (log_natCast_nonneg N))) le_rfl)
  constructor
  · exact le_trans (show log N / 2 ≤ z from le_add_of_nonneg_right (by positivity))
      ((le_log_iff_exp_le hp).mpr (by rw [hx]; exact (Nat.lt_floor_add_one _).le))
  · have hu : log (node N k) ≤ z + 1 := by
      rw [log_le_iff_le_exp hp,hx,exp_add z 1]
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos z).le
      linarith only [Nat.floor_le (exp_pos z).le,one_le_exp hz,h]
    refine hu.trans ?_
    unfold z
    linarith only [hj,K15.huge hn]

/-- Squarefree test moduli, in the original slice and also below the
switched cut.  No weights, primes r, or arbitrary short prefixes occur. -/
def modset (N x : ℕ) :=
  ((Wider51.slice N) ∩ BG06.moduli N).filter fun d ↦ d ≤ ⌊(x:ℝ)^exponent⌋₊

def err (N x a : ℕ) := ∑ d ∈ modset N x, Prefix54.err a x d

theorem common (N x : ℕ) : err N x N ≤ Side75A12.discrepancy N x := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact (mem_inter.mp (mem_filter.mp hd).1).1
  · exact fun _ _ _ ↦ abs_nonneg _

theorem moduli_bound (hn : threshold ≤ N) (hk : k ∈ Nodes78.indices N) :
    ⌊(node N k:ℝ)^exponent⌋₊ ≤ Wider51.capN N := by
  have h0 := zero_lt_one.trans (Article169.BG06.large hn)
  have hp : 0 < (node N k:ℝ) := by unfold node; positivity
  apply Nat.floor_mono
  rw [← log_le_log_iff (rpow_pos_of_pos hp _) (rpow_pos_of_pos h0 _),
    log_rpow hp, log_rpow h0]
  unfold exponent B76N09.level
  linarith only [(node_bounds hn hk).2, log_natCast_nonneg N]

private theorem in_modset (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hd : d ∈ BG06.moduli N) (hw : Λ₀ N r d ≠ 0) :
    d ∈ modset N (endpoint N r) := by
  have h := mem_Icc.mp (Article169.R64A08.support hn hr
    (by norm_num [B76N09.level] : 0.49 ≤ τ) hd hw)
  have hx : d ≤ ⌊(endpoint N r:ℝ)^exponent⌋₊ := h.2.trans (Nat.floor_mono
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (transport hn hr).1)
      (by norm_num [exponent,B76N09.level])))
  have hc : d.Coprime N :=
    (Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hd).1 (base_coprime N)).symm
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨h.1,hx.trans (moduli_bound hn (index_mem hn hr))⟩,hc⟩,hd⟩,hx⟩

private theorem deviation_aux (hn : threshold ≤ N) (r : ℕ) (t : ℝ) (S : Finset ℕ)
    (hin : ∀ {d}, d ∈ BG06.moduli N → Article169.BQ06.lam t N r d ≠ 0 → d ∈ S) :
    |mass t N r (endpoint N r) - (endpoint N r:ℝ) *
      wDensity (BG06.sieving N) Decomp.gShift (Article169.BQ06.lam t N r)| ≤
      ∑ d ∈ S, Prefix54.err (label N r) (endpoint N r) d := by
  let X := endpoint N r
  let e (d : ℕ) := F20.psiAP (X:ℝ) d (label N r) - (X:ℝ) / d.totient
  let A := (BG06.moduli N).filter fun d ↦ Article169.BQ06.lam t N r d ≠ 0
  have hsub : A ⊆ S :=
    fun _ h ↦ hin (mem_filter.mp h).1 (mem_filter.mp h).2
  have hsf := Nat.squarefree_prod_primeFactors (modulus (BG06.sieving N))
  rw [show (modulus (BG06.sieving N)).primeFactors = BG06.sieving N from
    Nat.primeFactors_prod (is_prime N 0.1249)] at hsf
  have eq : mass t N r X - X * wDensity (BG06.sieving N) Decomp.gShift (Article169.BQ06.lam t N r) = ∑ d ∈ A, Article169.BQ06.lam t N r d * e d := by
    rw [mass, show (∑ d ∈ A, Article169.BQ06.lam t N r d * e d) =
      ∑ d ∈ BG06.moduli N, Article169.BQ06.lam t N r d * e d from
        sum_filter_of_ne fun d _ h ↦ left_ne_zero_of_mul h]
    rw [wDensity,BG06.moduli,modulus,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [S09.gMul_gShift (hsf.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]
    unfold e
    ring
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ d ∈ A, |e d|) (sum_le_sum fun d hd ↦ ?_) ?_
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds
      (D:=Article169.BQ06.radius t N r) hn (by norm_num : (0:ℝ) < 0.1249)
      true (mem_filter.mp hd).1).1
  · exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)

theorem deviation (hn : threshold ≤ N) (hr : r ∈ rows N) :
    |mass τ N r (endpoint N r) - (endpoint N r:ℝ) * μ₀ N r| ≤
      err N (endpoint N r) (label N r) := by
  exact deviation_aux hn r τ _ fun hd hw ↦ in_modset hn hr hd hw

theorem upper_prefix (hn : threshold ≤ N) (hr : r ∈ rows N) :
    A78N09.discrepancy N r (N/r) ≤ err N (endpoint N r) (label N r) +
      ((endpoint N r:ℝ) - ↑(N/r:ℕ)) * μ₀ N r := by
  have hx : N/r ≤ endpoint N r := (Nat.le_succ _).trans (transport hn hr).1
  rw [original hn hr]
  linarith only [mass_mono τ hn hr hx,(le_abs_self _).trans (deviation hn hr)]

def rate (N x a : ℕ) := err N x a * log x / x

theorem err_nn (N x a : ℕ) : 0 ≤ err N x a := sum_nonneg fun _ _ ↦ abs_nonneg _

theorem rate_nn (N x a : ℕ) : 0 ≤ rate N x a :=
  div_nonneg (mul_nonneg (err_nn N x a) (log_natCast_nonneg x)) (Nat.cast_nonneg x)
private theorem scale_aux (hn : threshold ≤ N) (hr : r ∈ rows N) {E : ℝ} (he : 0 ≤ E) :
    E * (τ * U N r) ≤
      4.0000000000000000081 * (0.1894 * (E * log (endpoint N r) / endpoint N r)) *
        (((N:ℝ)/r) * (CN N / log N)) := by
  let X := endpoint N r
  let M := (N:ℝ)/r
  have hM : 0 < M := by unfold M; linarith only [long_row hn hr]
  have hl := log_pos (Article169.BG06.large hn)
  obtain ⟨_,hx,hu,_⟩ := transport hn hr
  have hX : 0 < (X:ℝ) := hM.trans_le hx
  have hv : 0 ≤ E * log X / X := div_nonneg (mul_nonneg he (log_natCast_nonneg X)) hX.le
  have ht : τ ≤ 0.5 := by norm_num [B76N09.level]
  have ht0 : 0 ≤ τ := by norm_num [B76N09.level]
  have hs : U N r * log N ≤ log X := by
    rw [← (Article169.R64A08.logs hn hr).2]
    exact log_le_log hM hx
  have hnum : 0.5 * 1.000023 ≤ 4.0000000000000000081 * 0.1894 * CN N := by
    linarith only [Article169.A77N12.cn N]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ = τ * (E * (U N r * log N)) := by ring
    _ ≤ τ * (E * log X) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs he) ht0
    _ = τ * ((E * log X / X) * X) := by rw [div_mul_cancel₀ _ hX.ne']
    _ ≤ 0.5 * ((E * log X / X) * (1.000023 * M)) := mul_le_mul ht
      (mul_le_mul_of_nonneg_left hu hv) (mul_nonneg hv hX.le) (by norm_num)
    _ = (0.5 * 1.000023) * ((E * log X / X) * M) := by ring
    _ ≤ (4.0000000000000000081 * 0.1894 * CN N) * ((E * log X / X) * M) :=
      mul_le_mul_of_nonneg_right hnum (mul_nonneg hv hM.le)
    _ = _ := by unfold X M; field_simp

private theorem err_scale (hn : threshold ≤ N) (hr : r ∈ rows N) (a : ℕ) :
    err N (endpoint N r) a * (τ * U N r) ≤
      4.0000000000000000081 * (0.1894 * rate N (endpoint N r) a) *
        (((N:ℝ)/r) * (CN N / log N)) := by
  exact scale_aux hn hr (err_nn _ _ _)

private theorem round_scale (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    ((endpoint N r:ℝ) - ↑(N/r:ℕ)) * μ₀ N r * (τ * U N r) ≤
      4.0000000000000000081 * 0.0000231 * (((N:ℝ)/r) * (CN N / log N)) := by
  obtain ⟨hx,_,_,hd⟩ := transport hn hr
  have hn' : (↑(N/r:ℕ):ℝ) ≤ endpoint N r := Nat.cast_le.mpr ((Nat.le_succ _).trans hx)
  have hc : 0 < CN N := by linarith only [Article169.A77N12.cn N]
  have hl := log_pos (Article169.BG06.large hn)
  have hf := Article169.R64A08.density hn he hr
    (by norm_num [B76N09.level] : 0.49 ≤ τ ∧ τ ≤ 0.5)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hn')).trans ?_
  refine (mul_le_mul_of_nonneg_right hd
    (by positivity : 0 ≤ 4.000000000000000008 * CN N / log N)).trans ?_
  have h : 0 ≤ ((N:ℝ)/r) * (CN N / log N) := by positivity
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

def rowRate (N r : ℕ) := rate N (endpoint N r) (label N r)

theorem scaled_prefix (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    A78N09.discrepancy N r (N/r) / log (Y N r) ≤
      (0.0000231 + 0.1894 * rowRate N r) * (κ * A78N09.unitCost N r) := by
  have hv : 0 ≤ rowRate N r := rate_nn _ _ _
  apply Article169.A78N09.normalize hn hr (by positivity)
  have ht : 0 ≤ τ := by norm_num [B76N09.level]
  have hu : 0 ≤ U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have h := mul_le_mul_of_nonneg_right (upper_prefix hn hr) (mul_nonneg ht hu)
  rw [add_mul] at h
  refine h.trans ((add_le_add (err_scale hn hr _) (round_scale hn he hr)).trans_eq ?_)
  unfold rowRate
  ring

/-- Saturate the distribution loss independently in each row. -/
def charge (N r : ℕ) := min (0.0000231 + 0.1894 * rowRate N r) 1

theorem row_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    A78N09.selected N r (A78N09.best N r) ≤ charge N r * (κ * A78N09.unitCost N r) := by
  have hu := Article169.A78N09.unit_nn hn r
  have hk : 0 ≤ κ := by norm_num [B76N09.factor]
  have hp : A77N09.proportion N 0 N = 1 := by
    have h := zero_lt_one.trans (Article169.BG06.large hn)
    simp [A77N09.proportion,h.ne']
  have hz : A78N09.discrepancy N r 0 = 0 := by
    simp [A78N09.discrepancy,F20.psiAP]
  refine (min_le_left _ _).trans ((A78N09.split_le N r).trans ?_)
  rw [charge,min_mul_of_nonneg _ _ (mul_nonneg hk hu),one_mul]
  apply le_min
  · refine (min_le_left _ _).trans ?_
    rw [A78N09.increment,Nat.zero_div,hz,sub_zero]
    exact scaled_prefix hn he hr
  · refine (min_le_right _ _).trans ?_
    rw [hp,one_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [A78N09.eta,B76N09.factor]) hu

def average (N : ℕ) := ∑ r ∈ main N, charge N r * R64A08.rowCost N r

theorem net_average (hn : threshold ≤ N) (he : Even N) :
    A78N09.net N ≤ κ * average N * H N := by
  unfold A78N09.net average
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun r hr ↦ (row_bound hn he (Article169.A76N09.sub hr)).trans_eq ?_
  unfold A78N09.unitCost
  ring

#print axioms net_average

/-- Maximal test over the indicated grid. Its domain does not mention
the primality of either component of a switched pair. -/
def choices (N : ℕ) := (range (base N+1)).filter fun a ↦ a.Coprime (base N)

private theorem choices_ne (N : ℕ) : (choices N).Nonempty :=
  ⟨1,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ (base_pos N)),Nat.coprime_one_left _⟩⟩

private theorem indices_ne (N : ℕ) : (Nodes78.indices N).Nonempty :=
  nonempty_range_iff.mpr (by omega)

theorem label_mem (hn : threshold ≤ N) (hr : r ∈ rows N) : label N r ∈ choices N := by
  let : NeZero (base N) := ⟨(base_pos N).ne'⟩
  refine mem_filter.mpr ⟨mem_range.mpr ?_,label_coprime _ _⟩
  rw [label,BG06.residue,ite_eq_left ⟨base_pos N,Article169.BG06.separated hn hr,base_coprime N⟩]
  exact (ZMod.val_lt _).trans (Nat.lt_succ_self _)

def gridMax (N : ℕ) (f : ℕ → ℕ → ℝ) :=
  (Nodes78.indices N).sup' (indices_ne N) fun k ↦
    (choices N).sup' (choices_ne N) fun a ↦ f (node N k) a

theorem gridMax_le {f : ℕ → ℕ → ℝ} {c : ℝ}
    (h : ∀ k ∈ Nodes78.indices N, ∀ a ∈ choices N, f (node N k) a ≤ c) :
    gridMax N f ≤ c :=
  sup'_le _ _ fun k hk ↦ sup'_le _ _ (h k hk)

theorem le_gridMax (hn : threshold ≤ N) (hr : r ∈ rows N) (f : ℕ → ℕ → ℝ) :
    f (endpoint N r) (label N r) ≤ gridMax N f := by
  refine (le_sup' (fun a ↦ f (endpoint N r) a) (label_mem hn hr)).trans ?_
  exact le_sup' (fun k ↦ (choices N).sup' (choices_ne N) fun a ↦ f (node N k) a) (index_mem hn hr)

theorem gridMax_nn {f : ℕ → ℕ → ℝ} (N : ℕ) (h : ∀ x a, 0 ≤ f x a) : 0 ≤ gridMax N f := by
  obtain ⟨k,hk⟩ := indices_ne N
  obtain ⟨a,ha⟩ := choices_ne N
  exact ((h _ _).trans (le_sup' (fun a ↦ f (node N k) a) ha)).trans
    (le_sup' (fun k ↦ (choices N).sup' (choices_ne N) fun a ↦ f (node N k) a) hk)

def envelope (N : ℕ) := gridMax N (rate N)

theorem envelope_nn (N : ℕ) : 0 ≤ envelope N := gridMax_nn N (rate_nn N)

theorem net_grid (hn : threshold ≤ N) (he : Even N) :
    A78N09.net N ≤ (0.000122 + 0.9951 * envelope N) * H N := by
  have hn0 := envelope_nn N
  have hk : 0 < κ := by norm_num [B76N09.factor]
  have hp := P13.hpos (above hn)
  have h := sum_le_sum (s:=main N) fun r hr ↦
    (row_bound hn he (Article169.A76N09.sub hr)).trans
      (mul_le_mul_of_nonneg_right (show charge N r ≤ 0.0000231 + 0.1894 * envelope N by
        refine (min_le_left _ _).trans ?_
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (le_gridMax hn (Article169.A76N09.sub hr) (rate N)) (by norm_num)))
        (mul_nonneg hk.le (Article169.A78N09.unit_nn hn r)))
  rw [← mul_sum,← mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Article169.A78N09.unit_sum hn) hk.le) (by positivity)).trans ?_)
  unfold B76N09.factor
  linarith only [mul_nonneg hn0 hp.le,hp]

theorem off_grid (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + A78N09.credit N ≤
      (5.25356040868536930937467 + 0.9951 * envelope N) * H N := by
  linarith only [A78N09.optimized hn he,net_grid hn he]

theorem count_grid (hn : threshold ≤ N) (he : Even N) :
    (0.07498165193186996 - 0.9951 * envelope N) * H N + 5.53573939858681188 * (H N / log N)
      + A78N09.credit N - 4.475 * Charge55.totalErr N - Cover78.net N < (D b170 N:ℝ) := by
  linarith only [Effective78.other_count hn he,net_grid hn he]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (h : 5.27 * H N ≤ (OffDiagonal.count N:ℝ) + A78N09.credit N) :
    ∃ k ∈ Nodes78.indices N, ∃ a ∈ choices N,
      0.0165 * node N k < err N (node N k) a * log (node N k) := by
  by_contra! hh
  have hb : envelope N ≤ 0.0165 := by
    refine gridMax_le fun k hk a ha ↦ ?_
    have hp : 0 < (node N k:ℝ) := by unfold node; positivity
    exact (div_le_iff₀ hp).mpr (hh k hk a ha)
  have hp := P13.hpos (above hn)
  linarith only [h,off_grid hn he,mul_le_mul_of_nonneg_right hb hp.le,hp]

#print axioms net_grid
#print axioms off_grid
#print axioms count_grid
#print axioms obstruction

/- Retune the actual upper weights.  The new cutoff now agrees with
   Wider51.capN at the smaller argument X.  In particular, no assertion
   about the discarded moduli of the old weights is needed. -/
def testSet (X a : ℕ) := (Icc 1 (Wider51.capN X)).filter fun d ↦ d.Coprime a
def ap (X m a : ℕ) := ∑ d ∈ testSet X a, Prefix54.err a m d

theorem ap_nodes (N m : ℕ) : ap N m N = Side75A12.discrepancy N m := rfl

theorem ap_nn (X m a : ℕ) : 0 ≤ ap X m a := sum_nonneg fun _ _ ↦ abs_nonneg _

def endRate (x a : ℕ) := ap x x a * log x / x
def shared (N : ℕ) := gridMax N endRate

theorem shared_nn (N : ℕ) : 0 ≤ shared N :=
  gridMax_nn N fun x _a ↦ div_nonneg
    (mul_nonneg (ap_nn _ _ _) (log_natCast_nonneg x)) (Nat.cast_nonneg x)

def level : ℝ := 0.4998999999999999999
def factor : ℝ := 8.001601

private theorem at_shared (hn : threshold ≤ N) (hr : r ∈ rows N) :
    mass level N r (endpoint N r) ≤ ap (endpoint N r) (endpoint N r) (label N r) +
      (endpoint N r:ℝ) * wDensity (BG06.sieving N) Decomp.gShift
        (Article169.BQ06.lam level N r) := by
  apply sub_le_iff_le_add.mp
  refine (le_abs_self _).trans (deviation_aux hn r level _ ?_)
  intro d hd hw
  have hd' := mem_Icc.mp (Article169.R64A08.support hn hr
    (by norm_num [level] : 0.49 ≤ level) hd hw)
  have hc : d.Coprime (label N r) :=
    (Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hd).1 (label_coprime N r)).symm
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd'.1,hd'.2.trans ?_⟩,hc⟩
  rw [show level + 0.0000000000000000001 = 0.4999 by norm_num [level]]
  exact Nat.floor_mono (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (transport hn hr).1)
    (by norm_num : (0:ℝ) ≤ 0.4999))

private theorem shared_mass (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    mass level N r (endpoint N r) * (level * U N r) ≤
      4.0000000000000000081 * (1.000023 + 0.1894 * shared N) *
        (((N:ℝ)/r) * (CN N / log N)) := by
  let X := endpoint N r
  let M := ((N:ℝ)/r) * (CN N / log N)
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Article169.A77N12.cn N]
  have hm : 0 ≤ M := by unfold M; positivity
  have hu : 0 ≤ U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have ht : 0 ≤ level := by norm_num [level]
  have ht' : level ≤ τ := by norm_num [level,B76N09.level]
  have ha := ap_nn X X (label N r)
  have h1 : ap X X (label N r) * (level * U N r) ≤
      4.0000000000000000081 * (0.1894 * shared N) * M := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' hu) ha).trans
      ((scale_aux hn hr ha).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_gridMax hn hr endRate) (by norm_num)) (by norm_num)) hm
  have hf := Article169.R64A08.density hn he hr
    (by norm_num [level] : 0.49 ≤ level ∧ level ≤ 0.5)
  have h2 : (X:ℝ) * (4.000000000000000008 * CN N / log N) ≤
      4.0000000000000000081 * 1.000023 * M := by
    refine (mul_le_mul_of_nonneg_right (transport hn hr).2.2.1
      (by positivity : 0 ≤ 4.000000000000000008 * CN N / log N)).trans ?_
    unfold M at hm ⊢
    simp only [div_eq_mul_inv] at hm ⊢
    linarith only [hm]
  refine (mul_le_mul_of_nonneg_right (at_shared hn hr) (mul_nonneg ht hu)).trans ?_
  rw [add_mul,mul_assoc (endpoint N r:ℝ)]
  refine (add_le_add h1 ((mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg X)).trans h2)).trans_eq ?_
  unfold M
  ring

private theorem shared_price (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    mass level N r (endpoint N r) / log (Y N r) ≤
      (1.000023 + 0.1894 * shared N) * (factor * A78N09.unitCost N r) := by
  let W := 1.000023 + 0.1894 * shared N
  have hw : 0 ≤ W := by have := shared_nn N; unfold W; positivity
  rw [A78N09.unitCost,← mul_assoc factor]
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Article169.A77N12.cn N]
  have hu : 0 < U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have ht : 0 < level := by norm_num [level]
  have hp : 0 < factor := by norm_num [factor]
  have hlog := Article169.R64A08.logpos hn hr
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  rw [div_le_iff₀ hlog]
  apply le_of_mul_le_mul_right _ (mul_pos ht hu)
  refine (shared_mass hn he hr).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Article169.R64A08.logbounds hn hr).1 (by
      unfold R64A08.rowCost H; positivity :
        0 ≤ W * (factor * H N * R64A08.rowCost N r))) (mul_pos ht hu).le)
  rw [Article169.R64A08.cost_eq,H]
  have hcoef : 4.0000000000000000081 ≤ factor * 0.99999999999999999998 * level := by
    norm_num [factor,level]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hw)
    (by positivity : 0 ≤ ((N:ℝ)/r) * (CN N / log N))) ?_
  exact le_of_eq (by field_simp)

private theorem compare_mass (hn : threshold ≤ N) (hr : r ∈ rows N) :
    ((Q16.Q N r).card:ℝ) + (A77N09.more N 0 N r).card ≤
      mass level N r (endpoint N r) / log (Y N r) + 2 * Y N r := by
  have hi := Article169.A78N09.included hn hr 0 N
  have h := Article169.A77N09.compare hn hr hi.1 hi.2.1
  have he : Next75A09.block N 0 N r = Q16.Q N r := by
    refine filter_true_of_mem fun q hq ↦ ?_
    exact ⟨Nat.mul_pos (row_prime hr).pos (mem_filter.mp (mem_filter.mp hq).1).2.pos,
      (mem_filter.mp hq).2.2.1.le⟩
  rw [card_union_of_disjoint hi.2.2,Nat.cast_add,he,Nat.zero_div,show Ioc 0 (N/r) = Icc 1 (N/r) by ext q; simp only [mem_Ioc,mem_Icc]; omega] at h
  refine h.trans (add_le_add (div_le_div_of_nonneg_right ?_ (Article169.R64A08.logpos hn hr).le) le_rfl)
  refine le_trans ?_ (mass_mono level hn hr ((Nat.le_succ _).trans (transport hn hr).1))
  rw [← mass_eq level hn hr]
  refine sum_le_sum fun q hq ↦ ?_
  have hq' := (Nat.mul_le_mul_left r (mem_Icc.mp hq).2).trans (Nat.mul_div_le N r)
  rw [term,gap,ite_eq_left hq',BQ06.weight]
  apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
  have hD : 1 < Kernel53.level N 0.1249 (Article169.BQ06.radius level N r) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.1249)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (is_prime N 0.1249) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _

theorem off_shared (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + A78N09.credit N ≤ (5.254611 + 0.995201 * shared N) * H N := by
  have h := sum_le_sum (s := main N) fun r hr ↦
    (compare_mass hn (Article169.A76N09.sub hr)).trans
      (add_le_add (shared_price hn he (Article169.A76N09.sub hr)) le_rfl)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
  have hy : (∑ r ∈ main N, 2 * Y N r) ≤ H N / 10^100 :=
    (sum_le_sum_of_subset_of_nonneg (Article169.A76N09.active_sub hn)
      (fun _ _ _ ↦ by unfold Article169.R64A08.y; positivity)).trans (Article169.R64A08.ends hn)
  have h0 := shared_nn N
  have hp := P13.hpos (above hn)
  have hm := h.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Article169.A78N09.unit_sum hn)
      (by norm_num [factor] : 0 ≤ factor)) (by positivity)) hy)
  have hc := covered hn
  unfold pairs at hc
  unfold A78N09.credit
  unfold factor at hm
  linarith only [hc,hm,hp,mul_nonneg h0 hp.le]

theorem count_shared (hn : threshold ≤ N) (he : Even N) :
    (0.07393106061723927 - 0.995201 * shared N) * H N + 5.53573939858681188 * (H N / log N)
      + A78N09.credit N - 4.475 * Charge55.totalErr N - Cover78.net N < (D b170 N:ℝ) := by
  linarith only [Cover78.other hn he,off_shared hn he,Reduced77.split hn,
    Nat.cast_nonneg (α:=ℝ) (Band59.short N).card]

theorem obstruction_shared (hn : threshold ≤ N) (he : Even N)
    (h : 5.27 * H N ≤ (OffDiagonal.count N:ℝ) + A78N09.credit N) :
    ∃ k ∈ Nodes78.indices N, ∃ a ∈ choices N,
      0.01546 * node N k < ap (node N k) (node N k) a * log (node N k) := by
  by_contra! hh
  have hb : shared N ≤ 0.01546 := by
    refine gridMax_le fun k hk a ha ↦ ?_
    have hp : 0 < (node N k:ℝ) := by unfold node; positivity
    exact (div_le_iff₀ hp).mpr (hh k hk a ha)
  have hp := P13.hpos (above hn)
  linarith only [h,off_shared hn he,mul_le_mul_of_nonneg_right hb hp.le,hp]

#print axioms off_shared
#print axioms count_shared
#print axioms obstruction_shared

/- Put the ordinary progression bill on the same relative scale.
   Retain the measured size at the terminal point.  Unlike a fixed
   Interior test this gives an estimate even for failed samples. -/
open private Article169.A77N12.log_floor from A77N12
open private Article169.A78N12.root_sum Article169.A78N12.first_grid from A78N12
open Wider51 Charge55 Side75A12
open A77N12 (harmonicError middle middle_spec cutoff_lt)
open A78N12 (mesh cell cell_mem cell_spec)
variable {m : ℕ}

def normal (N : ℕ) :=
  (Nodes78.indices N).sup' (indices_ne N) fun k ↦ ap N (A78N12.node N k) N * log N / N

theorem normal_nn (N : ℕ) : 0 ≤ normal N := by
  obtain ⟨k,hk⟩ := indices_ne N
  refine le_trans ?_ (le_sup' (fun k ↦ ap N (A78N12.node N k) N * log N / N) hk)
  exact div_nonneg (mul_nonneg (ap_nn _ _ _) (log_natCast_nonneg N)) (Nat.cast_nonneg N)

theorem sample_le (hn : threshold ≤ N) (hk : k ∈ Nodes78.indices N) :
    discrepancy N (A78N12.node N k) ≤ normal N * N / log N := by
  have h := le_sup' (fun k ↦ ap N (A78N12.node N k) N * log N / N) hk
  exact (le_div_iff₀ (log_pos (Article169.BG06.large hn))).mpr
    ((div_le_iff₀ (zero_lt_one.trans (Article169.BG06.large hn))).mp h)

private theorem log_scale (hn : threshold ≤ N) :
    Nodes78.scale N ≤ 0.000003 * log N := by
  have hb := Sector.at_tower hn
  have hl := log_pos (Article169.BG06.large hn)
  rw [Nodes78.scale,log_mul (by norm_num) hl.ne']
  linarith only [K15.huge hn,Sector.log_cut hb,
    log_le_sub_one_of_pos (show (0:ℝ) < 1000000 by norm_num),
    log_le_log hl (by linarith : log N ≤ 1+log N)]

-- Quantitative version of the interpolation in Nodes78.linear.
private theorem local_normal (hn : threshold ≤ N) (he : Even N)
    (hm : m ∈ middle N 0.000001) :
    discrepancy N m / m ≤ (2 * normal N * N / log N) * (m:ℝ)⁻¹ +
      4 * mesh N * (0.324021 * log N) * (√(m:ℝ))⁻¹ := by
  let k := cell N m
  have hk : k < ⌊4096 * log N⌋₊ + 1 := mem_range.mp (cell_mem hn hm)
  have hu := sample_le (k:=k) hn (mem_range.mpr (by omega))
  have hv := sample_le (k:=k+1) hn (mem_range.mpr (by omega))
  obtain ⟨ha,hb,hc⟩ := cell_spec hn hm
  have hl := log_pos (Article169.BG06.large hn)
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
    ((middle_spec 0.000001).mp hm).1)
  have h := sum_le_sum (s:=slice N) fun q _ ↦ A78N12.interpolate (m:=m) ha hb N q
  rw [sum_add_distrib,← mul_sum] at h
  have hs : (∑ q ∈ slice N, max 0 (max (-A78N12.signed N (A78N12.node N k) q)
      (A78N12.signed N (A78N12.node N (k+1)) q))) ≤
      discrepancy N (A78N12.node N k) + discrepancy N (A78N12.node N (k+1)) := by
    rw [discrepancy,discrepancy,← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    change max 0 (max _ _) ≤ |A78N12.signed N (A78N12.node N k) q| +
      |A78N12.signed N (A78N12.node N (k+1)) q|
    refine max_le (by positivity) (max_le ?_ ?_)
    · exact (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hx := mul_le_mul hc (A77N12.phi_sum hn he)
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hs' := hs.trans (add_le_add hu hv)
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add hs' hx)) hp.le).trans_eq ?_
  rw [add_div]
  congr 1
  · ring
  · have hr := Real.sqrt_pos.mpr hp
    rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hr.ne']
    linarith only [congrArg (fun x : ℝ ↦ 4 * mesh N * (0.324021 * log N) * x)
      (sq_sqrt hp.le)]

theorem harmonic_normal (hn : threshold ≤ N) (he : Even N) :
    harmonicError N 0.000001 ≤ (0.000632853515625 + 0.000006 * normal N) * N := by
  have hl := log_pos (Article169.BG06.large hn)
  have hp := normal_nn N
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hw : 4 * mesh N * (0.324021 * log N) * (2 * √(N:ℝ)) =
      0.000632853515625 * N := by
    rw [mesh]
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg N)]
  have h := sum_le_sum (s:=middle N 0.000001) fun m hm ↦ local_normal hn he hm
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have h1 := mul_le_mul_of_nonneg_left (Article169.A78N12.root_sum N)
    (by positivity : 0 ≤ 4 * mesh N * (0.324021 * log N))
  have h2 := mul_le_mul_of_nonneg_left ((Nodes78.mass hn).trans (log_scale hn))
    (by positivity : 0 ≤ 2 * normal N * N / log N)
  rw [hw] at h1
  rw [← mul_assoc,mul_right_comm _ (0.000003:ℝ) (log N),div_mul_cancel₀ _ hl.ne'] at h2
  unfold harmonicError
  linarith only [h,h1,h2]

theorem normal_total (hn : threshold ≤ N) (he : Even N) :
    totalErr N ≤ (0.00096 + 1.5151 * normal N) * H N := by
  have hl := log_pos (Article169.BG06.large hn)
  have h0 := normal_nn N
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
  have hx := (cutoff_lt hn (a:=0.000001) (by norm_num)).le
  have hl' := Article169.A77N12.log_floor hn
    ((Article169.A78N12.first_grid hn le_rfl).trans hx)
  have ht := sample_le (k:=⌊4096 * log N⌋₊ + 1) hn (mem_range.mpr (Nat.lt_succ_self _))
  rw [Nodes78.last_node hn] at ht
  have hy : A77N12.terminal N ≤ 1.00000002 * normal N * N / log N ^ 2 := by
    have hv : 0 < log (N-2:ℕ) := by linarith only [hl,hl']
    unfold A77N12.terminal
    refine (div_le_div_of_nonneg_right ht hv.le).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hl' h0,mul_nonneg h0 hl.le]
  have hr := A78N12.grid_rest_bound hn (a:=0.000001) le_rfl
  have hh := mul_le_mul_of_nonneg_left (harmonic_normal hn he)
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  have hc : 1.0000001 / log N ^ 2 * ((0.000632853515625 + 0.000006 * normal N) * N) +
      1.00000002 * normal N * N / log N ^ 2 ≤ (0.000959 + 1.5151 * normal N) * H N := by
    rw [H]
    field_simp
    linarith only [Article169.A77N12.cn N,h0,
      mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) h0]
  linarith only [A77N12.total_split hn he (a:=0.000001) (by norm_num),hr,hy,hh,hc,
    P13.hpos (above hn)]

#print axioms normal_total

/-- The two tests use exactly the same modulus cap and AP discrepancy.
    Only the ambient size, evaluation point and residue change. -/
def joint (N : ℕ) := max (normal N) (shared N)

theorem two_grids (hn : threshold ≤ N) (he : Even N) :
    (0.06963506061723927 - 6.7800725 * normal N - 0.995201 * shared N) * H N +
      5.53573939858681188 * (H N / log N) + A78N09.credit N - Cover78.net N <
        (D b170 N:ℝ) := by
  linarith only [count_shared hn he,normal_total hn he]

theorem joint_count (hn : threshold ≤ N) (he : Even N) :
    (0.06963506061723927 - 7.7752735 * joint N) * H N +
      5.53573939858681188 * (H N / log N) + A78N09.credit N - Cover78.net N <
        (D b170 N:ℝ) := by
  have hp := (P13.hpos (above hn)).le
  unfold joint
  linarith only [two_grids hn he,mul_le_mul_of_nonneg_right (le_max_left (normal N) (shared N)) hp,
    mul_le_mul_of_nonneg_right (le_max_right (normal N) (shared N)) hp]

/-- The obstruction uses explicit samples and the threshold of Statement312.
    The payment for the other rows remains separate. -/
theorem failure (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.00742943335923927 * H N + 5.53573939858681188 * (H N / log N) +
      A78N09.credit N < Cover78.net N ∨
    (∃ k ∈ Nodes78.indices N, 0.008 * N < ap N (A78N12.node N k) N * log N) ∨
    (∃ k ∈ Nodes78.indices N, ∃ a ∈ choices N,
      0.008 * node N k < ap (node N k) (node N k) a * log (node N k)) := by
  by_contra! hh
  have hb : joint N ≤ 0.008 := by
    refine max_le (sup'_le _ _ fun k hk ↦ ?_) (gridMax_le fun k hk a ha ↦ ?_)
    · exact (div_le_iff₀ (zero_lt_one.trans (Article169.BG06.large hn))).mpr (hh.2.1 k hk)
    · have hp : 0 < (node N k:ℝ) := by unfold node; positivity
      exact (div_le_iff₀ hp).mpr (hh.2.2 k hk a ha)
  linarith only [h,joint_count hn he,hh.1,mul_le_mul_of_nonneg_right hb (P13.hpos (above hn)).le]

#print axioms two_grids
#print axioms joint_count
#print axioms failure

/- The library's BV estimate supplies both grids eventually.  No index
   from eventually_atTop is identified with the article threshold. -/
private theorem test_uniform {X : ℕ} (h : BG06.Uniform X) (hm : m ≤ X) (a : ℕ) :
    ap X m a ≤ (X:ℝ) / (1 + log X)^135 := by
  let b := fun d : ℕ ↦ if d.Coprime a then a else 1
  have hb : ∀ d, (b d).Coprime d := by
    intro d
    unfold b
    split
    · next hd => exact hd.symm
    · exact Nat.coprime_one_left _
  have eq : ap X m a = ∑ d ∈ testSet X a, Prefix54.err (b d) m d := by
    refine sum_congr rfl fun d hd ↦ ?_
    rw [show b d = a from ite_eq_left (mem_filter.mp hd).2]
  rw [eq]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ ↦ abs_nonneg _)).trans (h b hb m hm)

private theorem decay {X : ℕ} {E : ℝ} (hx : 0 < (X:ℝ))
    (hL : log N / 2 ≤ log X) (he : E ≤ (X:ℝ) / (1 + log X)^135) :
    E * log X / X ≤ 1 / (1 + log N / 2)^134 := by
  have hl := log_natCast_nonneg X
  have hn := log_natCast_nonneg N
  have hpos : 0 < 1 + log X := by positivity
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hl) hx.le).trans ?_
  calc
    _ ≤ (X:ℝ) / (1 + log X)^135 * (1 + log X) / X :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hx.le
    _ = 1 / (1 + log X)^134 := by rw [show (135:ℕ) = 134 + 1 by decide,pow_succ]; field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
      (by positivity) (add_le_add le_rfl hL) _)

private theorem node_ge (hn : threshold ≤ N) (hk : k ∈ Nodes78.indices N) :
    √(N:ℝ) ≤ (node N k:ℝ) := by
  have h0 := zero_lt_one.trans (Article169.BG06.large hn)
  have hp : 0 < (node N k:ℝ) := by unfold node; positivity
  rw [← log_le_log_iff (sqrt_pos.mpr h0) hp,log_sqrt h0.le]
  exact (node_bounds hn hk).1

theorem joint_uniform (hn : threshold ≤ N) (h : BG06.Uniform N)
    (hs : ∀ k ∈ Nodes78.indices N, BG06.Uniform (node N k)) :
    joint N ≤ 1 / (1 + log N / 2)^134 := by
  refine max_le (sup'_le _ _ fun k _ ↦ ?_) (gridMax_le fun k hk a _ ↦ ?_)
  · exact decay (zero_lt_one.trans (Article169.BG06.large hn))
      (by linarith only [log_natCast_nonneg N])
      (test_uniform h ((min_le_left _ _).trans (Nat.sub_le N 2)) N)
  · exact decay (by unfold node; positivity : 0 < (node N k:ℝ)) (node_bounds hn hk).1
      (test_uniform (hs k hk) le_rfl a)

theorem joint_eventual : ∀ᶠ N : ℕ in atTop, joint N ≤ 1 / (1 + log N / 2)^134 := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp BG06.uniform_eventual
  filter_upwards [eventually_ge_atTop threshold,BG06.uniform_eventual,
    eventually_ge_atTop (m^2)] with N hn h hm'
  have h0 : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hm')
  exact joint_uniform hn h fun k hk ↦ hm _ (Nat.cast_le.mp (h0.trans (node_ge hn hk)))

private theorem err_uniform {X : ℕ} (h : BQ06.uniform exponent X)
    {a : ℕ} (ha : a ∈ choices N) :
    err N X a ≤ (X:ℝ) / (1 + log X)^135 := by
  let b := fun d : ℕ ↦ if a.Coprime d then a else 1
  have hb : ∀ d, (b d).Coprime d := by
    intro d
    unfold b
    split
    · assumption
    · exact Nat.coprime_one_left _
  have hs : modset N X ⊆ Icc 1 ⌊(X:ℝ)^exponent⌋₊ := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors
      (mem_inter.mp (mem_filter.mp hd).1).2,(mem_filter.mp hd).2⟩
  have eq : err N X a = ∑ d ∈ modset N X, Prefix54.err (b d) X d := by
    refine sum_congr rfl fun d hd ↦ ?_
    have hdv : d ∣ base N :=
      (Nat.mem_divisors.mp (mem_inter.mp (mem_filter.mp hd).1).2).1
    have hc := Nat.Coprime.of_dvd_right hdv (mem_filter.mp ha).2
    rw [show b d = a from ite_eq_left hc]
  rw [eq]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ abs_nonneg _)).trans (h b hb X le_rfl)

theorem envelope_eventual : ∀ᶠ N : ℕ in atTop, envelope N ≤ 1 / (1 + log N / 2)^134 := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (Article169.BQ06.bv (by norm_num [exponent,B76N09.level] : exponent < 0.5))
  filter_upwards [eventually_ge_atTop threshold,eventually_ge_atTop (m^2)] with N hn hm'
  have h0 : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hm')
  refine gridMax_le fun k hk a ha ↦ ?_
  exact decay (by unfold node; positivity : 0 < (node N k:ℝ)) (node_bounds hn hk).1
    (err_uniform (hm _ (Nat.cast_le.mp (h0.trans (node_ge hn hk)))) ha)

#print axioms joint_uniform
#print axioms joint_eventual
#print axioms envelope_eventual

/- Sparse distribution failures. A single outlying CRT class cannot
   explain a large count: many actual prime rows must be involved. -/
def exceptional (N : ℕ) (c : ℝ) := (main N).filter fun r ↦ c < rowRate N r
def reciprocal (N : ℕ) (c : ℝ) := ∑ r ∈ exceptional N c, 1 / (r:ℝ)

private theorem price4 (hn : threshold ≤ N) (hr : r ∈ rows N) :
    R64A08.rowCost N r ≤ 4 * (1 / (r:ℝ)) := by
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hu := (Article169.BQ06.range_u hn hr).1
  have hu0 : 0 < U N r := by linarith only [hu]
  rw [Article169.R64A08.cost_eq]
  field_simp
  nlinarith only [hu]

theorem sparse_average (hn : threshold ≤ N) {c : ℝ} (hc : 0 ≤ c) :
    average N ≤ (0.0000231 + 0.1894 * c) * 0.656679801085671162197423 +
      4 * reciprocal N c := by
  have h := B76N09.one_interval hn
  unfold A76N09.cost at h
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 0.0000231 + 0.1894 * c)) le_rfl)
  unfold reciprocal exceptional average
  rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr ↦ ?_
  have hp : 0 ≤ R64A08.rowCost N r := by unfold R64A08.rowCost; positivity
  split
  · exact ((mul_le_of_le_one_left hp (min_le_right _ _)).trans
      (price4 hn (Article169.A76N09.sub hr))).trans (le_add_of_nonneg_left (by positivity))
  · next h =>
      rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_not_gt h) (by norm_num)))) hp

theorem net_sparse (hn : threshold ≤ N) (he : Even N) {c : ℝ} (hc : 0 ≤ c) :
    A78N09.net N ≤ (0.000122 + 0.9951 * c + 32.000001 * reciprocal N c) * H N := by
  refine (net_average hn he).trans (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le)
  have hp : 0 ≤ reciprocal N c := sum_nonneg fun _ _ ↦ by positivity
  refine (mul_le_mul_of_nonneg_left (sparse_average hn hc)
    (by norm_num [B76N09.factor] : 0 ≤ κ)).trans ?_
  unfold B76N09.factor
  linarith only [hp,hc]

theorem many_rows (hn : threshold ≤ N) (he : Even N)
    (h : 5.27 * H N ≤ (OffDiagonal.count N:ℝ) + A78N09.credit N) :
    0.000202 < reciprocal N 0.01 ∧
    0.000202 * (N:ℝ) ^ (0.411764:ℝ) < ((exceptional N 0.01).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have hs : 0.000202 < reciprocal N 0.01 := by
    by_contra! hh
    linarith only [h,A78N09.optimized hn he,net_sparse hn he (by norm_num : (0:ℝ) ≤ 0.01),
      mul_le_mul_of_nonneg_right hh hp.le,hp]
  refine ⟨hs,?_⟩
  have h0 := zero_lt_one.trans (Article169.BG06.large hn)
  have hw := rpow_pos_of_pos h0 (0.411764:ℝ)
  refine (mul_lt_mul_of_pos_right hs hw).trans_le ?_
  unfold reciprocal
  rw [sum_mul]
  have hi : (∑ _r ∈ exceptional N 0.01, (1:ℝ)) = ((exceptional N 0.01).card:ℝ) := by simp
  refine le_trans ?_ hi.le
  refine sum_le_sum fun r hr ↦ ?_
  have hm := (mem_filter.mp hr).1
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime (Article169.A76N09.sub hm)).pos
  have hl := log_pos (Article169.BG06.large hn)
  have he' : 0.411764 < log r / log N :=
    lt_trans (by norm_num [b170]) (Side75A09.window hn hm).2.1
  have ht : (N:ℝ) ^ (0.411764:ℝ) < r := by
    rw [← log_lt_log_iff hw hrp,log_rpow h0]
    exact (lt_div_iff₀ hl).mp he'
  rw [one_div,inv_mul_le_iff₀ hrp,mul_one]
  exact ht.le

#print axioms sparse_average
#print axioms net_sparse
#print axioms many_rows
end Article169.A79N09
