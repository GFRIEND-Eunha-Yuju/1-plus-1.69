import Full96

/-! Diagonal variation on the original ordinary band. Integrate the
two linear displacement terms on each subsquare before transferring
the full diagonal once, with the two orientations identified. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A97N09
open Real Finset Sift Charge55 GoldbachBelowTwo.Sieve
open A94N09 (step old actual rho diagonal scale scale_ge wide_level)
open A92N11 (rad)
open V04 (size)
open private Article169.A96N09.steps Article169.A96N09.twice
  Article169.A96N09.recip from A96N09
open private Article169.R66A14.ps Article169.R66A14.level Article169.R66A14.ap from R66A14
open private Article169.R66A03.block from R66A03
open private Article169.R66A17.bounds Article169.R66A17.block from R66A17
open private Article169.R70A08.c_lower from R70A08
open private Article169.A94N09.diag_mem from A94N09
open private Article169.BQ16.diag_eq from Route60.Q16
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11
open private Article169.BD11.big Article169.BD11.block from Route55.D11
open private Article169.R66A14.edge from R66A14
local notation "bl" => Article169.R66A03.block
local notation "ed" => Article169.R66A14.edge

/- Refine the strip decomposition used for the R96 off-diagonal.
Only band 0 enters the pair sum. -/
namespace Fine
variable {N i j k l p q : ℕ}
private def n : ℕ := 48
private def pt (i k : ℕ) : ℚ := ed i + (ed (i+1) - ed i)*k/n
private def mu (i k : ℕ) : ℚ :=
  let r := pt i (k+1)/pt i k + 1
  2*((r-2)/r) - 2/10^12
private theorem geo : ∀ i ∈ range 11, pt i 0 = ed i ∧ pt i n = ed (i+1) ∧
    ∀ k ∈ range n, 0.01 ≤ pt i k ∧ ed i ≤ pt i k ∧ pt i k ≤ pt i (k+1) ∧
      pt i (k+1) ≤ ed (i+1) ∧ pt i (k+1) ≤ 1 ∧ 0 ≤ mu i k := by decide +kernel

private def strip (N i k : ℕ) := bl N (pt i k) (pt i (k+1))

private def initial (N : ℕ) (a : ℝ) := (primes (Cut.z N a)).filter fun p => ¬p ∣ N

private theorem diff (hn : threshold ≤ N) (f : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ bl N a b, f p) =
      (∑ p ∈ initial N b, f p) - ∑ p ∈ initial N a, f p := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have h : primes (Cut.z N a) ⊆ primes (Cut.z N b) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hab))
  have hs : initial N a ⊆ initial N b := filter_subset_filter _ h
  rw [← eq_sub_of_add_eq (sum_sdiff (f:=f) hs)]
  congr 1
  ext p
  simp only [Article169.R66A03.block,initial,mem_filter,mem_sdiff]
  tauto

private theorem split (hn : threshold ≤ N) (hi : i ∈ range 11) (f : ℕ → ℝ) :
    (∑ p ∈ J12a.band N i, f p) = ∑ k ∈ range n, ∑ p ∈ strip N i k, f p := by
  have hi' : i < 16 := (mem_range.mp hi).trans (by decide)
  obtain ⟨h0,h1,h⟩ := geo i hi
  rw [BD11.band_eq hn hi']
  change (∑ p ∈ bl N (Range52.edge i) (Range52.edge (i+1)), f p) = _
  rw [diff hn f (BL09.endpoints hi').2]
  let F := fun k => ∑ p ∈ initial N (pt i k), f p
  have ht : (∑ k ∈ range n, ∑ p ∈ strip N i k, f p) = ∑ k ∈ range n, (F (k+1)-F k) :=
    sum_congr rfl fun k hk => diff hn f (Rat.cast_le.mpr (h k hk).2.2.1)
  rw [ht,sum_range_sub]
  unfold F
  rw [h0,h1]
  rfl

private theorem inside (hn : threshold ≤ N) (hi : i ∈ range 11) (hk : k ∈ range n) :
    strip N i k ⊆ J12a.band N i := by
  obtain ⟨_,h1,_,h2,_⟩ := (geo i hi).2.2 k hk
  exact A92N06.Strip.inside hn ((mem_range.mp hi).trans (by decide : 11 < 16))
    (s:=⟨pt i k,pt i (k+1),0,0⟩) (Rat.cast_le.mpr h1) (Rat.cast_le.mpr h2)

private theorem mass (hn : threshold ≤ N) (hi : i ∈ range 11) (hk : k ∈ range n) :
    (mu i k:ℝ) ≤ ∑ p ∈ strip N i k, Z13.a p := by
  obtain ⟨ha,_,hab,_,hb,_⟩ := (geo i hi).2.2 k hk
  have ha' : 0.01 ≤ (pt i k:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr ha
  have hab' : (pt i k:ℝ) ≤ pt i (k+1) := Rat.cast_le.mpr hab
  refine le_trans ?_ (BD11.interval_lower hn ha' hab' (by exact_mod_cast hb))
  let r := pt i (k+1)/pt i k + 1
  have hr : 2 ≤ r := by
    have h := (one_le_div (by linarith only [ha] : 0 < pt i k)).mpr hab
    unfold r
    linarith only [h]
  have hq : 2*((r-2)/r) ≤ Article169.BQ11.poly r := by
    unfold Article169.BQ11.poly
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hx : 0 ≤ (r-2)/r := div_nonneg (sub_nonneg.mpr hr) (by linarith)
    simpa using (single_le_sum (f:=fun t : ℕ => ((r-2)/r)^(2*t+1)/(2*(t:ℚ)+1))
      (fun _ _ => by positivity) (by decide : 0 ∈ range 11))
  have hh := (Rat.cast_le (K:=ℝ)).mpr hq |>.trans
    (Article169.BQ11.poly_le (by exact_mod_cast hr))
  unfold r at hh
  unfold mu
  dsimp only
  push_cast at hh ⊢
  rw [add_sub_cancel_right] at hh
  exact sub_le_sub hh le_rfl

end Fine
local notation "pt" => Fine.pt 0
local notation "mu" => Fine.mu 0
local notation "bins" => Fine.n
local notation "tile" => fun N => Fine.strip N 0
variable {N i j k l p q : ℕ} {a b x : ℝ} {t : Finset ℕ}

private def disp (N k p : ℕ) := size N p - (pt k:ℝ)
private def moment (k : ℕ) : ℚ :=
  (pt (k+1) - pt k) * (0.4999995 * (pt (k+1) - pt k) / pt (k+1) - 2 / 10^12)

private theorem tail (hn : threshold ≤ N)
    (ha : 0.01 ≤ a) (hx : a ≤ x) (hu : x ≤ b) (hb : b ≤ 1) :
    (b-x)/b - 2/10^12 ≤
      ∑ p ∈ (bl N a b).filter (fun p => x ≤ size N p), Z13.a p := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have x0 : 0 < x := by linarith
  have b0 := x0.trans_le hu
  have h := one_sub_inv_le_log_of_pos (div_pos b0 x0)
  rw [inv_div] at h
  have hl : (b-x)/b ≤ log (b/x) := by rw [sub_div,div_self b0.ne']; exact h
  refine (sub_le_sub hl (le_refl _)).trans ((BD11.interval_lower hn (ha.trans hx) hu hb).trans ?_)
  change (∑ p ∈ bl N x b, Z13.a p) ≤ _
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    obtain ⟨h',hd⟩ := mem_filter.mp hp
    obtain ⟨_,hxl,_⟩ := Article169.R66A17.bounds hn (a:=x) (b:=b) h'
    obtain ⟨ht,hl'⟩ := mem_sdiff.mp h'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht,fun h => hl' (Nat.primesBelow_mono
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hx)) h)⟩,hd⟩,hxl⟩
  intro p hp _
  have pr := (Article169.R66A17.bounds hn (a:=a) (b:=b) (mem_filter.mp (mem_filter.mp hp).1).1).1
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le))

private theorem hzero : 0 ∈ range 11 := by decide

private theorem lower_moment (hn : threshold ≤ N) (hk : k ∈ range bins) :
    (moment k:ℝ) ≤ ∑ p ∈ tile N k, disp N k p * Z13.a p := by
  let a : ℝ := pt k
  let b : ℝ := pt (k+1)
  let d := (b-a)/1000000
  obtain ⟨ha,_,hab,_,hb,_⟩ := (Fine.geo 0 hzero).2.2 k hk
  have ha' : 0.01 ≤ a := by simpa [a] using ((Rat.cast_le (K:=ℝ)).mpr ha)
  have hab' : a ≤ b := Rat.cast_le.mpr hab
  have hb' : b ≤ 1 := by unfold b; exact_mod_cast hb
  have hd : 0 ≤ d := by unfold d; linarith
  have e : (∑ l ∈ range 1000000, (l:ℝ)) = 499999500000 := by
    rw [← Nat.cast_sum,sum_range_id]
    norm_num
  have he : (moment k:ℝ) =
      ∑ l ∈ range 1000000, d * ((b-(a+((l:ℝ)+1)*d))/b - 2/10^12) := by
    rw [← mul_sum,sum_sub_distrib,← sum_div,sum_sub_distrib,sum_add_distrib,
      ← sum_mul,sum_add_distrib,e]
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
    unfold moment
    push_cast
    unfold d a b
    ring
  rw [he]
  change _ ≤ ∑ p ∈ bl N a b, disp N k p * Z13.a p
  refine le_trans (sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
    (tail hn ha' (x:=a+((l:ℝ)+1)*d) (le_add_of_nonneg_right (by positivity)) ?_ hb') hd) ?_
  · have hu : (l:ℝ)+1 ≤ 1000000 := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hl)
    linarith only [mul_le_mul_of_nonneg_right hu hd,show 1000000*d=b-a by unfold d;ring]
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  have hx := (Article169.R66A17.bounds hn (a:=a) (b:=b) (mem_filter.mp hp).1).2.1
  have h := mul_le_mul_of_nonneg_right (Article169.A96N09.steps hx hd 1000000)
    (Article169.R66A14.ap (Fine.inside hn hzero hk hp))
  rw [sum_mul] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro l _
  change d * (if a + ((l:ℝ)+1)*d ≤ size N p then Z13.a p else 0) ≤
    (if a + ((l:ℝ)+1)*d ≤ size N p then d else 0) * Z13.a p
  split <;> simp

#print axioms lower_moment

/-- The tangent is shared by cells on an antidiagonal. Its argument
is the sum of the two midpoint log sizes in sieve coordinates. -/
private def U (j : ℕ) : ℚ := (0.499899999999 - (pt 0 + pt j))*11.49
private def z (j : ℕ) : ℚ := U (j+1)
private def m (j : ℕ) : ℚ := 1 / (z j - 1)
private def g (j : ℕ) : ℚ := 1 / z j
private def w (a : ℚ) := (2.75-a)/(2.75+a)
private def logTop (a : ℚ) := 1.011600912 - 2 * (w a + (w a)^3/3 + (w a)^5/5)
private def B (j : ℕ) := 1 + m j - logTop (z j - 1)
private def M (j : ℕ) := 2*m j + m j^2 + 2*B j*g j - m j
private def D0 : ℚ := 3.5621448359457 * 0.00001148998851
private def r (j : ℕ) :=
  D0 * (M j * (2*g j - g j^2 * U j) - (m j^2 + B j*g j^2))
private def s (j : ℕ) := D0 * M j * g j^2 * 11.49
private def price (k l : ℕ) :=
  r (k+l) * (mu k * mu l) + s (k+l) * (moment k * mu l + mu k * moment l)

private theorem checked : ∀ j ∈ range 95, 0 < z j - 1 ∧ z j - 1 ≤ 2.75 ∧
    0 ≤ B j ∧ 0 ≤ M j ∧ 0 ≤ r j ∧ 0 ≤ s j ∧ r j + s j ≤ 1 ∧ U j ≤ 3.75 := by
  decide +kernel

private theorem mom_nn : ∀ k ∈ range bins, 0 ≤ moment k := by decide +kernel

set_option maxHeartbeats 60000000 in
private theorem price_total :
    0.0000000531955915200 ≤ ∑ k ∈ range bins, ∑ l ∈ range bins, price k l := by
  decide +kernel

private theorem log_bound {a : ℚ} (ha : 0 < a) (hb : a ≤ 2.75) :
    log (a:ℝ) ≤ (logTop a:ℝ) := by
  have h0 : 0 < (a:ℝ) := Rat.cast_pos.mpr ha
  have h1 : (a:ℝ) ≤ 2.75 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hb
  have hc : log 2.75 ≤ 1.011600912 := by
    have hx := Real.sum_range_sub_log_div_le (x := 7/15) (by norm_num) 16
    rw [show (1+7/15:ℝ)/(1-7/15) = 2.75 by norm_num] at hx
    norm_num [sum_range_succ] at hx
    linarith only [(abs_le.mp hx).2]
  let u := (2.75-(a:ℝ))/(2.75+a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr h1) (by positivity)
  have ht : u < 1 := (div_lt_one (by positivity : 0 < 2.75+(a:ℝ))).mpr (by linarith)
  have h := Real.sum_range_le_log_div hu ht 3
  have heq : (1+u)/(1-u) = 2.75/(a:ℝ) := by
    rw [div_eq_div_iff (sub_pos.mpr ht).ne' h0.ne']
    unfold u
    field_simp
    ring
  rw [heq,log_div (by norm_num) h0.ne'] at h
  norm_num [sum_range_succ] at h
  have hw : (w a:ℝ) = u := by unfold w u;push_cast;rfl
  unfold logTop
  push_cast
  rw [hw]
  linarith only [h,hc]

private def envelope (j : ℕ) (u : ℝ) := (m j:ℝ) - (B j:ℝ)/u

private theorem log_slope (hj : j ∈ range 95) {x u : ℝ} (hl : 2 ≤ x) (hu : x ≤ u) :
    log (x-1)/x ≤ envelope j u := by
  obtain ⟨ha,hb,hB,_⟩ := checked j hj
  let a : ℝ := ((z j - 1:ℚ):ℝ)
  have ha' : 0 < a := Rat.cast_pos.mpr ha
  have hb' : 0 ≤ (B j:ℝ) := Rat.cast_nonneg.mpr hB
  have hm : (m j:ℝ)*a = 1 := by
    unfold m
    rw [Rat.cast_div,Rat.cast_one]
    exact one_div_mul_cancel ha'.ne'
  have h : log a ≤ 1 + (m j:ℝ) - (B j:ℝ) := by
    unfold B
    rw [Rat.cast_sub,Rat.cast_add,Rat.cast_one,sub_sub_cancel]
    exact log_bound ha hb
  have hs : 0 < x := by linarith
  have h0 : 0 < x-1 := by linarith
  have hh := log_le_sub_one_of_pos (div_pos h0 ha')
  rw [log_div h0.ne' ha'.ne'] at hh
  have hi : (x-1) / a = (m j:ℝ) * (x-1) := by
    rw [div_eq_iff ha'.ne',mul_right_comm,hm,one_mul]
  rw [hi] at hh
  unfold envelope
  refine le_trans ?_ (sub_le_sub le_rfl (div_le_div_of_nonneg_left hb' hs hu))
  rw [show (m j:ℝ) - (B j:ℝ) / x = (m j * x - B j) / x by field_simp]
  rw [div_le_iff₀ hs,div_mul_cancel₀ _ hs.ne']
  linarith only [h,hh]

private theorem slope (hj : j ∈ range 95) {s u k : ℝ} (hl : 2 ≤ s) (hb : s + step ≤ u) (hu : u ≤ 3.75)
    (hk : 0 ≤ k) (hc : k * u ≤ 3.5621448359457 * (step / (u-1) - envelope j u * step)) :
    buchstabf cBuchstab s + k ≤ buchstabf cBuchstab (s + step) := by
  have hd : 0 < step := by norm_num [step]
  have hs : 0 < s := by linarith
  have ht : 0 < s + step := by linarith
  have ha : 0 < s - 1 := by linarith
  have hb' : 0 < s + step - 1 := by linarith
  have he := one_sub_inv_le_log_of_pos (div_pos hb' ha)
  rw [log_div hb'.ne' ha.ne',inv_div,
    show 1 - (s-1)/(s+step-1) = step/(s+step-1) by field_simp; ring] at he
  have hf : step / (u-1) ≤ log (s+step-1) - log (s-1) :=
    (div_le_div_of_nonneg_left hd.le hb' (sub_le_sub hb le_rfl)).trans he
  have hx : step / (u-1) - envelope j u * step ≤
      log (s+step-1) - log (s-1) - log (s-1) / s * step :=
    sub_le_sub hf (mul_le_mul_of_nonneg_right (log_slope hj hl (show s ≤ u by linarith)) hd.le)
  have hp : 0 ≤ step / (u-1) - envelope j u * step := by
    have hku := mul_nonneg hk (show 0 ≤ u by linarith only [ht,hb])
    linarith only [hc,hku]
  have hc' := (mul_le_mul_of_nonneg_left hb hk).trans
    (hc.trans (mul_le_mul Article169.R70A08.c_lower hx hp
      (by linarith only [Article169.R70A08.c_lower])))
  rw [buchstabf_eq_on_2_4 _ hl (by linarith),
      buchstabf_eq_on_2_4 _ (by linarith) (by linarith),le_div_iff₀ ht]
  rw [show (cBuchstab * log (s-1) / s + k) * (s + step) =
      cBuchstab * log (s-1) + cBuchstab * (log (s-1) / s * step) + k * (s+step)
        by field_simp]
  linarith only [hc']

private theorem increment (hj : j ∈ range 95) {v u k : ℝ} (hn : threshold ≤ N) (hm : (N:ℝ)^v = modulus t)
    (hv : v ≤ 0.325) (hb : (0.499899 - v)*11.49 + step ≤ u) (hu : u ≤ 3.75)
    (hk : 0 ≤ k) (hc : k * u ≤ 3.5621448359457 * (step / (u-1) - envelope j u * step)) :
    Kernel53.factor false N ordinary (BE07.radius N t) + k ≤
      Kernel53.factor false N ordinary (rad N t) := by
  have hl : 2 ≤ (0.499899-v)*11.49 := by linarith only [hv]
  have h := (Article169.R66A14.level hn hm rfl (one_le_two.trans hl)).2
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,h,(wide_level hn hm hv).2]
  linarith only [slope hj hl hb hu hk hc]

private theorem linear (hj : j ∈ range 95) {u y : ℝ}
    (hu : 1 < u) (heq : u = (U j:ℝ) - 11.49*y) :
    ((r j:ℝ) + (s j:ℝ)*y)*u ≤
      3.5621448359457 * (step / (u-1) - envelope j u * step) := by
  obtain ⟨_,_,hb,ht,_⟩ := checked j hj
  have h1 := Article169.A96N09.recip (m j:ℝ) (sub_pos.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left (Article169.A96N09.recip (g j:ℝ) (zero_lt_one.trans hu))
    (Rat.cast_nonneg.mpr hb)
  rw [mul_one_div] at h2
  have h3 : ((M j:ℝ) * (2*(g j:ℝ) - (g j:ℝ)^2*u) -
      ((m j:ℝ)^2 + (B j:ℝ)*(g j:ℝ)^2))*u ≤ 1/(u-1) - envelope j u := by
    have h4 := mul_nonneg (Rat.cast_nonneg (K:=ℝ) |>.mpr ht) (sq_nonneg ((g j:ℝ)*u-1))
    unfold M at h4 ⊢
    unfold envelope
    push_cast at h4 ⊢
    linarith only [h1,h2,h4]
  have h5 : ((r j:ℝ) + (s j:ℝ)*y) = (D0:ℝ) * ((M j:ℝ) *
      (2*(g j:ℝ) - (g j:ℝ)^2*u) - ((m j:ℝ)^2 + (B j:ℝ)*(g j:ℝ)^2)) := by
    unfold r s
    push_cast
    rw [heq]
    ring
  rw [h5,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h3 (by norm_num [D0] : 0 ≤ (D0:ℝ))).trans_eq ?_
  norm_num [D0,step]
  ring


#print axioms linear
#print axioms increment
#print axioms price_total

private def balance (N : ℕ) (t : Finset ℕ) :=
  actual N t + BG08.loss N (rad N) t - old N t

/- The auxiliary diagonal p = q is subtracted below, before dividing
by two. It never enters the eligible modulus family. -/
private def cost (N p q : ℕ) :=
  if p = q then (Z13.a p * Z13.a q) * BE11.base N else balance N {p,q}

private def reward (N k l p q : ℕ) : ℝ :=
  ((r (k+l):ℝ) + (s (k+l):ℝ) * (disp N k p + disp N l q)) * (Z13.a p * Z13.a q)

private theorem pt_add (k l : ℕ) : pt 0 + pt (k+l) = pt k + pt l := by
  unfold Fine.pt
  push_cast
  ring

private theorem idx (hk : k ∈ range bins) (hl : l ∈ range bins) :
    k+l ∈ range 95 := by
  have h1 : k < 48 := mem_range.mp hk
  have h2 : l < 48 := mem_range.mp hl
  exact mem_range.mpr (by omega)

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hk : k ∈ range bins) (hl : l ∈ range bins)
    (hp : p ∈ tile N k) (hq : q ∈ tile N l) :
    reward N k l p q * BE11.base N ≤ cost N p q := by
  have hp' := Fine.inside hn hzero hk hp
  have hq' := Fine.inside hn hzero hl hq
  obtain ⟨pr,pl,_⟩ := Article169.R66A17.bounds hn (a:=(pt k:ℝ)) (b:=(pt (k+1):ℝ))
    (mem_filter.mp hp).1
  obtain ⟨qr,ql,_⟩ := Article169.R66A17.bounds hn (a:=(pt l:ℝ)) (b:=(pt (l+1):ℝ))
    (mem_filter.mp hq).1
  have hj := idx hk hl
  obtain ⟨_,_,_,_,hr,hs,hcap,hu⟩ := checked (k+l) hj
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  let v := size N p + size N q
  let y := disp N k p + disp N l q
  let u := (0.499899-v)*11.49 + step
  have hy : 0 ≤ y := add_nonneg (sub_nonneg.mpr pl) (sub_nonneg.mpr ql)
  have hv : v ≤ 0.325 := by
    unfold v
    linarith only [(BM19.band_size hp').2,(BM19.band_size hq').2]
  have hs' := (Rat.cast_nonneg (K:=ℝ)).mpr hs
  unfold cost
  split
  · have ht : y ≤ 1 := by
      have hlk := (Rat.cast_le (K:=ℝ)).mpr ((Fine.geo 0 hzero).2.2 k hk).1
      have hll := (Rat.cast_le (K:=ℝ)).mpr ((Fine.geo 0 hzero).2.2 l hl).1
      push_cast at hlk hll
      unfold y disp
      linarith only [hlk,hll,(BM19.band_size hp').2,(BM19.band_size hq').2]
    refine mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (mul_nonneg (Article169.R66A14.ap hp') (Article169.R66A14.ap hq')) ?_) hb
    have h := (Rat.cast_le (K:=ℝ)).mpr hcap
    push_cast at h
    linarith only [h,mul_le_mul_of_nonneg_left ht hs']
  rename_i hpq
  have heq : u = (U (k+l):ℝ) - 11.49*y := by
    unfold u v step U y disp
    rw [pt_add]
    push_cast
    ring
  have hu' : u ≤ 3.75 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hu
    push_cast at h
    linarith only [h,heq,hy]
  have hl' : 1 < u := by unfold u step; linarith only [hv]
  have hm : (N:ℝ)^v = (modulus {p,q}:ℝ) := by
    have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
    unfold v
    rw [rpow_add hN,Article169.R66A14.ps hn hp',Article169.R66A14.ps hn hq',
      modulus,prod_pair hpq,Nat.cast_mul]
  have ht : ∀ t ∈ ({p,q} : Finset ℕ), t.Prime := by simp [pr,qr]
  have hw : rho {p,q} = Z13.a p * Z13.a q := by
    unfold rho
    rw [← Z13.rho_eq ht,Y05.rho,prod_pair hpq]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (increment hj hn hm hv (le_refl u) hu'
      (add_nonneg (Rat.cast_nonneg.mpr hr) (mul_nonneg hs' hy))
      (linear hj hl' heq)) hb) (show 0 ≤ rho {p,q} by unfold rho; positivity)
  rw [balance,le_sub_iff_add_le']
  refine le_trans (b:=Ideal53.price false N (modulus {p,q}) ordinary (rad N {p,q})
    (T09.X N)) ?_ (le_trans ?_ (add_le_add
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus {p,q}) (rad N {p,q})).1 le_rfl))
  · unfold reward
    rw [← hw]
    unfold old Ideal53.price BE11.base rho
    unfold BE11.base rho y at h
    convert h using 1 <;> ring
  rw [BG08.loss,← sub_le_iff_le_add',abs_sub_comm]
  exact le_abs_self _

private theorem rectangle (hn : threshold ≤ N) (he : Even N)
    (hk : k ∈ range bins) (hl : l ∈ range bins) :
    (price k l:ℝ) * BE11.base N ≤ ∑ p ∈ tile N k, ∑ q ∈ tile N l, cost N p q := by
  obtain ⟨_,_,_,_,hr,hs,_⟩ := checked (k+l) (idx hk hl)
  have h0' := Fine.mass hn hzero hk
  have h1' := Fine.mass hn hzero hl
  have h00 : 0 ≤ (mu k:ℝ) :=
    Rat.cast_nonneg.mpr ((Fine.geo 0 hzero).2.2 k hk).2.2.2.2.2
  have h01 : 0 ≤ (mu l:ℝ) :=
    Rat.cast_nonneg.mpr ((Fine.geo 0 hzero).2.2 l hl).2.2.2.2.2
  have hm := (Rat.cast_nonneg (K:=ℝ)).mpr (mom_nn k hk)
  have hx := (Rat.cast_nonneg (K:=ℝ)).mpr (mom_nn l hl)
  have hm' := lower_moment hn hk
  have hx' := lower_moment hn hl
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h : (price k l:ℝ) ≤ ∑ p ∈ tile N k, ∑ q ∈ tile N l, reward N k l p q := by
    unfold price
    push_cast
    refine (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul h0' h1' h01 (h00.trans h0')) (Rat.cast_nonneg.mpr hr))
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hm' h1' h01 (hm.trans hm')) (mul_le_mul h0' hx' hx (h00.trans h0')))
        (Rat.cast_nonneg.mpr hs))).trans_eq ?_
    simp only [sum_mul_sum]
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    unfold reward
    ring
  refine (mul_le_mul_of_nonneg_right h hb).trans ?_
  simp only [sum_mul]
  exact sum_le_sum fun p hp => sum_le_sum fun q hq => point hn he hk hl hp hq

#print axioms point
#print axioms rectangle

private theorem total (hn : threshold ≤ N) (he : Even N) :
    0.0000000531955915200 * BE11.base N ≤
      ∑ p ∈ J12a.band N 0, ∑ q ∈ J12a.band N 0, cost N p q := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := (Rat.cast_le (K:=ℝ)).mpr price_total
  push_cast at h
  refine (mul_le_mul_of_nonneg_right h hb).trans ?_
  rw [Fine.split hn hzero,sum_mul]
  refine sum_le_sum fun k hk => ?_
  rw [sum_mul]
  simp_rw [Fine.split hn hzero]
  rw [sum_comm (s:=tile N k)]
  exact sum_le_sum fun l hl => rectangle hn he hk hl

private theorem atom (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) :
    Z13.a p ≤ 1/10^20 := by
  obtain ⟨pr,l,u⟩ := F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hb : p ∈ Article169.BD11.block N ordinary 0.2945 := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr u,pr⟩,fun he => l.not_gt (mem_range.mp (mem_filter.mp he).1)⟩
  have hbig := (Article169.BD11.big hn (by norm_num [ordinary] : 0.01 ≤ ordinary) hb).1
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hbig])

private theorem repeated (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ J12a.band N 0, cost N p p) ≤ 1/10^20 * BE11.base N := by
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc : (∑ p ∈ J12a.band N 0, Z13.a p) ≤ 1 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans
      (by exact_mod_cast (show BL09.width 0 ≤ 1 by decide +kernel))
  simp only [cost,ite_true,← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hb
  refine le_trans (b:=∑ p ∈ J12a.band N 0, (1/10^20:ℝ)*Z13.a p)
    (sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (atom hn hp) (Article169.R66A14.ap hp)) ?_
  rw [← mul_sum]
  linarith only [hc]

/-- A local price on the original unordered pairs. The fictitious p=q
terms have now been removed, and the factor of two is exact. -/
theorem integrated (hn : threshold ≤ N) (he : Even N) :
    0.00000002659779575999 * BE11.base N ≤
      ∑ t ∈ diagonal N, (actual N t + BG08.loss N (rad N) t - old N t) := by
  let S := J12a.band N 0
  have h : (∑ p ∈ S, ∑ q ∈ S, cost N p q) =
      (∑ p ∈ S, cost N p p) + 2 * (∑ t ∈ S.powersetCard 2, balance N t) := by
    rw [← Article169.A96N09.twice S (balance N),← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← add_sum_erase S (cost N p) hp]
    refine congrArg (cost N p p + ·) (sum_congr rfl fun q hq => ?_)
    exact ite_eq_right (mem_erase.mp hq).1.symm
  unfold S balance at h
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  unfold diagonal
  linarith only [h,total hn he,repeated hn he,hb]

private theorem rho_cap (hn : threshold ≤ N) :
    (∑ t ∈ diagonal N, rho t) ≤ 0.017613 := by
  let S := J12a.band N 0
  have h : 2 * (∑ t ∈ S.powersetCard 2, rho t) ≤
      (∑ p ∈ S, Z13.a p) * (∑ q ∈ S, Z13.a q) := by
    rw [← Article169.A96N09.twice S rho,sum_mul_sum]
    refine sum_le_sum fun p hp => ?_
    refine le_trans (b:= ∑ q ∈ S.erase p, Z13.a p * Z13.a q) ?_
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun q hq _ =>
        mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have ht : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    unfold rho
    rw [← Z13.rho_eq ht,Y05.rho,prod_pair hne.symm]
  have hm : (∑ p ∈ S, Z13.a p) ≤ 0.187683 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans
      (by norm_num [BL09.width,List.getD])
  have h0 : 0 ≤ ∑ p ∈ S, Z13.a p := sum_nonneg fun _ hp => Article169.R66A14.ap hp
  change (∑ t ∈ S.powersetCard 2, rho t) ≤ _
  linarith only [h,mul_self_le_mul_self h0 hm]

#print axioms integrated
#print axioms rho_cap

/- Specialize the transport bound to this diagonal's totient weight. -/
section Transfer
open Kernel53 Scheme53 Ideal53 Ux17 Duo55
open A85N12 (Account)
open A94N09 (Admissible support)
open private Article169.Mixed79.mixed_tail Article169.Mixed79.mixed_base from Mixed79
variable {D : Finset ℕ → ℝ}
private theorem transport (a : Account N) (hn : threshold ≤ N) (he : Even N)
    (hw : ∀ t ∈ diagonal N, (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ))
    (hne : ∀ t ∈ diagonal N, 0 < t.card) (hs : ∀ t ∈ diagonal N, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ diagonal N, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hb : ∀ t ∈ diagonal N, |T04.beta (up t) N ordinary (D t)| ≤ 0.00000000000001) :
    (∑ t ∈ diagonal N, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      Ideal53.price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      1.00000000000001 * A85N12.hard a + 6.65e-15 * H N := by
  let K := 29/10^15 * (T09.X N * Q11.density (small N ordinary))
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : (∑ t ∈ diagonal N, K * (1 / (modulus t).totient)) ≤ 6.65e-15 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (rho_cap hn) hK).trans ?_
    unfold K
    linarith only [Bias79.upper hn he,P13.hpos (above hn)]
  have ht := Article169.Mixed79.mixed_tail a.B a.Y hn hne hs D hw up
  have hc := Article169.Mixed79.mixed_base a.B a.Y hne hs hu
  have h : (∑ t ∈ diagonal N, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      Ideal53.price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (∑ t ∈ diagonal N, |Bias79.change N (modulus a.B) a.Y (up t) (D t) (modulus t)|) +
      (∑ t ∈ diagonal N, K * (1 / (modulus t).totient)) +
      0.00000000000001 * ∑ t ∈ diagonal N, |Bias79.rest N (modulus a.B) a.Y (modulus t)| := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun t hmem => ?_
    obtain ⟨_,hte⟩ := hs t hmem
    refine (abs_sub_le _ (Ux17.center (up t) N (modulus t) ordinary (D t)) _).trans
      (add_le_add (A85N12.estimate a hn he (by norm_num [ordinary]) le_rfl
        (T02.eligible_separated hte) (up t) _) ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    have hz : Bias79.rest N (modulus a.B) a.Y (modulus t) = Ux17.E N (modulus t) := by
      rcases a.spec with h|⟨h,_⟩
      · simp [Bias79.rest,Bias79.bias,h]
      exact Bias79.zero_base h (T02.eligible_separated hte)
    rw [hz]
    exact mul_le_mul_of_nonneg_right (hb t hmem) (abs_nonneg _)
  unfold A85N12.hard Bias79.hard
  linarith only [h,hx,ht,hc]

theorem transfer (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ diagonal N, BG08.loss N (rad N) t) ≤ 6.7e-15 * H N := by
  have hs : ∀ t ∈ diagonal N, Admissible N 3.744 t :=
    fun _ h => Article169.A94N09.diag_mem hn h
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hb (t : Finset ℕ) (_ : t ∈ diagonal N) :
      |T04.beta false N ordinary (rad N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have hh := transport (D := rad N)
    a hn he (fun t ht => (support hn (hs t ht)).1)
    (fun t ht => by rw [(hs t ht).1]; decide)
    (fun t ht => (hs t ht).2.1)
    (fun t ht => (support hn (hs t ht)).2)
    (fun _ => false) hb
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  refine hh.trans ?_
  linarith only [ha,hm,P13.hpos (above hn)]

end Transfer
#print axioms transfer

theorem diag_lift (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ diagonal N, old N t) + 3.4317376904e-7 * scale N < BQ16.diag N 0 := by
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have ht := integrated hn he
  rw [sum_sub_distrib,sum_add_distrib] at ht
  have hx : (∑ t ∈ diagonal N, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  linarith only [ht,hx,hb,transfer hn he,scale_ge hn,P13.hpos (above hn)]

/-- Drop-in replacement for A96N09.positive_variation. -/
theorem positive_variation (hn : threshold ≤ N) (he : Even N) :
    3.4317376904e-7 * scale N < A93N09.actualPlus N := by
  have hx : (∑ t ∈ diagonal N, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  have hv : BQ16.diag N 0 - (∑ t ∈ diagonal N, old N t) ≤ A93N09.actualPlus N := by
    rw [← hx,← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_right _ _
  linarith only [hv,diag_lift hn he]

open A90N18 (Y)
open B90N16 (spare)
open Tail90 (tailT)
open Best93 (credit reserve)
open Union92 (liftSum)
open Full96 (savedCredit saved_nn)

open A93N20 (wingGain tailGain)
open B90N16 (tailS)
theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    3.4317376904e-7 * scale N / 3 + A78N17.plus00 N / 3 < credit N - liftSum N / 36 := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have hx : 0 ≤ tailGain N := A93N20.gain_nn _ _
  unfold credit reserve Best93.anchorCredit Best92.reserve
  linarith only [hs,ht,hw,hx,Union92.lift_nn N,A92N16.recovery_nn hn (tailS N) (tailT N),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),Union92.crowded_le hn,
    A92N05.credit_nn hn (E90N02.S N),B90N05.paid_nn N Y,Nat.cast_nonneg (α:=ℝ) (spare N).card,
    (A93N09.sandwich hn he).1,positive_variation hn he]

/-- This version does not spend the measured cross correction or
the increment from cell 0,12. The lift sum has been removed once. -/
theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470980 * H N + 3.4317376904e-7 * scale N / 3 + A78N17.plus00 N / 3 +
      A95N16.earned N + B95N09.extra N + Full96.increment N < (D12 N:ℝ) := by
  linarith only [Full96.signed hn he,credit_floor hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76683164358667856086 * H N + savedCredit N < (D12 N:ℝ) := by
  have h := Full96.signed hn he
  unfold Full96.increment at h
  unfold savedCredit A96N15.remainder
  linarith only [h,credit_floor hn he,A96N16.earned_floor hn he,
    A96N06.cross_lower hn he,scale_ge hn,P13.hpos (above hn)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76683164358667856086 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (saved_nn hn he)) (chen hn he)

theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      ((A95N02.far N).card + B95N09.refund N + savedCredit N -
        2.08659420435669073684 * H N) < (D b170 N:ℝ) := by
  have h := chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,B95N09.two_price hn he,P13.hpos (above hn)]

#print axioms diag_lift
#print axioms positive_variation
#print axioms credit_floor
#print axioms signed
#print axioms chen
#print axioms d12
#print axioms far_margin
theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    0.76683164358667856086 * H N + Full96.savedCredit N < (D12 N:ℝ) := by
  rw [← Nero.e] at hn
  exact chen hn he

#print axioms explicit
end Article169.A97N09
