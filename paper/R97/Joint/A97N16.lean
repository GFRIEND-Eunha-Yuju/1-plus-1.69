import Full96

/-! Integrate an affine lower bound on the increment of the wide-radius
kernel on each rectangle. Both coordinates use local first moments.
Only mixed labels 1 through 10 enter the new price. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 45000000
open scoped Classical
namespace Article169.A97N16
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open A94N09 (step old actual rho scale scale_ge)
open V04 (size)
open private Article169.R66A14.edge Article169.R66A14.ps Article169.R66A14.ap Article169.R66A14.level from R66A14
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.apart from Route60.Q16
open private Article169.B76N06.cross_eq from B76N06
open private Article169.A94N09.cross_mem from A94N09
open private Article169.A95N16.ideal Article169.A95N16.price Article169.A95N16.total_price from A95N16
open private Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17
open private Article169.R66A03.block from R66A03
open private Article169.R66A17.bounds Article169.R66A17.block from R66A17
open private Article169.A96N09.sizes Article169.A96N09.steps Article169.A96N09.recip from A96N09
open private Article169.A94N06.Rect.packed Article169.A94N06.Rect.packed_eq from A94N06
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11
open private Article169.R70A08.c_lower from R70A08
open private Article169.A81N17.upper from A81N17
local notation "ed" => Article169.R66A14.edge
local notation "bl" => Article169.R66A03.block
local notation "keys" => Article169.BQ16.keys
variable {N i j k l p q : ℕ} {a b x : ℝ}

private def upperLog (r : ℚ) : ℚ :=
  Article169.A94N06.Rect.packed ((r-2)/r) + 1/10^7

private theorem log_bound {r : ℚ} (hr : 2 ≤ (r:ℝ)) (hr' : (r:ℝ) ≤ 3.75) :
    log ((r:ℝ)-1) ≤ (upperLog r:ℝ) := by
  let t : ℝ := ((r:ℝ)-2)/r
  have rp : 0 < (r:ℝ) := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr) rp.le
  have hu : t ≤ 7/15 := (div_le_iff₀ rp).mpr (by linarith)
  have he := Real.sum_range_sub_log_div_le (x:=t)
    (by rw [abs_of_nonneg ht]; linarith) 11
  have hid : (1+t)/(1-t) = (r:ℝ)-1 := by
    rw [div_eq_iff (by linarith : (1:ℝ)-t ≠ 0)]
    unfold t
    field_simp
    ring
  rw [hid,abs_of_nonneg ht] at he
  have he' : t ^ (2*11+1) / (1-t^2) ≤ (1:ℝ)/(2*10^7) := by
    refine (div_le_div_of_nonneg_left (pow_nonneg ht _)
      (by norm_num : (0:ℝ) < 1-(7/15:ℝ)^2)
      (sub_le_sub le_rfl (pow_le_pow_left₀ ht hu 2))).trans ?_
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hu _) (by norm_num)).trans ?_
    norm_num
  rw [upperLog,Article169.A94N06.Rect.packed_eq,Article169.BQ11.poly]
  push_cast
  unfold t at he he'
  linarith only [(abs_le.mp he).2,he']

private def B (z : ℝ) := 1 + 1/(z-1) - log (z-1)
private def mean (z : ℝ) := B z / z^2
private def slope (z : ℝ) := ((1/(z-1))^2 + 2*mean z)/z
private def D0 : ℝ := 3.5621448359457 * step

private theorem blower {z : ℝ} (h : 2 ≤ z) (h' : z ≤ 3.75) : 0.35 ≤ B z := by
  have hc : log 2.75 ≤ 1.012 := by
    have hx := Real.sum_range_sub_log_div_le (x := 7/15) (by norm_num) 7
    rw [show (1+7/15:ℝ)/(1-7/15) = 2.75 by norm_num] at hx
    norm_num [sum_range_succ] at hx
    linarith only [(abs_le.mp hx).2]
  unfold B
  linarith only [hc,log_le_log (by linarith : 0 < z-1) (by linarith : z-1 ≤ 2.75),
    one_div_le_one_div_of_le (by linarith : 0 < z-1) (by linarith : z-1 ≤ 2.75)]

private theorem bpos {z : ℝ} (h : 2 ≤ z) (h' : z ≤ 3.75) : 0 ≤ B z :=
  (by norm_num : (0:ℝ) ≤ 0.35).trans (blower h h')

private theorem slope_nn {z : ℝ} (h : 2 ≤ z) (h' : z ≤ 3.75) :
    0 ≤ slope z := by
  have hp := bpos h h'
  have hz : 0 < z := by linarith
  unfold slope mean
  positivity

/-- Supporting line of the increment at an arbitrary interior centre.
Both reciprocal estimates have equality at u = z. -/
private theorem tangent {z s u : ℝ} (hz : 2 ≤ z) (hz' : z ≤ 3.75)
    (hs : 2 ≤ s) (hu : s ≤ u) :
    (mean z + slope z*(z-u))*u ≤ 1/(u-1) - log (s-1)/s := by
  have zp : 0 < z := by linarith
  have hp : 0 < z-1 := by linarith
  have sp : 0 < s := by linarith
  have up : 0 < u := by linarith
  have hb := bpos hz hz'
  have hx : log (s-1)/s ≤ 1/(z-1) - B z/u := by
    refine le_trans ?_ (sub_le_sub le_rfl (div_le_div_of_nonneg_left hb sp hu))
    have hh := log_le_sub_one_of_pos (div_pos (by linarith : 0 < s-1) hp)
    rw [log_div (by linarith : s-1 ≠ 0) hp.ne',div_eq_inv_mul] at hh
    rw [div_le_iff₀ sp,sub_mul,div_mul_cancel₀ _ sp.ne',B,one_div]
    linarith only [hh]
  have h1 := Article169.A96N09.recip (1/(z-1)) (by linarith : 0 < u-1)
  have h2 := mul_le_mul_of_nonneg_left (Article169.A96N09.recip (1/z) up) hb
  have h3 := mul_nonneg (slope_nn hz hz') (sq_nonneg (z-u))
  rw [mul_one_div (B z) u] at h2
  have heq : (mean z + slope z*(z-u))*u + slope z*(z-u)^2 =
      (2*(1/(z-1)) - (1/(z-1))^2*(u-1)) - 1/(z-1) +
        B z * (2*(1/z) - (1/z)^2*u) := by
    unfold slope mean
    field_simp
    ring
  linarith only [heq,h1,h2,h3,hx]

private theorem increment {s z : ℝ} (hz : 2 ≤ z) (hz' : z ≤ 3.75)
    (hl : 2 ≤ s) (hu : s+step ≤ 3.75) :
    buchstabf cBuchstab s + D0 * (mean z + slope z * (z-(s+step))) ≤
      buchstabf cBuchstab (s+step) := by
  have hd : 0 < step := by norm_num [step]
  have hs : 0 < s := by linarith
  have ht : 0 < s + step := by linarith
  have ha : 0 < s - 1 := by linarith
  have hb' : 0 < s+step-1 := by linarith
  by_cases hk : 0 ≤ mean z + slope z * (z-(s+step))
  · have h := tangent hz hz' hl (le_add_of_nonneg_right hd.le)
    have he := one_sub_inv_le_log_of_pos (div_pos hb' ha)
    rw [log_div hb'.ne' ha.ne',inv_div,
      show 1 - (s-1)/(s+step-1) = step/(s+step-1) by field_simp; ring] at he
    have hx : (mean z + slope z * (z-(s+step)))*(s+step)*step ≤
        log (s+step-1) - log (s-1) - log (s-1)/s*step := by
      have h' := mul_le_mul_of_nonneg_right h hd.le
      rw [sub_mul,one_div_mul_eq_div] at h'
      exact h'.trans (sub_le_sub he le_rfl)
    have hc := mul_le_mul Article169.R70A08.c_lower hx
      (mul_nonneg (mul_nonneg hk ht.le) hd.le) (by linarith only [Article169.R70A08.c_lower])
    rw [buchstabf_eq_on_2_4 _ hl (by linarith),
        buchstabf_eq_on_2_4 _ (by linarith) (by linarith),le_div_iff₀ ht]
    rw [show (cBuchstab * log (s-1) / s + D0 * (mean z + slope z * (z-(s+step)))) * (s + step) =
      cBuchstab * log (s-1) + cBuchstab * (log (s-1) / s * step) +
      D0 * (mean z + slope z * (z-(s+step)))*(s+step) by field_simp]
    unfold D0
    linarith only [hc]
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (by unfold D0; positivity) (le_of_not_ge hk))).trans
      (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs) (Set.mem_Ioi.mpr ht)
      (le_add_of_nonneg_right hd.le))

/- The partition, mass and original mixed-label geometry follow A96N16.
The local tail sum extends the band argument of A96N09. -/
private def n : ℕ := 28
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

private def disp (N i l p : ℕ) := size N p - (pt i l:ℝ)
private def moment (i l : ℕ) : ℚ :=
  (pt i (l+1)-pt i l) * (0.499995 * (pt i (l+1)-pt i l) / pt i (l+1) - 2 / 10^12)

private theorem lo (hn : threshold ≤ N) (hp : p ∈ strip N i l) :
    (pt i l:ℝ) ≤ size N p :=
  (Article169.R66A17.bounds hn (a:=(pt i l:ℝ)) (b:=(pt i (l+1):ℝ)) (mem_filter.mp hp).1).2.1

private theorem tail (hn : threshold ≤ N) (hi : i ∈ range 11) (hl : l ∈ range n)
    (ha : 0.01 ≤ a) (ha' : a = (pt i l:ℝ)) (hb : b = (pt i (l+1):ℝ))
    (hx : a ≤ x) (hu : x ≤ b) (hb' : b ≤ 1) :
    (b-x)/b - 2/10^12 ≤
      ∑ p ∈ (strip N i l).filter (fun p => x ≤ size N p), Z13.a p := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have x0 : 0 < x := by linarith
  have b0 := x0.trans_le hu
  have h := one_sub_inv_le_log_of_pos (div_pos b0 x0)
  rw [inv_div] at h
  have hlog : (b-x)/b ≤ log (b/x) := by rw [sub_div,div_self b0.ne']; exact h
  refine (sub_le_sub hlog (le_refl _)).trans ((BD11.interval_lower hn (ha.trans hx) hu hb').trans ?_)
  change (∑ p ∈ (primes (Cut.z N b) \ primes (Cut.z N x)).filter (fun p => ¬p ∣ N), Z13.a p) ≤ _
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => Article169.R66A14.ap (inside hn hi hl (mem_filter.mp hp).1))
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨ht,hl⟩ := mem_sdiff.mp hp
  have pr := (mem_filter.mp ht).2
  have hz : Cut.z N x ≤ p := le_of_not_gt fun h => hl (mem_filter.mpr ⟨mem_range.mpr h,pr⟩)
  refine mem_filter.mpr ⟨?_,?_⟩
  · unfold strip
    rw [← ha',← hb]
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht, fun h => hl (Nat.primesBelow_mono
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hx)) h)⟩,hd⟩
  rw [V04.size,le_div_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
  exact log_le_log (by positivity) (Nat.ceil_le.mp hz)

/-- Apply the lower-tail sum on each strip before forming a rectangle. -/
private theorem band_moment (hn : threshold ≤ N) (hi : i ∈ range 11) (hl : l ∈ range n) :
    (moment i l:ℝ) ≤ ∑ p ∈ strip N i l, disp N i l p * Z13.a p := by
  let a : ℝ := pt i l
  let b : ℝ := pt i (l+1)
  let d := (b-a)/100000
  obtain ⟨ha,_,hab,_,hb,_⟩ := (geo i hi).2.2 l hl
  have ha' : 0.01 ≤ a := by simpa [a] using ((Rat.cast_le (K:=ℝ)).mpr ha)
  have hab' : a ≤ b := Rat.cast_le.mpr hab
  have hb' : b ≤ 1 := by unfold b; exact_mod_cast hb
  have hd : 0 ≤ d := by unfold d; linarith
  have e : (∑ k ∈ range 100000, (k:ℝ)) = 4999950000 := by
    rw [← Nat.cast_sum,sum_range_id]
    norm_num
  have he : (moment i l:ℝ) =
      ∑ k ∈ range 100000, d * ((b-(a+((k:ℝ)+1)*d))/b - 2/10^12) := by
    rw [← mul_sum,sum_sub_distrib,← sum_div,sum_sub_distrib,sum_add_distrib,
      ← sum_mul,sum_add_distrib,e]
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
    unfold moment
    push_cast
    unfold d a b
    ring
  rw [he]
  refine le_trans (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (tail (i:=i) hn hi hl ha' rfl (show b = _ by rfl)
      (x:=a+((k:ℝ)+1)*d) (le_add_of_nonneg_right (by positivity)) ?_ hb') hd) ?_
  · have hu : (k:ℝ)+1 ≤ 100000 := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
    linarith only [mul_le_mul_of_nonneg_right hu hd,show 100000*d=b-a by unfold d;ring]
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  have h := mul_le_mul_of_nonneg_right (Article169.A96N09.steps (lo hn hp) hd 100000) (Article169.R66A14.ap (inside hn hi hl hp))
  rw [sum_mul] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro k _
  change d * (if a + ((k:ℝ)+1)*d ≤ size N p then Z13.a p else 0) ≤
    (if a + ((k:ℝ)+1)*d ≤ size N p then d else 0) * Z13.a p
  split <;> simp

/- The centre is a displacement: the lower first moment divided by
the lower mass. Nonnegative intercept and slope allow both lower
bounds to be inserted independently in rectangle. -/
private def centre (i k : ℕ) : ℚ := moment i k / mu i k
private def z (j k l : ℕ) : ℚ :=
  (0.499899999999 - (pt 0 k + pt j l + (centre 0 k + centre j l)))*11.49

private theorem centers : ∀ i ∈ range 11, ∀ k ∈ range n,
    0 < mu i k ∧ 0 ≤ centre i k ∧ pt i k + centre i k ≤ pt i (k+1) := by decide +kernel

private theorem limits : ∀ j ∈ Ico 1 11, 0.105 + ed (j+1) ≤ 0.325 ∧
    (0.499899999999 - (ed 0 + ed j))*11.49 ≤ 3.75 := by decide +kernel

private def rate (j k l : ℕ) : ℚ :=
  let w := z j k l
  3.5621448359457 * 0.00001148998851 * ((1+1/(w-1)-upperLog w)/w^2)

private def ticket (j k l : ℕ) : ℚ :=
  (⌊rate j k l * (mu 0 k * mu j l) * 10^24⌋:ℚ) / 10^24

def bump (j : ℕ) := ∑ k ∈ range n, ∑ l ∈ range n, ticket j k l

private theorem middle (hj : j ∈ Ico 1 11) (hk : k ∈ range n) (hl : l ∈ range n) :
    2 ≤ (z j k l:ℝ) ∧ (z j k l:ℝ) ≤ 3.75 := by
  have hi := mem_range.mpr (mem_Ico.mp hj).2
  have h0 : 0 ∈ range 11 := by decide
  have e : ed 1 = 0.105 := by decide +kernel
  have h : 2 ≤ z j k l ∧ z j k l ≤ 3.75 := by
    obtain ⟨_,pl,_,pr,_⟩ := (geo 0 h0).2.2 k hk
    obtain ⟨_,ql,_,qr,_⟩ := (geo j hi).2.2 l hl
    obtain ⟨_,pa,pb⟩ := centers 0 h0 k hk
    obtain ⟨_,qa,qb⟩ := centers j hi l hl
    unfold z
    constructor
    · linarith only [e,pr,qr,pb,qb,(limits j hj).1]
    · linarith only [pl,ql,pa,qa,(limits j hj).2]
  exact ⟨by exact_mod_cast h.1,by simpa using (Rat.cast_le (K:=ℝ)).mpr h.2⟩

private theorem small : ∀ i ∈ range 11, ∀ k ∈ range n, centre i k ≤ 0.0015 := by
  decide +kernel

private def R (j k l : ℕ) : ℝ :=
  D0 * (mean (z j k l) - slope (z j k l) * (11.49 * ((centre 0 k:ℝ) + centre j l)))
private def S (j k l : ℕ) : ℝ := D0 * slope (z j k l) * 11.49
private def reward (N j k l p q : ℕ) :=
  (R j k l + S j k l * (disp N 0 k p + disp N j l q)) * (Z13.a p * Z13.a q)

private theorem nonneg (hj : j ∈ Ico 1 11) (hk : k ∈ range n) (hl : l ∈ range n) :
    0 ≤ R j k l ∧ 0 ≤ S j k l := by
  obtain ⟨hz,hz'⟩ := middle hj hk hl
  have hsp := slope_nn hz hz'
  have hd : 0 ≤ D0 := by norm_num [D0,step]
  refine ⟨mul_nonneg hd (sub_nonneg.mpr ?_),mul_nonneg (mul_nonneg hd hsp) (by norm_num)⟩
  have h1 := (Rat.cast_le (K:=ℝ)).mpr (small 0 (by decide) k hk)
  have h2 := (Rat.cast_le (K:=ℝ)).mpr (small j (mem_range.mpr (mem_Ico.mp hj).2) l hl)
  push_cast at h1 h2
  refine (mul_le_mul_of_nonneg_left (by linarith only [h1,h2] :
      11.49 * ((centre 0 k:ℝ) + centre j l) ≤ 0.04) hsp).trans ?_
  generalize (z j k l:ℝ) = w at *
  have hw : 0 < w := by linarith
  have hm : 0.024 ≤ mean w := by
    rw [mean,le_div_iff₀ (by positivity : 0 < w^2)]
    linarith only [blower hz hz',pow_le_pow_left₀ hw.le hz' 2]
  have hu : slope w ≤ (1+2*mean w)/2 := by
    unfold slope
    rw [div_le_iff₀ hw]
    have hq : 1/(w-1) ≤ 1 := (div_le_iff₀ (by linarith : 0 < w-1)).mpr (by linarith)
    have hv := pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith : 0 ≤ w-1)) hq 2
    nlinarith only [hv,mul_nonneg (by linarith : 0 ≤ (1+2*mean w)) (by linarith : 0 ≤ w-2)]
  linarith only [hm,hu]

private theorem at_center (hj : j ∈ Ico 1 11) (hk : k ∈ range n) (hl : l ∈ range n) :
    (ticket j k l:ℝ) ≤ R j k l * ((mu 0 k:ℝ) * mu j l) +
      S j k l * ((moment 0 k:ℝ) * mu j l + (mu 0 k:ℝ) * moment j l) := by
  have ht : ticket j k l ≤ rate j k l * (mu 0 k * mu j l) := by
    rw [ticket,div_le_iff₀ (by norm_num)]
    exact Int.floor_le _
  refine ((Rat.cast_le (K:=ℝ)).mpr ht).trans ?_
  obtain ⟨hz,hz'⟩ := middle hj hk hl
  have hp : 0 < (mu 0 k:ℝ) := Rat.cast_pos.mpr (centers 0 (by decide) k hk).1
  have hq : 0 < (mu j l:ℝ) := Rat.cast_pos.mpr (centers j (mem_range.mpr (mem_Ico.mp hj).2) l hl).1
  have hrate : (rate j k l:ℝ) ≤ D0 * mean (z j k l) := by
    unfold rate
    dsimp only
    push_cast
    unfold D0 step mean B
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sub_le_sub le_rfl (log_bound hz hz')) (sq_nonneg _)) (by norm_num)
  rw [Rat.cast_mul,Rat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hrate (mul_pos hp hq).le).trans_eq ?_
  unfold R S centre
  push_cast
  field_simp
  ring

private theorem rectangle (hn : threshold ≤ N) (hj : j ∈ Ico 1 11)
    (hk : k ∈ range n) (hl : l ∈ range n) :
    (ticket j k l:ℝ) ≤ ∑ p ∈ strip N 0 k, ∑ q ∈ strip N j l, reward N j k l p q := by
  have hi := mem_range.mpr (mem_Ico.mp hj).2
  have h0 : 0 ∈ range 11 := by decide
  have hp : 0 ≤ (mu 0 k:ℝ) := Rat.cast_nonneg.mpr (centers 0 h0 k hk).1.le
  have hq : 0 ≤ (mu j l:ℝ) := Rat.cast_nonneg.mpr (centers j hi l hl).1.le
  have hm : 0 ≤ (moment 0 k:ℝ) := by
    have hh := (centers 0 h0 k hk)
    apply Rat.cast_nonneg.mpr
    have hc := hh.2.1
    unfold centre at hc
    simpa using (le_div_iff₀ hh.1).mp hc
  have hx : 0 ≤ (moment j l:ℝ) := by
    have hh := (centers j hi l hl)
    apply Rat.cast_nonneg.mpr
    have hc := hh.2.1
    unfold centre at hc
    simpa using (le_div_iff₀ hh.1).mp hc
  have h0' := mass hn h0 hk
  have h1' := mass hn hi hl
  have hm' := band_moment hn h0 hk
  have hx' := band_moment hn hi hl
  obtain ⟨hr,hs⟩ := nonneg hj hk hl
  refine (at_center hj hk hl).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul h0' h1' hq (hp.trans h0')) hr)
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hm' h1' hq (hm.trans hm')) (mul_le_mul h0' hx' hx (hp.trans h0')))
      hs)).trans_eq ?_)
  simp only [sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  unfold reward
  ring

set_option maxHeartbeats 180000000 in
theorem total_bump : 0.000000787262207088534853 ≤ (∑ i ∈ range 10, bump (i+1)) := by
  decide +kernel

private def balance (N : ℕ) (t : Finset ℕ) :=
  actual N t + BG08.loss N (A92N11.rad N) t - old N t

private theorem point (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11)
    (hk : k ∈ range n) (hl : l ∈ range n) (hp : p ∈ strip N 0 k) (hq : q ∈ strip N j l) :
    reward N j k l p q * BE11.base N ≤ balance N {p,q} := by
  have hp' := inside hn (by decide : 0 ∈ range 11) hk hp
  have hq' := inside hn (mem_range.mpr (mem_Ico.mp hj).2) hl hq
  have hpq := Article169.BQ16.apart (by have := (mem_Ico.mp hj).1; omega : 0 ≠ j) hp' hq'
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  let v := size N p + size N q
  let s := (0.499899-v)*11.49
  have hm : (N:ℝ)^v = modulus {p,q} := by
    unfold v
    rw [rpow_add hN,Article169.R66A14.ps hn hp',Article169.R66A14.ps hn hq',
      modulus,prod_pair hpq,Nat.cast_mul]
  have hu' := (Rat.cast_le (K:=ℝ)).mpr (limits j hj).1
  have hl' := (Rat.cast_le (K:=ℝ)).mpr (limits j hj).2
  push_cast at hu' hl'
  have hv : v ≤ 0.325 := by
    unfold v
    linarith only [hu',(BM19.band_size hp').2,Article169.A81N17.upper (mem_Ico.mp hj).2 hq']
  have hs : 2 ≤ s := by unfold s; linarith only [hv]
  have hu : s+step ≤ 3.75 := by
    unfold s v step
    linarith only [hl',Article169.A96N09.sizes hn (by decide : 0 < 11) hp',
      Article169.A96N09.sizes hn (mem_Ico.mp hj).2 hq']
  obtain ⟨hz,hz'⟩ := middle hj hk hl
  have hd : R j k l + S j k l * (disp N 0 k p + disp N j l q) =
      D0 * (mean (z j k l) + slope (z j k l) * ((z j k l:ℝ)-(s+step))) := by
    have e : (z j k l:ℝ)-(s+step) =
        11.49*(disp N 0 k p + disp N j l q - ((centre 0 k:ℝ)+centre j l)) := by
      unfold z s v step disp
      push_cast
      ring
    rw [e]
    unfold R S
    ring
  have hi : Kernel53.factor false N ordinary (BE07.radius N {p,q}) +
      (R j k l + S j k l * (disp N 0 k p + disp N j l q)) ≤
      Kernel53.factor false N ordinary (A92N11.rad N {p,q}) := by
    have h := (Article169.R66A14.level hn hm rfl (one_le_two.trans hs)).2
    simp only [Kernel53.factor,Bool.false_eq_true,ite_false,h,(A94N09.wide_level hn hm hv).2,hd]
    rw [sub_add_eq_add_sub]
    exact sub_le_sub (increment hz hz' hs hu) le_rfl
  have hbase : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hbase)
    (show 0 ≤ rho {p,q} by unfold rho; positivity)
  have hw : Z13.a p * Z13.a q = rho {p,q} := by
    have ht : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp').1).1,(Prime55.facts hn (mem_filter.mp hq').1).1]
    unfold rho
    rw [← Z13.rho_eq ht,Y05.rho,prod_pair hpq]
  rw [balance,le_sub_iff_add_le']
  refine le_trans (b:=Ideal53.price false N (modulus {p,q}) ordinary (A92N11.rad N {p,q})
    (T09.X N)) ?_ (le_trans ?_ (add_le_add
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus {p,q}) (A92N11.rad N {p,q})).1 le_rfl))
  · unfold reward
    rw [hw]
    unfold old Ideal53.price BE11.base rho
    unfold BE11.base rho at h
    convert h using 1 <;> ring
  rw [BG08.loss,← sub_le_iff_le_add',abs_sub_comm]
  exact le_abs_self _

def loss (N j : ℕ) := ∑ t ∈ keys N 0 j, BG08.loss N (A92N11.rad N) t

theorem cross_gain (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11) :
    (∑ t ∈ keys N 0 j, old N t) + (bump j:ℝ) * BE11.base N ≤
      BQ16.cross N 0 j + loss N j := by
  obtain ⟨hjl,hju⟩ := mem_Ico.mp hj
  have hh : (bump j:ℝ) * BE11.base N ≤ ∑ t ∈ keys N 0 j, balance N t := by
    rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject (by omega : 0 ≠ j) N),
      sum_product,split hn (by decide : 0 ∈ range 11)]
    unfold bump
    rw [Rat.cast_sum,sum_mul]
    refine sum_le_sum fun k hk => ?_
    rw [Rat.cast_sum,sum_mul]
    simp_rw [split hn (mem_range.mpr hju)]
    rw [sum_comm (s:=strip N 0 k)]
    refine sum_le_sum fun l hl => ?_
    have hb : 0 ≤ BE11.base N :=
      mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
    refine (mul_le_mul_of_nonneg_right (rectangle hn hj hk hl) hb).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun p hp => by
      rw [sum_mul]
      exact sum_le_sum fun q hq => point hn he hj hk hl hp hq
  unfold balance at hh
  rw [sum_sub_distrib,sum_add_distrib] at hh
  rw [Article169.B76N06.cross_eq (by decide : 0 < 12) (by omega : j < 12) (by omega)]
  exact le_sub_iff_add_le'.mp hh

/-- Different labels give disjoint sets of unordered two-prime keys.
The ten full bands pay a single AP charge. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ range 10, loss N (i+1)) ≤ 4.902e-12 * H N := by
  let K := fun i => keys N 0 (i+1)
  have hd : Set.PairwiseDisjoint (↑(range 10) : Set ℕ) K := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro t hi hj
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨r,s⟩,hy,heq⟩ := mem_image.mp hj
    obtain ⟨_,hq⟩ := mem_product.mp hx
    obtain ⟨hr,hs⟩ := mem_product.mp hy
    change ({r,s} : Finset ℕ) = {p,q} at heq
    have hm : q ∈ ({r,s} : Finset ℕ) := heq.symm ▸ mem_insert_of_mem (mem_singleton_self q)
    rcases mem_insert.mp hm with h|h
    · exact Article169.BQ16.apart (by omega : i+1 ≠ 0) hq hr h
    · exact Article169.BQ16.apart (by omega : i+1 ≠ j+1) hq hs (mem_singleton.mp h)
  unfold loss
  rw [← sum_biUnion hd]
  apply A94N09.transfer (u:=3.75) hn he
  intro t ht
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
  have hj : i+1 ∈ Ico 1 11 := mem_Ico.mpr ⟨by omega,by have := mem_range.mp hi; omega⟩
  obtain ⟨ha,hb,v,hv,hc,hf⟩ := Article169.A94N09.cross_mem hn hj ht
  refine ⟨ha,hb,v,hv,hc,hf.trans ?_⟩
  have h := (Rat.cast_le (K:=ℝ)).mpr (limits (i+1) hj).2
  rw [show ed 0 = 100/1149 by decide +kernel] at h
  unfold A94N09.endpoint
  push_cast at h ⊢
  linarith only [h]

theorem ten (hn : threshold ≤ N) (he : Even N) :
    0.0995677503878459151917 * BE11.base N + 0.00001015751892249959148 * scale N <
      ∑ i ∈ range 10, BQ16.cross N 0 (i+1) := by
  have h : (∑ i ∈ range 10, ((Article169.A95N16.price (i+1):ℝ) * Article169.Next75A17.base N +
      (bump (i+1):ℝ) * BE11.base N)) ≤
      ∑ i ∈ range 10, (BQ16.cross N 0 (i+1) + loss N (i+1)) := by
    refine sum_le_sum fun i hi ↦ ?_
    have hj : i+1 ∈ Ico 1 11 := mem_Ico.mpr ⟨by omega,by have := mem_range.mp hi; omega⟩
    exact (add_le_add (Article169.A95N16.ideal hn he hj) le_rfl).trans (cross_gain hn he hj)
  rw [sum_add_distrib,← sum_mul,← sum_mul,← Rat.cast_sum,← Rat.cast_sum,Article169.A95N16.total_price,
    show ((1.2846568490578194:ℚ):ℝ) = 1.2846568490578194 by norm_num,
    sum_add_distrib] at h
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc := (Rat.cast_le (K:=ℝ)).mpr total_bump
  rw [show ((0.000000787262207088534853:ℚ):ℝ) = 0.000000787262207088534853 by norm_num] at hc
  have hd : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hx : 12.9023388 * Article169.Next75A17.base N = BE11.base N := Article169.Next75A17.base_id N
  linarith only [h,hx,joint hn he,mul_le_mul_of_nonneg_right hc hb,hb,hd,scale_ge hn,P13.hpos (above hn)]

/-- Direct replacement for A96N16.earned_floor, on exactly the same ten
labels. This uses neither the diagonal nor labels 11 and 12. -/
theorem earned_floor (hn : threshold ≤ N) (he : Even N) :
    0.00000169291982041659858 * scale N < A95N16.earned N := by
  unfold A95N16.earned
  linarith only [ten hn he]

/-- Substitute the new floor in Full96.signed once, retaining savedCredit. -/
theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76683167734836271154858 * H N + Full96.savedCredit N +
      0.00025139290760186914858 * (H N / log N) < (D12 N:ℝ) := by
  have h := Full96.signed hn he
  unfold Full96.increment at h
  unfold Full96.savedCredit A96N15.remainder
  have hc := Full96.credit_floor hn he
  have hf := earned_floor hn he
  have hx := A96N06.cross_lower hn he
  unfold scale at hc hf hx
  have hp := P13.hpos (above hn)
  linarith only [h,hc,hf,hx,hp,div_nonneg hp.le (log_natCast_nonneg N)]

/-- Same output form as Full96.chen for downstream substitutions. -/
theorem chen_saved (hn : threshold ≤ N) (he : Even N) :
    0.76683167734836271154858 * H N + Full96.savedCredit N < (D12 N:ℝ) := by
  linarith only [chen hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.76683167734836271154858 * H N < (D12 N:ℝ) := by
  linarith only [chen hn he,Full96.saved_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      ((A95N02.far N).card + B95N09.refund N + Full96.savedCredit N +
        0.00025139290760186914858 * (H N / log N) - 2.086594170595006586147940357660792 * H N) < (D b170 N:ℝ) := by
  have h := chen hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,B95N09.two_price hn he,P13.hpos (above hn)]

#print axioms increment
#print axioms cross_gain
#print axioms total_bump
#print axioms joint
#print axioms ten
#print axioms earned_floor
#print axioms chen
#print axioms chen_saved
#print axioms d12
#print axioms far_margin

theorem log_cut :
    log ((1-0.47605494847939439097142161)/0.47605494847939439097142161) ≤
      0.09585352976129533870849006 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.47605494847939439097142161) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem log_pos_cut :
    log ((1-0.47605484124907697685814004)/0.47605484124907697685814004) ≤
      0.09585395966854533874915369 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.47605484124907697685814004) (by norm_num) 12
  norm_num [sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem count (hn : threshold ≤ N) (he : Even N) :
    (0.000003439258 + 0.000000000000000000347003) * H N +
      A90N09.refund N 0.47605494847939439097142161 / 2 < (D 0.9085970887553505114 N:ℝ) := by
  have h : 0.76683167734836271154858 * H N < (D12 N:ℝ) := by
    exact d12 hn he
  rw [P01.split 0.9085970887553505114,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.9085970887553505114)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_cut
  linarith only [h,hu,P13.hpos (above hn)]

theorem count_pos (hn : threshold ≤ N) (he : Even N) :
    0.000000000000000000021687 * H N < (D 0.9085966981429586901 N:ℝ) := by
  have h : 0.76683167734836271154858 * H N < (D12 N:ℝ) := by
    exact d12 hn he
  rw [P01.split 0.9085966981429586901,Nat.cast_add] at h
  have hu := A90N09.bad_with_refund hn he (b:=0.9085966981429586901)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) log_pos_cut
  linarith only [h,hu,P13.hpos (above hn),A90N09.refund_nn hn 0.47605484124907697685814004]

theorem explicit_count (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N <
      (GoldbachBelowTwo.D 0.9085970887553505114 N:ℝ) := by
  rw [← Nero.e] at hn
  rw [← Nero.d,← Nero.h]
  linarith only [count hn he,P13.hpos (above hn),
    A90N09.refund_nn hn 0.47605494847939439097142161]

theorem positive_exponent (N : ℕ) (he : Even N)
    (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    GoldbachBelowTwo.LiLiu 0.9085966981429586901 N := by
  rw [← Nero.e] at hn
  exact Chen89.standard hn (by norm_num) (count_pos hn he)

#print axioms explicit_count
#print axioms positive_exponent
end Article169.A97N16
