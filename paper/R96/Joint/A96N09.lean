import B95N09

/-! A lower first moment of the logarithmic location inside each prime
band. A tangent bound applied before transfer then prices both coordinates
of each mixed pair. The triangular eleventh cell is left unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.A96N09
open Finset Real Sift Charge55
open A94N09 (old actual rho step envelope wt endpoint scale scale_ge)
open V04 (size)
open private Article169.R66A14.edge Article169.R66A14.ps Article169.R66A14.ap from R66A14
open private Article169.A94N09.cross_mem from A94N09
open private Article169.A81N17.upper from A81N17
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.apart from Route60.Q16
open private Article169.B76N06.cross_eq from B76N06
open private Article169.A95N16.ideal Article169.A95N16.price Article169.A95N16.total_price from A95N16
open private Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17
local notation "ed" => Article169.R66A14.edge
local notation "keys" => Article169.BQ16.keys
variable {N i j p q : ℕ} {a b x d : ℝ}

private theorem steps (hx : a ≤ x) (hd : 0 ≤ d) (n : ℕ) :
    (∑ k ∈ range n, if a + ((k:ℝ)+1)*d ≤ x then d else 0) ≤ x-a := by
  induction n with
  | zero => simpa using sub_nonneg.mpr hx
  | succ n ih =>
    rw [sum_range_succ]
    split
    · rename_i h
      have hu : (∑ k ∈ range n, if a + ((k:ℝ)+1)*d ≤ x then d else 0) ≤ (n:ℝ)*d := by
        simpa only [sum_const,card_range,nsmul_eq_mul] using (sum_le_sum (s:=range n) (g:=fun _ => d)
          (f:=fun k : ℕ => if a + ((k:ℝ)+1)*d ≤ x then d else 0) (fun k _ => by split <;> first | rfl | assumption))
      linarith only [hu,h]
    · simpa using ih

private def disp (N i p : ℕ) := size N p - (ed i:ℝ)
private def moment (i : ℕ) : ℚ :=
  (ed (i+1) - ed i) * (0.4995 * (ed (i+1) - ed i) / ed (i+1) - 2 / 10^12)

private theorem geometry : ∀ i ∈ range 11,
    0.01 ≤ ed i ∧ ed i ≤ ed (i+1) ∧ ed (i+1) ≤ 1 ∧ 0 ≤ moment i ∧ 0 ≤ wt i := by
  decide +kernel

private theorem sizes (hn : threshold ≤ N) (hi : i < 11) (hp : p ∈ J12a.band N i) :
    (ed i:ℝ) ≤ size N p := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have pr := (Prime55.facts hn (mem_filter.mp hp).1).1
  rw [BD11.band_eq hn (by omega : i < 16)] at hp
  have h := (mem_sdiff.mp (mem_filter.mp hp).1).2
  have hz : Cut.z N (Range52.edge i) ≤ p := le_of_not_gt fun ht =>
    h (mem_filter.mpr ⟨mem_range.mpr ht,pr⟩)
  rw [V04.size,le_div_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
  exact log_le_log (by positivity) (Nat.ceil_le.mp hz)

private theorem tail (hn : threshold ≤ N) (hi : i < 11)
    (ha : 0.01 ≤ a) (ha' : a = (ed i:ℝ)) (hb : b = (ed (i+1):ℝ))
    (hx : a ≤ x) (hu : x ≤ b) (hb' : b ≤ 1) :
    (b-x)/b - 2/10^12 ≤
      ∑ p ∈ (J12a.band N i).filter (fun p => x ≤ size N p), Z13.a p := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have x0 : 0 < x := by linarith
  have b0 := x0.trans_le hu
  have h := one_sub_inv_le_log_of_pos (div_pos b0 x0)
  rw [inv_div] at h
  have hl : (b-x)/b ≤ log (b/x) := by rw [sub_div,div_self b0.ne']; exact h
  refine (sub_le_sub hl (le_refl _)).trans ((BD11.interval_lower hn (ha.trans hx) hu hb').trans ?_)
  change (∑ p ∈ (primes (Cut.z N b) \ primes (Cut.z N x)).filter (fun p => ¬p ∣ N), Z13.a p) ≤ _
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => Article169.R66A14.ap (mem_filter.mp hp).1)
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨ht,hl⟩ := mem_sdiff.mp hp
  have pr := (mem_filter.mp ht).2
  have hz : Cut.z N x ≤ p := le_of_not_gt fun h => hl (mem_filter.mpr ⟨mem_range.mpr h,pr⟩)
  refine mem_filter.mpr ⟨?_,?_⟩
  · rw [BD11.band_eq hn (by omega : i < 16)]
    have ha0 : a = Range52.edge i := ha'
    have hb0 : b = Range52.edge (i+1) := hb
    rw [← ha0,← hb0]
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht, fun h => hl (Nat.primesBelow_mono
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hx)) h)⟩,hd⟩
  rw [V04.size,le_div_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
  exact log_le_log (by positivity) (Nat.ceil_le.mp hz)

theorem band_moment (hn : threshold ≤ N) (hi : i < 11) :
    (moment i:ℝ) ≤ ∑ p ∈ J12a.band N i, disp N i p * Z13.a p := by
  let a : ℝ := ed i
  let b : ℝ := ed (i+1)
  let d := (b-a)/1000
  obtain ⟨ha,hab,hb,_⟩ := geometry i (mem_range.mpr hi)
  have ha' : 0.01 ≤ a := by simpa [a] using ((Rat.cast_le (K:=ℝ)).mpr ha)
  have hab' : a ≤ b := Rat.cast_le.mpr hab
  have hb' : b ≤ 1 := by unfold b; exact_mod_cast hb
  have hd : 0 ≤ d := by unfold d; linarith
  have e : (∑ k ∈ range 1000, (k:ℝ)) = 499500 := by
    rw [← Nat.cast_sum,sum_range_id]
    norm_num
  have he : (moment i:ℝ) =
      ∑ k ∈ range 1000, d * ((b-(a+((k:ℝ)+1)*d))/b - 2/10^12) := by
    rw [← mul_sum,sum_sub_distrib,← sum_div,sum_sub_distrib,sum_add_distrib,
      ← sum_mul,sum_add_distrib,e]
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
    unfold moment
    push_cast
    unfold d a b
    ring
  rw [he]
  refine le_trans (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (tail (i:=i) hn hi ha' rfl (show b = _ by rfl)
      (x:=a+((k:ℝ)+1)*d) (le_add_of_nonneg_right (by positivity)) ?_ hb') hd) ?_
  · have hu : (k:ℝ)+1 ≤ 1000 := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
    linarith only [mul_le_mul_of_nonneg_right hu hd,show 1000*d=b-a by unfold d;ring]
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  have h := mul_le_mul_of_nonneg_right (steps (sizes hn hi hp) hd 1000) (Article169.R66A14.ap hp)
  rw [sum_mul] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro k _
  change d * (if a + ((k:ℝ)+1)*d ≤ size N p then Z13.a p else 0) ≤
    (if a + ((k:ℝ)+1)*d ≤ size N p then d else 0) * Z13.a p
  split <;> simp

#print axioms band_moment

/- The log envelope has three branches. Linearize both reciprocal
terms at a point near the mean, chosen separately in each rectangle. -/
private def A (j : ℕ) : ℚ := if j ≤ 1 then 4/11 else if j ≤ 5 then 1/2 else 2/3
private def B (j : ℕ) : ℚ := if j ≤ 1 then 0.3516 else if j ≤ 5 then 0.8068 else 1.2612
private def z (j : ℕ) : ℚ :=
  (([3555,3365,3196,3058,2960,2824,2641,2474,2389,2353,2234] : List ℕ).getD j 0 : ℚ)/1000
private def m (j : ℕ) : ℚ := 1 / (z j - 1)
private def n (j : ℕ) : ℚ := 1 / z j
private def M (j : ℕ) := 2*m j + m j^2 + 2*B j*n j - A j
private def D0 : ℚ := 3.5621448359457 * 0.00001148998851
private def r (j : ℕ) :=
  D0 * (M j * (2*n j - n j^2 * endpoint j) - (m j^2 + B j*n j^2))
private def s (j : ℕ) := D0 * M j * n j^2 * 11.49
private def benefit (j : ℕ) :=
  r j * (wt 0 * wt j) + s j * (moment 0 * wt j + wt 0 * moment j)
private theorem checked : ∀ j ∈ Ico 0 11, 0 ≤ B j ∧ 0 ≤ M j ∧ 0 ≤ r j ∧
    0 ≤ s j ∧ endpoint j ≤ 3.75 := by decide +kernel

private theorem recip (t : ℝ) (hx : 0 < x) : 2*t - t^2*x ≤ 1/x := by
  rw [le_div_iff₀ hx]
  nlinarith only [sq_nonneg (t*x-1)]

private theorem branch (j : ℕ) (x : ℝ) :
    envelope x ≤ (A j:ℝ) - (B j:ℝ)/x := by
  unfold envelope A B
  split_ifs <;> norm_num

private theorem linear (hj : j ∈ Ico 0 11) {u y : ℝ}
    (hu : 1 < u) (heq : u = (endpoint j:ℝ) - 11.49*y) :
    ((r j:ℝ) + (s j:ℝ)*y)*u ≤
      3.5621448359457 * (step / (u-1) - envelope u * step) := by
  obtain ⟨hb,ht,_⟩ := checked j hj
  have h1 := recip (m j:ℝ) (sub_pos.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left (recip (n j:ℝ) (zero_lt_one.trans hu))
    (Rat.cast_nonneg.mpr hb)
  rw [mul_one_div] at h2
  have h3 : ((M j:ℝ) * (2*(n j:ℝ) - (n j:ℝ)^2*u) -
      ((m j:ℝ)^2 + (B j:ℝ)*(n j:ℝ)^2))*u ≤ 1/(u-1) - envelope u := by
    have h4 := mul_nonneg (Rat.cast_nonneg (K:=ℝ) |>.mpr ht) (sq_nonneg ((n j:ℝ)*u-1))
    unfold M at h4 ⊢
    push_cast at h4 ⊢
    linarith only [h1,h2,h4,branch j u]
  have h5 : ((r j:ℝ) + (s j:ℝ)*y) = (D0:ℝ) * ((M j:ℝ) *
      (2*(n j:ℝ) - (n j:ℝ)^2*u) - ((m j:ℝ)^2 + (B j:ℝ)*(n j:ℝ)^2)) := by
    unfold r s
    push_cast
    rw [heq]
    ring
  rw [h5,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h3 (by norm_num [D0] : 0 ≤ (D0:ℝ))).trans_eq ?_
  norm_num [D0,step]
  ring

#print axioms linear

private def reward (N j p q : ℕ) : ℝ :=
  ((r j:ℝ) + (s j:ℝ) * (disp N 0 p + disp N j q)) * (Z13.a p * Z13.a q)

private theorem point (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 0 11)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N j) (hpq : p ≠ q) :
    old N {p,q} + reward N j p q * BE11.base N ≤
      actual N {p,q} + BG08.loss N (A92N11.rad N) {p,q} := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hj
  obtain ⟨_,_,hr0,hs0,hu⟩ := checked j hj
  let v := size N p + size N q
  let y := disp N 0 p + disp N j q
  let u := (0.499899-v)*11.49 + step
  have hy : 0 ≤ y := add_nonneg (sub_nonneg.mpr (sizes hn (by decide : 0 < 11) hp))
    (sub_nonneg.mpr (sizes hn hr hq))
  have hv : v ≤ 0.325 := by
    have h := (show ∀ k ∈ Ico 0 11, 0.105 + ed (k+1) ≤ 0.325 by decide +kernel) j hj
    have h' := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at h'
    unfold v
    linarith only [h',(BM19.band_size hp).2,Article169.A81N17.upper hr hq]
  have heq : u = (endpoint j:ℝ) - 11.49*y := by
    unfold u v step endpoint y disp
    push_cast
    rw [show ed 0 = 100/1149 by decide +kernel]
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
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hpq,Nat.cast_mul]
  have ht : ∀ t ∈ ({p,q} : Finset ℕ), t.Prime := by
    simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
  have hw : rho {p,q} = Z13.a p * Z13.a q := by
    unfold rho
    rw [← Z13.rho_eq ht,Y05.rho,prod_pair hpq]
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (A94N09.increment hn hm hv (le_refl u) hu'
      (add_nonneg (Rat.cast_nonneg.mpr hr0) (mul_nonneg (Rat.cast_nonneg.mpr hs0) hy))
      (linear hj hl' heq)) hb) (show 0 ≤ rho {p,q} by unfold rho; positivity)
  refine le_trans (b:=Ideal53.price false N (modulus {p,q}) ordinary (A92N11.rad N {p,q})
    (T09.X N)) ?_ (le_trans ?_ (add_le_add
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus {p,q}) (A92N11.rad N {p,q})).1 le_rfl))
  · unfold reward
    rw [← hw]
    unfold old Ideal53.price BE11.base rho
    unfold BE11.base rho y at h
    convert h using 1 <;> ring
  rw [BG08.loss,← sub_le_iff_le_add',abs_sub_comm]
  exact le_abs_self _

#print axioms point

private theorem rectangle (hn : threshold ≤ N) (hj : j ∈ Ico 0 11) :
    (benefit j:ℝ) ≤ ∑ p ∈ J12a.band N 0, ∑ q ∈ J12a.band N j, reward N j p q := by
  have ij := (mem_Ico.mp hj).2
  have h (i : ℕ) (hi : i < 11) : (wt i:ℝ) ≤ ∑ p ∈ J12a.band N i, Z13.a p := by
    unfold wt
    push_cast
    exact BD11.band_numeric hn (by omega)
  obtain ⟨_,_,_,hm0,h0⟩ := geometry 0 (by decide)
  obtain ⟨_,_,_,hmj,hj0⟩ := geometry j (mem_range.mpr ij)
  obtain ⟨_,_,hr,hs,_⟩ := checked j hj
  have h00 := (Rat.cast_nonneg (K:=ℝ)).mpr h0
  have h01 := (Rat.cast_nonneg (K:=ℝ)).mpr hj0
  have hm := (Rat.cast_nonneg (K:=ℝ)).mpr hm0
  have hx := (Rat.cast_nonneg (K:=ℝ)).mpr hmj
  have h0' := h 0 (by decide)
  have h1' := h j ij
  have hm' := band_moment hn (by decide : 0 < 11)
  have hx' := band_moment hn ij
  unfold benefit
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

/-- Sum the variable lower price while paying one transfer charge per
rectangle, independently of the number of thresholds used for the moment. -/
private theorem mixed (hn : threshold ≤ N) (he : Even N) (hj : j ∈ Ico 1 11) :
    (∑ t ∈ keys N 0 j, old N t) + (benefit j:ℝ) * BE11.base N ≤
      BQ16.cross N 0 j + 4.902e-12 * H N := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have hz : 0 ≠ j := by omega
  have ht := A94N09.transfer hn he (fun _ h => Article169.A94N09.cross_mem hn hj h)
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Article169.B76N06.cross_eq (by decide : 0 < 12) (by omega : j < 12) hz]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (rectangle hn (mem_Ico.mpr ⟨Nat.zero_le _,hu⟩)) hb))
    (le_trans ?_ (add_le_add le_rfl ht))
  simp only [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hz N),
    sum_product,sum_mul,← sum_add_distrib]
  exact sum_le_sum fun p hp => sum_le_sum fun q hq => point hn he (mem_Ico.mpr ⟨Nat.zero_le _,hu⟩) hp hq (Article169.BQ16.apart hz hp hq)

private theorem total_extra : 0.00000076395862 ≤ (∑ i ∈ range 10, benefit (i+1)) := by
  decide +kernel
theorem ten (hn : threshold ≤ N) (he : Even N) :
    0.0995677503878459151917 * BE11.base N + 0.0000098568040 * scale N <
      ∑ i ∈ range 10, BQ16.cross N 0 (i+1) := by
  have h : (∑ i ∈ range 10, ((Article169.A95N16.price (i+1):ℝ) * Article169.Next75A17.base N +
      (benefit (i+1):ℝ) * BE11.base N)) ≤
      ∑ i ∈ range 10, (BQ16.cross N 0 (i+1) + 4.902e-12 * H N) := by
    refine sum_le_sum fun i hi ↦ ?_
    have hj : i+1 ∈ Ico 1 11 := mem_Ico.mpr ⟨by omega,by have := mem_range.mp hi; omega⟩
    exact (add_le_add (Article169.A95N16.ideal hn he hj) le_rfl).trans (mixed hn he hj)
  rw [sum_add_distrib,← sum_mul,← sum_mul,← Rat.cast_sum,← Rat.cast_sum,Article169.A95N16.total_price,
    show ((1.2846568490578194:ℚ):ℝ) = 1.2846568490578194 by norm_num,
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at h
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc := (Rat.cast_le (K:=ℝ)).mpr total_extra
  rw [show ((0.00000076395862:ℚ):ℝ) = 0.00000076395862 by norm_num] at hc
  have hd : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hx : 12.9023388 * Article169.Next75A17.base N = BE11.base N := Article169.Next75A17.base_id N
  linarith only [h,hx,mul_le_mul_of_nonneg_right hc hb,hb,hd,scale_ge hn,P13.hpos (above hn)]

#print axioms ten

open A95N16 (earned)
open Best93 (credit)

theorem earned_floor (hn : threshold ≤ N) (he : Even N) :
    0.0000098568040 * scale N / 6 < earned N := by
  unfold earned
  linarith only [ten hn he]

/-- The extra on cells 01 to 0,10 replaces only the old earned floor.
No change to the ideal value on cell 0,11 or to the diagonal. -/
theorem pairs (hn : threshold ≤ N) (he : Even N) :
    0.1335124925132254668117 * BE11.base N + 4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N + 0.0000098568040 * scale N <
        A90N08.pairs N + BQ16.cross N 0 11 := by
  linarith only [B95N09.pairs hn he,earned_floor hn he]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470980 * H N + credit N + 0.0000098568040 * scale N / 6 + B95N09.extra N <
      (D12 N:ℝ) := by
  linarith only [B95N09.signed hn he,earned_floor hn he]

def crossRest (N : ℕ) := earned N - 0.0000098568040 * scale N / 6

theorem crossRest_pos (hn : threshold ≤ N) (he : Even N) : 0 < crossRest N :=
  sub_pos.mpr (earned_floor hn he)

theorem cross_chen (hn : threshold ≤ N) (he : Even N) :
    0.76658173621704313333 * H N + B95N09.extra N + crossRest N < (D12 N:ℝ) := by
  unfold crossRest
  linarith only [B95N09.signed hn he,A94N09.credit_floor hn,(A95N09.diagonal_gain hn he).1,
    scale_ge hn,P13.hpos (above hn)]

#print axioms earned_floor
#print axioms pairs
#print axioms signed
#print axioms cross_chen

section Diagonal
open A94N09 (diagonal)
open private Article169.BD11.big Article169.BD11.block from Route55.D11
open private Article169.A94N09.diag_mem from A94N09
open private Article169.BQ16.diag_eq from Route60.Q16

private theorem twice (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    (∑ p ∈ S, ∑ q ∈ S.erase p, f {p,q}) = 2 * (∑ t ∈ S.powersetCard 2, f t) := by
  have h (p : ℕ) (hp : p ∈ S) :
      (∑ q ∈ S.erase p, f {p,q}) =
      ∑ t ∈ S.powersetCard 2, if p ∈ t then f t else 0 := by
    rw [← sum_filter]
    apply sum_bij (fun q _ => ({p,q}:Finset ℕ))
    · intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),
        card_eq_two.mpr ⟨p,q,hne.symm,rfl⟩⟩,mem_insert_self _ _⟩
    · intro q hq r hr e
      have h : q ∈ ({p,r}:Finset ℕ) := e ▸ (by simp : q ∈ ({p,q} : Finset ℕ))
      exact mem_singleton.mp ((mem_insert.mp h).resolve_left (mem_erase.mp hq).1)
    · intro t ht
      obtain ⟨ht,hm⟩ := mem_filter.mp ht
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
      obtain ⟨u,v,hu,rfl⟩ := card_eq_two.mp hc
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl
      · exact ⟨v,mem_erase.mpr ⟨hu.symm,hs (by simp)⟩,rfl⟩
      · exact ⟨u,mem_erase.mpr ⟨hu,hs (by simp)⟩,pair_comm _ _⟩
    · intros; rfl
  rw [sum_congr rfl h,sum_comm,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  have he : S.filter (fun p => p ∈ t) = t := by
    ext p
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hs h,h⟩⟩
  rw [← sum_filter,he,sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat]

private theorem atom (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) :
    reward N 0 p p ≤ 1/10^20 * Z13.a p := by
  obtain ⟨pr,l,u⟩ := F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hb : p ∈ Article169.BD11.block N ordinary 0.2945 := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr u,pr⟩,fun he => l.not_gt (mem_range.mp (mem_filter.mp he).1)⟩
  have hbig := (Article169.BD11.big hn (by norm_num [ordinary] : 0.01 ≤ ordinary) hb).1
  have hz : Z13.a p ≤ 1/10^20 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hbig])
  have hk : (r 0:ℝ) + (s 0:ℝ)*(disp N 0 p + disp N 0 p) ≤ 1 := by
    have ht : disp N 0 p ≤ 1 := by
      unfold disp
      rw [show ed 0 = 100/1149 by decide +kernel]
      push_cast
      linarith only [(BM19.band_size hp).2]
    have h := (show r 0 + s 0 * 2 ≤ 1 by decide +kernel)
    have h' := (Rat.cast_le (K:=ℝ)).mpr h
    push_cast at h'
    have hs : 0 ≤ (s 0:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
    linarith only [h',mul_le_mul_of_nonneg_left ht hs]
  have ha := Article169.R66A14.ap hp
  unfold reward
  exact (mul_le_of_le_one_left (mul_nonneg ha ha) hk).trans (mul_le_mul_of_nonneg_right hz ha)

private theorem distinct (hn : threshold ≤ N) :
    5.12937728e-8 ≤ ∑ p ∈ J12a.band N 0, ∑ q ∈ (J12a.band N 0).erase p, reward N 0 p q := by
  have h := rectangle hn (by decide : 0 ∈ Ico 0 11)
  have he : (∑ p ∈ J12a.band N 0, ∑ q ∈ J12a.band N 0, reward N 0 p q) =
      (∑ p ∈ J12a.band N 0, reward N 0 p p) +
      ∑ p ∈ J12a.band N 0, ∑ q ∈ (J12a.band N 0).erase p, reward N 0 p q := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p hp => (add_sum_erase _ _ hp).symm
  have hu := sum_le_sum fun p hp => atom hn (p:=p) hp
  rw [← mul_sum] at hu
  have hc : (∑ p ∈ J12a.band N 0, Z13.a p) ≤ 1 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans
      (by exact_mod_cast (show BL09.width 0 ≤ 1 by decide +kernel))
  have hd := (Rat.cast_le (K:=ℝ)).mpr (show 0.0000000512937729 ≤ benefit 0 by decide +kernel)
  push_cast at hd
  linarith only [h,he,hu,hc,hd]

#print axioms twice
#print axioms distinct

theorem diag_lift (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ diagonal N, old N t) + 3.308999e-7 * scale N < BQ16.diag N 0 := by
  let S := J12a.band N 0
  have h : (∑ p ∈ S, ∑ q ∈ S.erase p, old N {p,q}) +
      (∑ p ∈ S, ∑ q ∈ S.erase p, reward N 0 p q) * BE11.base N ≤
      ∑ p ∈ S, ∑ q ∈ S.erase p, (actual N {p,q} + BG08.loss N (A92N11.rad N) {p,q}) := by
    simp only [sum_mul,← sum_add_distrib]
    exact sum_le_sum fun p hp => sum_le_sum fun q hq => point hn he (by decide : 0 ∈ Ico 0 11)
      hp (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm
  rw [twice S (old N),twice S (fun t => actual N t + BG08.loss N (A92N11.rad N) t),
    sum_add_distrib] at h
  have ht := A94N09.transfer hn he (fun _ h => Article169.A94N09.diag_mem hn h)
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hx : (∑ t ∈ diagonal N, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  unfold diagonal at ht hx ⊢
  unfold S at h
  linarith only [h,ht,hx,hb,mul_le_mul_of_nonneg_right (distinct hn) hp,scale_ge hn,P13.hpos (above hn)]

open A90N18 (Y)
open B90N16 (spare tailS)
open Tail90 (tailT)
open A93N20 (wingGain tailGain)
open Best93 (reserve)

theorem positive_variation (hn : threshold ≤ N) (he : Even N) :
    3.308999e-7 * scale N < A93N09.actualPlus N := by
  have hx : (∑ t ∈ diagonal N, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  have hv : BQ16.diag N 0 - (∑ t ∈ diagonal N, old N t) ≤ A93N09.actualPlus N := by
    rw [← hx,← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_right _ _
  linarith only [hv,diag_lift hn he]

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    3.308999e-7 * scale N / 3 + A78N17.plus00 N / 3 < credit N := by
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hw : 0 ≤ wingGain N := add_nonneg (A92N16.recovery_nn hn _ _) (A93N20.gain_nn _ _)
  have hx : 0 ≤ tailGain N := A93N20.gain_nn _ _
  unfold credit reserve Best93.anchorCredit Best92.reserve
  linarith only [hs,ht,hw,hx,Union92.lift_nn N,A92N16.recovery_nn hn (tailS N) (tailT N),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N),Union92.crowded_le hn,
    A92N05.credit_nn hn (E90N02.S N),B90N05.paid_nn N Y,Nat.cast_nonneg (α:=ℝ) (spare N).card,
    (A93N09.sandwich hn he).1,positive_variation hn he]

#print axioms diag_lift
#print axioms positive_variation
#print axioms credit_floor
end Diagonal

/-- Unspent part of the measured R95 credit after booking the diagonal. -/
def diagRest (N : ℕ) := credit N - 3.308999e-7 * scale N / 3

theorem diagRest_floor (hn : threshold ≤ N) (he : Even N) :
    A78N17.plus00 N / 3 < diagRest N := by
  unfold diagRest
  linarith only [credit_floor hn he]

def retained (N : ℕ) := crossRest N + diagRest N +
    0.00000175310063333333 * (H N / log N)

theorem retained_pos (hn : threshold ≤ N) (he : Even N) :
    A78N17.plus00 N / 3 < retained N := by
  unfold retained
  linarith only [crossRest_pos hn he,diagRest_floor hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem full (hn : threshold ≤ N) (he : Even N) :
    0.76658174956534313333 * H N + B95N09.extra N + retained N < (D12 N:ℝ) := by
  unfold retained crossRest diagRest scale
  linarith only [B95N09.signed hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76658174956534313333 * H N + B95N09.extra N + A78N17.plus00 N / 3 < (D12 N:ℝ) := by
  linarith only [full hn he,retained_pos hn he]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    0.76658174956534313333 * H N < (D12 N:ℝ) := by
  rw [← Nero.e] at hn
  linarith only [chen hn he,B95N09.extra_nn hn he,A78N17.plus_nonneg N]

#print axioms retained_pos
#print axioms full
#print axioms chen
#print axioms explicit

/-- Preserve the complete B95 two-factor refund and strip bonus. -/
theorem bad_split (hn : threshold ≤ N) (he : Even N) :
    ((A95N07.bad N).card:ℝ) + B95N09.badCredit N + B95N09.stripBonus N / 2 +
      retained N < 2.08684065912002616438 * H N + (D b170 N:ℝ) := by
  have hc := full hn he
  rw [P01.split b170,Nat.cast_add] at hc
  unfold B95N09.badCredit A95N07.reserve B95N09.residual
  linarith only [hc,B95N09.exchange hn,A95N07.tiny_loss hn,A95N02.account hn,
    A93N10.bad_exact hn,(A93N10.defect_bounds hn).2,B95N09.mass_split hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      max (B95N09.room N - (Square94.part N 2).card)
        (((A95N07.bad N).card:ℝ) + B95N09.badCredit N + B95N09.stripBonus N / 2 +
          retained N - 2.08684409837802616438 * H N) < (D b170 N:ℝ) := by
  rw [← max_add_add_left,max_lt_iff]
  exact ⟨B95N09.part2_margin hn he,by linarith only [bad_split hn he]⟩

#print axioms crossRest_pos
#print axioms diagRest_floor
#print axioms bad_split
#print axioms margin
end Article169.A96N09
