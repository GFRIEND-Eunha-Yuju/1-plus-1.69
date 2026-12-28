import A96N03
import A96N09

/-! Transfer the finer ideal prices to the enlarged sieve radius on the
original rows. A tangent in the sum of both displacements prices every
mixed cell and both nonzero diagonal bands. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open scoped Classical
namespace Article169.A97N03
open Finset Real Sift Charge55
open A94N09 (old actual rho step envelope wt scale scale_ge Admissible)
open V04 (size)
open private Article169.R66A14.edge Article169.R66A14.ps Article169.R66A14.ap from R66A14
open private Article169.A81N17.upper from A81N17
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.apart Article169.BQ16.diag_eq from Route60.Q16
open private Article169.B76N06.cross_eq Article169.B76N06.fits Article169.B76N06.strip Article169.B76N06.pairs from B76N06
open private Article169.Next75A17.base Article169.Next75A17.base_pos Article169.Next75A17.base_id Article169.Next75A17.fee from Next75A17
open private Article169.A96N09.disp Article169.A96N09.sizes
  Article169.A96N09.twice from A96N09
local notation "ed" => Article169.R66A14.edge
local notation "keys" => Article169.BQ16.keys
local notation "base" => Article169.Next75A17.base

local notation "disp" => Article169.A96N09.disp
variable {N i j p q : ℕ} {x : ℝ}
private def endpoint (i j : ℕ) := (0.499899999999 - (ed i + ed j)) * (11.49:ℚ)
private def z (i j : ℕ) : ℚ := ((([354720, 335849, 318887, 305344, 295442, 281779, 263429, 246883, 238457, 234904, 222773, 0, 316978, 300016, 286472, 276571, 262908, 244558, 228012, 219586, 216033, 0, 0, 0, 283053, 269510, 259608, 245945, 227595, 0, 0, 0, 0]) : List ℕ).getD (11*i+j) 0 : ℚ)/100000
private def A (i j : ℕ) : ℚ := if 3.337 ≤ z i j then 4/11 else if 2.7264 ≤ z i j then 1/2 else 2/3
private def B (i j : ℕ) : ℚ := if 3.337 ≤ z i j then 0.3516 else if 2.7264 ≤ z i j then 0.8068 else 1.2612
private theorem recip (t : ℝ) (hx : 0 < x) : 2*t - t^2*x ≤ 1/x := by
  rw [le_div_iff₀ hx]
  nlinarith only [sq_nonneg (t*x-1)]

open private Article169.A96N09.steps from A96N09

private def center (i : ℕ) : ℚ := ed i + (ed (i+1)-ed i)*0.5000005
private def moment (i : ℕ) : ℚ :=
  let b := ed (i+1)
  let t := 1/(b+center i)
  (b-ed i)*(4*b*(2*t-t^2*(b+center i))-2-2/10^12)

private theorem geometry : ∀ i ∈ range 11,
    0.01 ≤ ed i ∧ ed i ≤ ed (i+1) ∧ ed (i+1) ≤ 1 ∧ 0 ≤ moment i ∧ 0 ≤ wt i := by
  decide +kernel

private theorem tangent {b x : ℝ} (hx : 0 < x) (hx' : x ≤ b) (t : ℝ) :
    4*b*(2*t-t^2*(b+x))-2 ≤ log (b/x) := by
  have hb := hx.trans_le hx'
  have hh := Real.sum_range_le_log_div (x:=(b-x)/(b+x))
    (div_nonneg (sub_nonneg.mpr hx') (by positivity))
    ((div_lt_one (by positivity)).mpr (by linarith)) 1
  have hden : 1 - (b-x)/(b+x) ≠ 0 := sub_ne_zero.mpr
    ((div_lt_one (by positivity)).mpr (by linarith)).ne'
  rw [show (1+(b-x)/(b+x))/(1-(b-x)/(b+x)) = b/x by
    rw [div_eq_div_iff hden hx.ne']
    field_simp
    ring] at hh
  norm_num [sum_range_succ] at hh
  have h := mul_le_mul_of_nonneg_left (recip t (show 0 < b+x by positivity)) (show 0 ≤ 4*b by positivity)
  refine (sub_le_sub h le_rfl).trans ?_
  rw [show 4*b*(1/(b+x))-2 = (b-x)/(b+x)*2 by field_simp; ring]
  linarith only [hh]
private theorem tail {a b x : ℝ} (t : ℝ) (hn : threshold ≤ N) (hi : i < 11)
    (ha : 0.01 ≤ a) (ha' : a = (ed i:ℝ)) (hb : b = (ed (i+1):ℝ))
    (hx : a ≤ x) (hu : x ≤ b) (hb' : b ≤ 1) :
    4*b*(2*t-t^2*(b+x))-2 - 2/10^12 ≤
      ∑ p ∈ (J12a.band N i).filter (fun p => x ≤ size N p), Z13.a p := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have x0 : 0 < x := by linarith
  have hl := tangent x0 hu t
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
/-- Sum an affine minorant at a million thresholds using the closed sum of the indices. -/
theorem band_moment (hn : threshold ≤ N) (hi : i < 11) :
    (moment i:ℝ) ≤ ∑ p ∈ J12a.band N i, disp N i p * Z13.a p := by
  let a : ℝ := ed i
  let b : ℝ := ed (i+1)
  let d := (b-a)/1000000
  obtain ⟨ha,hab,hb,_⟩ := geometry i (mem_range.mpr hi)
  have ha' : 0.01 ≤ a := by simpa [a] using ((Rat.cast_le (K:=ℝ)).mpr ha)
  have hab' : a ≤ b := Rat.cast_le.mpr hab
  have hb' : b ≤ 1 := by unfold b; exact_mod_cast hb
  have hd : 0 ≤ d := by unfold d; linarith
  have e : (∑ k ∈ range 1000000, (k:ℝ)) = 499999500000 := by
    rw [← Nat.cast_sum,sum_range_id]
    norm_num
  let t : ℝ := 1/(b+(center i:ℝ))
  have he : (moment i:ℝ) =
      ∑ k ∈ range 1000000, d * (4*b*(2*t-t^2*(b+(a+((k:ℝ)+1)*d)))-2-2/10^12) := by
    rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,
      ← sum_mul,sum_add_distrib,e]
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
    simp only [moment,t,center]
    push_cast
    unfold d a b
    ring
  rw [he]
  refine le_trans (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (tail (i:=i) t hn hi ha' rfl (show b = _ by rfl)
      (x:=a+((k:ℝ)+1)*d) (le_add_of_nonneg_right (by positivity)) ?_ hb') hd) ?_
  · have hu : (k:ℝ)+1 ≤ 1000000 := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
    linarith only [mul_le_mul_of_nonneg_right hu hd,show 1000000*d=b-a by unfold d;ring]
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  have h := mul_le_mul_of_nonneg_right (Article169.A96N09.steps (Article169.A96N09.sizes hn hi hp) hd 1000000) (Article169.R66A14.ap hp)
  rw [sum_mul] at h
  refine le_trans ?_ h
  apply sum_le_sum
  intro k _
  change d * (if a + ((k:ℝ)+1)*d ≤ size N p then Z13.a p else 0) ≤
    (if a + ((k:ℝ)+1)*d ≤ size N p then d else 0) * Z13.a p
  split <;> simp

private def m (i j : ℕ) : ℚ := 1 / (z i j - 1)
private def n (i j : ℕ) : ℚ := 1 / z i j
private def M (i j : ℕ) := 2*m i j + m i j^2 + 2*B i j*n i j - A i j
private def D0 : ℚ := 3.5621448359457 * 0.00001148998851
private def r (i j : ℕ) :=
  D0 * (M i j * (2*n i j - n i j^2 * endpoint i j) - (m i j^2 + B i j*n i j^2))
private def s (i j : ℕ) := D0 * M i j * n i j^2 * 11.49
private def benefit (i j : ℕ) :=
  r i j * (wt i * wt j) + s i j * (moment i * wt j + wt i * moment j)

private def Good (i j : ℕ) : Prop :=
  0 ≤ B i j ∧ 0 ≤ M i j ∧ 0 ≤ r i j ∧ 0 ≤ s i j ∧ endpoint i j ≤ 3.75 ∧
  i < 11 ∧ j < 11 ∧ ed (i+1) + ed (j+1) ≤ 0.325 ∧ r i j + s i j * 2 ≤ 1
private instance (i j : ℕ) : Decidable (Good i j) := by unfold Good; infer_instance

private theorem branch (i j : ℕ) (x : ℝ) :
    envelope x ≤ (A i j:ℝ) - (B i j:ℝ)/x := by
  unfold envelope A B
  split_ifs <;> norm_num

private theorem linear (hj : Good i j) {u y : ℝ}
    (hu : 1 < u) (heq : u = (endpoint i j:ℝ) - 11.49*y) :
    ((r i j:ℝ) + (s i j:ℝ)*y)*u ≤
      3.5621448359457 * (step / (u-1) - envelope u * step) := by
  obtain ⟨hb,ht,_⟩ := hj
  have h1 := recip (m i j:ℝ) (sub_pos.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left (recip (n i j:ℝ) (zero_lt_one.trans hu))
    (Rat.cast_nonneg.mpr hb)
  rw [mul_one_div] at h2
  have h3 : ((M i j:ℝ) * (2*(n i j:ℝ) - (n i j:ℝ)^2*u) -
      ((m i j:ℝ)^2 + (B i j:ℝ)*(n i j:ℝ)^2))*u ≤ 1/(u-1) - envelope u := by
    have h4 := mul_nonneg (Rat.cast_nonneg (K:=ℝ) |>.mpr ht) (sq_nonneg ((n i j:ℝ)*u-1))
    unfold M at h4 ⊢
    push_cast at h4 ⊢
    linarith only [h1,h2,h4,branch i j u]
  have h5 : ((r i j:ℝ) + (s i j:ℝ)*y) = (D0:ℝ) * ((M i j:ℝ) *
      (2*(n i j:ℝ) - (n i j:ℝ)^2*u) - ((m i j:ℝ)^2 + (B i j:ℝ)*(n i j:ℝ)^2)) := by
    unfold r s
    push_cast
    rw [heq]
    ring
  rw [h5,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h3 (by norm_num [D0] : 0 ≤ (D0:ℝ))).trans_eq ?_
  norm_num [D0,step]
  ring

#print axioms band_moment
#print axioms linear

private def reward (N i j p q : ℕ) : ℝ :=
  ((r i j:ℝ) + (s i j:ℝ) * (disp N i p + disp N j q)) * (Z13.a p * Z13.a q)

private theorem top (hj : Good i j) (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) :
    size N p + size N q ≤ 0.325 := by
  obtain ⟨_,_,_,_,_,hi,hj,hu,_⟩ := hj
  have h := (Rat.cast_le (K:=ℝ)).mpr hu
  push_cast at h
  exact (add_le_add (Article169.A81N17.upper hi hp) (Article169.A81N17.upper hj hq)).trans h

private theorem eligible (hn : threshold ≤ N) (hj : Good i j) (hp : p ∈ J12a.band N i)
    (hq : q ∈ J12a.band N j) (hne : p ≠ q) : Admissible N 4 {p,q} := by
  have hs {k w : ℕ} (hk : k < 11) (hw : w ∈ J12a.band N k) : w ∈ Article169.B76N06.strip N := by
    obtain ⟨hw,e⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw,Nat.zero_le _,by omega⟩
  have hcard := card_eq_two.mpr (show ∃ a b : ℕ, a ≠ b ∧ ({p,q} : Finset ℕ) = {a,b} from ⟨p,q,hne,rfl⟩)
  have ht := top hj hp hq
  obtain ⟨_,_,_,_,hu,hi,hj,_⟩ := hj
  refine ⟨hcard,Article169.B76N06.fits hn (mem_powersetCard.mpr ⟨?_,hcard⟩),size N p + size N q,?_,ht,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with h|h
    · exact h.symm ▸ hs hi hp
    · exact (mem_singleton.mp h).symm ▸ hs hj hq
  · have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hne,Nat.cast_mul]
  · have h := (Rat.cast_le (K:=ℝ)).mpr hu
    unfold endpoint at h
    push_cast at h
    unfold step
    linarith only [h,Article169.A96N09.sizes hn hi hp,Article169.A96N09.sizes hn hj hq]

private theorem point (hn : threshold ≤ N) (he : Even N) (hj : Good i j)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hpq : p ≠ q) :
    old N {p,q} + reward N i j p q * BE11.base N ≤
      actual N {p,q} + BG08.loss N (A92N11.rad N) {p,q} := by
  have ⟨_,_,hr0,hs0,hu,hi,hr,_⟩ := hj
  let v := size N p + size N q
  let y := disp N i p + disp N j q
  let u := (0.499899-v)*11.49 + step
  have hy : 0 ≤ y := add_nonneg (sub_nonneg.mpr (Article169.A96N09.sizes hn hi hp))
    (sub_nonneg.mpr (Article169.A96N09.sizes hn hr hq))
  have hv : v ≤ 0.325 := top hj hp hq
  have heq : u = (endpoint i j:ℝ) - 11.49*y := by
    unfold u v step endpoint y Article169.A96N09.disp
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

private theorem rectangle (hn : threshold ≤ N) (hj : Good i j) :
    (benefit i j:ℝ) ≤ ∑ p ∈ J12a.band N i, ∑ q ∈ J12a.band N j, reward N i j p q := by
  obtain ⟨_,_,hr,hs,_,hi,ij,_⟩ := hj
  have h (i : ℕ) (hi : i < 11) : (wt i:ℝ) ≤ ∑ p ∈ J12a.band N i, Z13.a p := by
    unfold wt
    push_cast
    exact BD11.band_numeric hn (by omega)
  obtain ⟨_,_,_,hm0,h0⟩ := geometry i (mem_range.mpr hi)
  obtain ⟨_,_,_,hmj,hj0⟩ := geometry j (mem_range.mpr ij)
  have h00 := (Rat.cast_nonneg (K:=ℝ)).mpr h0
  have h01 := (Rat.cast_nonneg (K:=ℝ)).mpr hj0
  have hm := (Rat.cast_nonneg (K:=ℝ)).mpr hm0
  have hx := (Rat.cast_nonneg (K:=ℝ)).mpr hmj
  have h0' := h i hi
  have h1' := h j ij
  have hm' := band_moment hn hi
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
private theorem mixed (hn : threshold ≤ N) (he : Even N) (hj : Good i j) (hz : i ≠ j) :
    (∑ t ∈ keys N i j, old N t) + (benefit i j:ℝ) * BE11.base N ≤
      BQ16.cross N i j + 4.902e-12 * H N := by
  have ⟨_,_,_,_,_,hi,hu,_⟩ := hj
  have ht := A94N09.transfer (S:=keys N i j) (u:=4) hn he (by
    intro t h
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    exact eligible hn hj hp hq (Article169.BQ16.apart hz hp hq))
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Article169.B76N06.cross_eq (by omega : i < 12) (by omega : j < 12) hz]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (rectangle hn hj) hb))
    (le_trans ?_ (add_le_add le_rfl ht))
  simp only [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hz N),
    sum_product,sum_mul,← sum_add_distrib]
  exact sum_le_sum fun p hp => sum_le_sum fun q hq => point hn he hj hp hq (Article169.BQ16.apart hz hp hq)

#print axioms mixed

open private Article169.BD11.big Article169.BD11.block from Route55.D11
private theorem atom (hn : threshold ≤ N) (hi : Good i i) (hp : p ∈ J12a.band N i) :
    reward N i i p p ≤ 1/10^20 * Z13.a p := by
  obtain ⟨pr,l,u⟩ := F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hb : p ∈ Article169.BD11.block N ordinary 0.2945 := mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr u,pr⟩,fun he => l.not_gt (mem_range.mp (mem_filter.mp he).1)⟩
  have hbig := (Article169.BD11.big hn (by norm_num [ordinary] : 0.01 ≤ ordinary) hb).1
  have hz : Z13.a p ≤ 1/10^20 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hbig])

  have ⟨_,_,_,hs,_,hu,_,_,hc⟩ := hi
  have hd : disp N i p + disp N i p ≤ 2 := by
    have he := geometry i (mem_range.mpr hu)
    have hl := (Rat.cast_le (K:=ℝ)).mpr he.1
    have hh := (Rat.cast_le (K:=ℝ)).mpr he.2.2.1
    push_cast at hl hh
    unfold Article169.A96N09.disp
    linarith only [hl,hh,Article169.A81N17.upper hu hp]
  have hk : (r i i:ℝ) + (s i i:ℝ)*(disp N i p + disp N i p) ≤ 1 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hc
    push_cast at h
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (Rat.cast_nonneg.mpr hs))).trans h
  have ha := Article169.R66A14.ap hp
  unfold reward
  exact (mul_le_of_le_one_left (mul_nonneg ha ha) hk).trans (mul_le_mul_of_nonneg_right hz ha)

private theorem distinct (hn : threshold ≤ N) (hi : Good i i) :
    (benefit i i:ℝ) - 1/10^20 ≤ ∑ p ∈ J12a.band N i, ∑ q ∈ (J12a.band N i).erase p, reward N i i p q := by
  have h := rectangle hn hi
  have he : (∑ p ∈ J12a.band N i, ∑ q ∈ J12a.band N i, reward N i i p q) =
      (∑ p ∈ J12a.band N i, reward N i i p p) +
      ∑ p ∈ J12a.band N i, ∑ q ∈ (J12a.band N i).erase p, reward N i i p q := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p hp => (add_sum_erase _ _ hp).symm
  have hu := sum_le_sum fun p hp => atom hn hi (p:=p) hp
  rw [← mul_sum] at hu
  have hlt := hi.2.2.2.2.2.1
  have hc : (∑ p ∈ J12a.band N i, Z13.a p) ≤ 1 :=
    (BL09.band_numeric hn (by omega : i < 16)).trans
      (by exact_mod_cast (show ∀ k ∈ range 11, BL09.width k ≤ 1 by decide +kernel) i (mem_range.mpr hlt))
  linarith only [h,he,hu,hc]

private def diagonal (N i : ℕ) := (J12a.band N i).powersetCard 2
private def half (i : ℕ) := (benefit i i - 1/10^20)/2

private theorem diag_lift (hn : threshold ≤ N) (he : Even N) (hi : Good i i) (hi' : i < 3) :
    (∑ t ∈ diagonal N i, old N t) + (half i:ℝ) * BE11.base N ≤
      BQ16.diag N i + 4.902e-12 * H N := by
  let S := J12a.band N i
  have h : (∑ p ∈ S, ∑ q ∈ S.erase p, old N {p,q}) +
      (∑ p ∈ S, ∑ q ∈ S.erase p, reward N i i p q) * BE11.base N ≤
      ∑ p ∈ S, ∑ q ∈ S.erase p, (actual N {p,q} + BG08.loss N (A92N11.rad N) {p,q}) := by
    simp only [sum_mul,← sum_add_distrib]
    exact sum_le_sum fun p hp => sum_le_sum fun q hq => point hn he hi
      hp (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm
  rw [Article169.A96N09.twice S (old N),Article169.A96N09.twice S
    (fun t => actual N t + BG08.loss N (A92N11.rad N) t),sum_add_distrib] at h
  have ht := A94N09.transfer (S:=diagonal N i) (u:=4) hn he (by
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    exact eligible hn hi (hs (mem_insert_self _ _)) (hs (mem_insert_of_mem (mem_singleton_self _))) hpq)
  have hp : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hx : (∑ t ∈ diagonal N i, actual N t) = BQ16.diag N i :=
    (Article169.BQ16.diag_eq N hi').symm
  unfold diagonal at ht hx ⊢
  unfold S at h
  unfold half
  push_cast
  linarith only [h,ht,hx,mul_le_mul_of_nonneg_right (distinct hn hi) hp]

#print axioms diag_lift

private theorem convert_price (hn : threshold ≤ N) (he : Even N)
    {L C : ℝ} {b k g : ℚ} (hl : (b:ℝ) * base N ≤ L)
    (hr : L + (k:ℝ) * BE11.base N ≤ C + 4.902e-12 * H N)
    (hk : 0 ≤ k ∧ g + 4.902e-12 ≤ k * 12.902338932367021202558811075889) :
    (b:ℝ) * base N + (g:ℝ) * scale N ≤ C := by
  have h := (Rat.cast_le (K:=ℝ)).mpr hk.2
  push_cast at h
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hs := (P13.hpos (above hn)).le.trans (scale_ge hn)
  linarith only [hl,hr,mul_le_mul_of_nonneg_right h hs,
    mul_le_mul_of_nonneg_left hb.le (Rat.cast_nonneg (K:=ℝ) |>.mpr hk.1),scale_ge hn]

open private Article169.A96N03.price_mass Article169.A96N03.gridRate
  Article169.A96N03.num11 Article169.A96N03.num12 Article169.A96N03.num13 Article169.A96N03.num14 Article169.A96N03.num15 Article169.A96N03.num16 Article169.A96N03.num17 Article169.A96N03.num18 Article169.A96N03.num19 Article169.A96N03.num22 Article169.A96N03.num23 Article169.A96N03.num24 Article169.A96N03.num25 Article169.A96N03.num26 from A96N03
open private Article169.A95N09.price_le Article169.A95N09.price from A95N09
private theorem new_cross (hn : threshold ≤ N) (he : Even N) (h : Good i j) (hne : i ≠ j)
    {b g : ℚ} (hb : b ≤ Article169.A96N03.gridRate i j)
    (hg : 0 ≤ benefit i j ∧ g + 4.902e-12 ≤ benefit i j * 12.902338932367021202558811075889) :
    (b:ℝ) * base N + (g:ℝ) * scale N ≤ BQ16.cross N i j := by
  have ⟨_,_,_,_,_,hi,hj,hu,_⟩ := h
  exact convert_price hn he (Article169.A96N03.price_mass hn he hi hj hu hne hb)
    (mixed hn he h hne) hg

private theorem first_cross (hn : threshold ≤ N) (he : Even N) (h : Good 0 j)
    (hj : j ∈ Ico 1 11) {g : ℚ}
    (hg : 0 ≤ benefit 0 j ∧ g + 4.902e-12 ≤ benefit 0 j * 12.902338932367021202558811075889) :
    (Article169.A95N09.price j:ℝ) * base N + (g:ℝ) * scale N ≤ BQ16.cross N 0 j := by
  exact convert_price hn he (Article169.A95N09.price_le hn he hj)
    (mixed hn he h (by have := (mem_Ico.mp hj).1; omega)) hg

open private Article169.BQ08.delta Article169.BQ08.F from Route60.Q08
open private Article169.Next75A17.band1 Article169.Next75A17.band2 from Next75A17
open private Article169.A94N06.Rect.rectangle Article169.A94N06.Rect.quick
  Article169.A94N06.Rect.quick_eq Article169.A94N06.Rect.pairMass from A94N06
open private Article169.A81N17.coeff from A81N17
open private Article169.A77N17.pairMass Article169.A77N17.deficit from A77N17
private theorem diag_price (he : Even N) {S : Finset (Finset ℕ)}
    {L U B : ℚ} (hm : (L:ℝ) ≤ ∑ t ∈ S, 1 / ((modulus t).totient:ℝ))
    (hd : (∑ t ∈ S, Article169.BQ08.delta N t) ≤ (U:ℝ))
    (hc : 0 ≤ 0.9999999999 * L - U ∧ B ≤ 12.9023388 * (0.9999999999 * L - U)) :
    (B:ℝ) * base N ≤ ∑ t ∈ S, old N t := by
  have hf : ((0.9999999999 * L - U : ℚ):ℝ) ≤ ∑ t ∈ S,
      Kernel53.factor false N ordinary (BE07.radius N t) * (1 / ((modulus t).totient:ℝ)) := by
    simp only [Article169.BQ08.delta,Article169.BQ08.F,sub_mul,sum_sub_distrib,← mul_sum] at hd
    push_cast
    norm_num only [Rat.cast_ofScientific]
    linarith only [hd,mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 0.9999999999)]
  have hx := mul_le_mul (Article169.Next75A17.base_id N).le hf ((Rat.cast_nonneg (K := ℝ)).mpr hc.1)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hmain : (B:ℝ) * base N ≤ ∑ t ∈ S,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc.2
    rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at h
    refine (mul_le_mul_of_nonneg_right h (Article169.Next75A17.base_pos N he)).trans ?_
    rw [mul_right_comm]
    refine hx.trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring
  exact hmain
private theorem diag (hn : threshold ≤ N) (he : Even N) (hi : i < 3)
    (hu : ed (i+1) + ed (i+1) ≤ 0.325) {L U B T : ℚ} (ht : T ≤ Article169.A96N03.gridRate i i)
    (hm : (L:ℝ) ≤ Z10.layer (J12a.band N i) 2)
    (hu' : (BL09.width i ^ 2 - T / 12.9023388) / 2 ≤ U)
    (hc : 0 ≤ 0.9999999999 * L - U ∧ B ≤ 12.9023388 * (0.9999999999 * L - U)) :
    (B:ℝ) * base N ≤ ∑ t ∈ diagonal N i, old N t := by
  refine diag_price he (L:=L) (U:=U) hm ?_ hc
  unfold diagonal
  · have hr := Article169.A94N06.Rect.rectangle hn (mem_range.mpr (by omega : i < 11)) (mem_range.mpr (by omega : i < 11)) hu
    have hT := (Rat.cast_le (K:=ℝ)).mpr ht
    have hU := (Rat.cast_le (K:=ℝ)).mpr hu'
    unfold Article169.A96N03.gridRate at hT
    rw [show Article169.A94N06.Rect.quick = Article169.A81N17.coeff from
      funext fun a ↦ funext (Article169.A94N06.Rect.quick_eq a)] at hT
    norm_num only [Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_ofScientific] at hT hU
    have hD := Article169.A77N17.deficit hn hi
    rw [show Article169.A77N17.pairMass N i i = Article169.A94N06.Rect.pairMass N i i from rfl] at hD
    linarith only [hD,hr,hT,hU]

private theorem ideal11 (hn : threshold ≤ N) (he : Even N) :
    0.0938219346500962 * base N ≤ ∑ t ∈ diagonal N 1, old N t := by
  rw [show (0.0938219346500962:ℝ) = ((0.0938219346500962:ℚ):ℝ) by norm_num]
  refine diag (i := 1) (B := 0.0938219346500962) hn he (by decide) (by decide +kernel)
    (L := 0.0083664901118996969738252) (U := 0.0010947902972202061) Article169.A96N03.num11 ?_ (by decide +kernel) (by decide +kernel)
  exact le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num)
    (Article169.Next75A17.band1 hn))

private theorem ideal22 (hn : threshold ≤ N) (he : Even N) :
    0.0684167353509757 * base N ≤ ∑ t ∈ diagonal N 2, old N t := by
  rw [show (0.0684167353509757:ℝ) = ((0.0684167353509757:ℚ):ℝ) by norm_num]
  refine diag (i := 2) (B := 0.0684167353509757) hn he (by decide) (by decide +kernel)
    (L := 0.0069912743741005131585207) (U := 0.0016886128628404715) Article169.A96N03.num22 ?_ (by decide +kernel) (by decide +kernel)
  exact le_trans (by norm_num) (BD11.pair_lower hn (filter_subset _ _) (by norm_num)
    (Article169.Next75A17.band2 hn))

theorem shifted04 (hn : threshold ≤ N) (he : Even N) :
    0.1193346753963998 * base N + 0.000000584013321622 * scale N ≤ BQ16.cross N 0 4 := by
  have h := first_cross (j:=4) (g:=0.000000584013321622) hn he (by decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h
theorem shifted05 (hn : threshold ≤ N) (he : Even N) :
    0.1717374139555935 * base N + 0.000001115463994141 * scale N ≤ BQ16.cross N 0 5 := by
  have h := first_cross (j:=5) (g:=0.000001115463994141) hn he (by decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h
theorem shifted06 (hn : threshold ≤ N) (he : Even N) :
    0.1550556371244370 * base N + 0.000001548586549597 * scale N ≤ BQ16.cross N 0 6 := by
  have h := first_cross (j:=6) (g:=0.000001548586549597) hn he (by decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h
theorem shifted07 (hn : threshold ≤ N) (he : Even N) :
    0.0812656494548649 * base N + 0.000001286146267924 * scale N ≤ BQ16.cross N 0 7 := by
  have h := first_cross (j:=7) (g:=0.000001286146267924) hn he (by decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h
theorem shifted14 (hn : threshold ≤ N) (he : Even N) :
    0.0745425406519775 * base N + 0.000000540697842465 * scale N ≤ BQ16.cross N 1 4 := by
  have h := new_cross (g:=0.000000540697842465) hn he (by decide +kernel) (by decide) Article169.A96N03.num14 (by decide +kernel)
  rw [show (0.0745425406519775:ℝ) = ((0.0745425406519775:ℚ):ℝ) by norm_num,
    show (0.000000540697842465:ℝ) = ((0.000000540697842465:ℚ):ℝ) by norm_num]
  exact h
theorem shifted15 (hn : threshold ≤ N) (he : Even N) :
    0.1035127921289331 * base N + 0.000001045510312983 * scale N ≤ BQ16.cross N 1 5 := by
  have h := new_cross (g:=0.000001045510312983) hn he (by decide +kernel) (by decide) Article169.A96N03.num15 (by decide +kernel)
  rw [show (0.1035127921289331:ℝ) = ((0.1035127921289331:ℚ):ℝ) by norm_num,
    show (0.000001045510312983:ℝ) = ((0.000001045510312983:ℚ):ℝ) by norm_num]
  exact h
theorem shifted16 (hn : threshold ≤ N) (he : Even N) :
    0.0861436465230102 * base N + 0.000001466468035136 * scale N ≤ BQ16.cross N 1 6 := by
  have h := new_cross (g:=0.000001466468035136) hn he (by decide +kernel) (by decide) Article169.A96N03.num16 (by decide +kernel)
  rw [show (0.0861436465230102:ℝ) = ((0.0861436465230102:ℚ):ℝ) by norm_num,
    show (0.000001466468035136:ℝ) = ((0.000001466468035136:ℚ):ℝ) by norm_num]
  exact h
theorem shifted24 (hn : threshold ≤ N) (he : Even N) :
    0.0596166605494826 * base N + 0.000000655410883850 * scale N ≤ BQ16.cross N 2 4 := by
  have h := new_cross (g:=0.000000655410883850) hn he (by decide +kernel) (by decide) Article169.A96N03.num24 (by decide +kernel)
  rw [show (0.0596166605494826:ℝ) = ((0.0596166605494826:ℚ):ℝ) by norm_num,
    show (0.000000655410883850:ℝ) = ((0.000000655410883850:ℚ):ℝ) by norm_num]
  exact h
theorem shifted25 (hn : threshold ≤ N) (he : Even N) :
    0.0781025155429078 * base N + 0.000001271572478896 * scale N ≤ BQ16.cross N 2 5 := by
  have h := new_cross (g:=0.000001271572478896) hn he (by decide +kernel) (by decide) Article169.A96N03.num25 (by decide +kernel)
  rw [show (0.0781025155429078:ℝ) = ((0.0781025155429078:ℚ):ℝ) by norm_num,
    show (0.000001271572478896:ℝ) = ((0.000001271572478896:ℚ):ℝ) by norm_num]
  exact h
theorem shifted17 (hn : threshold ≤ N) (he : Even N) :
    0.0387930551650369 * base N + 0.000001220599693520 * scale N ≤ BQ16.cross N 1 7 := by
  have h := new_cross (g:=0.000001220599693520) hn he (by decide +kernel) (by decide) Article169.A96N03.num17 (by decide +kernel)
  rw [show (0.0387930551650369:ℝ) = ((0.0387930551650369:ℚ):ℝ) by norm_num,
    show (0.000001220599693520:ℝ) = ((0.000001220599693520:ℚ):ℝ) by norm_num]
  exact h
theorem shifted26 (hn : threshold ≤ N) (he : Even N) :
    0.0554247222906996 * base N + 0.000001787773255647 * scale N ≤ BQ16.cross N 2 6 := by
  have h := new_cross (g:=0.000001787773255647) hn he (by decide +kernel) (by decide) Article169.A96N03.num26 (by decide +kernel)
  rw [show (0.0554247222906996:ℝ) = ((0.0554247222906996:ℚ):ℝ) by norm_num,
    show (0.000001787773255647:ℝ) = ((0.000001787773255647:ℚ):ℝ) by norm_num]
  exact h
theorem shifted08 (hn : threshold ≤ N) (he : Even N) :
    0.0174165178354164 * base N + 0.000000362639374700 * scale N ≤ BQ16.cross N 0 8 := by
  have h := first_cross (j:=8) (g:=0.000000362639374700) hn he (by decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h
theorem shifted18 (hn : threshold ≤ N) (he : Even N) :
    0.0071321980260020 * base N + 0.000000345455887145 * scale N ≤ BQ16.cross N 1 8 := by
  have h := new_cross (g:=0.000000345455887145) hn he (by decide +kernel) (by decide) Article169.A96N03.num18 (by decide +kernel)
  rw [show (0.0071321980260020:ℝ) = ((0.0071321980260020:ℚ):ℝ) by norm_num,
    show (0.000000345455887145:ℝ) = ((0.000000345455887145:ℚ):ℝ) by norm_num]
  exact h
theorem shifted13 (hn : threshold ≤ N) (he : Even N) :
    0.0768391486211847 * base N + 0.000000451270177209 * scale N ≤ BQ16.cross N 1 3 := by
  have h := new_cross (g:=0.000000451270177209) hn he (by decide +kernel) (by decide) Article169.A96N03.num13 (by decide +kernel)
  rw [show (0.0768391486211847:ℝ) = ((0.0768391486211847:ℚ):ℝ) by norm_num,
    show (0.000000451270177209:ℝ) = ((0.000000451270177209:ℚ):ℝ) by norm_num]
  exact h
theorem shifted23 (hn : threshold ≤ N) (he : Even N) :
    0.0631741161819107 * base N + 0.000000539619863610 * scale N ≤ BQ16.cross N 2 3 := by
  have h := new_cross (g:=0.000000539619863610) hn he (by decide +kernel) (by decide) Article169.A96N03.num23 (by decide +kernel)
  rw [show (0.0631741161819107:ℝ) = ((0.0631741161819107:ℚ):ℝ) by norm_num,
    show (0.000000539619863610:ℝ) = ((0.000000539619863610:ℚ):ℝ) by norm_num]
  exact h
theorem shifted09 (hn : threshold ≤ N) (he : Even N) :
    0.0176954583509666 * base N + 0.000000419525946472 * scale N ≤ BQ16.cross N 0 9 := by
  have h := first_cross (j:=9) (g:=0.000000419525946472) hn he (by decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h
theorem shifted19 (hn : threshold ≤ N) (he : Even N) :
    0.0065393678859818 * base N + 0.000000400506205344 * scale N ≤ BQ16.cross N 1 9 := by
  have h := new_cross (g:=0.000000400506205344) hn he (by decide +kernel) (by decide) Article169.A96N03.num19 (by decide +kernel)
  rw [show (0.0065393678859818:ℝ) = ((0.0065393678859818:ℚ):ℝ) by norm_num,
    show (0.000000400506205344:ℝ) = ((0.000000400506205344:ℚ):ℝ) by norm_num]
  exact h
theorem shifted010 (hn : threshold ≤ N) (he : Even N) :
    0.0666650215861833 * base N + 0.000002754026399303 * scale N ≤ BQ16.cross N 0 10 := by
  have h := first_cross (j:=10) (g:=0.000002754026399303) hn he (by decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h
theorem shifted01 (hn : threshold ≤ N) (he : Even N) :
    0.2846435649881378 * base N + 0.000000630063461972 * scale N ≤ BQ16.cross N 0 1 := by
  have h := first_cross (j:=1) (g:=0.000000630063461972) hn he (by decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h
theorem shifted02 (hn : threshold ≤ N) (he : Even N) :
    0.2500682390988121 * base N + 0.000000771279248764 * scale N ≤ BQ16.cross N 0 2 := by
  have h := first_cross (j:=2) (g:=0.000000771279248764) hn he (by decide +kernel) (by decide) (by decide +kernel)
  norm_num [Article169.A95N09.price,List.getD] at h ⊢
  exact h
theorem shifted11 (hn : threshold ≤ N) (he : Even N) :
    0.0938219346500962 * base N + 0.000000300234255735 * scale N ≤ BQ16.diag N 1 := by
  have h := convert_price (g:=0.000000300234255735) hn he (ideal11 hn he)
    (diag_lift hn he (i:=1) (by decide +kernel) (by decide)) (by decide +kernel)
  rw [show (0.0938219346500962:ℝ) = ((0.0938219346500962:ℚ):ℝ) by norm_num,
    show (0.000000300234255735:ℝ) = ((0.000000300234255735:ℚ):ℝ) by norm_num]
  exact h
theorem shifted12 (hn : threshold ≤ N) (he : Even N) :
    0.1620824699587761 * base N + 0.000000723921935067 * scale N ≤ BQ16.cross N 1 2 := by
  have h := new_cross (g:=0.000000723921935067) hn he (by decide +kernel) (by decide) Article169.A96N03.num12 (by decide +kernel)
  rw [show (0.1620824699587761:ℝ) = ((0.1620824699587761:ℚ):ℝ) by norm_num,
    show (0.000000723921935067:ℝ) = ((0.000000723921935067:ℚ):ℝ) by norm_num]
  exact h
theorem shifted22 (hn : threshold ≤ N) (he : Even N) :
    0.0684167353509757 * base N + 0.000000432153334160 * scale N ≤ BQ16.diag N 2 := by
  have h := convert_price (g:=0.000000432153334160) hn he (ideal22 hn he)
    (diag_lift hn he (i:=2) (by decide +kernel) (by decide)) (by decide +kernel)
  rw [show (0.0684167353509757:ℝ) = ((0.0684167353509757:ℚ):ℝ) by norm_num,
    show (0.000000432153334160:ℝ) = ((0.000000432153334160:ℚ):ℝ) by norm_num]
  exact h
#print axioms shifted26
#print axioms shifted12
#print axioms shifted11
#print axioms shifted22
#print axioms shifted010

/-- All eighteen reserve terms are paid at the enlarged radius. -/
theorem reserve_price (hn : threshold ≤ N) (he : Even N) :
    4.11475639071033702907603 * base N + 0.0000659056224014280323592 * scale N ≤ A86N17.reserve N := by
  unfold A86N17.reserve
  linarith only [shifted04 hn he,
    shifted05 hn he,
    shifted06 hn he,
    shifted07 hn he,
    shifted14 hn he,
    shifted15 hn he,
    shifted16 hn he,
    shifted24 hn he,
    shifted25 hn he,
    shifted17 hn he,
    shifted26 hn he,
    shifted08 hn he,
    shifted18 hn he,
    shifted13 hn he,
    shifted23 hn he,
    shifted09 hn he,
    shifted19 hn he,
    shifted010 hn he]


open private Article169.A95N09.Pool.fee_nn from A95N09
open private Article169.A81N17.cell_nn from A81N17
open A95N09.Pool (uplift)

open A94N03 (singleton_price)
open private Article169.A94N03.side_explicit_local from A94N03
open private Article169.A94N03.tri01_local from A94N03
open private Article169.A94N03.tri10_local from A94N03
open private Article169.A94N03.cube1_local from A94N03
open private Article169.A94N03.tri12_local from A94N03
open private Article169.A94N03.tri20_local from A94N03
open private Article169.A94N03.tri21_local from A94N03
open A85N12 (Account)
open B90N11 (root joint_error)
open A93N09 (benchmark)
open A86N17 (rest pairCredit splitSaving saved)
open A78N17 (price00 plus00 plus_nonneg)
open private Article169.Next75A17.fee from Next75A17

open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.together from Next75A17

open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
set_option maxHeartbeats 70000000
open A79N17 (singleCredit singleCredit_nonneg single_price)
open A80N17 (wideErr)

/-- Only the zero diagonal still needs its original error in the moment identity. -/
private theorem pair_cap (N : ℕ) :
    pairCredit N ≤ 11.6603773 * wideErr N - 11.6595771 * Article169.Next75A17.fee N 0 := by
  have hc := Article169.A81N17.cell_nn N
  have hf := Article169.A95N09.Pool.fee_nn N
  unfold pairCredit
  linarith only [hf 1,hf 4,hf 2,hf 5,hf 8,hf 14,hf 15,hf 16,hf 17,
    hc 1 4,hc 1 5,hc 1 6,hc 2 4,hc 2 5,hc 1 7,hc 2 6,hc 0 8,hc 1 8,
    hc 1 3,hc 2 3,hc 0 9,hc 1 9,hc 0 10]

private theorem biasedCore (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    12.75860831691546362003173 * Article169.Next75A17.base N +
      (12.575244644392431390981935312 / 3 + 0.000002913868158317131) * (T09.X N * Q11.density (small N ordinary)) +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + 0.0000939385159382529149778 * scale N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N + A93N09.excess N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    by change _ ≤ BQ16.diag N 0; unfold A93N09.excess benchmark; exact le_of_eq (by ring)
  unfold Next75A17.cap Budget64.S A78N06.tripleSlack rest
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [reserve_price hn he,h00,pair_cap N,shifted01 hn he,shifted02 hn he,
    shifted11 hn he,shifted12 hn he,shifted22 hn he,
    Article169.A94N03.side_explicit_local hn he, Article169.A94N03.tri01_local hn he, Article169.A94N03.tri10_local hn he,
    Article169.A94N03.cube1_local hn he, Article169.A94N03.tri12_local hn he, Article169.A94N03.tri20_local hn he, Article169.A94N03.tri21_local hn he,
    root a hn he, singleton_price hn he, Article169.Next75A17.full hn he,
    (Next75A17.pure_bounds hn he).2,
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem biased (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.842096168499901562 * scale N +
      rest N + singleCredit N + pairCredit N +
      5.8856815 * A78N06.tripleSlack N + 23.3191542 * plus00 N + 11.6595771 * A93N09.excess N + 18 * A85N12.hard a - 14.8301887 * singleErr N +
      15.5470187 * (Next75A17.cap N - Base58.triples N) + 12.7028799 * pureErr N -
      18.00000000000018 * A85N12.full a - 11.6603773 * wideErr N - 18.5885614 * tripleErr N ≤ Budget64.S N := by
  have h := biasedCore a hn he
  have hid := Article169.Next75A17.base_id N
  have hd : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  unfold BE11.base at hd
  linarith only [h, hid, hd,scale_ge hn,P13.hpos (above hn)]


theorem settled (a : Account N) (hn : threshold ≤ N) (he : Even N) :
    66.842096168499901562 * scale N + saved N + 11.6595771 * A93N09.excess N -
      1.050416636802e-10 * H N - 18.00000000000018 * A85N12.full a -
      3.432700200000214327002 * A85N12.hard a ≤ Budget64.S N := by
  unfold saved splitSaving
  linarith only [biased a hn he,joint_error a hn he,P13.hpos (above hn)]

theorem ledger (hn : threshold ≤ N) (he : Even N) :
    66.842096168388073898 * H N + 66.842096168499901562 * (H N / log N) +
      saved N + 11.6595771 * A93N09.excess N < Budget64.S N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have ht := settled a hn he
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  unfold A85N12.full scale at ht
  have hp := P13.hpos (above hn)
  linarith only [ht,ha,hm,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms reserve_price
#print axioms ledger

open Angle Tables Pricing
open Rows94 (retained retained_nn)
theorem signed_full (hn : threshold ≤ N) (he : Even N) :
    66.841818464100179724 * H N + 66.841818464317070469 * (H N / log N) +
      23.3191542 * A78N17.plus00 N + A93N09.gain N + retained N + A94N09.Pool.gain N + uplift N < Budget64.S N := by
  have h := ledger hn he
  unfold A86N17.saved at h
  unfold A93N09.gain retained A94N09.Pool.gain uplift scale
  linarith only [h,A95N03.slack hn he,A93N03.pure_slack hn he,
    P13.hpos (above hn),div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem zero_variation (hn : threshold ≤ N) (he : Even N) :
    0.000000335795004984 * scale N < A93N09.actualPlus N := by
  have hx : (∑ t ∈ diagonal N 0, actual N t) = BQ16.diag N 0 :=
    (Article169.BQ16.diag_eq N (by decide : 0 < 3)).symm
  have hv : BQ16.diag N 0 - (∑ t ∈ diagonal N 0, old N t) ≤ A93N09.actualPlus N := by
    rw [← hx,← sum_sub_distrib]
    exact sum_le_sum fun _ _ => le_max_right _ _
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  have hg : (0:ℚ) < half 0 ∧ 0.000000335795004984 + 4.902e-12 ≤ half 0 * 12.902338932367021202558811075889 := by decide +kernel
  have hu := (Rat.cast_le (K:=ℝ)).mpr hg.2
  push_cast at hu
  linarith only [hv,diag_lift (i:=0) hn he (by decide +kernel) (by decide),
    mul_lt_mul_of_pos_left hb (Rat.cast_pos (K:=ℝ) |>.mpr hg.1),
    mul_le_mul_of_nonneg_right hu ((P13.hpos (above hn)).le.trans (scale_ge hn)),scale_ge hn]

#print axioms zero_variation

/-- Absorb the diagonal variation only once, retaining the other half of plus00. -/
theorem shifted_full (hn : threshold ≤ N) (he : Even N) :
    66.842115350996930129 * H N + 66.842115351213820874 * (H N / log N) +
      11.6595771 * A78N17.plus00 N + retained N < Budget64.S N := by
  have h := signed_full hn he
  have hd := zero_variation hn he
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  unfold A94N09.Pool.gain uplift A93N09.gain scale at h
  unfold scale at hd
  linarith only [h,hd,(A93N09.sandwich hn he).1,hw,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.842115350996930129 * H N < Budget64.S N := by
  linarith only [shifted_full hn he,retained_nn hn,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms shifted_full

/-- The threshold and predicates agree with Overlap93.fixed_rows. -/
theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528015773271315778 ∧
    Budget64.rowFee N < 1.528015773271315778 ∧
    66.842115350996930129 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.528015773271315778 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

#print axioms signed_full
#print axioms positive
#print axioms fixed_rows

end Article169.A97N03
