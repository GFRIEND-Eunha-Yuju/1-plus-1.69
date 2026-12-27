import Close84

/-! Transfer the actual corrected error to the absolute progression error.
The second transfer keeps the real-zero exponent throughout partial summation. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 900000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A85N03
open Finset Real Sift Wider51 Charge55 Modal79 Power79
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open private Article169.A77N12.cn from A77N12
variable {N d : ℕ} {Y a : ℝ} {p : A80N05.Pair} {z : ℂ}

/-- Only multiples of the original conductor receive the bias. -/
theorem support (N d : ℕ) (Y : ℝ) :
    totalErr N ≤ Bias79.error N d Y +
      |Y| * ∑ q ∈ A76N12.multiples N d, (q.totient : ℝ)⁻¹ := by
  rw [totalErr, Bias79.error, mul_sum, A76N12.multiples, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  by_cases h : d ∣ q
  · simpa only [Bias79.rest, Bias79.bias, h, ite_true, sub_zero, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.totient), ← div_eq_mul_inv] using
      abs_sub_le (Ux17.E N q) (Y / q.totient) 0
  · simp [Bias79.rest, Bias79.bias, h]

theorem transfer (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (ha : 0 ≤ a) (hy : |Y| ≤ a * T09.X N) :
    totalErr N ≤ Bias79.error N d Y + a * (0.490912 * H N * log N ^ 2 / d.totient) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have ht : 0 < (d.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  refine (support N d Y).trans (add_le_add le_rfl ?_)
  have hu := hy.trans (mul_le_mul_of_nonneg_left (BL01.mass_le hn) ha)
  refine (mul_le_mul hu (A78N12.multiple_phi hn he hd)
    (sum_nonneg fun _ _ => by positivity) ((abs_nonneg _).trans hu)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  unfold H
  field_simp
  linarith only [Article169.A77N12.cn N,
    mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]

theorem conductor (hn : threshold ≤ N) (he : Even N) (hc : Page81.Candidate N p z) :
    totalErr N ≤ 0.000186 * H N + 0.490912 * H N * log N ^ 2 / p.1.totient := by
  obtain ⟨Y,hy,hb⟩ := Floor82.corrected hn he hc
  have hd : 0 < p.1 := lt_of_lt_of_le (by decide) (Page81.large hn hc)
  have h := transfer hn he hd zero_le_one (by rwa [one_mul] : |Y| ≤ 1 * T09.X N)
  rw [one_mul] at h
  exact h.trans (add_le_add hb le_rfl)

#print axioms conductor

/-- On the support of the Abel cut, the Page radius controls the difference
between the damping factors at m and at the full endpoint N. -/
theorem on_cut (hn : threshold ≤ N) (hc : Page81.Candidate N p z)
    {m : ℕ} (hm : A77N12.cutoff N 1e-54 < m) :
    (m:ℝ) ^ z.re / z.re ≤ 1.00001 / exp ((1-z.re) * log N) * m := by
  obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hb : 0 < z.re := by linarith only [hl]
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hL : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < log N := zero_lt_one.trans_le hL
  unfold A77N12.cutoff at hm
  have hm0 : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hQ := A81N05.cutoff_ge hn
  let R := 18 * (A81N05.cutoff N)^2
  have hr : 1 < R := by
    dsimp [R]
    linarith only [one_le_pow₀ (n:=2) hQ]
  have hlog := log_pos hr
  have hdiff : log N - log m ≤ log R := by
    rw [← log_div hN.ne' hm0.ne']
    apply log_le_log (by positivity)
    calc
      _ ≤ 10^54 * log N := by
        rw [div_le_iff₀ hm0]
        linarith only [(div_lt_iff₀ hp).mp hm]
      _ ≤ A81N05.cutoff N := by
        have hh := mul_le_mul_of_nonneg_right (Grid80.tall hn) hp.le
        unfold A81N05.cutoff
        linarith only [hh,pow_le_pow_right₀ hL (by decide : 2 ≤ 7),hp]
      _ ≤ R := by
        dsimp [R]
        linarith only [le_self_pow₀ hQ (by decide : 2 ≠ 0),hQ]
  have hrad : 1-z.re ≤ 1 / (500000 * log R) := sub_le_comm.mp hc.2.2.1
  have hgap : (1-z.re) * (log N - log m) ≤ 0.000002 := by
    refine (mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr hu.le)).trans ?_
    linarith only [(le_div_iff₀ (by positivity : 0 < 500000 * log R)).mp hrad]
  have hβ : 0.999999 ≤ z.re := by
    have h := hc.2.2.1
    linarith only [h,Page81.radius_le hn]
  have hcost : exp ((1-z.re)*(log N-log m)) ≤ 1.00001 * z.re := by
    have h := Real.add_one_le_exp (-((1-z.re)*(log N-log m)))
    rw [exp_neg, ← one_div] at h
    have h' : 0.999998 ≤ 1 / exp ((1-z.re)*(log N-log m)) := by
      linarith only [h,hgap]
    linarith only [(le_div_iff₀ (exp_pos _)).mp h',hβ]
  have eq : exp (log m * z.re) * exp ((1-z.re)*log N) =
      exp ((1-z.re)*(log N-log m)) * m := by
    rw [← exp_add, show log m * z.re + (1-z.re) * log N =
      (1-z.re)*(log N-log m) + log m by ring, exp_add, exp_log hm0]
  rw [Real.rpow_def_of_pos hm0,div_mul_eq_mul_div,div_le_div_iff₀ hb (exp_pos _),eq]
  exact (mul_le_mul_of_nonneg_right hcost hm0.le).trans_eq (by ring)


end Article169.A85N03

/- Extend the contour argument of Line82, Ordinary82, Near82 and Pooled82
from the quadratic grid to every integer in the tail of the Abel sum. -/
namespace Article169.A85N03
set_option maxHeartbeats 2400000
open Real
structure Endpoint (N m : ℕ) : Prop where
  upper : m ≤ N
  size : 3 < (m:ℝ) ∧ 10^38 ≤ log m
  scale : 0.99999 * log N ≤ log m

namespace Continuous
open A80N05 B81N09 LeanLab.PNTPort LeanLab.PNTPort.PsiChi
open Line82 (ratio box)
open Prime82 (smooth match_power)
open Complex (I Rectangle)
open DirichletCharacter (LFunction)
open ArithmeticFunction (vonMangoldt)
open private Article169.A81N11.bump from A81N11
local notation "F" => Article169.A81N11.bump
variable {N m : ℕ} {p : Pair} {s z : ℂ}

lemma level (hk : Endpoint N m) : log N ≤ 2 * log m := by
  linarith only [hk.scale,log_natCast_nonneg N]

lemma strip (hn : threshold ≤ N) (hk : Endpoint N m) (hp : p ∈ low N N) [NeZero p.1]
    (hs : 1 - w m ≤ s.re) (hu : s.re ≤ 2) (ht : |s.im| ≤ T m)
    (hd : ∀ z : ℂ, Page81.Candidate N p z → w m / 4 ≤ ‖s-z‖) :
    ratio p s ≤ log m ^ 2 := by
  refine (B81N05.derivative_bound hn hk.size.2 hk.scale hp hs hu ht hd).2.trans ?_
  nlinarith only [hk.size.2]

lemma residue_est (hn : threshold ≤ N) (hk : Endpoint N m) (hz : Page81.Candidate N p z) :
    ‖Prime82.residue m z - (( (m:ℝ) ^ z.re / z.re : ℝ) : ℂ)‖ ≤ 0.01 * m / log m ^ 14 := by
  obtain ⟨hi,hl,hu⟩ := A81N05.real_box hn hz.1 hz.2.1 hz.2.2
  have h := B81N03.residue_err (by linarith only [hk.size.1] : (1:ℝ) ≤ m)
    hk.size.2 hl.le hu.le
  have e : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  rw [e] at h
  exact h

theorem left (hn : threshold ≤ N) (hk : Endpoint N m) (hp : p ∈ low N N) [NeZero p.1]
    (t : ℝ) (ht : |t| ≤ T m) :
    ratio p ((a N p m:ℂ) + t*I) ≤ log m^2 := by
  have hy := hk.size.2
  have h := bounds N p hy
  refine (strip hn hk hp ?_ ?_ ?_
    (fun _ hz => left_gap hn hy hz t))
  · simpa [w,L] using h.1
  · simpa using h.2.2.2.le.trans (show (1:ℝ) ≤ 2 by norm_num)
  · simpa [T] using ht

theorem horizontal (hn : threshold ≤ N) (hk : Endpoint N m) (hp : p ∈ low N N) [NeZero p.1]
    (σ : ℝ) (hσ : a N p m ≤ σ) (hσ' : σ ≤ b m) :
    ratio p ((σ:ℂ) + (T m:ℂ)*I) ≤ log m^2 ∧
    ratio p ((σ:ℂ) + -(T m:ℂ)*I) ≤ log m^2 := by
  have hy := hk.size.2
  have ht : 0 ≤ T m := by linarith only [height_min hy]
  have hl := (bounds N p hy).1.trans hσ
  have hu := hσ'.trans (sides hy).2.1
  constructor
  · refine (strip hn hk hp ?_ ?_ ?_
      (fun _ hz => (horizontal_gap hn hy hz σ).1))
    · simpa [w,L] using hl
    · simpa using hu
    · simp [abs_of_nonneg ht]
  rw [neg_mul,← sub_eq_add_neg]
  refine (strip hn hk hp ?_ ?_ ?_
    (fun _ hz => (horizontal_gap hn hy hz σ).2))
  · simpa [w,L] using hl
  · simpa using hu
  · simp [abs_of_nonneg ht]

theorem right (_hn : threshold ≤ N) (hk : Endpoint N m) (p : Pair) [NeZero p.1] (t : ℝ) :
    ratio p ((b m:ℂ) + t*I) ≤ log m^2 := by
  simpa only [b,one_div,ratio] using B81N04.right p.2 hk.size.2 t

theorem regular_sum (hn : threshold ≤ N) (hk : Endpoint N m) (hp : p ∈ low N N) [NeZero p.1]
    (h : ¬ ∃ z, Near N p m z) :
    ‖smooth p m‖ ≤ 0.1 * m / Real.log m^14 := by
  obtain ⟨hx,hy⟩ := hk.size
  obtain ⟨_,_,ha,hb⟩ := bounds N p hy
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  refine B81N02.smoothed_bound hc hx hy (by linarith only [ha]) hb
    (save N p hx hy) ?_ (right hn hk p) (left hn hk hp) ?_
  · intro s hs
    have hbox : s ∈ Rectangle ((a N p m : ℂ) - I*T m)
        ((b m : ℂ) + I*T m) := by
      simpa only [b,T,Complex.ofReal_pow] using hs
    obtain ⟨l,_,t⟩ := box hy hbox
    exact regular hn hy (level hk) hp h l t
  intro σ hl hr
  simpa only [ratio,T,Complex.ofReal_pow] using horizontal hn hk hp σ hl hr

theorem ordinary (hn : threshold ≤ N) (hk : Endpoint N m) (hp : p ∈ low N N)
    (h : ¬ ∃ z, Near N p m z) :
    ‖BV.psiChi m p.2‖ ≤ 0.11 * m / Real.log m^14 := by
  have hq := (in_packet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have : NeZero p.1 := ⟨by omega⟩
  refine (norm_le_norm_sub_add _ (smooth p m)).trans ?_
  exact (add_le_add (B81N01.unsmooth_fourteen p.2 (by linarith only [hk.size.1] : 0 < (m:ℝ)) hk.size.2) (regular_sum hn hk hp h)).trans_eq (by ring)

theorem shifted (hn : threshold ≤ N) (hk : Endpoint N m) (hp : p ∈ low N N)
    [NeZero p.1] (hz : Near N p m z) :
    let X : ℝ := m
    RectangleIntegral (SmoothedChiIntegrand p.2 F (ε X) X)
      ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X) =
        -(2*π*I) * Prime82.residue X z := by
  intro X
  obtain ⟨hx,hy⟩ := hk.size
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  obtain ⟨hl,_,ha,_⟩ := inside hn hy hz
  have hr : (z.re : ℂ) = z := by
    have h := (A81N05.real_box hn hz.1.1 hz.1.2.1 hz.1.2.2).1
    apply Complex.ext <;> simp [h]
  have u : ∀ s ∈ Rectangle ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X),
      LFunction p.2 s = 0 → s = z.re := by
    intro s hs hs0
    rw [hr]
    obtain ⟨l,r,t⟩ := box hy hs
    exact (Page81.unique hn ((B81N09.rectangle hn hy (level hk) hp).mp
      ⟨hs0,l,r,t⟩).1 hz.1).2
  have h1 : 0 < X := by unfold X; linarith only [hx]
  have he : ε X < 1 := (sides hy).2.2.2.trans_lt (by norm_num)
  have h2 : 0 < a N p X := lt_of_lt_of_le (by norm_num) (bounds N p hy).2.2.1
  have h3 : a N p X < z.re := by unfold X; linarith only [hl,(widths hy).1]
  have h4 : 0 < T X := lt_trans (by norm_num) (height_min hy)
  have h := B81N07.rectangle hc h1 (sides hy).2.2.1 he h2 h3 ha h4
    (by rw [hr]; exact (B81N09.simple hn hz).1)
    (by rw [hr]; exact B81N05.candidate_deriv_ne hn hz.1) u
  rw [hr] at h
  exact h.trans (by unfold Prime82.residue ε; ring)

theorem smoothed_near (hn : threshold ≤ N) (hk : Endpoint N m) (hp : p ∈ low N N)
    [NeZero p.1] (hz : Near N p m z) :
    ‖smooth p m + Prime82.residue m z‖ ≤
      0.1 * m / Real.log m^14 := by
  obtain ⟨hx,hy⟩ := hk.size
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  have hl := (bounds N p hy).2.2.1
  have h2 : Real.log m^2 ≤ Real.log m^49 :=
    pow_le_pow_right₀ (by linarith only [hy]) (by norm_num)
  refine le_trans (B81N11.scaled hc hx rfl hy (by linarith only [hl] : 1/2 ≤ a N p m)
    (bounds N p hy).2.1 (shifted hn hk hp hz) ?_ ?_) ?_
  · exact fun t ht => (left hn hk hp t ht).trans h2
  · intro σ hl hr
    have h := horizontal hn hk hp σ hl hr
    exact ⟨h.1.trans h2,h.2.trans h2⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (pow_nonneg (Real.log_natCast_nonneg _) _)

theorem near (hn : threshold ≤ N) (hk : Endpoint N m) (hp : p ∈ low N N)
    (hz : Near N p m z) :
    ‖BV.psiChi m p.2 + ((↑(m:ℝ):ℂ)^z / z)‖ ≤
      0.12 * m / Real.log m^14 := by
  have hq := (in_packet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have : NeZero p.1 := ⟨by omega⟩
  rw [match_power hn hz.1 _ (Nat.cast_nonneg _)]
  have aux (a b c d : ℂ) : ‖a+d‖ ≤ ‖a-b‖ + ‖b+c‖ + ‖c-d‖ := by
    rw [show a + d = (a-b) + (b+c) - (c-d) by ring]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (aux _ (smooth p m) (Prime82.residue m z) _).trans ?_
  exact (add_le_add (add_le_add (B81N01.unsmooth_fourteen p.2 (by linarith only [hk.size.1] : 0 < (m:ℝ)) hk.size.2)
    (smoothed_near hn hk hp hz)) (residue_est hn hk hz.1)).trans_eq (by ring)

theorem secondary (hn : threshold ≤ N) (hk : Endpoint N m) (hp : p ∈ low N N)
    (hz : Page81.Candidate N p z) :
    ‖BV.psiChi m p.2 + ((↑(m:ℝ):ℂ)^z / z)‖ ≤
      0.12 * m / Real.log m^14 := by
  by_cases h : Near N p m z
  · exact near hn hk hp h
  have hs : ¬ ∃ w, Near N p m w := by
    rintro ⟨w,hw⟩
    obtain ⟨_,rfl⟩ := Page81.unique hn hz hw.1
    exact h hw
  obtain ⟨hx,hy⟩ := hk.size
  have hpos : 0 < z.re := by linarith only [(A81N05.real_box hn hz.1 hz.2.1 hz.2.2).2.1]
  rw [match_power hn hz _ (Nat.cast_nonneg _)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (add_le_add (ordinary hn hk hp hs) (far hn hx hy hz h)).trans_eq (by ring)

theorem clean (hn : threshold ≤ N) (hk : Endpoint N m) (hp : p ∈ low N N)
    (h : ¬ ∃ z, Page81.Candidate N p z) :
    ‖BV.psiChi m p.2‖ ≤ (m:ℝ) / Real.log m^14 := by
  have hs : ¬ ∃ z, Near N p m z := by
    rintro ⟨z,hz⟩
    exact h ⟨z,hz.1⟩
  exact (ordinary hn hk hp hs).trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)) (by positivity))

theorem project (hn : threshold ≤ N) (he : Even N) {M : Choice81.Model}
    (hm : Choice81.Valid N M) (hk : Endpoint N m) (hp : p ∈ low N N) :
    |proj m N p - (if p.1 = M.b ∧ p.2^2 = 1 then M.f m else 0)| ≤
      (m:ℝ) / Real.log m^14 :=
  B81N13.projection hn he hp hm (fun _ hz => (secondary hn hk hp hz).trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num)) (by positivity)))
    (clean hn hk hp)


open Finset Wider51
open private Article169.B81N12.small_powers from B81N12
open private Article169.A81N12.induced from A81N12
variable {q : ℕ} {M : Choice81.Model}

theorem induction_error (hn : threshold ≤ N) (hk : Endpoint N m) (hq : q ∈ slice N) :
    BV.psiBad m q ≤ (m:ℝ) / log m ^ 14 := by
  have hx : 2 ≤ (m:ℝ) := by linarith only [hk.size.1]
  have hl := hk.size.2
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have h3 : (q:ℝ) ≤ N := (Nat.cast_le.mpr h2).trans
    ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ) ^ (0.4999:ℝ))).trans
      (rpow_le_self_of_one_le hn1 (by norm_num)))
  have h4 := log_le_log (Nat.cast_pos.mpr h1) h3
  have hl0 : 0 < log m := by linarith
  have hd : 0 < log 2 := by linarith only [log_two_gt_d9]
  have h5 : log q / log 2 ≤ 4 * log m := by
    rw [div_le_iff₀ hd]
    linarith only [h4,hk.scale,hl0,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le hl0.le]
  refine (BV.psiBad_le (by linarith : (1:ℝ) ≤ m) h1).trans ?_
  exact (mul_le_mul_of_nonneg_right h5 hl0.le).trans
    (by rw [mul_assoc,← sq]; exact Article169.B81N12.small_powers hx hl)

theorem ap (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N M)
    (hk : Endpoint N m) (hq : q ∈ slice N) (hb : (q:ℝ) ≤ 10^30 * log N^7) :
    Correct80.dist N M.b M.f m q ≤ (m:ℝ)/log m^14 + (m:ℝ)/log m^14 := by
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp hq).1).1)
  refine (B81N12.ap_signed hn he hv hq _).trans (add_le_add (induction_error hn hk hq) ?_)
  rw [div_le_iff₀ ht]
  have hc := B81N12.sum_bound (M:=M) (m:=m) hq fun p hp =>
    project hn he hv hk (B81N12.packet_low hq hb hp)
  exact (abs_add_le _ _).trans ((add_le_add
    (A81N11.psi_fourteen (by linarith only [hk.size.1] : 2 ≤ (m:ℝ)) hk.size.2) hc).trans_eq
      (by ring))

/-- A single conductor cutoff for the entire tail, independent of m. -/
def limit (N : ℕ) := 10^24 * log N ^ 7

theorem limit_min (hn : threshold ≤ N) : 1 ≤ limit N :=
  one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by linarith only [Grid80.tall hn]))

private theorem price {x y L : ℝ} (hx : 0 ≤ x) (hy : 10^38 ≤ y)
    (hL : 10^40 ≤ L) (hyL : y ≤ L) (hLy : L ≤ 2*y) :
    0.324021 * L * (4 * (10^24 * L^7) * (x/y^14 + x/y^14 + x/y^14) +
      25000 * y^4 * (x/(10^24 * L^7))) ≤ 1e-51 * x / L := by
  have h1 : 0 < L := by linarith only [hL]
  have h2 : 0 < y := by linarith only [hy]
  have h3 : 10^90 * L^9 ≤ y^14 := by
    have h4 : (10:ℝ)^114 ≤ y^3 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^38) hy 3
    have h5 := pow_le_pow_left₀ h1.le hLy 9
    rw [mul_pow] at h5
    calc
      _ ≤ y^5 * y^9 := by
        have ha : 10^90 * (2:ℝ)^9 ≤ y^5 := by
          linarith only [h4,pow_le_pow_right₀ (by linarith only [hy] : 1 ≤ y) (by decide : 3 ≤ 5)]
        linarith only [h5,mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ y^9)]
      _ = _ := by ring
  have h4 : 10^38 * y^4 ≤ L^5 := by
    rw [show L^5 = L*L^4 by ring]
    exact mul_le_mul (by linarith only [hL]) (pow_le_pow_left₀ h2.le hyL _) (by positivity) h1.le
  have ha : 0.324021 * L * (4 * (10^24 * L^7) * (x/y^14 + x/y^14 + x/y^14)) ≤
      5e-52 * x / L := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h3 hx,mul_nonneg hx (by positivity : 0 ≤ L^9)]
  have hb : 0.324021 * L * (25000 * y^4 * (x/(10^24 * L^7))) ≤ 5e-52 * x / L := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h4 hx,mul_nonneg hx (by positivity : 0 ≤ y^4)]
  rw [mul_add]
  exact (add_le_add ha hb).trans_eq (by ring)

theorem estimate (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N M)
    (hk : Endpoint N m) {d : ℕ} {f : ℕ → ℝ} (hd : d ∈ A81N12.lower N (limit N))
    (hcompat : ∀ q ∈ A81N12.lower N (limit N),
      Correct80.dist N d f m q = Correct80.dist N M.b M.f m q) :
    Modal79.discrepancy N d f m ≤ (N:ℝ)/(1+log N)^136 + 1e-51 * m / log N := by
  obtain ⟨hx,hy⟩ := hk.size
  have h0 : 0 < (m:ℝ) := by linarith
  have hy0 : 0 < log m := by linarith only [hy]
  have hL := Grid80.tall hn
  have hl : 0 < log N := by linarith only [hL]
  have hb := limit_min hn
  have hu : 1000 * limit N ≤ 10^30 * log m ^ 7 := by
    have h := pow_le_pow_left₀ hl.le (level hk) 7
    rw [mul_pow] at h
    unfold limit
    linarith only [h,pow_nonneg hy0.le 7]
  have hQ := (A80N05.coverage hn (Nat.cast_le.mpr hk.upper) h0 hk.scale).trans
    (Nat.floor_mono (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by linarith only [hb]) hu))
  have hbal : A81N12.Balanced N d f m (limit N) ((m:ℝ)/log m^14 + (m:ℝ)/log m^14) := by
    refine A81N12.of_pointwise (by linarith only [hb]) (by positivity) fun q hq => ?_
    rw [hcompat q hq]
    refine ap hn he hv hk (mem_filter.mp hq).1 ((mem_filter.mp hq).2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hi := Article169.A81N12.induced (by linarith only [hb] : 0 ≤ limit N)
    (by positivity : 0 ≤ (m:ℝ)/log m^14) hbal
    (fun q hq => induction_error hn hk (mem_filter.mp hq).1)
  have hh := A81N12.high_bound (by linarith only [hx] : 2 ≤ (m:ℝ)) hy hb (by linarith only [hu,hb])
  refine (A81N12.transfer (f:=f) hd hn he hk.upper hQ hb).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (add_le_add hi hh) (by positivity : 0 ≤ 0.324021 * log N)).trans
    (price h0.le hy hL (log_le_log h0 (Nat.cast_le.mpr hk.upper)) (level hk))

end Continuous

open Finset Abel54 Pool54 Sift Charge55 Wider51
open Modal79 (amplitude discrepancy)
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open private Article169.A77N12.log_floor Article169.A77N12.cn from A77N12
open private Article169.Side75A12.large from Side75A12
variable {N m d : ℕ} {M : Choice81.Model} {p : A80N05.Pair} {z : ℂ}

def tailFn (N : ℕ) (f : ℕ → ℝ) (m : ℕ) :=
  if A77N12.cutoff N 1e-54 < m then f m else 0

theorem endpoint (hn : threshold ≤ N) (hm : m ≤ N) (hm0 : 2 ≤ m)
    (hc : A77N12.cutoff N 1e-54 < m) : Endpoint N m := by
  have hL := Grid80.tall hn
  have hl : 0 < log N := by linarith only [hL]
  have h1 : 1 ≤ log N := by linarith only [hL]
  have ht : 10.287 * log N ≤ 1e-54 * (1+log N)^137 := by
    have hs : (10:ℝ)^80 ≤ log N ^ 2 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^40) hL 2
    have hh : log N ^ 3 ≤ (1+log N)^137 :=
      (pow_le_pow_left₀ hl.le (show log N ≤ 1+log N by linarith) 3).trans
        (pow_le_pow_right₀ (by linarith) (by decide))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1e-54))
    linarith only [mul_le_mul_of_nonneg_right hs hl.le,hl]
  have hfirst : A77N12.first N ≤ A77N12.cutoff N 1e-54 := by
    rw [A77N12.first,A77N12.cutoff,div_le_div_iff₀ (by positivity) hl]
    rw [mul_right_comm (10.287:ℝ) (N:ℝ),mul_right_comm (1e-54:ℝ) (N:ℝ)]
    exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
  have ha := Article169.A77N12.log_floor hn (hfirst.trans hc.le)
  have hy : 10^38 ≤ log m := by linarith only [ha,hL]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨hm,⟨by linarith only [hy,log_le_sub_one_of_pos hp],hy⟩,by linarith only [ha,hl]⟩

private theorem totals (hn : threshold ≤ N) :
    2 * ((N:ℝ)/(1+log N)^136) + 1e-51 / log N * T09.X N ≤ 3e-51 * H N := by
  have hL := Grid80.tall hn
  have hl : 0 < log N := by linarith only [hL]
  have h0 := Nat.cast_nonneg (α:=ℝ) N
  have hb : 10^60 * log N ^ 2 ≤ (1+log N)^136 := by
    have hs : (10:ℝ)^80 ≤ log N ^ 2 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^40) hL 2
    have hh : log N ^ 4 ≤ (1+log N)^136 :=
      (pow_le_pow_left₀ hl.le (show log N ≤ 1+log N by linarith) 4).trans
        (pow_le_pow_right₀ (by linarith) (by decide))
    refine le_trans ?_ hh
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (log N)),sq_nonneg (log N)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left h0 (by positivity) hb) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (BL01.mass_le hn) (by positivity : 0 ≤ 1e-51 / log N))).trans ?_
  unfold H
  field_simp
  linarith only [h0,Article169.A77N12.cn N,mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) h0]

/-- Integrate over every actual Abel endpoint. The only omitted initial
segment has length at most 10⁻⁵⁴ N/log N. -/
theorem integrated (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N M)
    {f : ℕ → ℝ} (hd : d ∈ A81N12.lower N (Continuous.limit N))
    (hcompat : ∀ m q, q ∈ A81N12.lower N (Continuous.limit N) →
      Correct80.dist N d f m q = Correct80.dist N M.b M.f m q) :
    Bias79.error N d (amplitude N (tailFn N f)) ≤ 1e-50 * H N := by
  let F := B76N12.front N (A77N12.cutoff N 1e-54)
  have hf : F ⊆ cuts N := filter_subset _ _
  have hfront : (∑ m ∈ F, diff N m * discrepancy N d (tailFn N f) m) =
      B76N12.bill N F := by
    refine sum_congr rfl fun m hm => ?_
    have h : ¬ A77N12.cutoff N 1e-54 < m := not_lt.mpr (mem_filter.mp hm).2.2
    simp [discrepancy,Modal79.target,Bias79.bias,tailFn,h,Side75A12.discrepancy,Prefix54.err]
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have htail : (∑ m ∈ cuts N \ F, diff N m * discrepancy N d (tailFn N f) m) ≤
      3e-51 * H N := by
    let E := (N:ℝ)/(1+log N)^136
    let c := (1e-51:ℝ)/log N
    have hE : 0 ≤ E := by unfold E; positivity
    have hc : 0 ≤ c := by unfold c; positivity
    calc
      _ ≤ ∑ m ∈ cuts N \ F, (diff N m * E + c * (diff N m * m)) := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hm
        obtain ⟨hm0,hmu⟩ := cut_bounds ha
        have hm' : A77N12.cutoff N 1e-54 < m := by
          by_cases ht : m = N-2
          · subst m
            exact A77N12.cutoff_lt hn (by norm_num)
          exact lt_of_not_ge fun h => hb (mem_filter.mpr ⟨ha,lt_of_le_of_ne hmu ht,h⟩)
        have hk := endpoint hn (hmu.trans (Nat.sub_le _ _)) hm0 hm'
        have eq : discrepancy N d (tailFn N f) m = discrepancy N d f m := by
          simp only [discrepancy,Modal79.target,tailFn,ite_eq_left hm']
        rw [eq]
        refine (mul_le_mul_of_nonneg_left
          (Continuous.estimate hn he hv hk hd (hcompat m)) (Abel54.pos ha)).trans_eq ?_
        change diff N m * (E + 1e-51 * m / log N) = _
        rw [mul_add]
        congr 1
        unfold c
        ring
      _ ≤ ∑ m ∈ cuts N, (diff N m * E + c * (diff N m * m)) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun m hm _ =>
          add_nonneg (mul_nonneg (Abel54.pos hm) hE)
            (mul_nonneg hc (mul_nonneg (Abel54.pos hm) (Nat.cast_nonneg _)))
      _ ≤ 3e-51 * H N := by
        rw [sum_add_distrib,← sum_mul,← mul_sum]
        have h := totals hn
        rw [← Sharp54.mass_eq (Article169.Side75A12.large hn)] at h
        exact (add_le_add (mul_le_mul_of_nonneg_right (small_mass N) hE) le_rfl).trans h
  have h := Modal79.transfer hn d (tailFn N f)
  rw [← sum_sdiff hf,hfront] at h
  have hh : B76N12.bill N F ≤ 0.87046 * 1e-54 * H N + 2 * (H N / 10^150) :=
    A77N12.front_estimate hn he (by norm_num)
  linarith only [h,htail,hh,P13.hpos (above hn)]

#print axioms integrated
set_option maxHeartbeats 400000

/-- The finite conductor cutoff is uniform across endpoints. -/
theorem corrected (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N M)
    (hb : (M.b:ℝ) ≤ Continuous.limit N) :
    Bias79.error N M.b (amplitude N (tailFn N M.f)) ≤ 1e-50 * H N :=
  integrated (d:=M.b) (f:=M.f) hn he hv (mem_filter.mpr ⟨B81N12.conductor_mem hn hv,hb⟩) (fun _ _ _ => rfl)

theorem plain (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N Choice81.plain) :
    totalErr N ≤ 1e-50 * H N := by
  have h := corrected hn he hv (by simpa [Choice81.plain] using Continuous.limit_min hn)
  simpa [Bias79.error,Bias79.rest,Bias79.bias,amplitude,tailFn,totalErr,Choice81.plain] using h

theorem beyond (hn : threshold ≤ N) (he : Even N) (hv : Choice81.Valid N M)
    (hb : Continuous.limit N < (M.b:ℝ)) :
    totalErr N ≤ 1e-50 * H N := by
  have ho : 1 ∈ A81N12.lower N (Continuous.limit N) :=
    mem_filter.mpr ⟨A76N12.down (B81N12.conductor_mem hn hv) (one_dvd _),
      by simpa using Continuous.limit_min hn⟩
  have hcompat (m q : ℕ) (hq : q ∈ A81N12.lower N (Continuous.limit N)) :
      Correct80.dist N 1 (fun _ => 0) m q = Correct80.dist N M.b M.f m q := by
    have hq0 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    have hd : ¬ M.b ∣ q := fun ht => (not_le.mpr hb)
      ((Nat.cast_le.mpr (Nat.le_of_dvd hq0 ht)).trans (mem_filter.mp hq).2)
    simp [Correct80.dist,Correct80.correction,hd]
  have h := integrated (d:=1) (f:=fun _ => 0) hn he hv ho hcompat
  simpa [Bias79.error,Bias79.rest,Bias79.bias,amplitude,tailFn,totalErr] using h

theorem power_amplitude (hn : threshold ≤ N) (hc : Page81.Candidate N p z)
    {σ : ℝ} (hs : |σ| ≤ 1) :
    |amplitude N (tailFn N (Power79.value z.re σ))| ≤
      (1.00001 / exp ((1-z.re) * log N)) * T09.X N := by
  have hb : 0 < z.re := by
    have h := (A81N05.real_box hn hc.1 hc.2.1 hc.2.2).2.1
    linarith only [h]
  rw [← Sharp54.mass_eq (Article169.Side75A12.large hn),mass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul,abs_of_nonneg (Abel54.pos hm),mul_left_comm _ (diff N m)]
  refine mul_le_mul_of_nonneg_left ?_ (Abel54.pos hm)
  unfold tailFn
  split
  next h =>
    have hv : 0 ≤ (m:ℝ)^z.re / z.re := by positivity
    rw [Power79.value,abs_mul,abs_of_nonneg hv]
    exact (mul_le_of_le_one_left hv hs).trans (on_cut hn hc h)
  next => rw [abs_zero]; positivity

theorem weighted (hn : threshold ≤ N) (he : Even N) (hc : Page81.Candidate N p z) :
    totalErr N ≤ 1e-50 * H N +
      0.490917 * H N * log N ^ 2 / (p.1.totient * exp ((1-z.re)*log N)) := by
  have hv : Choice81.Valid N (Choice81.adjusted N p z) := Or.inr ⟨p,z,hc,rfl⟩
  have hp := P13.hpos (above hn)
  rcases le_or_gt ((Choice81.adjusted N p z).b:ℝ) (Continuous.limit N) with h|h
  · have hs : |-(p.2 N).re| ≤ 1 := by
      rw [abs_neg]
      exact (Complex.abs_re_le_norm _).trans (p.2.norm_le_one _)
    have hd0 : 0 < p.1 := lt_of_lt_of_le (by decide) (Page81.large hn hc)
    have hh := transfer hn he hd0 (by positivity) (power_amplitude hn hc hs)
    have hbound := corrected hn he hv h
    dsimp only [Choice81.adjusted] at hbound
    refine hh.trans (add_le_add hbound ?_)
    have ht0 : 0 < (p.1.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd0)
    have hL : 0 < log N := by linarith only [Sector.at_tower hn]
    field_simp
    norm_num
  exact (beyond hn he hv h).trans (le_add_of_nonneg_right (by positivity))

#print axioms corrected
#print axioms weighted
#print axioms plain
#print axioms beyond

/-- The reduced conductor barrier, including the entire Page attenuation. -/
theorem medium (hn : threshold ≤ N) (he : Even N) (hc : Page81.Candidate N p z)
    (h : 1722.516 * log N ^ 2 ≤ p.1.totient * exp ((1-z.re)*log N)) :
    totalErr N ≤ 0.000285 * H N := by
  have hp := P13.hpos (above hn)
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (weighted hn he hc).trans ?_
  refine (add_le_add le_rfl
    (div_le_div_of_nonneg_left (by positivity) (by positivity) h)).trans ?_
  field_simp
  linarith only [hp]

theorem narrow (hn : threshold ≤ N) (he : Even N)
    (h : 0.000285 * H N < totalErr N) :
    ∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2 ∧
      t.1.1.totient * exp ((1-t.2.re)*log N) < 1722.516 * log N ^ 2 := by
  obtain ⟨p,z,hc⟩ := Range83.locate hn he h
  refine ⟨⟨p,z⟩,⟨hc,lt_of_not_ge fun hs => (not_le.mpr h) (medium hn he hc.1 hs)⟩,?_⟩
  rintro ⟨q,w⟩ hw
  obtain ⟨h1,h2⟩ := Page81.unique hn hw.1.1 hc.1
  exact Prod.ext h1 h2

/-- The corrected estimate needed by the signed sieve, or a raw estimate
when the conductor is too large for the finite AP cutoff. -/
theorem dichotomy (hn : threshold ≤ N) (he : Even N) :
    totalErr N ≤ 1e-50 * H N ∨
    ∃ (d : ℕ) (Y : ℝ), 10^100 ≤ d ∧ Squarefree d ∧ |Y| ≤ T09.X N ∧
      Bias79.error N d Y ≤ 1e-50 * H N := by
  by_cases hh : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := hh
    have hv : Choice81.Valid N (Choice81.adjusted N p z) := Or.inr ⟨p,z,hc,rfl⟩
    rcases le_or_gt ((Choice81.adjusted N p z).b:ℝ) (Continuous.limit N) with hb|hb
    · obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
      have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
        (mem_filter.mp hc.1).2).1
      have hco := corrected hn he hv hb
      dsimp only [Choice81.adjusted] at hco
      refine Or.inr ⟨p.1,amplitude N (tailFn N (Power79.value z.re (-(p.2 N).re))),
        Page81.large hn hc,hd,?_,hco⟩
      apply Modal79.amplitude_le hn
      intro m hm
      unfold tailFn
      split
      next h =>
        have hs : |-(p.2 N).re| ≤ 1 := (abs_neg _).le.trans
          ((Complex.abs_re_le_norm _).trans (p.2.norm_le_one _))
        obtain ⟨ha,hb'⟩ := cut_bounds hm
        have hk := endpoint hn (hb'.trans (Nat.sub_le _ _)) ha h
        have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
        have h9 : (9:ℝ) ≤ m := by linarith only [hk.size.2,log_le_sub_one_of_pos hm0]
        have ht := (Power79.profile hl.le hu.le hs N).size m hb'
        rw [Power79.uncut hl.le hu.le (show 9 ≤ m by exact_mod_cast h9)] at ht
        exact ht
      next => rw [abs_zero]; exact Nat.cast_nonneg _
    exact Or.inl (beyond hn he hv hb)
  exact Or.inl (plain hn he (.inl ⟨hh,rfl⟩))

/-- Keep the full R84 signed refund. -/
theorem signed (hn : threshold ≤ N) (he : Even N) :
    66.58706791338459 * H N + 66.587100635461 * (H N / log N) +
      Sieve84.saved N < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  rcases dichotomy hn he with h|⟨d,Y,hx,hd,hy,hb⟩
  · linarith only [hp,hh,h,Sieve84.regular hn he]
  by_cases hs : d.primeFactors ⊆ small N ordinary
  · have hq : modulus d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hd
    have hbig : 10^20 ≤ d := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) hx
    have hM : Bias79.Model N d.primeFactors Y := ⟨hs,by rwa [hq],hy⟩
    have hu := Sieve84.corrected hM hn he
    rw [hq] at hu
    have hk : 0 ≤ Bias79.hard N d Y := sum_nonneg fun _ _ => abs_nonneg _
    linarith only [hp,hh,hb,hk,hu]
  linarith only [hp,hh,hb,Sieve84.regular hn he,Conductor79.outside hn he hs Y]

theorem rows (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.542185076 ∧ Budget64.rowFee N < 1.542185076 := by
  have hp := P13.hpos (above hn)
  have hs : Budget64.rowFee N < 1.542185076 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [signed hn he,Sieve84.nonneg hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

theorem margin (hn : threshold ≤ N) (he : Even N) :
    Close84.limit N + 0.003348 * H N < Close83.rowBill N +
      18 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  unfold Close84.limit Close83.rowBill
  linarith only [signed hn he,Ledger77.account hn]

#print axioms medium
#print axioms narrow
#print axioms dichotomy
#print axioms signed
#print axioms rows
#print axioms margin
set_option maxHeartbeats 1300000

/-- On this part of the old exceptional window both actual error bills
are strictly negative. The two bounds feed separate counting inequalities. -/
theorem erase (hn : threshold ≤ N) (he : Even N) (hc : Page81.Candidate N p z)
    (h : 3610 * log N ^ 2 ≤ p.1.totient * exp ((1-z.re)*log N)) :
    totalErr N ≤ 0.000136 * H N ∧
    A81N16.pairErr N ≤ -(0.00000017634919 * H N) ∧
    A81N16.shortErr N ≤ -(0.00003166691096 * H N) := by
  have hp := P13.hpos (above hn)
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have herr : totalErr N ≤ 0.000136 * H N := by
    refine (weighted hn he hc).trans ?_
    refine (add_le_add le_rfl
      (div_le_div_of_nonneg_left (by positivity) (by positivity) h)).trans ?_
    field_simp
    linarith only [hp]
  refine ⟨herr,?_⟩
  have hi : 0 ≤ A81N16.improvement N := by
    unfold A81N16.improvement
    exact (le_max_left _ _).trans (le_max_left _ _)
  constructor <;>
    simp only [A81N16.pairErr,A81N16.shortErr,
      A80N16.pairBill,A80N16.shortBill,A79N16.debit,add_max] <;>
    apply max_le <;>
    linarith only [herr,hi,hp,A79N16.split_marked N,
      R70A12.marked_le N,A79N16.fee_nn N 1,A79N16.fee_nn N 2,
      A79N16.fee_nn N 3,A79N16.fee_nn N 4]

theorem ordinary_over (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N)
    (herr : totalErr N ≤ 1e-50 * H N) :
    Close83.Over N 0.2016467091319638 0.00233498343503233 0.200563997899778954 := by
  have hp := P13.hpos (above hn)
  have hi : 0 ≤ A81N16.improvement N := by
    unfold A81N16.improvement
    exact (le_max_left _ _).trans (le_max_left _ _)
  have h : A81N16.pairErr N ≤ -(0.000476134944619999 * H N) ∧
      A81N16.shortErr N ≤ -(0.000476134944619999 * H N) := by
    constructor <;>
      simp only [A81N16.pairErr,A81N16.shortErr,
        A80N16.pairBill,A80N16.shortBill,A79N16.debit,add_max] <;>
      apply max_le <;>
      linarith only [herr,hi,hp,A79N16.split_marked N,
        R70A12.marked_le N,A79N16.fee_nn N 1,A79N16.fee_nn N 2,
        A79N16.fee_nn N 3,A79N16.fee_nn N 4]
  obtain ⟨a,b,c⟩ := Close83.losses hn he hd
  exact ⟨by linarith only [a,h.1,hp],by linarith only [b,h.2,hp],by linarith only [c,herr,hp]⟩

theorem alternative (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (∃! t : A80N05.Pair × ℂ, Range83.Window N t.1 t.2 ∧
      t.1.1.totient * exp ((1-t.2.re)*log N) < 1722.516 * log N ^ 2) ∨
    Close83.Over N 0.20057475053654379483 0.001294515401382328 0.1997089978997789436 := by
  rcases le_or_gt (totalErr N) (0.000285 * H N) with herr|h
  · obtain ⟨hp,hq⟩ := Tight83.medium hn herr
    obtain ⟨a,b,c⟩ := Close83.losses hn he hd
    exact Or.inr ⟨by linarith only [a,hp,P13.hpos (above hn)],by linarith only [b,hq],
      by linarith only [c,herr]⟩
  exact Or.inl (narrow hn he h)

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : Close83.rowBill N ≤ Close84.limit N + 0.003348 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,margin hn he]

#print axioms erase
#print axioms ordinary_over
#print axioms alternative
#print axioms point

#print axioms Continuous.estimate
end Article169.A85N03
