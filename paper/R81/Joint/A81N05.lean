import Correct80
import Vendor.GoldbachLean.LeanLab.PNTPort.DirichletZF.RealZero
import Vendor.GoldbachLean.LeanLab.PNTPort.DirichletZF.LogDerivStrip

/-! Effective exclusion of competing real primitive characters. The real-axis
pole bound is obtained by finite summation, without an unspecified constant. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 65536
open scoped Classical LSeries.notation ComplexConjugate
namespace Article169.A81N05
open Finset Real LeanLab.PNTPort DirichletZF Chebyshev
open ArithmeticFunction hiding log id
open private Article169.Z12.triangular from Article169.Z12
variable {N m q d : ℕ}

theorem mertens_upper (m : ℕ) :
    (∑ n ∈ Ioc 0 m, Λ n / (n:ℝ)) ≤ log m + 6 := by
  by_cases hm : m = 0
  · simp [hm]
  have h0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have h (n : ℕ) (hn : n ∈ Ioc 0 m) :
      (m:ℝ) * (Λ n / (n:ℝ)) ≤ (↑(m/n : ℕ):ℝ) * Λ n + Λ n := by
    have hn0 := (mem_Ioc.mp hn).1
    have hl : (m:ℝ) < (n:ℝ) * (↑(m/n : ℕ)+1:ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ m hn0
    have hh : (m:ℝ) / n ≤ (↑(m/n : ℕ)+1:ℝ) :=
      (div_le_iff₀ (Nat.cast_pos.mpr hn0)).mpr (by rw [mul_comm]; exact hl.le)
    calc
      _ = (m:ℝ) / n * Λ n := by ring
      _ ≤ _ := by simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hh
                    (vonMangoldt_nonneg (n:=n))
  have ht : (∑ n ∈ Ioc 0 m, log n) ≤ (m:ℝ) * log m := by
    refine (sum_le_sum (fun n hn => log_le_log
      (Nat.cast_pos.mpr (mem_Ioc.mp hn).1) (Nat.cast_le.mpr (mem_Ioc.mp hn).2))).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  have hp : (∑ n ∈ Ioc 0 m, Λ n) ≤ 6 * (m:ℝ) := by
    have hp := psi_le_const_mul_self h0.le
    rw [Chebyshev.psi,Nat.floor_natCast] at hp
    refine hp.trans (mul_le_mul_of_nonneg_right ?_ h0.le)
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have hh := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,← Article169.Z12.triangular le_rfl] at hh
  exact le_of_mul_le_mul_left (by linarith only [ht,hp,hh]) h0

/-- A finite majorant with leading constant one at the pole. -/
private theorem partial_bound (a : ℕ → ℝ) (C : ℝ)
    (h : ∀ m : ℕ, ∑ n ∈ Ioc 0 m, a n ≤ log m + C)
    {u : ℝ} (hu : 0 < u) (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Ioc 0 m, a n * (n:ℝ)^(-u)) +
      (log m + C - ∑ n ∈ Ioc 0 m, a n) * (m:ℝ)^(-u) ≤
        C + (1 - (m:ℝ)^(-u))/u := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    have hq : 0 < ((m+1:ℕ):ℝ) := by positivity
    have hr := rpow_pos_of_pos hp (-u)
    have hs := rpow_pos_of_pos hq (-u)
    have hdec : ((m+1:ℕ):ℝ)^(-u) ≤ (m:ℝ)^(-u) :=
      rpow_le_rpow_of_nonpos hp (Nat.cast_le.mpr (Nat.le_succ _)) (by linarith)
    have hh := mul_le_mul_of_nonneg_left hdec (sub_nonneg.mpr (h m))
    have ht := log_le_sub_one_of_pos (div_pos hr hs)
    rw [log_div hr.ne' hs.ne',log_rpow hp,log_rpow hq,le_sub_iff_add_le,
      le_div_iff₀ hs] at ht
    rw [sum_Ioc_succ_top (by omega),sum_Ioc_succ_top (by omega)]
    have hx : (log ((m+1:ℕ):ℝ) - log m) * ((m+1:ℕ):ℝ)^(-u) ≤
        (1 - ((m+1:ℕ):ℝ)^(-u))/u - (1 - (m:ℝ)^(-u))/u := by
      rw [← sub_div,le_div_iff₀ hu]
      linarith only [ht]
    linarith only [ih,hx,hh]

private theorem pole_sum (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ m : ℕ, ∑ n ∈ Ioc 0 m, a n ≤ log m + C)
    {u : ℝ} (hu : 0 < u) (b : ℕ → ℝ) (hb : Summable b) (hz : b 0 = 0)
    (he : ∀ n : ℕ, 0 < n → b n = a n * (n:ℝ)^(-u)) :
    (∑' n : ℕ, b n) ≤ 1/u + C := by
  apply hb.tsum_le_of_sum_range_le
  rintro (_|m)
  · rw [sum_range_zero]; positivity
  have heq : (range (m+1)).erase 0 = Ioc 0 m := by
    ext n
    simp only [mem_erase,mem_range,mem_Ioc]
    omega
  rw [← sum_erase_add _ _ (mem_range.mpr (Nat.succ_pos m)),heq,hz,add_zero]
  by_cases hm : m = 0
  · simp [hm]; positivity
  have hp : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  rw [sum_congr (rfl : Ioc 0 m = _) (fun n hn => he n (mem_Ioc.mp hn).1)]
  have hw := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) m) (-u)
  refine (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (h m)) hw)).trans
    ((partial_bound a C h hu m hp).trans ?_)
  rw [add_comm C]
  exact add_le_add (div_le_div_of_nonneg_right (sub_le_self _ hw) hu.le) le_rfl

/-- Explicit one-sided log derivative estimate at every real 1+u, u>0. -/
theorem pole {u : ℝ} (hu : 0 < u) :
    (LSeries ↗ArithmeticFunction.vonMangoldt ((1+u:ℝ):ℂ)).re ≤ 1/u + 6 := by
  have hs : 1 < ((1+u:ℝ):ℂ).re := by simp [hu]
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  rw [LSeries,Complex.re_tsum h]
  refine pole_sum (fun n => Λ n / (n:ℝ)) 6 (by norm_num) mertens_upper hu _
    (Complex.reCLM.summable h) (by simp) ?_
  intro n hn
  have h0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [LSeries.term_of_ne_zero hn.ne',← Complex.ofReal_natCast,← Complex.ofReal_cpow h0.le,
    ← Complex.ofReal_div,Complex.ofReal_re,rpow_add h0,rpow_one,rpow_neg h0.le]
  ring

theorem Z_le : Z ≤ 3 := by
  have h (m : ℕ) : ∑ n ∈ Ioc 0 m, (n:ℝ)⁻¹ ≤ log m + 1 := by
    have he : Ioc 0 m = Icc 1 m := by ext; simp [Nat.succ_le_iff]
    rw [he,add_comm]
    exact Y09.harmonic_bound m
  rw [show (3:ℝ) = 1/(1/2) + 1 by norm_num]
  refine pole_sum (fun n => (n:ℝ)⁻¹) 1 (by norm_num) h (by norm_num) _
    summable_Z (by simp) ?_
  intro n hn
  have h0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [LSeries.term_of_ne_zero hn.ne',← Complex.ofReal_natCast,
    show (3:ℂ)/2 = (((1:ℝ)+1/2:ℝ):ℂ) by norm_num,← Complex.ofReal_cpow h0.le]
  simp only [Pi.one_apply,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
    rpow_add h0,rpow_one,rpow_neg h0.le]
  rw [abs_of_pos (by positivity : 0 < (n:ℝ) * (n:ℝ)^((1:ℝ)/2))]
  ring

theorem K0_le : K0 ≤ 16000 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < (5/6)/(4/5))
  unfold K0
  refine le_trans (add_le_add le_rfl (one_div_le_one_div_of_le
    (by norm_num) (mul_le_mul_of_nonneg_left h
      (by norm_num : (0:ℝ) ≤ (5/6)^2/(4/5)-4/5)))) (by norm_num)

#print axioms pole
#print axioms Z_le
#print axioms K0_le

open DirichletCharacter (LFunction)
variable {η : ℝ} {χ ξ : DirichletCharacter ℂ q} {z w : ℂ}

/-- Closed box at 1. -/
def Box (η : ℝ) (z : ℂ) := 1 - η ≤ z.re ∧ |z.im| ≤ η

def radius (Q : ℝ) := 1 / (500000 * log (18 * Q ^ 2))

private def score [NeZero q] (χ : DirichletCharacter ℂ q) (η : ℝ) (v : ℂ) :=
  ((analyticOrderNatAt (fShift χ 0) v : ℂ) / (((2*η:ℝ):ℂ) - 1/2 - v)).re

variable [NeZero q]

private theorem nn (hχ : χ ≠ 1) (hη : 0 < η) (v : ℂ) (hv : v ∈ Tset hχ 0) :
    0 ≤ score χ η v := by
  refine re_natCast_div_nonneg _ ?_
  have hh := re_lt_of_mem_Tset hv
  simp
  linarith

/-- The minimum of a/(a²+b²) on 2η ≤ a ≤ 3η, |b| ≤ η
is 3/(10η). We keep the analytic multiplicity in the numerator. -/
private theorem contribution (hχ : χ ≠ 1) (hη : 0 < η)
    {v : ℂ} (hv : v ∈ Tset hχ 0) (hb : 1 - η ≤ v.re + 3/2) (hg : |v.im| ≤ η) :
    (analyticOrderNatAt (fShift χ 0) v:ℝ) * (3/(10*η)) ≤ score χ η v := by
  let a := 2*η - 1/2 - v.re
  have hl : 2*η < a := by unfold a; linarith only [re_lt_of_mem_Tset hv]
  have hu : a ≤ 3*η := by unfold a; linarith only [hb]
  have ha : 0 < a := by linarith
  have hh : v.im^2 ≤ η^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v.im) hg 2
  have hp : 0 < a^2 + v.im^2 := by positivity
  have he : score χ η v =
      (analyticOrderNatAt (fShift χ 0) v:ℝ) * (a / (a^2 + v.im^2)) := by
    rw [score,Complex.div_re,Complex.normSq_apply]
    simp [a]
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [div_le_div_iff₀ (by positivity) hp]
  nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 3*a-η by linarith)]

private theorem shift (hχ : χ ≠ 1) (hη : 0 < η) (ht : η ≤ 1/31) :
    (LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) ((1+2*η:ℝ):ℂ)).re +
      (∑ v ∈ Tset hχ 0, score χ η v) ≤ K0 * log (Bt q 0) := by
  have h := shift_with_sum hχ 0 (show 2*η ∈ Set.Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
  simp only [Complex.ofReal_zero,mul_zero,add_zero,Complex.re_sum] at h
  rw [← neg_logDeriv_re_eq_LSeries (by linarith : 1 < 1 + 2*η),Complex.ofReal_add,
    Complex.ofReal_one]
  exact le_sub_iff_add_le.mp h

private theorem budget (hη : 0 < η) (ht : η ≤ 1 / (500000 * log (Bt q 0))) :
    η ≤ 1/31 ∧ 1/(2*η) + 6 + 3*(K0*log (Bt q 0)) < 2*(3/(10*η)) := by
  have hl : 1 ≤ log (Bt q 0) := one_le_log_Bt 0
  have hp : 0 < log (Bt q 0) := by linarith
  have h := (le_div_iff₀ (by positivity : 0 < 500000 * log (Bt q 0))).mp ht
  have h1 := mul_le_mul_of_nonneg_left hl hη.le
  constructor
  · linarith only [h,h1]
  have hk := mul_le_mul_of_nonneg_right K0_le (mul_nonneg hp.le hη.le)
  apply lt_of_mul_lt_mul_right _ hη.le
  rw [add_mul,add_mul,show 1/(2*η)*η = 1/2 by field_simp,
    show 2*(3/(10*η))*η = 3/5 by field_simp; ring]
  linarith only [h,h1,hk]

#print axioms contribution

private theorem at_zero (hχ : χ ≠ 1) (hη : 0 < η) (ht : η ≤ 1/31)
    (hz : LFunction χ z = 0) (hb : Box η z) :
    z-3/2 ∈ Tset hχ 0 ∧ 1 ≤ analyticOrderNatAt (fShift χ 0) (z-3/2) ∧
    3/(10*η) ≤ score χ η (z-3/2) := by
  have hv := mem_Tset_of_box hχ ht hz hb.1 hb.2
  have hord : 1 ≤ analyticOrderNatAt (fShift χ 0) (z-3/2) :=
    one_le_order hχ 0 (mem_Tset.mp hv).2
  refine ⟨hv,hord,?_⟩
  have hm : (1:ℝ) ≤ analyticOrderNatAt (fShift χ 0) (z-3/2) := by exact_mod_cast hord
  exact (le_mul_of_one_le_left (by positivity) hm).trans
    (contribution hχ hη hv (by simpa using hb.1) (by simpa using hb.2))

private theorem score_lt (hχ : χ ≠ 1) (hη : 0 < η)
    (ht : η ≤ 1/(500000*log (Bt q 0))) :
    (∑ v ∈ Tset hχ 0, score χ η v) < 2*(3/(10*η)) := by
  obtain ⟨ha,hb⟩ := budget hη ht
  have hp := mul_nonneg K0_pos.le (log_nonneg (one_lt_Bt (N:=q) 0).le)
  linarith only [hp,hb,shift hχ hη ha,pole (by positivity : 0 < 2*η),
    zeta_plus_L_nonneg χ (by linarith : 1 < 1+2*η)]

/-- Uniqueness within one character, including nonreal characters. -/
theorem page (hχ : χ ≠ 1) (hη : 0 < η) (ht : η ≤ 1/(500000*log (Bt q 0)))
    (hz : LFunction χ z = 0) (hw : LFunction χ w = 0) (hb : Box η z) (hc : Box η w) :
    z = w := by
  by_contra hne
  have ht' := (budget hη ht).1
  obtain ⟨hz',_,hs⟩ := at_zero hχ hη ht' hz hb
  obtain ⟨hw',_,htw⟩ := at_zero hχ hη ht' hw hc
  have hn : z-3/2 ≠ w-3/2 := fun h => hne (sub_left_inj.mp h)
  have hsub : {z-3/2,w-3/2} ⊆ Tset hχ 0 := insert_subset hz' (singleton_subset_iff.mpr hw')
  have h := sum_le_sum_of_subset_of_nonneg (f := score χ η) hsub (fun v hv _ => nn hχ hη v hv)
  rw [sum_pair hn] at h
  linarith only [h,hs,htw,score_lt hχ hη ht]

theorem simple_shift (hχ : χ ≠ 1) (hη : 0 < η) (ht : η ≤ 1/(500000*log (Bt q 0)))
    (hz : LFunction χ z = 0) (hb : Box η z) :
    analyticOrderNatAt (fShift χ 0) (z-3/2) = 1 := by
  obtain ⟨hv,hm,_⟩ := at_zero hχ hη (budget hη ht).1 hz hb
  by_contra hh
  have hm' : (2:ℝ) ≤ analyticOrderNatAt (fShift χ 0) (z-3/2) := by
    exact_mod_cast (show 2 ≤ analyticOrderNatAt (fShift χ 0) (z-3/2) by omega)
  have h := contribution hχ hη hv (by simpa using hb.1) (by simpa using hb.2)
  exact (not_le.mpr (score_lt hχ hη ht)) ((mul_le_mul_of_nonneg_right hm' (by positivity)).trans
    (h.trans (single_le_sum (f:=score χ η) (nn hχ hη) hv)))

/-- Effective Landau--Page at one common modulus for real characters. -/
theorem exceptional (hχ : χ ≠ 1) (hξ : ξ ≠ 1) (hr : χ^2 = 1) (hs : ξ^2 = 1)
    (hη : 0 < η) (ht : η ≤ 1/(500000*log (Bt q 0)))
    (hz : LFunction χ z = 0) (hw : LFunction ξ w = 0) (hb : Box η z) (hc : Box η w) :
    χ = ξ := by
  by_contra hne
  have hmul : χ*ξ ≠ 1 := by
    intro h
    have hh : ξ = ξ⁻¹ := by rw [eq_inv_iff_mul_eq_one,← pow_two,hs]
    exact hne (by rw [hh,eq_inv_iff_mul_eq_one,h])
  obtain ⟨ht',hcost⟩ := budget hη ht
  obtain ⟨hz',_,h1⟩ := at_zero hχ hη ht' hz hb
  obtain ⟨hw',_,h2⟩ := at_zero hξ hη ht' hw hc
  have hs1 := h1.trans (single_le_sum (f:=score χ η) (nn hχ hη) hz')
  have hs2 := h2.trans (single_le_sum (f:=score ξ η) (nn hξ hη) hw')
  have hs3 := sum_nonneg (nn hmul hη)
  linarith only [hs1,hs2,hs3,hcost,shift hχ hη ht',shift hξ hη ht',shift hmul hη ht',
    pole (by positivity : 0 < 2*η),four_nonneg hr hs (by linarith : 1 < 1+2*η)]

#print axioms page
#print axioms simple_shift
#print axioms exceptional

open A80N05 (Pair packet active low lowReal)
variable {Q : ℝ} {p r : Pair}

theorem radius_pos (hQ : 1 ≤ Q) : 0 < radius Q := by
  have hh := one_le_pow₀ hQ (n:=2)
  exact one_div_pos.mpr (mul_pos (by norm_num) (log_pos (by linarith)))

theorem fits (hp : (q:ℝ) ≤ Q^2) : radius Q ≤ 1/(500000*log (Bt q 0)) := by
  have hb : 0 < log (Bt q 0) := log_pos (one_lt_Bt _)
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (log_le_log (by linarith only [one_lt_Bt (N:=q) 0]) ?_) (by norm_num))
  unfold Bt
  rw [abs_zero]
  linarith only [hp,mul_le_mul_of_nonneg_left Z_le (Nat.cast_nonneg q)]

/-- A primitive pair can be used without a global instance at conductor zero. -/
def Root (p : Pair) (z : ℂ) : Prop :=
  ∃ _hp : NeZero p.1, LFunction p.2 z = 0

private theorem lift_zero (h : p.1 ∣ q) (hp : p ∈ packet N)
    (hz : Root p z) :
    DirichletCharacter.changeLevel h p.2 ≠ 1 ∧
      LFunction (DirichletCharacter.changeLevel h p.2) z = 0 := by
  obtain ⟨hd,_,hpr⟩ := A80N05.in_packet.mp hp
  obtain ⟨_,hz⟩ := hz
  have hχ := BV.ne_one_of_isPrimitive hd hpr
  exact ⟨mt (DirichletCharacter.changeLevel_eq_one_iff h).mp hχ,by
    rw [DirichletCharacter.LFunction_changeLevel h p.2 (Or.inl hχ),hz,zero_mul]⟩

/-- Two possibly different primitive conductors. The common modulus is their
product, so the denominator in the uniform box uses log(18 Q²). -/
theorem two_moduli (hQ : 1 ≤ Q) (hp : p ∈ packet N) (hr : r ∈ packet m)
    (hp2 : p.2^2 = 1) (hr2 : r.2^2 = 1)
    (hl : (p.1:ℝ) ≤ Q) (hu : (r.1:ℝ) ≤ Q)
    (hz : Root p z) (hw : Root r w) (hb : Box (radius Q) z) (hc : Box (radius Q) w) :
    p = r ∧ z = w := by
  have h1 := A80N05.in_packet.mp hp
  have h2 := A80N05.in_packet.mp hr
  have hpos : 0 < p.1 * r.1 :=
    Nat.mul_pos (lt_of_lt_of_le (by decide) h1.1) (lt_of_lt_of_le (by decide) h2.1)
  have : NeZero (p.1 * r.1) := ⟨hpos.ne'⟩
  have ht := fits (q:=p.1*r.1) (Q:=Q) (by
    rw [Nat.cast_mul,sq]; exact mul_le_mul hl hu (by positivity) (by linarith))
  have hlp := dvd_mul_right p.1 r.1
  have hlr := dvd_mul_left r.1 p.1
  obtain ⟨hχ,hz'⟩ := lift_zero hlp hp hz
  obtain ⟨hξ,hw'⟩ := lift_zero hlr hr hw
  have heq := exceptional hχ hξ (by rw [← map_pow,hp2,map_one]) (by rw [← map_pow,hr2,map_one])
    (radius_pos hQ) ht hz' hw' hb hc
  have hd := congrArg A80N05.desc heq
  rw [A80N05.desc_lift h1.2.2 hlp,A80N05.desc_lift h2.2.2 hlr] at hd
  rw [← heq] at hw'
  exact ⟨hd,page hχ (radius_pos hQ) ht hz' hw' hb hc⟩

theorem root_real (hQ : 1 ≤ Q) (hp : p ∈ packet N) (hp2 : p.2^2 = 1)
    (hl : (p.1:ℝ) ≤ Q) (hz : Root p z) (hb : Box (radius Q) z) : z.im = 0 := by
  have hc : Root p (conj z) := by
    obtain ⟨h,hz'⟩ := hz
    have hpr := A80N05.in_packet.mp hp
    refine ⟨h,?_⟩
    rw [LFunction_conj (BV.ne_one_of_isPrimitive hpr.1 hpr.2.2) hp2,hz',_root_.map_zero]
  have h := (two_moduli hQ hp hp hp2 hp2 hl hl hz hc hb
    ⟨by simpa using hb.1,by simpa using hb.2⟩).2
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  linarith

#print axioms two_moduli
#print axioms root_real

def cutoff (N : ℕ) := 10^30 * log N ^ 7

theorem cutoff_ge (hn : threshold ≤ N) : 1 ≤ cutoff N :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith only [K15.huge hn]))

def bad (N : ℕ) := (lowReal N N).filter fun p =>
  ∃ z, Root p z ∧ Box (radius (cutoff N)) z

theorem low_unique (hn : threshold ≤ N) (hp : p ∈ lowReal N N) (hr : r ∈ lowReal N N)
    (hz : Root p z) (hw : Root r w) (hb : Box (radius (cutoff N)) z)
    (hc : Box (radius (cutoff N)) w) : p = r ∧ z = w := by
  obtain ⟨hp,hp2⟩ := mem_filter.mp hp
  obtain ⟨hr,hr2⟩ := mem_filter.mp hr
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  obtain ⟨hr,hu⟩ := mem_filter.mp hr
  exact two_moduli (cutoff_ge hn) (mem_filter.mp hp).1 (mem_filter.mp hr).1
    hp2 hr2 hl hu hz hw hb hc

theorem bad_card (hn : threshold ≤ N) : (bad N).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp r hr
  obtain ⟨hp,z,hz,hb⟩ := mem_filter.mp hp
  obtain ⟨hr,w,hw,hc⟩ := mem_filter.mp hr
  exact (low_unique hn hp hr hz hw hb hc).1

theorem real_box (hn : threshold ≤ N) (hp : p ∈ lowReal N N)
    (hz : Root p z) (hb : Box (radius (cutoff N)) z) :
    z.im = 0 ∧ 1/2 < z.re ∧ z.re < 1 := by
  obtain ⟨hp,hp2⟩ := mem_filter.mp hp
  obtain ⟨ha,hl⟩ := mem_filter.mp hp
  have hpr := (mem_filter.mp ha).1
  have hQ := cutoff_ge hn
  have hh : (p.1:ℝ) ≤ cutoff N ^ 2 := le_trans (show (p.1:ℝ) ≤ cutoff N from hl) (by nlinarith only [hQ])
  refine ⟨root_real hQ hpr hp2 hl hz hb,?_⟩
  obtain ⟨_,hz⟩ := hz
  have he := A80N05.in_packet.mp hpr
  have ht := (budget (radius_pos hQ) (fits hh)).1
  exact ⟨by linarith only [hb.1,ht],lt_of_not_ge fun h =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re p.2
      (Or.inl (BV.ne_one_of_isPrimitive he.1 he.2.2)) h hz⟩

theorem low_subset {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ N) : lowReal N x ⊆ lowReal N N := by
  intro p hp
  obtain ⟨hl,hp2⟩ := mem_filter.mp hp
  obtain ⟨ha,hd⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_nonneg hx) (log_le_log (by linarith) hu) 7) (by norm_num))⟩,hp2⟩

/-- A common deleted set for every sample, including when a conductor is
present only on part of the mesh. -/
theorem low_free {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ N)
    (hp : p ∈ lowReal N x \ bad N) (hz : Root p z)
    (hi : |z.im| ≤ radius (cutoff N)) :
    z.re < 1 - radius (cutoff N) := by
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  exact lt_of_not_ge fun h => hp' (mem_filter.mpr ⟨low_subset hx hu hp,z,hz,h,hi⟩)

#print axioms bad_card
#print axioms real_box
#print axioms low_free

/-! To reach arbitrary heights without an ineffective compactness constant,
apply the disc estimate to the pole-removed zeta function. -/
open Filter Topology MeasureTheory
open Complex (I)

private def reg : ℂ → ℂ := Function.update (fun s => (s-1)*riemannZeta s) 1 1

private theorem reg_eq {s : ℂ} (h : s ≠ 1) : reg s = (s-1)*riemannZeta s :=
  Function.update_of_ne h _ _

private theorem reg_diff : Differentiable ℂ reg := by
  let f := fun s : ℂ => (s-1)*riemannZeta s
  have hc : ContinuousAt reg 1 := continuousAt_update_same.mpr riemannZeta_residue_one
  have hfd (s : ℂ) (hs : s ≠ 1) : DifferentiableAt ℂ f s :=
    (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
  intro s
  by_cases hs : s = 1
  · subst s
    let S := {w : ℂ | ‖reg w‖ < 2}
    have hS : S ∈ 𝓝 (1:ℂ) := hc.norm.preimage_mem_nhds (gt_mem_nhds (by
      simp [reg] : ‖reg 1‖ < 2))
    have hD : DifferentiableOn ℂ f (S \ {1}) := fun w hw =>
      (hfd w hw.2).differentiableWithinAt
    have hb : BddAbove ((fun z => ‖z‖) ∘ f '' (S \ {1})) := by
      refine ⟨2,?_⟩
      rintro _ ⟨w,hw,rfl⟩
      have ht : ‖reg w‖ < 2 := hw.1
      rw [reg_eq hw.2] at ht
      exact ht.le
    have hh := Complex.differentiableOn_update_limUnder_of_bddAbove hS hD hb
    have ht : Tendsto f (𝓝[≠] (1:ℂ)) (𝓝 1) := riemannZeta_residue_one
    rw [ht.limUnder_eq] at hh
    exact hh.differentiableAt hS
  apply (hfd s hs).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hs] with w hw using reg_eq hw

private theorem reg_ne {s : ℂ} (hs : 1 ≤ s.re) : reg s ≠ 0 := by
  by_cases h : s = 1
  · simp [reg,h]
  rw [reg_eq h]
  exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs)

private theorem reg_upper {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖reg s‖ ≤ ‖s‖ * (1+2*‖s-1‖) := by
  by_cases h : s = 1
  · simp [reg,h]
  let F := fun u : ℝ => (↑(Int.fract u):ℂ) * (u:ℂ)^(-s-1)
  have he : ‖∫ u in Set.Ioi (1:ℝ), F u‖ ≤ 2 := by
    have ht : -s.re-1 < -1 := by linarith
    refine (norm_integral_le_of_norm_le
      (integrableOn_Ioi_rpow_of_lt ht (by norm_num : (0:ℝ) < 1)) ?_).trans ?_
    rotate_left
    · rw [integral_Ioi_rpow_of_lt ht (by norm_num : (0:ℝ) < 1),one_rpow,sub_add_cancel,neg_div_neg_eq]
      rw [div_le_iff₀ (by linarith : 0 < s.re)]
      linarith
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Int.abs_fract,
      Complex.norm_cpow_eq_rpow_re_of_pos hu0,Complex.sub_re,Complex.neg_re,Complex.one_re]
    exact mul_le_of_le_one_left (by positivity) (Int.fract_lt_one u).le
  have heq : reg s = s - s * ((s-1) * ∫ u in Set.Ioi (1:ℝ), F u) := by
    rw [reg_eq h,ZetaAltFormula (by linarith) h,riemannZeta1]
    unfold F
    have hh := sub_ne_zero.mpr h
    field_simp
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg s) (norm_nonneg (s-1)))]

private def c (t : ℝ) : ℂ := 3/2 + I*t

private theorem reg_lower (t : ℝ) : 1/6 ≤ ‖reg (c t)‖ := by
  have h : (c t).re = 3/2 := re_c t
  have hn : c t ≠ 1 := by intro h'; rw [h',Complex.one_re] at h; norm_num at h
  rw [reg_eq hn,norm_mul]
  have hl : 1/2 ≤ ‖c t-1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.sub_re,h,Complex.one_re]
    norm_num
  have hh := norm_LFunction_ge (1 : DirichletCharacter ℂ 1) t
  rw [DirichletCharacter.LFunction_modOne_eq] at hh
  exact le_trans (by norm_num : (1:ℝ)/6 ≤ 1/2 * (1/3)) (mul_le_mul hl
    ((one_div_le_one_div_of_le Z_pos Z_le).trans hh) (by norm_num) (norm_nonneg _))

private def g (t : ℝ) (s : ℂ) := reg (s + c t) / reg (c t)

private theorem c_ne (t : ℝ) : reg (c t) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (reg_lower t))

private theorem g0 (t : ℝ) : g t 0 = 1 := by simp [g,c_ne]

private theorem ga (t : ℝ) : AnalyticOnNhd ℂ (g t) Set.univ := by
  have h : Differentiable ℂ (g t) := (reg_diff.comp (differentiable_id.add_const (c t))).div_const _
  exact h.differentiableOn.analyticOnNhd isOpen_univ

private theorem finite_g (t : ℝ) : (SetOfZeros 1 (g t)).Finite := by
  by_contra hh
  have hi : (SetOfZeros 1 (g t)).Infinite := hh
  have sub : SetOfZeros 1 (g t) ⊆ Metric.closedBall (0:ℂ) 1 :=
    fun _ hx => by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.1
  obtain ⟨w,_,hw⟩ := hi.exists_accPt_of_subset_isCompact (isCompact_closedBall _ _) sub
  have h : Set.EqOn (g t) 0 Set.univ := by
    apply (ga t).eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (Set.mem_univ w)
    simp only [mem_closure_iff_clusterPt,← accPt_principal_iff_clusterPt]
    exact hw.mono (Filter.principal_mono.mpr fun _ h => h.2)
  exact one_ne_zero ((g0 t).symm.trans (h (Set.mem_univ 0)))

private theorem g_bound (q : ℕ) [NeZero q] (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 5/6) :
    ‖g t w‖ ≤ Bt q t ^ 4 := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q : 1 ≤ q)
  have hl : 2 * (|t| + 3) ≤ Bt q t := by
    unfold Bt
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) one_le_Z)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hq) (by positivity)
  have hb : 6 ≤ Bt q t := by linarith only [hl,abs_nonneg t]
  have hp : 0 < Bt q t := by linarith
  have hc : ‖w+c t‖ ≤ Bt q t := by
    have hn : ‖c t‖ ≤ 3/2 + |t| := by
      unfold c
      refine (norm_add_le _ _).trans ?_
      rw [norm_div,Complex.norm_ofNat,Complex.norm_ofNat,norm_mul,Complex.norm_I,one_mul,
        Complex.norm_real,Real.norm_eq_abs]
    exact (norm_add_le _ _).trans (by linarith only [hw,hl,hn,abs_nonneg t])
  have hd : ‖w+c t-1‖ ≤ Bt q t + 1 := (norm_sub_le _ _).trans
    (add_le_add hc (norm_one.le))
  have hr : 1/2 ≤ (w+c t).re := by
    rw [Complex.add_re,show (c t).re = 3/2 from re_c t]
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1]
  rw [g,norm_div,div_le_iff₀ (norm_pos_iff.mpr (c_ne t))]
  refine (reg_upper hr).trans ((mul_le_mul hc (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd (by norm_num))) (by positivity) hp.le).trans ?_)
  have h2 : 36 ≤ Bt q t ^ 2 := by nlinarith only [hb]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (Bt q t))
  have h4 := mul_le_mul_of_nonneg_right hb hp.le
  exact le_trans (by linarith only [h3,h4,h2,hb])
    (mul_le_mul_of_nonneg_left (reg_lower t) (pow_nonneg hp.le 4))

#print axioms reg_upper
#print axioms g_bound

private theorem reg_deriv {s : ℂ} (hs : 1 < s.re) :
    deriv reg s / reg s = 1/(s-1) + deriv riemannZeta s / riemannZeta s := by
  have h : s ≠ 1 := by intro hh; rw [hh,Complex.one_re] at hs; exact (lt_irrefl _) hs
  have he : reg =ᶠ[𝓝 s] fun z => (z-1)*riemannZeta z := by
    filter_upwards [eventually_ne_nhds h] with w hw using reg_eq hw
  have hh := ((hasDerivAt_id' s).sub_const (1:ℂ)).mul
    (differentiableAt_riemannZeta h).hasDerivAt
  rw [he.deriv_eq,reg_eq h]
  change deriv ((fun x : ℂ => x - 1) * riemannZeta) s / _ = _
  rw [hh.deriv]
  have h1 := riemannZeta_ne_zero_of_one_lt_re hs
  have h2 := sub_ne_zero.mpr h
  field_simp

private theorem reg_disc (q : ℕ) [NeZero q] (t : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    let s : ℂ := 1 + u + I*t;
    -(deriv reg s / reg s).re ≤ 4*K0*log (Bt q t) := by
  intro s
  let a : ℂ := u - 1/2
  have he : a + c t = s := by unfold a c s; ring
  have h1 : 1 < s.re := by simp [s,hu.1]
  have h0 := reg_ne h1.le
  have hz : g t a ≠ 0 := by rw [g,he]; exact div_ne_zero h0 (c_ne t)
  have ha : a ∈ Metric.closedBall (0:ℂ) (2/3) \ SetOfZeros (4/5) (g t) := by
    refine ⟨?_, fun h => hz h.2⟩
    have h : a = ((u - 1/2 : ℝ):ℂ) := by unfold a; push_cast; ring
    rw [Metric.mem_closedBall,dist_zero_right,h,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hu.1,hu.2]
  have hd : deriv (g t) a / g t a = deriv reg s / reg s := by
    have hd' : deriv (g t) a = deriv reg s / reg (c t) := by
      unfold g
      rw [deriv_div_const,deriv_comp_add_const,he]
    rw [hd',g,he]
    have hc := c_ne t
    field_simp
  have hB : 1 < Bt q t ^ 4 := one_lt_pow₀ (one_lt_Bt t) (by decide)
  have han : AnalyticOnNhd ℂ (g t) (Metric.closedBall 0 1) :=
    fun z _ => ga t z (Set.mem_univ _)
  have h := FinalBound hB (by norm_num : (0:ℝ)<2/3)
    (by norm_num : (2/3:ℝ)<3/4) (by norm_num : (3/4:ℝ)<1)
    (by norm_num : (3/4:ℝ)<4/5) (by norm_num : (4/5:ℝ)<5/6) (by norm_num : (5/6:ℝ)<1)
    han (g0 t) (finite_g t) (g_bound q t) ha
  have hterm : ∀ v ∈ (finiteSetOfZeros_mono (by norm_num : (3/4:ℝ)<1) (finite_g t)).toFinset,
      0 ≤ ((analyticOrderNatAt (g t) v : ℂ) / (a-v)).re := by
    intro v hv
    have hv' := (Set.Finite.mem_toFinset _).mp hv
    have hx : (v+c t).re < 1 := lt_of_not_ge fun h =>
      (div_ne_zero (reg_ne h) (c_ne t)) hv'.2
    rw [Complex.add_re,show (c t).re = 3/2 from re_c t] at hx
    apply re_natCast_div_nonneg
    simp [a]
    linarith only [hx,hu.1]
  rw [hd,log_pow,Nat.cast_ofNat] at h
  have hneg := (Complex.re_le_norm _).trans ((norm_neg (_:ℂ)).le.trans h)
  rw [Complex.neg_re,Complex.sub_re,Complex.re_sum] at hneg
  unfold K0
  linarith only [hneg,sum_nonneg hterm]

/-- Explicit pole term valid at every height. -/
theorem zeta_shift (q : ℕ) [NeZero q] (t : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    let s : ℂ := 1 + u + I*t;
    -(deriv riemannZeta s / riemannZeta s).re ≤
      (1/(s-1)).re + 4*K0*log (Bt q t) := by
  intro s
  have h := reg_disc q t hu
  change -(deriv reg s / reg s).re ≤ _ at h
  rw [reg_deriv (by simp [s,hu.1] : 1 < s.re), Complex.add_re] at h
  linarith only [h]

#print axioms zeta_shift

private def negD (χ : DirichletCharacter ℂ q) (u t : ℝ) :=
  -(deriv (LFunction χ) (1+u+I*t) / LFunction χ (1+u+I*t)).re

private theorem principal (q : ℕ) [NeZero q] {u : ℝ} (hu : 0 < u) :
    negD (1 : DirichletCharacter ℂ q) u 0 ≤ 1/u + 6 := by
  have hs : 1 < ((1+u:ℝ):ℂ).re := by simp [hu]
  have hd := neg_logDeriv_re_eq_LSeries (χ:=(1 : DirichletCharacter ℂ q))
    (by linarith : 1 < 1 + u)
  rw [Complex.ofReal_add,Complex.ofReal_one] at hd
  rw [negD,Complex.ofReal_zero,mul_zero,add_zero,hd]
  rw [show (1:ℂ)+u = ((1+u:ℝ):ℂ) by push_cast; rfl]
  refine le_trans ?_ (pole hu)
  have s1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ q) hs
  have s2 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  simp only [LSeries]
  rw [Complex.re_tsum s1,Complex.re_tsum s2]
  exact (Complex.reCLM.summable s1).tsum_le_tsum (fun n => term_principal_le (1+u) n)
    (Complex.reCLM.summable s2)

private theorem second_real (q : ℕ) [NeZero q] {t u : ℝ}
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (ht : u ≤ |t|) :
    negD (1 : DirichletCharacter ℂ q) u (2*t) ≤ 1/(5*u) + 128001*log (Bt q t) := by
  let s : ℂ := 1 + u + I*((2*t:ℝ):ℂ)
  have hs : 1 < s.re := by simp [s,hu.1]
  have h := zeta_shift q (2*t) hu
  change -(deriv riemannZeta s / riemannZeta s).re ≤ (1/(s-1)).re + _ at h
  have hdiff := logDeriv_trivChar_sub_zeta (N:=q) hs
  have h1 := (Complex.re_le_norm (-(deriv (LFunction (1 : DirichletCharacter ℂ q)) s /
    LFunction (1 : DirichletCharacter ℂ q) s - deriv riemannZeta s / riemannZeta s))).trans
    ((norm_neg _).le.trans hdiff)
  rw [Complex.neg_re,Complex.sub_re] at h1
  have h2 : (1/(s-1)).re ≤ 1/(5*u) := by
    have he : s-1 = (u:ℂ) + ((2*t:ℝ):ℂ)*I := by unfold s; ring
    rw [he,one_div,Complex.inv_re,Complex.normSq_add_mul_I]
    simp only [Complex.ofReal_re,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,mul_one,sub_zero,add_zero]
    have ht2 : u^2 ≤ t^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hu.1.le ht 2
    have hp := hu.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [ht2]
  have h3 := log_Bt_two_mul_le (N:=q) t
  have h4 := mul_le_mul_of_nonneg_right K0_le (log_nonneg (one_lt_Bt (N:=q) (2*t)).le)
  change -(deriv (LFunction (1 : DirichletCharacter ℂ q)) s /
    LFunction (1 : DirichletCharacter ℂ q) s).re ≤ _
  linarith only [h,h1,h2,h3,h4,log_N_le_log_Bt (N:=q) t]

private theorem second (χ : DirichletCharacter ℂ q) {t u : ℝ}
    (hu : u ∈ Set.Ioo (0:ℝ) 1) (ht : χ^2 ≠ 1 ∨ u ≤ |t|) :
    negD (χ^2) u (2*t) ≤ 1/(5*u) + 128001*log (Bt q t) := by
  by_cases hh : χ^2 = 1
  · rw [hh]
    exact second_real q hu (ht.resolve_left (not_not.mpr hh))
  have h := shiftAny_bound hh (2*t) hu
  have h1 := mul_le_mul_of_nonneg_right K0_le (log_nonneg (one_lt_Bt (N:=q) (2*t)).le)
  have hp := hu.1
  unfold negD
  linarith only [h,h1,log_Bt_two_mul_le (N:=q) t,one_le_log_Bt (N:=q) t,
    show 0 < 1/(5*u) by positivity]

private theorem trig (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    0 ≤ 3*negD (1 : DirichletCharacter ℂ q) u 0 + 4*negD χ u t + negD (χ^2) u (2*t) := by
  have h := three_four_one χ (by linarith : 1 < 1+u) t
  simp only [Complex.ofReal_add,Complex.ofReal_one,neg_div_re_eq] at h
  rw [show (1:ℂ)+u+t*I = 1+u+I*t by ring,
      show (1:ℂ)+u+2*t*I = 1+u+I*((2*t:ℝ):ℂ) by push_cast; ring] at h
  simpa only [negD,Complex.ofReal_zero,mul_zero,add_zero] using h

/-- De la Vallée Poussin estimate with a variable upper bound for the logarithm.
The sole excluded case is a real character very close to the real axis. -/
theorem high_zero (hχ : χ ≠ 1) (hz : LFunction χ z = 0) {Y : ℝ}
    (hL : log (Bt q z.im) ≤ Y)
    (ht : χ^2 ≠ 1 ∨ 1/(800000*Y) ≤ |z.im|) :
    z.re ≤ 1 - 1/(5200000*Y) := by
  have hl := one_le_log_Bt (N:=q) z.im
  have hp : 1 ≤ Y := hl.trans hL
  let D := 200000*Y
  let u := 1/(4*D)
  have hD : 1 < D := by unfold D; linarith
  have hu : u ∈ Set.Ioo (0:ℝ) 1 := by
    unfold u
    constructor
    · exact one_div_pos.mpr (by linarith)
    · rw [div_lt_one (by linarith)]; linarith
  have ht' : χ^2 ≠ 1 ∨ u ≤ |z.im| := by
    rw [show u = 1/(800000*Y) by unfold u D; ring]
    exact ht
  have hh := shiftOne_bound hχ hu hz
  change negD χ u z.im ≤ _ at hh
  have hK := mul_le_mul_of_nonneg_right K0_le (log_nonneg (one_lt_Bt (N:=q) z.im).le)
  have hcomb : 4/(1+u-z.re) ≤ (16/5)/u + D := by
    rw [show 4/(1+u-z.re) = 4 * (1/(1+u-z.re)) by ring,
      show (16/5)/u = 3*(1/u) + 1/(5*u) by ring]
    linarith only [trig χ hu.1 z.im, principal q hu.1, second χ hu ht',hh,hK,hL,hl,
      show D = 200000*Y from rfl]
  have hβ : z.re < 1 := lt_of_not_ge fun h =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h hz
  refine (beta_le_of_comb' hD hcomb (by linarith only [hβ,hu.1] : 0 < 1+u-z.re)).trans ?_
  apply sub_le_sub_left
  have h0 : 0 < Y := by linarith
  unfold D
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h0]

#print axioms high_zero

/-- One height parameter works even when the set of conductors changes with x. -/
def heightLog (N : ℕ) (t : ℝ) := log (18 * (cutoff N)^2 * (|t| + 3))

theorem log_control (hn : threshold ≤ N) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ N)
    (hp : p ∈ low N x) (t : ℝ) :
    log (Bt p.1 t) ≤ heightLog N t ∧ log (18 * (cutoff N)^2) ≤ heightLog N t := by
  obtain ⟨ha,hd⟩ := mem_filter.mp hp
  have hpr := A80N05.in_packet.mp (mem_filter.mp ha).1
  have : NeZero p.1 := ⟨by have := hpr.1; omega⟩
  have hQ := cutoff_ge hn
  have hh : (p.1:ℝ) ≤ cutoff N := hd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_nonneg hx) (log_le_log (by linarith only [hx]) hu) 7) (by norm_num))
  have h2 : (p.1:ℝ) ≤ cutoff N ^2 := hh.trans (by nlinarith only [hQ])
  unfold heightLog
  constructor
  · apply log_le_log (lt_trans zero_lt_one (one_lt_Bt _))
    rw [Bt, mul_right_comm (2*(p.1:ℝ)) (|t|+3) Z]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [h2,mul_le_mul_of_nonneg_left Z_le (Nat.cast_nonneg p.1),Nat.cast_nonneg (α:=ℝ) p.1]
  · have hh' := zero_lt_one.trans_le hQ
    exact log_le_log (by positivity) (le_mul_of_one_le_right (by positivity)
      (by linarith only [abs_nonneg t]))

/-- Every zero in the right-hand strip belongs to the same possible
exceptional primitive real character and is itself real. -/
theorem strip (hn : threshold ≤ N) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ N)
    (hp : p ∈ low N x) (hz : Root p z) :
    z.re ≤ 1 - 1/(5200000 * heightLog N z.im) ∨
       (p ∈ bad N ∧ Box (radius (cutoff N)) z ∧ z.im = 0 ∧ 1/2 < z.re ∧ z.re < 1) := by
  obtain ⟨hL,h0⟩ := log_control hn hx hu hp z.im
  have hpr := A80N05.in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨hinst,hz'⟩ := hz
  have hχ := BV.ne_one_of_isPrimitive hpr.1 hpr.2.2
  by_cases ht : p.2 ^ 2 ≠ 1 ∨ 1/(800000 * heightLog N z.im) ≤ |z.im|
  · exact Or.inl (high_zero hχ hz' hL ht)
  push Not at ht
  have hl : 0 < log (18 * cutoff N ^ 2) := log_pos (by linarith only [one_le_pow₀ (cutoff_ge hn) (n:=2)])
  have h1 : 1/(800000*heightLog N z.im) ≤ radius (cutoff N) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hl,h0])
  have h2 : 1/(5200000*heightLog N z.im) ≤ radius (cutoff N) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hl,h0])
  by_cases hb : 1-radius (cutoff N) ≤ z.re
  · have hr : p ∈ lowReal N N := low_subset hx hu (mem_filter.mpr ⟨hp,ht.1⟩)
    have hbox : Box (radius (cutoff N)) z := ⟨hb,ht.2.le.trans h1⟩
    have hz : Root p z := ⟨hinst,hz'⟩
    exact Or.inr ⟨mem_filter.mpr ⟨hr,z,hz,hbox⟩,hbox,real_box hn hr hz hbox⟩
  · exact Or.inl (by linarith only [hb,h2])

theorem zero_free (hn : threshold ≤ N) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ N)
    (hp : p ∈ low N x \ bad N) (hz : Root p z) :
    z.re ≤ 1 - 1/(5200000 * heightLog N z.im) := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hp
  exact (strip hn hx hu h hz).resolve_right fun he => h' he.1

#print axioms strip
#print axioms zero_free

private theorem loglog_small (hn : threshold ≤ N) :
    10^59 * log (log N) ≤ √(log N) := by
  have hp : 0 < log N := by linarith only [K15.huge hn]
  have hu : 0 ≤ √(log N) := sqrt_nonneg _
  have hs : 10^120 ≤ √(log N) := le_sqrt_of_sq_le (by linarith only [K15.huge hn])
  have ht : 10^60 ≤ √(√(log N)) := le_sqrt_of_sq_le (by linarith only [hs])
  have h2 := log_le_self (sqrt_nonneg (√(log N)))
  rw [log_sqrt hu,log_sqrt hp.le] at h2
  have h3 := mul_le_mul_of_nonneg_right ht (sqrt_nonneg (√(log N)))
  rw [← sq, sq_sqrt hu] at h3
  linarith only [h2,h3,hu]

theorem height_sqrt (hn : threshold ≤ N) {t : ℝ} (ht : |t| ≤ exp (√(log N))) :
    heightLog N t ≤ 2 * √(log N) := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : 10^120 ≤ √(log N) := le_sqrt_of_sq_le (by linarith only [K15.huge hn])
  have ht' : log (|t|+3) ≤ log (4*exp (√(log N))) :=
    log_le_log (by positivity) (by linarith only [ht,add_one_le_exp (√(log N)),hs])
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at ht'
  unfold heightLog cutoff
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_pow,log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [ht',loglog_small hn,hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<18),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

/-- Even for the exceptional character, all zeros other than the possible
single real root in the box enjoy the same quantitative saving. -/
theorem saving (hn : threshold ≤ N) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ N)
    (hx' : 0.99999 * log N ≤ log x) (hp : p ∈ low N x) (hz : Root p z)
    (ht : |z.im| ≤ exp (√(log N))) :
    200 * log (log N) ≤ (1 - z.re) * log x ∨
      (p ∈ bad N ∧ Box (radius (cutoff N)) z ∧ z.im = 0 ∧ 1/2 < z.re ∧ z.re < 1) := by
  refine (strip hn hx hu hp hz).imp_left fun h => ?_
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs := sqrt_pos_of_pos hl
  have hym := (log_control hn hx hu hp z.im).1
  obtain ⟨inst,_⟩ := hz
  have hy : 0 < heightLog N z.im := (log_pos (one_lt_Bt (N:=p.1) z.im)).trans_le hym
  have h1 : 1/(10400000*√(log N)) ≤ 1-z.re :=
    (one_div_le_one_div_of_le (by positivity : 0 < 5200000 * heightLog N z.im)
      (by linarith only [height_sqrt hn ht])).trans (by linarith only [h])
  have h2 : 200 * log (log N) ≤ log x / (10400000 * √(log N)) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right (loglog_small hn) hs.le
    rw [← sq, sq_sqrt hl.le] at h3
    linarith only [hx',h3,hl]
  rw [div_eq_mul_one_div, mul_comm (log x)] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (log_nonneg hx))

open A78N12 (node)

/-- Pointwise saving on the zero terms, uniform over all nonzero sample
indices after at most one deletion for the whole mesh. -/
theorem node_power (hn : threshold ≤ N) {k : ℕ} (hk : k ≠ 0)
    (hp : p ∈ low N (node N k) \ bad N) (hz : Root p z)
    (ht : |z.im| ≤ exp (√(log N))) :
    (node N k:ℝ) ^ z.re ≤ (node N k:ℝ) / (log N)^200 := by
  have hx : (1:ℝ) ≤ node N k := by
    exact_mod_cast (le_trans (by decide) (Power79.node_large hn hk) : 1 ≤ node N k)
  have hu : (node N k:ℝ) ≤ N := Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _))
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  have h := (saving hn hx hu (A80N05.node_log hn hk) hp hz ht).resolve_right fun h => hp' h.1
  have h0 := zero_lt_one.trans_le hx
  have hl : 0 < log N := by linarith only [K15.huge hn]
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow h0,
    log_div h0.ne' (by positivity), log_pow, Nat.cast_ofNat]
  linarith only [h]

#print axioms height_sqrt
#print axioms saving
#print axioms node_power

/-- Simplicity for the original L-function, with no change of coordinates in
the conclusion. -/
theorem simple (hχ : χ ≠ 1) (hη : 0 < η) (ht : η ≤ 1/(500000*log (Bt q 0)))
    (hz : LFunction χ z = 0) (hb : Box η z) :
    analyticOrderNatAt (LFunction χ) z = 1 := by
  have h := simple_shift hχ hη ht hz hb
  unfold fShift at h
  rw [analyticOrderNatAt_fun_comp_add_right] at h
  simpa using h

theorem simple_box (hn : threshold ≤ N) (hp : p ∈ lowReal N N)
    [NeZero p.1] (hz : LFunction p.2 z = 0) (hb : Box (radius (cutoff N)) z) :
    analyticOrderNatAt (LFunction p.2) z = 1 := by
  obtain ⟨ha,hd⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hpr := A80N05.in_packet.mp (mem_filter.mp ha).1
  have hQ := cutoff_ge hn
  have h2 := (show (p.1:ℝ) ≤ cutoff N from hd).trans
    (show cutoff N ≤ cutoff N ^ 2 by nlinarith only [hQ])
  exact simple (BV.ne_one_of_isPrimitive hpr.1 hpr.2.2) (radius_pos hQ) (fits h2) hz hb

/-- The decay criterion used by Correct80 holds unconditionally except
possibly for one simple real zero of one primitive real character. -/
theorem decays_or_single (hn : threshold ≤ N) (hp : p ∈ low N N)
    [NeZero p.1] (hz : LFunction p.2 z = 0) (ht : |z.im| ≤ exp (√(log N))) :
    Decay79.Decays N p.1 z.re ∨
      (p ∈ bad N ∧ Box (radius (cutoff N)) z ∧ z.im = 0 ∧ 1/2 < z.re ∧ z.re < 1 ∧
        analyticOrderNatAt (LFunction p.2) z = 1) := by
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast (le_trans (by decide) (above hn) : 1 ≤ N)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  rcases saving hn hx le_rfl (by linarith only [hl]) hp ⟨inferInstance,hz⟩ ht with h|h
  · left
    have hd := (A80N05.in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have hφ : (1:ℝ) ≤ p.1.totient := by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < p.1 by omega)
    have hφ' := zero_lt_one.trans_le hφ
    have hll := log_le_log (by norm_num) (K15.huge hn)
    rw [log_pow, Nat.cast_ofNat] at hll
    have h10 : 1 < log 10 :=
      (lt_log_iff_exp_lt (by norm_num : (0:ℝ)<10)).mpr (by linarith only [exp_one_lt_d9])
    unfold Decay79.Decays
    rw [log_div (by positivity) hφ'.ne', log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
    linarith only [h,hll,h10,log_nonneg hφ,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000)]
  · obtain ⟨he,hb,hi,hl',hu⟩ := h
    exact Or.inr ⟨he,hb,hi,hl',hu,simple_box hn (mem_filter.mp he).1 hz hb⟩

#print axioms simple
#print axioms simple_box
#print axioms decays_or_single

private theorem height_shift (hn : threshold ≤ N) {t v : ℝ}
    (hy : 1 ≤ heightLog N t) (hv : |v - t| ≤ 3/4) :
    heightLog N v ≤ 5/4 * heightLog N t := by
  have hQ := zero_lt_one.trans_le (cutoff_ge hn)
  have h : |v| + 3 ≤ 5/4 * (|t| + 3) := by
    linarith only [abs_sub_abs_le_abs_sub v t,hv,abs_nonneg t]
  unfold heightLog at *
  refine (log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 18 * cutoff N ^ 2))).trans ?_
  rw [mul_left_comm, log_mul (by norm_num) (by positivity)]
  linarith only [hy,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/4)]

/-- Explicit strip for contour shifting. For the one possible exceptional
character the same bound applies off a short interval of heights at zero. -/
theorem log_deriv (hn : threshold ≤ N) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ N)
    (hp : p ∈ low N x) [NeZero p.1] {σ t : ℝ}
    (ht : p ∉ bad N ∨ 1/(13000000 * heightLog N t) ≤ |t|)
    (hσ : 1 - 1/(13000000 * heightLog N t) ≤ σ) (hσ' : σ ≤ 2) :
    LFunction p.2 (σ + I*t) ≠ 0 ∧
      ‖deriv (LFunction p.2) (σ + I*t) / LFunction p.2 (σ + I*t)‖ ≤
        130016000 * heightLog N t ^ 2 := by
  have hpr := A80N05.in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hχ := BV.ne_one_of_isPrimitive hpr.1 hpr.2.2
  have hY := (log_control hn hx hu hp t).1
  have hB := one_le_log_Bt (N:=p.1) t
  have hy := hB.trans hY
  have hy' := zero_lt_one.trans_le hy
  let gap := 1/(13000000 * heightLog N t)
  have hgap : 0 < gap := by unfold gap; positivity
  have hgap' : gap ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hy])
  let c : ℂ := 3/2 + I*t
  let s : ℂ := σ + I*t
  have hs : ‖s-c‖ ≤ 2/3 := by
    have e : s-c = ((σ - 3/2:ℝ):ℂ) := by apply Complex.ext <;> simp [s,c]
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_le]
    change 1 - gap ≤ σ at hσ
    constructor <;> linarith only [hgap',hσ,hσ']
  have hd : ∀ ρ : ℂ, LFunction p.2 ρ = 0 → ‖ρ-c‖ ≤ 3/4 → gap ≤ ‖s-ρ‖ := by
    intro ρ hρ hc
    rcases strip hn hx hu hp (z:=ρ) ⟨inferInstance,hρ⟩ with h|h
    · have hv : |ρ.im - t| ≤ 3/4 := by
        simpa [c] using (Complex.abs_im_le_norm (ρ-c)).trans hc
      have hr := (one_le_log_Bt (N:=p.1) ρ.im).trans (log_control hn hx hu hp ρ.im).1
      have hr' := zero_lt_one.trans_le hr
      have hg : 2 * gap ≤ 1/(5200000 * heightLog N ρ.im) := by
        unfold gap
        rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [height_shift hn hy hv]
      apply le_trans _ (Complex.re_le_norm _)
      rw [Complex.sub_re, show s.re = σ by simp [s]]
      change 1 - gap ≤ σ at hσ
      linarith only [hσ,hg,h]
    · apply le_trans _ (Complex.abs_im_le_norm _)
      rw [Complex.sub_im,h.2.2.1,sub_zero, show s.im = t by simp [s]]
      exact ht.resolve_left (not_not.mpr h.1)
  have hne : LFunction p.2 s ≠ 0 := by
    intro hz
    have h := hd s hz (hs.trans (by norm_num))
    rw [sub_self,norm_zero] at h
    exact hgap.not_ge h
  refine ⟨hne,(logDeriv_le_of_dist hχ t hs hne hgap hd).trans ?_⟩
  have h109 : 1/10 ≤ log (10/9) := by
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ)<10/9 by norm_num)
    norm_num at h
    exact h
  have h1 : K0 * log (Bt p.1 t) ≤ 16000 * heightLog N t ^ 2 :=
    mul_le_mul K0_le (hY.trans (by nlinarith only [hy])) (by linarith only [hB]) (by norm_num)
  have h2 : log (Bt p.1 t) / log (10/9) ≤ 10 * heightLog N t := by
    rw [div_le_iff₀ (by linarith only [h109])]
    linarith only [hY,mul_le_mul_of_nonneg_left h109 hy'.le]
  have h3 := div_le_div_of_nonneg_right h2 hgap.le
  rw [show 10 * heightLog N t / gap = 130000000 * heightLog N t ^ 2 by
    unfold gap; rw [one_div,div_inv_eq_mul]; ring] at h3
  linarith only [h1,h3]

#print axioms log_deriv

/-- A fixed rectangle for all nonexceptional small conductors. -/
theorem rectangle (hn : threshold ≤ N) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ N)
    (hp : p ∈ low N x \ bad N) [NeZero p.1] {σ t : ℝ}
    (ht : |t| ≤ exp (√(log N)))
    (hσ : 1 - 1/(26000000 * √(log N)) ≤ σ) (hσ' : σ ≤ 2) :
    LFunction p.2 (σ + I*t) ≠ 0 ∧
      ‖deriv (LFunction p.2) (σ + I*t) / LFunction p.2 (σ + I*t)‖ ≤
        520064000 * log N := by
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  have hH := height_sqrt hn ht
  have hy := (log_pos (one_lt_Bt (N:=p.1) t)).trans_le (log_control hn hx hu hp t).1
  have hg : 1/(26000000 * √(log N)) ≤ 1/(13000000 * heightLog N t) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hH])
  refine (log_deriv hn hx hu hp (Or.inl hp') ((sub_le_sub_left hg _).trans hσ) hσ').imp_right
    fun h => h.trans ?_
  have h2 := pow_le_pow_left₀ hy.le hH 2
  rw [mul_pow, sq_sqrt (log_natCast_nonneg N)] at h2
  linarith only [h2]

#print axioms rectangle

def truncation (N : ℕ) := exp (√(log N) / 100000000)
def leftEdge (N : ℕ) := 1 - 1/(26000000 * √(log N))

private theorem edge_price (hn : threshold ≤ N) {x : ℝ} (hx : 1 ≤ x)
    (hx' : 0.99999 * log N ≤ log x) :
    2080256000 * log N * truncation N * x ^ leftEdge N ≤ x / (log N)^200 := by
  have h0 := zero_lt_one.trans_le hx
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : 10^120 ≤ √(log N) := le_sqrt_of_sq_le (by linarith only [K15.huge hn])
  have ht := sqrt_pos_of_pos hl
  have h1 : √(log N) / 27000000 ≤ 1/(26000000 * √(log N)) * log x := by
    rw [one_div,inv_mul_eq_div,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [sq_sqrt hl.le,hx',hl]
  unfold leftEdge truncation
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow h0,log_mul (by positivity) (by positivity),log_exp,log_mul (by norm_num) hl.ne',
    log_div h0.ne' (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [h1,hs,loglog_small hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2080256000)]

/-- The length of the entire shifted vertical edge times the pointwise
norm of the Perron integrand, prior to division by 2π. -/
theorem perron_left (hn : threshold ≤ N) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ N)
    (hx' : 0.99999 * log N ≤ log x) (hp : p ∈ low N x \ bad N) [NeZero p.1]
    {t : ℝ} (ht : |t| ≤ truncation N) :
    let s : ℂ := leftEdge N + I*t
    2 * truncation N * ‖deriv (LFunction p.2) s / LFunction p.2 s * (x:ℂ)^s / s‖ ≤
      x / (log N)^200 := by
  intro s
  have hs : 10^120 ≤ √(log N) := le_sqrt_of_sq_le (by linarith only [K15.huge hn])
  have ht' : |t| ≤ exp (√(log N)) :=
    ht.trans (exp_le_exp.mpr (by linarith only [hs]))
  have h1 : 1/2 ≤ leftEdge N := by
    unfold leftEdge
    have h : 1/(26000000 * √(log N)) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hs])
    linarith only [h]
  have h2 : leftEdge N ≤ 2 := by
    unfold leftEdge
    linarith only [show 0 ≤ 1/(26000000 * √(log N)) by positivity]
  have h := (rectangle hn hx hu hp ht' le_rfl h2).2
  have hr : s.re = leftEdge N := by simp [s]
  have h3 : 1/2 ≤ ‖s‖ := (h1.trans hr.ge).trans (Complex.re_le_norm s)
  have h0 := zero_lt_one.trans_le hx
  have hh : 0 < truncation N := exp_pos _
  rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos h0,hr]
  have h4 : ‖deriv (LFunction p.2) s / LFunction p.2 s‖ * x ^ leftEdge N / ‖s‖ ≤
      2 * (520064000 * log N * x ^ leftEdge N) := by
    rw [div_le_iff₀ (by linarith only [h3])]
    have hl := log_natCast_nonneg N
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x ^ leftEdge N)).trans ?_
    have hh' := mul_le_mul_of_nonneg_left h3 (by positivity :
      0 ≤ 520064000 * log N * x ^ leftEdge N)
    linarith only [hh']
  refine (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * truncation N)).trans ?_
  refine le_trans (le_of_eq ?_) (edge_price hn hx hx')
  ring

#print axioms perron_left
#print axioms mertens_upper
#print axioms radius_pos
#print axioms fits
#print axioms cutoff_ge
#print axioms low_unique
#print axioms low_subset
#print axioms log_control

/-- The unnormalized vertical integral in the imaginary parameter. -/
theorem perron_integral (hn : threshold ≤ N) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ N)
    (hx' : 0.99999 * log N ≤ log x) (hp : p ∈ low N x \ bad N) [NeZero p.1] :
    ‖∫ t in -truncation N..truncation N,
      let s : ℂ := leftEdge N + I*t
      deriv (LFunction p.2) s / LFunction p.2 s * (x:ℂ)^s / s‖ ≤ x / (log N)^200 := by
  have hT : 0 < truncation N := exp_pos _
  have h2 : 0 < 2 * truncation N := by positivity
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := x / (log N)^200 / (2 * truncation N)) ?_).trans ?_
  swap
  · apply le_of_eq
    rw [show truncation N - -truncation N = 2 * truncation N by ring,
      abs_of_pos h2, div_mul_cancel₀ _ h2.ne']
  · intro t ht
    rw [Set.uIoc_of_le (by linarith only [hT] : -truncation N ≤ truncation N)] at ht
    rw [le_div_iff₀ h2,mul_comm]
    exact perron_left hn hx hu hx' hp (abs_le.mpr ⟨ht.1.le,ht.2⟩)

#print axioms perron_integral

end Article169.A81N05
