import Coupled69

/-! Improved direct lower sieve for the actual [4,6] row.
Two polynomial lower bounds for log(1+x) have nonnegative derivative errors
certified by squares. The first controls both reciprocal-prime distributions.
The second controls the Buchstab factor on the positive part of the rectangle. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.R70A05
open Finset Filter Real Tables Sift Book52 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BP08.c_lower Article169.BP08.eps_le from Route59.P08
open private Article169.R66A06.invPhi Article169.R66A06.pos Article169.R66A06.left
  Article169.R66A06.right Article169.R66A06.compare_layers Article169.R66A06.full_level
  Article169.R66A06.radius_eq Article169.R66A06.base Article169.R66A06.base_nonneg
  Article169.R66A06.factorize Article169.R66A06.cover Article169.R66A06.sub
  Article169.R66A06.bag Article169.R66A06.box Article169.R66A06.pack
  Article169.R66A06.inj from R66A06
open R66A06
attribute [local irreducible] Mertens52.eps
variable {N p q i : ℕ}

private theorem minorant (F G : ℝ → ℝ) (hz : F 0 = 0)
    (hd : ∀ t, HasDerivAt F (G t) t) (hb : ∀ t : ℝ, G t * (1+t) ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) : F x ≤ log (1+x) := by
  let f (t : ℝ) := log (1+t) - F t
  have hdf (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f ((1+t)⁻¹ - G t) t := by
    have h := ((hasDerivAt_id' t).const_add 1).log (show 1 + t ≠ 0 by positivity)
    simpa only [f, one_div] using! h.sub (hd t)
  have hs (t : ℝ) (ht : 0 ≤ t) : G t ≤ (1+t)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    exact hb t
  have h : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t ht ↦ (hdf t ht).continuousAt.continuousWithinAt)
      (f' := fun t ↦ (1+t)⁻¹ - G t)
      (fun t ht ↦ (hdf t (interior_subset ht)).hasDerivWithinAt)
      (fun _ ht ↦ sub_nonneg.mpr (hs _ (interior_subset ht)))
  have h0 : f 0 = 0 := by simp [f,hz]
  exact sub_nonneg.mp (h0.ge.trans (h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx))

/-- The density matches 1/(1+x) at 0.02 and 0.07. Its primitive starts at zero. -/
private def mass (x : ℝ) :=
  (29778800*x - 29772500*x^2/2 + 29500000*x^3/3 - 25000000*x^4/4) / 29778849

private def rho (x : ℝ) :=
  (29778800 - 29772500*x + 29500000*x^2 - 25000000*x^3) / 29778849

private theorem dmass (t : ℝ) : HasDerivAt mass (rho t) t := by
  have h := hasDerivAt_id' t
  convert ((((h.const_mul 29778800).sub (((h.pow 2).const_mul 29772500).div_const 2)).add
    (((h.pow 3).const_mul 29500000).div_const 3)).sub
    (((h.pow 4).const_mul 25000000).div_const 4)).div_const 29778849 using 1
  · rfl
  · norm_num [rho]; ring

private theorem mass_le {x : ℝ} (hx : 0 ≤ x) : mass x ≤ log (1+x) := by
  refine minorant mass rho (by norm_num [mass]) dmass (fun t ↦ ?_) hx
  rw [← sub_nonneg,show 1 - rho t * (1+t) =
    (50*t - 1)^2 * (100*t - 7)^2 / 29778849 by unfold rho; ring]
  positivity

/-- On the factor side the contacts for the derivative are 0.02, 0.09, 0.16. -/
private def approxLog (x : ℝ) :=
  (25988985225*x - 25988810625*x^2/2 + 25980500000*x^3/3 -
    25807812500*x^4/4 + 24062500000*x^5/5 - 15625000000*x^6/6) / 25988986521

private theorem approxLog_le {x : ℝ} (hx : 0 ≤ x) : approxLog x ≤ log (1+x) := by
  let G (t : ℝ) := (25988985225 - 25988810625*t + 25980500000*t^2 -
    25807812500*t^3 + 24062500000*t^4 - 15625000000*t^5) / 25988986521
  refine minorant approxLog G (by norm_num [approxLog]) (fun t ↦ ?_) (fun t ↦ ?_) hx
  · have h := hasDerivAt_id' t
    convert ((((((h.const_mul 25988985225).sub (((h.pow 2).const_mul 25988810625).div_const 2)).add
      (((h.pow 3).const_mul 25980500000).div_const 3)).sub
      (((h.pow 4).const_mul 25807812500).div_const 4)).add
      (((h.pow 5).const_mul 24062500000).div_const 5)).sub
      (((h.pow 6).const_mul 15625000000).div_const 6)).div_const 25988986521 using 1
    · rfl
    · norm_num [G]; ring
  · rw [← sub_nonneg,show 1 - G t * (1+t) =
      (50*t - 1)^2 * (100*t - 9)^2 * (25*t - 4)^2 / 25988986521 by unfold G; ring]
    positivity

private def tailMass (a d t : ℝ) := mass ((d-t)/a) - 2/10^12

private theorem layer (hn : threshold ≤ N) (hi : i < 16) {a d t : ℝ}
    (ha : Range52.edge i = a) (ha0 : 0.01 ≤ a) (ht : t ≤ d)
    (hu : a + (d-t) ≤ Range52.edge (i+1)) (hu' : a + (d-t) ≤ 1)
    (z : ℕ → ℝ) (hz : ∀ p ∈ J12a.band N i, d - (V04.size N p - a) ≤ z p) :
    tailMass a d t ≤ ∑ p ∈ J12a.band N i, if t ≤ z p then Article169.R66A06.invPhi p else 0 := by
  have h0 : 0 < a := by linarith
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hx : 0 ≤ (d-t)/a := div_nonneg (sub_nonneg.mpr ht) h0.le
  have hl := mass_le hx
  rw [show 1 + (d-t)/a = (a+(d-t))/a by field_simp] at hl
  refine le_trans (sub_le_sub hl (le_refl (2/10^12))) ?_
  refine le_trans (BD11.interval_lower hn ha0 (by linarith : a ≤ a + (d-t)) hu') ?_
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hm,hnd⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hm
    obtain ⟨hr,hpr⟩ := mem_filter.mp h1
    have hm' : p ∈ J12a.band N i := by
      rw [BD11.band_eq hn hi,ha]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        ((mem_range.mp hr).trans_le (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hu))),
        hpr⟩,h2⟩,hnd⟩
    refine mem_filter.mpr ⟨hm',le_trans ?_ (hz p hm')⟩
    have he : V04.size N p ≤ a + (d-t) := by
      rw [V04.size,div_le_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
      exact log_le_log (by exact_mod_cast hpr.pos) (Nat.lt_ceil.mp (mem_range.mp hr)).le
    linarith only [he]
  · exact fun _ hp _ ↦ Article169.R66A06.pos (mem_filter.mp hp).1

private theorem integrate (s : Finset ℕ) (z : ℕ → ℝ) {a l d : ℝ}
    (hld : l ≤ d) (hz : ∀ p ∈ s, l ≤ z p ∧ z p ≤ d)
    (hm : ∀ t ∈ Set.Icc l d, tailMass a d t ≤
      ∑ p ∈ s, if t ≤ z p then Article169.R66A06.invPhi p else 0)
    (P g A : ℝ → ℝ) (hg : Continuous g) (hP : ∀ t, HasDerivAt P (g t) t)
    (hA : ∀ t, HasDerivAt A (P t * (rho ((d-t)/a) / a)) t)
    (hp : 0 ≤ P l) (hg0 : ∀ t ∈ Set.Icc l d, 0 ≤ g t) :
    A d - A l - 2/10^12 * P d ≤ ∑ p ∈ s, Article169.R66A06.invPhi p * P (z p) := by
  let M := tailMass a d
  have hM (t : ℝ) : HasDerivAt M (-(rho ((d-t)/a) / a)) t := by
    have h := ((hasDerivAt_id' t).const_sub d).div_const a
    convert ((dmass ((d-t)/a)).comp t h).sub_const (2/10^12) using 1
    · rfl
    · ring
  refine le_trans ?_ (Article169.R66A06.compare_layers Article169.R66A06.invPhi M
    (fun t ↦ rho ((d-t)/a) / a)
    (by unfold M tailMass mass; fun_prop) hM s z hld hz hm P g A hg hP hA hp hg0)
  unfold M tailMass
  simp [mass]

private def mon (n : ℕ) (t : ℝ) := t^(n+1)/((n:ℝ)+1)

private theorem dmon (n : ℕ) (t : ℝ) : HasDerivAt (mon n) (t^n) t := by
  convert ((hasDerivAt_id' t).pow (n+1)).div_const ((n:ℝ)+1) using 1
  · rfl
  · simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    have : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp

/-- Primitive of a monomial against the cubic density from the mass bound. -/
private def J (n : ℕ) (a d t : ℝ) :=
  (rho (d/a)/a) * mon n t +
    ((29772500/a^2 - 59000000*d/a^3 + 75000000*d^2/a^4)/29778849) * mon (n+1) t +
    ((29500000/a^3 - 75000000*d/a^4)/29778849) * mon (n+2) t +
    (25000000/a^4/29778849) * mon (n+3) t

private theorem dJ (n : ℕ) (a d t : ℝ) :
    HasDerivAt (J n a d) (t^n * (rho ((d-t)/a)/a)) t := by
  convert ((((dmon n t).const_mul (rho (d/a)/a)).add
    ((dmon (n+1) t).const_mul ((29772500/a^2 - 59000000*d/a^3 +
      75000000*d^2/a^4)/29778849))).add
    ((dmon (n+2) t).const_mul ((29500000/a^3 - 75000000*d/a^4)/29778849))).add
    ((dmon (n+3) t).const_mul (25000000/a^4/29778849)) using 1
  · rfl
  · simp only [rho,pow_add]
    ring

/-- Available slack at the lower left corner, rounded down with room for the
sieve error in the factor. The cutoff is zero outside the positive part. -/
private def span : ℝ := 0.01633459616

/-- The coefficients are rounded down successively after multiplying by 2+x,
where x = 11.49*(t+10^(-11)). The resulting polynomial difference in t has
nonnegative coefficients, checked in poly_lb. -/
private def P (t : ℝ) :=
  20.46452027*t - 235.1365481*t^2 + 2251.141441*t^3 -
    20639.42032*t^4 + 184621.9917*t^5 - 1471312.173*t^6

private theorem poly_lb {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ span) :
    P t + 1/10^10 ≤ buchstabf cBuchstab (2 + 11.49*(t+0.00000000001)) := by
  let x := 11.49*(t+0.00000000001)
  have hx : 0 ≤ x := by unfold x; positivity
  have htop : x ≤ 2 := by unfold x; unfold span at hu; linarith
  change _ ≤ buchstabf cBuchstab (2+x)
  rw [buchstabf_eq_on_2_4 _ (by linarith) (by linarith),
    show 2+x-1 = 1+x by ring,le_div_iff₀ (by positivity)]
  have hc := mul_le_mul_of_nonneg_right Article169.BP08.c_lower
    (log_nonneg (show 1 ≤ 1+x by linarith))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (approxLog_le hx)
    (by norm_num : (0:ℝ) ≤ 3.5621447)).trans hc)
  unfold P approxLog x
  ring_nf
  linarith only [ht,sq_nonneg t,pow_nonneg ht 3,pow_nonneg ht 4,pow_nonneg ht 5,
    pow_nonneg ht 6,pow_nonneg ht 7]

private def D (t : ℝ) :=
  20.46452027 - 470.2730962*t + 6753.424323*t^2
    - 82557.68128*t^3 + 923109.9585*t^4 - 8827873.038*t^5

private def A (d t : ℝ) :=
  20.46452027*J 1 0.16675 d t - 235.1365481*J 2 0.16675 d t + 2251.141441*J 3 0.16675 d t
    - 20639.42032*J 4 0.16675 d t + 184621.9917*J 5 0.16675 d t - 1471312.173*J 6 0.16675 d t

private theorem dP (t : ℝ) : HasDerivAt P (D t) t := by
  have h := hasDerivAt_id' t
  convert (((((h.const_mul 20.46452027).sub
    ((h.pow 2).const_mul 235.1365481)).add
    ((h.pow 3).const_mul 2251.141441)).sub
    ((h.pow 4).const_mul 20639.42032)).add
    ((h.pow 5).const_mul 184621.9917)).sub
    ((h.pow 6).const_mul 1471312.173) using 1
  · rfl
  · norm_num [D]; ring

private theorem dA (d t : ℝ) :
    HasDerivAt (A d) (P t * (rho ((d-t)/0.16675)/0.16675)) t := by
  have h (n : ℕ) := dJ n 0.16675 d t
  convert ((((((h 1).const_mul 20.46452027).sub
    ((h 2).const_mul 235.1365481)).add
    ((h 3).const_mul 2251.141441)).sub
    ((h 4).const_mul 20639.42032)).add
    ((h 5).const_mul 184621.9917)).sub
    ((h 6).const_mul 1471312.173) using 1
  · rfl
  · unfold P; ring

/-- Rounded-down inner integral, including the endpoint debit. -/
private def Q (t : ℝ) :=
  61.36277839*t^2 - 592.6755776*t^3 + 4443.938822*t^4
    - 31587.71273*t^5 + 221538.2685*t^6 - 1478005.585*t^7
    + 1259533.17*t^8 - 1645204*t^9 + 1901928*t^10 - 1/10^11

private def E' (t : ℝ) :=
  122.72555678*t - 1778.0267328*t^2 + 17775.755288*t^3
    - 157938.56365*t^4 + 1329229.611*t^5 - 10346039.095*t^6
    + 10076265.36*t^7 - 14806836*t^8 + 19019280*t^9

private def B (t : ℝ) :=
  61.36277839*J 2 0.14275 span t - 592.6755776*J 3 0.14275 span t + 4443.938822*J 4 0.14275 span t
    - 31587.71273*J 5 0.14275 span t + 221538.2685*J 6 0.14275 span t
    - 1478005.585*J 7 0.14275 span t
    + 1259533.17*J 8 0.14275 span t - 1645204*J 9 0.14275 span t + 1901928*J 10 0.14275 span t
    - J 0 0.14275 span t / 10^11

private theorem dQ (t : ℝ) : HasDerivAt Q (E' t) t := by
  have h := hasDerivAt_id' t
  convert ((((((((((h.pow 2).const_mul 61.36277839).sub
    ((h.pow 3).const_mul 592.6755776)).add
    ((h.pow 4).const_mul 4443.938822)).sub
    ((h.pow 5).const_mul 31587.71273)).add
    ((h.pow 6).const_mul 221538.2685)).sub
    ((h.pow 7).const_mul 1478005.585)).add
    ((h.pow 8).const_mul 1259533.17)).sub
    ((h.pow 9).const_mul 1645204)).add
    ((h.pow 10).const_mul 1901928)).sub_const (1/10^11) using 1
  · rfl
  · norm_num [E']; ring

private theorem dB (t : ℝ) :
    HasDerivAt B (Q t * (rho ((span-t)/0.14275)/0.14275)) t := by
  have h (n : ℕ) := dJ n 0.14275 span t
  convert ((((((((((h 2).const_mul 61.36277839).sub
    ((h 3).const_mul 592.6755776)).add
    ((h 4).const_mul 4443.938822)).sub
    ((h 5).const_mul 31587.71273)).add
    ((h 6).const_mul 221538.2685)).sub
    ((h 7).const_mul 1478005.585)).add
    ((h 8).const_mul 1259533.17)).sub
    ((h 9).const_mul 1645204)).add
    ((h 10).const_mul 1901928)).sub ((h 0).div_const (10^11)) using 1
  · rfl
  · unfold Q; ring

private def height (N p : ℕ) : ℝ := span - (V04.size N p - 0.14275)
private def slack (N p q : ℕ) : ℝ := max 0 (height N p - (V04.size N q - 0.16675))

private theorem heights (hn : threshold ≤ N) (hp : p ∈ J12a.band N 4) :
    span - 0.009 ≤ height N p ∧ height N p ≤ span := by
  obtain ⟨hl,hu⟩ := Article169.R66A06.left hn hp
  unfold height
  constructor <;> linarith

private theorem inner_num {d : ℝ} (hl : 0 ≤ d) (hu : d ≤ span) :
    Q d ≤ A d d - A d 0 - 2/10^12 * P d := by
  unfold span at hu
  norm_num [Q,A,P,J,mon,rho]
  ring_nf
  linarith only [hu,hl,sq_nonneg d,pow_nonneg hl 3,pow_nonneg hl 4,pow_nonneg hl 5,
    pow_nonneg hl 6,pow_nonneg hl 7,pow_nonneg hl 8,pow_nonneg hl 9,pow_nonneg hl 10]

private theorem inner_bound (hn : threshold ≤ N) (hp : p ∈ J12a.band N 4) :
    Q (height N p) ≤ ∑ q ∈ J12a.band N 6, Article169.R66A06.invPhi q * P (slack N p q) := by
  obtain ⟨hl,hu⟩ := heights hn hp
  have h0 := le_trans (by norm_num [span] : (0:ℝ) ≤ span - 0.009) hl
  refine le_trans (inner_num h0 hu)
    (integrate _ _ (a := 0.16675) h0 ?_ ?_ P D (A (height N p))
      (by unfold D; fun_prop) dP (dA _) (by norm_num [P]) ?_)
  · intro q hq
    exact ⟨le_max_left _ _,
      max_le h0 (sub_le_self _ (sub_nonneg.mpr (Article169.R66A06.right hn hq).1))⟩
  · intro t ht
    refine layer hn (by decide : 6 < 16) (by norm_num [Range52.edge,edges,List.getD])
      (by norm_num) ht.2 ?_ ?_ _ (fun _ _ ↦ le_max_right _ _)
    · norm_num [Range52.edge,edges,List.getD]
      unfold span at hu
      linarith only [ht.1,hu]
    · unfold span at hu
      linarith only [ht.1,hu]
  · intro t ht
    have h : t ≤ span := ht.2.trans hu
    unfold span at h
    unfold D
    linarith only [h,sq_nonneg t,pow_nonneg ht.1 4,
      mul_le_mul_of_nonneg_right h (sq_nonneg t),
      mul_le_mul_of_nonneg_right h (pow_nonneg ht.1 4)]

private def value (N p q : ℕ) : ℝ :=
  Article169.R66A06.invPhi p * (Article169.R66A06.invPhi q * P (slack N p q))

private theorem weighted (hn : threshold ≤ N) :
    0.00049174934533 ≤ ∑ p ∈ J12a.band N 4, ∑ q ∈ J12a.band N 6, value N p q := by
  refine le_trans (b := B span - B (span - 0.009) - 2/10^12 * Q span)
    (by norm_num [B,J,Q,span,mon,rho]) ?_
  refine le_trans (integrate (J12a.band N 4) (height N) (a := 0.14275)
    (by norm_num [span]) (fun _ hp ↦ heights hn hp) ?_ Q E' B
    (by unfold E'; fun_prop) dQ dB (by norm_num [Q,span]) ?_) ?_
  · intro t ht
    refine layer hn (by decide : 4 < 16) (by norm_num [Range52.edge,edges,List.getD])
      (by norm_num) ht.2 ?_ ?_ _ (fun _ _ ↦ le_rfl)
    · norm_num [Range52.edge,edges,List.getD]
      linarith only [ht.1]
    · linarith only [ht.1]
  · intro t ht
    have h0 : 0 ≤ t := (by norm_num [span] : (0:ℝ) ≤ span - 0.009).trans ht.1
    have h := ht.2
    unfold span at h
    unfold E'
    linarith only [h0,pow_nonneg h0 3,pow_nonneg h0 5,pow_nonneg h0 7,pow_nonneg h0 9,
      mul_le_mul_of_nonneg_right h h0,mul_le_mul_of_nonneg_right h (pow_nonneg h0 3),
      mul_le_mul_of_nonneg_right h (pow_nonneg h0 5),mul_le_mul_of_nonneg_right h (pow_nonneg h0 7)]
  · refine sum_le_sum fun p hp ↦ ?_
    simp only [value,← mul_sum]
    exact mul_le_mul_of_nonneg_left (inner_bound hn hp) (Article169.R66A06.pos hp)

private theorem lower_factor (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6)
    (hs : 0 < slack N p q) :
    P (slack N p q) ≤ Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have h := log_pos hN
  have he : slack N p q = height N p - (V04.size N q - 0.16675) :=
    max_eq_right (le_of_not_ge fun hv ↦ hs.not_ge (max_le le_rfl hv))
  have hu : slack N p q ≤ span := by
    rw [he]
    exact (sub_le_self _ (sub_nonneg.mpr (Article169.R66A06.right hn hq).1)).trans (heights hn hp).2
  have hr : log (Kernel53.level N ordinary (BE07.radius N {p,q})) / log (Core53.z N ordinary) =
      (0.499899 - (V04.size N p + V04.size N q))*11.49 := by
    rw [Article169.R66A06.full_level hn hp hq,Article169.R66A06.radius_eq hn hp hq,
      Core53.z,log_rpow h0,log_rpow h0,
      div_eq_iff (mul_pos (by norm_num [ordinary]) h).ne']
    unfold ordinary
    ring
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hr]
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl Article169.BP08.eps_le) ((poly_lb hs.le hu).trans ?_)
  have hd : 2+11.49*(slack N p q + 0.00000000001) ≤
      (0.499899 - (V04.size N p + V04.size N q))*11.49 := by
    rw [he,height,span]
    linarith
  have ht : 0 ≤ 2+11.49*(slack N p q + 0.00000000001) := by positivity
  exact buchstabf_monotoneOn_zero cBuchstab_pos (Set.mem_Ici.mpr ht)
    (Set.mem_Ici.mpr (ht.trans hd)) hd

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6) :
    Article169.R66A06.base N * value N p q ≤ max 0
      (Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N)) := by
  by_cases hs : 0 < slack N p q
  · rw [Article169.R66A06.factorize hp hq]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (lower_factor hn hp hq hs) (Article169.R66A06.pos hq))
      (Article169.R66A06.pos hp))
      (Article169.R66A06.base_nonneg hn he)) (le_max_right _ _)
  · have hz : slack N p q = 0 := le_antisymm (le_of_not_gt hs) (le_max_left _ _)
    rw [value,hz,show P 0 = 0 by norm_num [P],mul_zero,mul_zero,mul_zero]
    exact le_max_left _ _

theorem product_credit (hn : threshold ≤ N) (he : Even N) :
    0.0063447166581 * H N ≤ directCredit N (BE07.radius N) := by
  refine le_trans (b := Article169.R66A06.base N *
    (∑ p ∈ J12a.band N 4, ∑ q ∈ J12a.band N 6, value N p q)) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted hn)
      (Article169.R66A06.base_nonneg hn he))
    unfold Article169.R66A06.base
    linarith only [BG08.base_lower hn he,P13.hpos (above hn)]
  · rw [directCredit,show row.key = [4,6] from rfl,
      Subset.antisymm (Article169.R66A06.cover hn) (Article169.R66A06.sub hn),
      Article169.R66A06.bag,sum_image (Article169.R66A06.inj N),Article169.R66A06.box,sum_product]
    simp only [mul_sum,Article169.R66A06.pack]
    exact sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ point hn he hp hq

/-! Localize the error to moduli whose large prime labels are exactly [4,6].
This permits simultaneous use of the [2,4] bound without charging its slice twice. -/

def slice46 (N : ℕ) := (Wider51.slice N).filter fun m ↦
  Core53.labels (Tables.level N)
    (m.primeFactors.filter fun p ↦ ordinary ≤ V04.size N p) = [4,6]

def cost (N : ℕ) := ∑ m ∈ slice46 N, |Ux17.E N m|

theorem disjoint24 (hn : threshold ≤ N) : Disjoint (R66A05.slice24 N) (slice46 N) := by
  refine disjoint_left.mpr fun m h24 h46 ↦ ?_
  exact (by decide : [2,4] ≠ ([4,6] : List ℕ))
    ((R66A05.recover hn h24).symm.trans (mem_filter.mp h46).2)

theorem cost_pair (hn : threshold ≤ N) : R66A05.cost N + cost N ≤ totalErr N := by
  rw [R66A05.cost,cost,← sum_union (disjoint24 hn)]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (filter_subset _ _) (filter_subset _ _)) (fun _ _ _ ↦ abs_nonneg _)

private theorem in_slice {t : Finset ℕ} (ht : t ∈ Scheme53.eligible N [4,6])
    {d : ℕ} (hd : d ∣ modulus (small N ordinary))
    (hu : (modulus t:ℝ) * d ≤ (N:ℝ)^(0.4999:ℝ)) :
    modulus t * d ∈ slice46 N := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos ht hd,
    Nat.le_floor (by rw [Nat.cast_mul]; exact hu)⟩,(T02.coprime_mul ht hd).symm⟩,?_⟩
  rw [T02.recover ht hd]
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2

private theorem base_cost (hn : threshold ≤ N) :
    (∑ t ∈ Scheme53.eligible N [4,6], |Ux17.E N (modulus t)|) ≤ cost N := by
  have hsub : (Scheme53.eligible N [4,6]).image modulus ⊆ slice46 N := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    rw [← Nat.mul_one (modulus t)]
    apply in_slice ht (one_dvd _)
    rw [Nat.cast_one,mul_one]
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hz : 1 ≤ Kernel53.level N ordinary (BE07.radius N t) :=
      le_trans (Real.one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)) (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hz).trans
      ((product_support hn t ht).trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  exact (sum_image (f := fun m ↦ |Ux17.E N m|) (T02.modulus_injOn N [4,6])).symm.le.trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _))

open Kernel53 Ideal53 in
private theorem centered_cost (hn : threshold ≤ N) :
    (∑ t ∈ Scheme53.eligible N [4,6], |test false N (modulus t) ordinary (BE07.radius N t)
      (realAP N) - Ux17.center false N (modulus t) ordinary (BE07.radius N t)|) ≤ cost N := by
  let P := (modulus (small N ordinary)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff false N ordinary (BE07.radius N x.1) x.2
  let F (x : Finset ℕ × ℕ) := Nat.lcm (modulus x.1) x.2
  let R := (Scheme53.eligible N [4,6] ×ˢ P).filter fun x ↦ w x ≠ 0
  have hinj : Set.InjOn F (↑R : Set (Finset ℕ × ℕ)) :=
    (T02.lcm_injOn N [4,6]).mono (filter_subset _ _)
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hsub : R.image F ⊆ slice46 N := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hd := (Nat.mem_divisors.mp hq).1
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd ht hd).lcm_eq_mul]
    have hu := (T17.coeff_bounds (D := BE07.radius N t) hn ho false hq).2 hw
    exact in_slice ht hd ((mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans
      (Ux17.width_le hn (product_support hn t ht)))
  calc
    _ ≤ ∑ x ∈ Scheme53.eligible N [4,6] ×ˢ P, |w x * Ux17.E N (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht ↦ ?_
      rw [Ux17.test_eq (T02.eligible_separated ht)]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx ↦ ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne ↦ hx (mem_filter.mpr ⟨h,ne⟩)),
        zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (T17.coeff_bounds (D := BE07.radius N x.1) hn ho false
          (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)

theorem loss_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Scheme53.eligible N [4,6], BG08.loss N (BE07.radius N) t) ≤
      (1 + 2/10^10000) * cost N := by
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add (centered_cost hn)
    (mul_le_mul_of_nonneg_left (base_cost hn) (by positivity : (0:ℝ) ≤ 2/10^10000)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (Ux04.beta_small hn he le_rfl _) (abs_nonneg _)

/-- Only the [4,6] discrepancy slice is spent, including the centering term. -/
theorem explicit_local (hn : threshold ≤ N) (he : Even N) :
    0.0063447166581 * H N - (1 + 2/10^10000) * cost N ≤ obs N row := by
  refine (sub_le_sub (product_credit hn he) (loss_bound hn he)).trans ?_
  rw [Marked53.exact_obs marked_row, Scheme53.restrict, directCredit]
  simp only [row,Int.cast_one,one_mul,sub_le_iff_le_add,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ max_le (add_nonneg ?_ (abs_nonneg _)) ?_
  · rw [← Prime55.count_eq,S14.count]
    positivity
  · rw [BG08.loss,abs_sub_comm,← sub_le_iff_le_add']
    exact le_trans (sub_le_sub le_rfl
      (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t)
        (BE07.radius N t)).1) (le_abs_self _)

private theorem beta_round : (1:ℝ) + 2/10^10000 ≤ 1.000000000001 := by
  have h : (2:ℝ)/10^10000 ≤ 2/10^13 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide))
  exact (add_le_add (le_refl (1:ℝ)) h).trans (by norm_num)

/-- Retain the [2,4] budget when eliminating the [4,6] slice. -/
theorem explicit_separated (hn : threshold ≤ N) (he : Even N) :
    0.0063447166581 * H N - 1.000000000001 * (totalErr N - R66A05.cost N) ≤ obs N row := by
  refine le_trans (sub_le_sub le_rfl (mul_le_mul beta_round ?_ ?_ (by norm_num)))
    (explicit_local hn he)
  · linarith only [cost_pair hn]
  · exact sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Joint reserve, using each discrepancy modulus at the larger applicable weight. -/
theorem reserved (hn : threshold ≤ N) (he : Even N) :
    0.2408186727068 * H N - 7.509435100004 * totalErr N ≤ Tail66.reserve N := by
  have h24 : 0 ≤ R66A05.cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h46 : 0 ≤ cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have bound24 := (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right beta_round h24)).trans
    (R66A05.explicit_lower hn he)
  unfold Tail66.reserve
  linarith only [R66A04.explicit_lower hn he,bound24,explicit_separated hn he,
    h24,h46,cost_pair hn,P13.hpos (above hn)]

/-- Finite lower bound for the row with one common discrepancy sum. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.0063447166581 * H N - 1.000001 * totalErr N ≤ obs N row :=
  (sub_le_sub (product_credit hn he) le_rfl).trans
    (direct_transfer hn he _ (product_support hn))

theorem uniform_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.006344716658 * H N < obs N row := by
  linarith only [explicit_lower hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem main : ∀ᶠ N : ℕ in atTop, Even N → 0.006344716658 * H N < obs N row := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact uniform_lower hn he hb

/-- Lower bound on the actual row margin, on the original budget scale. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    -(0.06040043983547 * H N) - 1.000000000001 * (totalErr N - R66A05.cost N) ≤
      R64A15.marginAt N row := by
  rw [R64A15.marginAt,show R64A15.basic row = 4672160954549900 by decide,Budget.den]
  push_cast
  linarith only [explicit_separated hn he]

/-- Comparison only for the ideal direct prices under the enlarged cap. -/
theorem near_optimal (hn : threshold ≤ N) (he : Even N) (R : Finset ℕ → ℝ)
    (hr : ∀ t ∈ Scheme53.eligible N [4,6], (modulus t:ℝ) * R t ≤ (N:ℝ)^(0.4999:ℝ)) :
    0.99303057 * directCredit N R < directCredit N (BE07.radius N) := by
  linarith only [product_credit hn he,direct_ceiling hn he R hr,P13.hpos (above hn)]

end Article169.R70A05
#print axioms Article169.R70A05.product_credit
#print axioms Article169.R70A05.explicit_lower
#print axioms Article169.R70A05.main
#print axioms Article169.R70A05.cost_pair
#print axioms Article169.R70A05.explicit_local
#print axioms Article169.R70A05.explicit_separated
#print axioms Article169.R70A05.reserved
#print axioms Article169.R70A05.margin
#print axioms Article169.R70A05.near_optimal
