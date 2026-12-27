import Fusion76
import R66A06

/-!
Continuous integration of the two anchors followed by the late prime.
The innermost reciprocal measure omits the first anchor before integration.
A shift of 10⁻¹² absorbs both the endpoint error and one omitted atom.
The joint bound replaces the 004/005 contribution in Fusion76.before.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.A77N13
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.BP08.eps_le Article169.BP08.c_lower from Route59.P08
open private Article169.R66A14.ap Article169.R66A14.X Article169.R66A14.x0 from R66A14
open private Article169.BD11.big from Route55.D11
open private Article169.R66A06.compare_layers Article169.R66A06.log_lb from R66A06
open private Article169.Next75A13.lev Article169.Next75A13.count_le from Next75A13
open private Article169.R66A14.valid from R66A14
open private Article169.A76N13.lev Article169.A76N13.family Article169.A76N13.loss
  Article169.A76N13.cost Article169.A76N13.count_le Article169.A76N13.joint_error
  Article169.A76N13.loss_nonneg from A76N13
attribute [local irreducible] Mertens52.eps

variable {N p q r i k : ℕ} {s : Finset ℕ} {a b d l t : ℝ}

-- The cubic density and factor polynomial, with their certificates, are
-- from R70A05. That module is not part of the R76 import closure.
namespace L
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
private def span : ℝ := 0.0173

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

end L

private def shift : ℝ := 1 / 10^12
private def room (N : ℕ) (b d : ℝ) (p : ℕ) :=
  min d (max 0 (d - (V04.size N p - b)))

private theorem bounds (hd : 0 ≤ d) (N : ℕ) (b : ℝ) (p : ℕ) :
    0 ≤ room N b d p ∧ room N b d p ≤ d :=
  ⟨le_min hd (le_max_left _ _),min_le_left _ _⟩

private theorem reduce_room (h : 0 < room N b d p) :
    room N b d p ≤ d - (V04.size N p - b) := by
  have hh : 0 < max 0 (d - (V04.size N p - b)) := h.trans_le (min_le_right _ _)
  have hx : 0 < d - (V04.size N p - b) := by simpa using hh
  exact (min_le_right _ _).trans_eq (max_eq_right hx.le)

private def covers (N i : ℕ) (s : Finset ℕ) :=
  s = J12a.band N i ∨ ∃ p ∈ J12a.band N i, s = (J12a.band N i).erase p

private theorem drop_one (hn : threshold ≤ N) (hi : i < 16) (hs : covers N i s)
    (z : ℕ → ℝ) (t : ℝ) :
    (∑ p ∈ J12a.band N i, if t ≤ z p then Z13.a p else 0) ≤
      (∑ p ∈ s, if t ≤ z p then Z13.a p else 0) + 1/10^28 := by
  rcases hs with rfl | ⟨p,hp,rfl⟩
  · exact le_add_of_nonneg_right (by norm_num)
  rw [← sum_erase_add _ _ hp]
  refine add_le_add le_rfl ?_
  split
  · have hb := Article169.BD11.big hn (BL09.endpoints hi).1 (BL09.band_subset hn hi hp)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hb.1])
  · norm_num

private theorem shifted_log (ha : 0.01 ≤ a) (hau : a ≤ 0.16) (hb : b = a+shift)
    (ht : t ≤ d) :
    L.mass ((d-t)/b) + 1/10^28 ≤ log ((b+(d-t))/a) - 2/10^12 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by unfold shift at hb; linarith
  have hx : 0 ≤ (d-t)/b := div_nonneg (sub_nonneg.mpr ht) hb0.le
  have hg := L.mass_le hx
  have hg' := Article169.R66A06.log_lb (div_nonneg (show 0 ≤ shift by norm_num [shift]) ha0.le)
  have hm : (3:ℝ)/10^12 ≤ 2*(shift/a)/(2+shift/a) := by
    unfold shift
    field_simp
    linarith
  rw [show (b+(d-t))/a = (1+(d-t)/b)*(1+shift/a) by
        field_simp; rw [hb],
      log_mul (by positivity) (by unfold shift; positivity)]
  linarith only [hg,hm.trans hg']

private theorem tail (hn : threshold ≤ N) (hi : i < 16) (hs : covers N i s)
    (ha : Range52.edge i = a) (ha0 : 0.01 ≤ a) (hau : a ≤ 0.16) (hb : b = a+shift)
    (ht : t ≤ d) (hu : b + (d-t) ≤ Range52.edge (i+1)) (hu' : b + (d-t) ≤ 1) :
    L.mass ((d-t)/b) ≤
      ∑ p ∈ s, if t ≤ room N b d p then Z13.a p else 0 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h := (shifted_log ha0 hau hb ht).trans
    (BD11.interval_lower hn ha0 (by unfold shift at hb; linarith : a ≤ b+(d-t)) hu')
  refine le_of_add_le_add_right ((h.trans ?_).trans (drop_one hn hi hs (room N b d) t))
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
    refine mem_filter.mpr ⟨hm',le_min ht (le_max_of_le_right ?_)⟩
    have he : V04.size N p ≤ b + (d-t) := by
      rw [V04.size,div_le_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
      exact log_le_log (by exact_mod_cast hpr.pos) (Nat.lt_ceil.mp (mem_range.mp hr)).le
    linarith only [he]
  · exact fun _ hp _ ↦ Article169.R66A14.ap (mem_filter.mp hp).1

private theorem integrate (hn : threshold ≤ N) (hi : i < 16) (hs : covers N i s)
    (ha : Range52.edge i = a) (ha0 : 0.01 ≤ a) (hau : a ≤ 0.16) (hb : b = a+shift)
    (hld : l ≤ d) (hl : ∀ p ∈ s, l ≤ room N b d p)
    (hu : b + (d-l) ≤ Range52.edge (i+1)) (hu' : b + (d-l) ≤ 1)
    (P g A : ℝ → ℝ) (hg : Continuous g) (hP : ∀ t, HasDerivAt P (g t) t)
    (hA : ∀ t, HasDerivAt A (P t * (L.rho ((d-t)/b) / b)) t)
    (hp : 0 ≤ P l) (hg0 : ∀ t ∈ Set.Icc l d, 0 ≤ g t) :
    A d - A l ≤ ∑ p ∈ s, Z13.a p * P (room N b d p) := by
  let M := fun t : ℝ => L.mass ((d-t)/b)
  have hM (t : ℝ) : HasDerivAt M (-(L.rho ((d-t)/b) / b)) t := by
    have h := ((hasDerivAt_id' t).const_sub d).div_const b
    convert (L.dmass ((d-t)/b)).comp t h using 1
    · rfl
    · ring
  have hm (t : ℝ) (ht : t ∈ Set.Icc l d) :
      M t ≤ ∑ p ∈ s, if t ≤ room N b d p then Z13.a p else 0 :=
    tail hn hi hs ha ha0 hau hb ht.2 (by linarith only [ht.1,hu]) (by linarith only [ht.1,hu'])
  refine le_trans ?_ (Article169.R66A06.compare_layers Z13.a M
    (fun t ↦ L.rho ((d-t)/b) / b)
    (by unfold M L.mass; fun_prop) hM s (room N b d) hld
    (fun p h ↦ ⟨hl p h,min_le_left _ _⟩) hm P g A hg hP hA hp hg0)
  simp [M,L.mass]

-- Polynomial convolutions on the positive part of the logarithmic simplex.
private def anchor : ℝ := 100/1149 + shift
private def start (k : ℕ) : ℝ := (if k = 3 then 0.1345 else if k = 4 then 0.14275 else 0.15175) + shift
private def height (k : ℕ) : ℝ := 0.32583459615 - 2*anchor - start k
private def floorAt (k : ℕ) : ℝ :=
  if k = 3 then height 3 + start 3 - 0.14275 else if k = 4 then height 4 + start 4 - 0.15175 else 0

private def primP (a d t : ℝ) :=
  20.46452027*L.J 1 a d t - 235.1365481*L.J 2 a d t + 2251.141441*L.J 3 a d t
     - 20639.42032*L.J 4 a d t + 184621.9917*L.J 5 a d t - 1471312.173*L.J 6 a d t

private theorem derivprimP (a d t : ℝ) :
    HasDerivAt (primP a d) (L.P t * (L.rho ((d-t)/a) / a)) t := by
  have h (n : ℕ) := L.dJ n a d t
  convert (((((((h 1).const_mul 20.46452027).sub
      ((h 2).const_mul 235.1365481)).add
      ((h 3).const_mul 2251.141441)).sub
      ((h 4).const_mul 20639.42032)).add
      ((h 5).const_mul 184621.9917)).sub
      ((h 6).const_mul 1471312.173)) using 1
  · rfl
  · unfold L.P; ring

private theorem posD (ht : 0 ≤ t) (hu : t ≤ 0.0173) : 0 ≤ L.D t := by
  have hi (n : ℕ) := mul_le_mul_of_nonneg_left hu (pow_nonneg ht n)
  unfold L.D
  linarith only [pow_nonneg ht 0,pow_nonneg ht 1,pow_nonneg ht 2,pow_nonneg ht 3,
    pow_nonneg ht 4,pow_nonneg ht 5,
    hi 0,hi 2,hi 4]

private def Q (t : ℝ) :=
  117.568475494*t^2 - 1350.76349577*t^3 + 11615.4183023*t^4
     - 89036.115883*t^5 + 558081.622013*t^6 - 3525916.98014*t^7
     + 6197844.88618*t^8 - 14133617.1272*t^9 + 25629359.7953*t^10
private def dQ (t : ℝ) :=
  235.136950988*t^1 - 4052.29048731*t^2 + 46461.6732092*t^3
     - 445180.579415*t^4 + 3348489.732078*t^5 - 24681418.86098*t^6
     + 49582759.08944*t^7 - 127202554.1448*t^8 + 256293597.953*t^9

private theorem derivQ (t : ℝ) : HasDerivAt Q (dQ t) t := by
  have h := hasDerivAt_id' t
  convert ((((((((((h.pow 2).const_mul 117.568475494).sub
      ((h.pow 3).const_mul 1350.76349577)).add
      ((h.pow 4).const_mul 11615.4183023)).sub
      ((h.pow 5).const_mul 89036.115883)).add
      ((h.pow 6).const_mul 558081.622013)).sub
      ((h.pow 7).const_mul 3525916.98014)).add
      ((h.pow 8).const_mul 6197844.88618)).sub
      ((h.pow 9).const_mul 14133617.1272)).add
      ((h.pow 10).const_mul 25629359.7953)) using 1
  · rfl
  · norm_num [dQ]; ring

private def primQ (a d t : ℝ) :=
  117.568475494*L.J 2 a d t - 1350.76349577*L.J 3 a d t + 11615.4183023*L.J 4 a d t
     - 89036.115883*L.J 5 a d t + 558081.622013*L.J 6 a d t - 3525916.98014*L.J 7 a d t
     + 6197844.88618*L.J 8 a d t - 14133617.1272*L.J 9 a d t + 25629359.7953*L.J 10 a d t

private theorem derivprimQ (a d t : ℝ) :
    HasDerivAt (primQ a d) (Q t * (L.rho ((d-t)/a) / a)) t := by
  have h (n : ℕ) := L.dJ n a d t
  convert ((((((((((h 2).const_mul 117.568475494).sub
      ((h 3).const_mul 1350.76349577)).add
      ((h 4).const_mul 11615.4183023)).sub
      ((h 5).const_mul 89036.115883)).add
      ((h 6).const_mul 558081.622013)).sub
      ((h 7).const_mul 3525916.98014)).add
      ((h 8).const_mul 6197844.88618)).sub
      ((h 9).const_mul 14133617.1272)).add
      ((h 10).const_mul 25629359.7953)) using 1
  · rfl
  · unfold Q; ring

private theorem posdQ (ht : 0 ≤ t) (hu : t ≤ 0.0173) : 0 ≤ dQ t := by
  have hi (n : ℕ) := mul_le_mul_of_nonneg_left hu (pow_nonneg ht n)
  unfold dQ
  linarith only [pow_nonneg ht 1,pow_nonneg ht 2,pow_nonneg ht 3,pow_nonneg ht 4,
    pow_nonneg ht 5,pow_nonneg ht 6,pow_nonneg ht 7,pow_nonneg ht 8,
    pow_nonneg ht 9,
    hi 1,hi 3,hi 5,hi 7]

private def V (t : ℝ) :=
  450.286520205*t^3 - 5173.23614459*t^4 + 41495.7137166*t^5
     - 284110.221411*t^6 + 1503271.15766*t^7 - 7782888.0843*t^8
     + 20289189.1126*t^9 - 49768388.605*t^10 + 101630553.587*t^11
     - 103609961.7*t^12 + 117197612.501*t^13 - 93660377.7322*t^14
private def dV (t : ℝ) :=
  1350.859560615*t^2 - 20692.94457836*t^3 + 207478.568583*t^4
     - 1704661.328466*t^5 + 10522898.10362*t^6 - 62263104.6744*t^7
     + 182602702.0134*t^8 - 497683886.05*t^9 + 1117936089.457*t^10
     - 1243319540.4*t^11 + 1523568962.513*t^12 - 1311245288.2508*t^13

private theorem derivV (t : ℝ) : HasDerivAt V (dV t) t := by
  have h := hasDerivAt_id' t
  convert (((((((((((((h.pow 3).const_mul 450.286520205).sub
      ((h.pow 4).const_mul 5173.23614459)).add
      ((h.pow 5).const_mul 41495.7137166)).sub
      ((h.pow 6).const_mul 284110.221411)).add
      ((h.pow 7).const_mul 1503271.15766)).sub
      ((h.pow 8).const_mul 7782888.0843)).add
      ((h.pow 9).const_mul 20289189.1126)).sub
      ((h.pow 10).const_mul 49768388.605)).add
      ((h.pow 11).const_mul 101630553.587)).sub
      ((h.pow 12).const_mul 103609961.7)).add
      ((h.pow 13).const_mul 117197612.501)).sub
      ((h.pow 14).const_mul 93660377.7322)) using 1
  · rfl
  · norm_num [dV]; ring

private def primV (a d t : ℝ) :=
  450.286520205*L.J 3 a d t - 5173.23614459*L.J 4 a d t + 41495.7137166*L.J 5 a d t
     - 284110.221411*L.J 6 a d t + 1503271.15766*L.J 7 a d t - 7782888.0843*L.J 8 a d t
     + 20289189.1126*L.J 9 a d t - 49768388.605*L.J 10 a d t + 101630553.587*L.J 11 a d t
     - 103609961.7*L.J 12 a d t + 117197612.501*L.J 13 a d t - 93660377.7322*L.J 14 a d t

private theorem derivprimV (a d t : ℝ) :
    HasDerivAt (primV a d) (V t * (L.rho ((d-t)/a) / a)) t := by
  have h (n : ℕ) := L.dJ n a d t
  convert (((((((((((((h 3).const_mul 450.286520205).sub
      ((h 4).const_mul 5173.23614459)).add
      ((h 5).const_mul 41495.7137166)).sub
      ((h 6).const_mul 284110.221411)).add
      ((h 7).const_mul 1503271.15766)).sub
      ((h 8).const_mul 7782888.0843)).add
      ((h 9).const_mul 20289189.1126)).sub
      ((h 10).const_mul 49768388.605)).add
      ((h 11).const_mul 101630553.587)).sub
      ((h 12).const_mul 103609961.7)).add
      ((h 13).const_mul 117197612.501)).sub
      ((h 14).const_mul 93660377.7322)) using 1
  · rfl
  · unfold V; ring

private theorem posdV (ht : 0 ≤ t) (hu : t ≤ 0.0173) : 0 ≤ dV t := by
  have hi (n : ℕ) := mul_le_mul_of_nonneg_left hu (pow_nonneg ht n)
  unfold dV
  linarith only [pow_nonneg ht 2,pow_nonneg ht 3,pow_nonneg ht 4,pow_nonneg ht 5,
    pow_nonneg ht 6,pow_nonneg ht 7,pow_nonneg ht 8,pow_nonneg ht 9,
    pow_nonneg ht 10,pow_nonneg ht 11,pow_nonneg ht 12,pow_nonneg ht 13,
    hi 2,hi 4,hi 6,hi 8,hi 10,hi 12]

private theorem roundP (hd : 0 ≤ d) :
    Q d ≤ primP anchor d d - primP anchor d 0 := by
  norm_num [Q,primP,anchor,shift,L.J,L.mon,L.rho]
  ring_nf
  linarith only [pow_nonneg hd 2,pow_nonneg hd 3,pow_nonneg hd 4,pow_nonneg hd 5,
    pow_nonneg hd 6,pow_nonneg hd 7,pow_nonneg hd 8,pow_nonneg hd 9,
    pow_nonneg hd 10]

private theorem roundQ (hd : 0 ≤ d) :
    V d ≤ primQ anchor d d - primQ anchor d 0 := by
  norm_num [V,primQ,anchor,shift,L.J,L.mon,L.rho]
  ring_nf
  linarith only [pow_nonneg hd 3,pow_nonneg hd 4,pow_nonneg hd 5,pow_nonneg hd 6,
    pow_nonneg hd 7,pow_nonneg hd 8,pow_nonneg hd 9,pow_nonneg hd 10,
    pow_nonneg hd 11,pow_nonneg hd 12,pow_nonneg hd 13,pow_nonneg hd 14]


private def val (k : ℕ) := primV (start k) (height k) (height k) -
    primV (start k) (height k) (floorAt k)

private theorem numeric3 : 0.00005750838587276 ≤ val 3 := by
  norm_num [val,primV,start,anchor,shift,floorAt,height,L.J,L.mon,L.rho]

private theorem numeric4 : 0.00000475213999367 ≤ val 4 := by
  norm_num [val,primV,start,anchor,shift,floorAt,height,L.J,L.mon,L.rho]

private theorem numeric5 : 0.00000000000000012329687273 ≤ val 5 := by
  norm_num [val,primV,start,anchor,shift,floorAt,height,L.J,L.mon,L.rho]

private theorem top (hk : k = 3 ∨ k = 4 ∨ k = 5) :
    0 ≤ floorAt k ∧ floorAt k ≤ height k ∧ height k ≤ 0.0173 := by
  rcases hk with rfl | rfl | rfl <;> norm_num [floorAt,height,start,anchor,shift]

private theorem inner (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0)
    (hd : 0 ≤ d) (hu : d ≤ 0.0173) :
    Q d ≤ ∑ r ∈ (J12a.band N 0).erase p, Z13.a r * L.P (room N anchor d r) := by
  refine (roundP hd).trans (integrate hn (by decide : 0 < 16) (Or.inr ⟨p,hp,rfl⟩)
    (a := 100/1149) (b := anchor) (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num) (by norm_num) rfl hd (fun r _ ↦ (bounds hd N anchor r).1)
    ?_ ?_ L.P L.D (primP anchor d) (by unfold L.D; fun_prop)
    L.dP (derivprimP _ _) (by norm_num [L.P]) (fun t ht ↦ posD ht.1 (ht.2.trans hu)))
  · norm_num [anchor,shift,Range52.edge,Tables.edges,List.getD]
    linarith only [hu]
  · unfold anchor shift
    linarith only [hu]

private theorem middle (hn : threshold ≤ N) (hd : 0 ≤ d) (hu : d ≤ 0.0173) :
    V d ≤ ∑ p ∈ J12a.band N 0, Z13.a p * Q (room N anchor d p) := by
  refine (roundQ hd).trans (integrate hn (by decide : 0 < 16) (Or.inl rfl)
    (a := 100/1149) (b := anchor) (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num) (by norm_num) rfl hd (fun p _ ↦ (bounds hd N anchor p).1)
    ?_ ?_ Q dQ (primQ anchor d) (by unfold dQ; fun_prop)
    derivQ (derivprimQ _ _) (by norm_num [Q]) (fun t ht ↦ posdQ ht.1 (ht.2.trans hu)))
  · norm_num [anchor,shift,Range52.edge,Tables.edges,List.getD]
    linarith only [hu]
  · unfold anchor shift
    linarith only [hu]

open private Article169.BP15.location Article169.BP15.edge from Route59.P15

private def side (N k : ℕ) := room N (start k) (height k)
private def first (N k q : ℕ) := room N anchor (side N k q)
private def slack (N k q p : ℕ) := room N anchor (first N k q p)

private theorem side_range (hk : k = 3 ∨ k = 4 ∨ k = 5) (N q : ℕ) :
    0 ≤ side N k q ∧ side N k q ≤ 0.0173 := by
  obtain ⟨ha,hb,hc⟩ := top hk
  exact ⟨(bounds (ha.trans hb) N (start k) q).1,
    (bounds (ha.trans hb) N (start k) q).2.trans hc⟩

private theorem outer_layer (hn : threshold ≤ N) (hk : k = 3 ∨ k = 4 ∨ k = 5) :
    val k ≤ ∑ q ∈ J12a.band N k, Z13.a q * V (side N k q) := by
  obtain ⟨ha,hb,hc⟩ := top hk
  refine integrate hn (by omega : k < 16) (Or.inl rfl) (a := Range52.edge k)
    (b := start k) rfl ?_ ?_ ?_ hb ?_ ?_ ?_ V dV (primV (start k) (height k))
    (by unfold dV; fun_prop) derivV (derivprimV _ _) ?_
    (fun t ht ↦ posdV (ha.trans ht.1) (ht.2.trans hc))
  · rcases hk with rfl | rfl | rfl <;> norm_num [Range52.edge,Tables.edges,List.getD]
  · rcases hk with rfl | rfl | rfl <;> norm_num [Range52.edge,Tables.edges,List.getD]
  · rcases hk with rfl | rfl | rfl <;> norm_num [Range52.edge,Tables.edges,List.getD,start]
  · intro q hq
    refine le_min hb ?_
    rcases hk with rfl | rfl | rfl
    · have hh := (Article169.BP15.location hn (by decide : 3 < 16) hq).2
      norm_num [Article169.BP15.edge,Tables.edges,List.getD] at hh
      refine le_max_of_le_right ?_
      rw [show floorAt 3 = height 3 + start 3 - 0.14275 by rfl]
      linarith only [hh]
    · have hh := (Article169.BP15.location hn (by decide : 4 < 16) hq).2
      norm_num [Article169.BP15.edge,Tables.edges,List.getD] at hh
      refine le_max_of_le_right ?_
      rw [show floorAt 4 = height 4 + start 4 - 0.15175 by rfl]
      linarith only [hh]
    · exact le_max_left _ _
  · rcases hk with rfl | rfl | rfl <;>
      norm_num [Range52.edge,Tables.edges,List.getD,floorAt,height,start,anchor,shift]
  · rcases hk with rfl | rfl | rfl <;> norm_num [floorAt,height,start,anchor,shift]
  · rcases hk with rfl | rfl | rfl <;> norm_num [V,floorAt,height,start,anchor,shift]

private def cell (N k q : ℕ) (z : ℕ × ℕ) :=
  Z13.a z.1 * (Z13.a z.2 * L.P (slack N k q z.1 z.2))

/-- A sum over ordered, distinct anchors. The diagonal is already absent. -/
private theorem ordered (hn : threshold ≤ N) (hk : k = 3 ∨ k = 4 ∨ k = 5) :
    val k ≤ ∑ q ∈ J12a.band N k, Z13.a q *
      ∑ z ∈ (J12a.band N 0 ×ˢ J12a.band N 0).filter (fun z ↦ z.1 ≠ z.2), cell N k q z := by
  refine (outer_layer hn hk).trans (sum_le_sum fun q hq ↦
    mul_le_mul_of_nonneg_left ?_ (Article169.R66A14.ap hq))
  obtain ⟨hd,hu⟩ := side_range hk N q
  rw [sum_filter,sum_product]
  refine (middle hn hd hu).trans (sum_le_sum fun p hp ↦ ?_)
  have hh := bounds hd N anchor p
  have h := mul_le_mul_of_nonneg_left (inner hn hp hh.1 (hh.2.trans hu)) (Article169.R66A14.ap hp)
  rw [mul_sum] at h
  refine h.trans_eq ?_
  rw [← sum_filter,show (J12a.band N 0).filter (fun r ↦ (p,r).1 ≠ (p,r).2) =
    (J12a.band N 0).erase p by ext r; simp [ne_comm,and_comm]]
  rfl

private theorem lev (hn : threshold ≤ N) (hk : k = 3 ∨ k = 4 ∨ k = 5) (hq : q ∈ J12a.band N k)
    (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0) (hpr : p ≠ r) :
    (modulus {q,p,r}:ℝ) * Kernel53.level N ordinary (BE07.radius N {q,p,r}) ≤
      (N:ℝ)^(0.499899:ℝ) ∧
    log (Kernel53.level N ordinary (BE07.radius N {q,p,r})) / log (Core53.z N ordinary) =
      (0.499899-(V04.size N q + V04.size N p + V04.size N r))*11.49 := by
  rcases hk with rfl | hk
  · exact Article169.Next75A13.lev hn hq hp hr hpr
  · exact Article169.A76N13.lev hn hk hq hp hr hpr

private theorem count_le (N : ℕ) (hk : k = 3 ∨ k = 4 ∨ k = 5) :
    (∑ t ∈ Article169.A76N13.family N k, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤
      Article169.A76N13.mixed N k := by
  rcases hk with rfl | hk
  · exact Article169.Next75A13.count_le N
  · exact Article169.A76N13.count_le N hk

-- Price each ordered pair at its actual level, before passing to the unordered family.
private theorem lower_factor (hn : threshold ≤ N) (hk : k = 3 ∨ k = 4 ∨ k = 5)
    (hq : q ∈ J12a.band N k) (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0)
    (hpr : p ≠ r) (hs : 0 < slack N k q p r) :
    L.P (slack N k q p r) ≤ Kernel53.factor false N ordinary (BE07.radius N {q,p,r}) := by
  have h1 : slack N k q p r ≤ first N k q p := min_le_left _ _
  have h2 : first N k q p ≤ side N k q := min_le_left _ _
  have hu : slack N k q p r ≤ L.span :=
    ((h1.trans h2).trans (side_range hk N q).2).trans (by norm_num [L.span])
  have h3 : 0 < first N k q p := hs.trans_le h1
  have h4 : 0 < side N k q := h3.trans_le h2
  have hx := reduce_room hs
  have hy := reduce_room h3
  have hz := reduce_room h4
  have hd : 2 + 11.49*(slack N k q p r + 0.00000000001) ≤
      (0.499899-(V04.size N q + V04.size N p + V04.size N r))*11.49 := by
    simp only [slack,first,side,height] at hx hy hz ⊢
    linarith only [hx,hy,hz]
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,(lev hn hk hq hp hr hpr).2]
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl Article169.BP08.eps_le) ((L.poly_lb hs.le hu).trans ?_)
  have ht : 0 ≤ 2 + 11.49*(slack N k q p r + 0.00000000001) := by positivity
  exact buchstabf_monotoneOn_zero cBuchstab_pos (Set.mem_Ici.mpr ht)
    (Set.mem_Ici.mpr (ht.trans hd)) hd

private theorem cell_le (hn : threshold ≤ N) (he : Even N) (hk : k = 3 ∨ k = 4 ∨ k = 5)
    (hq : q ∈ J12a.band N k) (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0)
    (hpr : p ≠ r) :
    Article169.R66A14.X N * Z13.a q * cell N k q (p,r) ≤ Article169.A76N13.cost N {q,p,r} := by
  by_cases hs : 0 < slack N k q p r
  · have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : k ≠ 0)) hq
    have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
      have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
        simp [(Prime55.facts hn (mem_filter.mp hq).1).1,(Prime55.facts hn (mem_filter.mp hp).1).1,
          (Prime55.facts hn (mem_filter.mp hr).1).1]
      rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
          show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
    have hf := lower_factor hn hk hq hp hr hpr hs
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
      (mul_nonneg (Article169.R66A14.ap hq)
        (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hr)))
    refine le_trans (b := Ideal53.price false N (modulus {q,p,r}) ordinary
      (BE07.radius N {q,p,r}) (T09.X N)) ?_ ?_
    · refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
      · simp only [cell]
        ring
      · rw [← hv]
        unfold Article169.R66A14.X Ideal53.price
        ring
    · have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
        (modulus {q,p,r}) (BE07.radius N {q,p,r})).1
      rw [Article169.A76N13.cost,← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
      exact (sub_le_sub_left h _).trans (le_abs_self _)
  · have h0 := (side_range hk N q).1
    have h1 := (bounds h0 N anchor p).1
    have hz : slack N k q p r = 0 :=
      le_antisymm (le_of_not_gt hs) (bounds h1 N anchor r).1
    simp only [cell,hz,show L.P 0 = 0 by norm_num [L.P],mul_zero]
    rw [Article169.A76N13.cost,← Prime55.count_eq,S14.count]
    exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

private theorem square (hn : threshold ≤ N) (heven : Even N) (hk : k = 3 ∨ k = 4 ∨ k = 5)
    (hr : r ∈ J12a.band N k) :
    Article169.R66A14.X N * Z13.a r *
      (∑ z ∈ (J12a.band N 0 ×ˢ J12a.band N 0).filter (fun z ↦ z.1 ≠ z.2), cell N k r z) ≤
      2 * (∑ t ∈ (J12a.band N 0).powersetCard 2, Article169.A76N13.cost N (insert r t)) := by
  let S := J12a.band N 0 ×ˢ J12a.band N 0
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hm : ∀ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), g z ∈ (J12a.band N 0).powersetCard 2 := by
    rintro ⟨p,q⟩ h
    obtain ⟨hz,hne⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mem_powersetCard.mpr ⟨by
      intro b hb
      rcases mem_insert.mp hb with h | h
      · rw [h]; exact hp
      · rw [mem_singleton.mp h]; exact hq,card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  conv_rhs => rw [mul_sum]
  refine sum_le_sum ?_
  intro t ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
  have hp := hs (mem_insert_self _ _)
  have hq := hs (mem_insert_of_mem (mem_singleton_self _))
  have he : (S.filter (fun z ↦ z.1 ≠ z.2)).filter (fun z ↦ g z = {p,q}) = {(p,q),(q,p)} := by
    ext ⟨a,b⟩
    simp only [mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq,S,g]
    constructor
    · rintro ⟨⟨_,hne⟩,e⟩
      have ha : a ∈ ({p,q}:Finset ℕ) := e ▸ mem_insert_self _ _
      have hb : b ∈ ({p,q}:Finset ℕ) := e ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert,mem_singleton] at ha hb
      grind
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨⟨⟨hp,hq⟩,hpq⟩,rfl⟩
      · exact ⟨⟨⟨hq,hp⟩,hpq.symm⟩,pair_comm _ _⟩
  rw [he,sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul,mul_add]
  refine add_le_add (cell_le hn heven hk hr hp hq hpq) ?_
  rw [pair_comm p q]
  exact cell_le hn heven hk hr hq hp hpq.symm


private theorem transfer (hn : threshold ≤ N) (he : Even N) (hk : k = 3 ∨ k = 4 ∨ k = 5) :
    val k / 2 * (T09.X N * Q11.density (small N ordinary)) ≤
      Article169.A76N13.mixed N k + Article169.A76N13.loss N k := by
  have hh : Article169.R66A14.X N * val k ≤
      2 * (∑ t ∈ Article169.A76N13.family N k, Article169.A76N13.cost N t) := by
    refine (mul_le_mul_of_nonneg_left (ordered hn hk) (Article169.R66A14.x0 he)).trans ?_
    rw [Article169.A76N13.family,sum_image (Article169.BQ14.unique
      (Article169.BQ13.bands_disjoint (by omega : k ≠ 0))),Article169.BQ14.rows,sum_product]
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun q hq ↦ ?_
    rw [← mul_assoc]
    exact square hn he hk hq
  unfold Article169.R66A14.X at hh
  simp only [Article169.A76N13.cost,sum_add_distrib] at hh
  unfold Article169.A76N13.loss
  linarith only [hh,count_le N hk]

private theorem third (hn : threshold ≤ N) (he : Even N) :
    0.0003709963429726 * (H N + 0.99999999999 * (H N / log N)) ≤
      Side75A13.missed003 N + Article169.A76N13.loss N 3 := by
  change _ ≤ Article169.A76N13.mixed N 3 + _
  have h := transfer hn he (k:=3) (by decide)
  have h0 := R66A01.base_lower hn he
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (log_natCast_nonneg N)
  have hx : 0 ≤ T09.X N * Q11.density (small N ordinary) := by linarith only [h0,hp,hq]
  linarith only [h,h0,hp,hq,mul_le_mul_of_nonneg_right numeric3 hx]

private theorem fourth (hn : threshold ≤ N) (he : Even N) :
    0.0000306568604246 * (H N + 0.99999999999 * (H N / log N)) ≤
      Next75A02.missed004 N + Article169.A76N13.loss N 4 := by
  change _ ≤ Article169.A76N13.mixed N 4 + _
  have h := transfer hn he (k:=4) (by decide)
  have h0 := R66A01.base_lower hn he
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (log_natCast_nonneg N)
  have hx : 0 ≤ T09.X N * Q11.density (small N ordinary) := by linarith only [h0,hp,hq]
  linarith only [h,h0,hp,hq,mul_le_mul_of_nonneg_right numeric4 hx]

private theorem fifth (hn : threshold ≤ N) (he : Even N) :
    0.0000000000000007954090205 * (H N + 0.99999999999 * (H N / log N)) ≤
      Article169.A76N13.missed005 N + Article169.A76N13.loss N 5 := by
  unfold Article169.A76N13.missed005
  have h := transfer hn he (k:=5) (by decide)
  have h0 := R66A01.base_lower hn he
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (log_natCast_nonneg N)
  have hx : 0 ≤ T09.X N * Q11.density (small N ordinary) := by linarith only [h0,hp,hq]
  linarith only [h,h0,hp,hq,mul_le_mul_of_nonneg_right numeric5 hx]

theorem lower005_log (hn : threshold ≤ N) (he : Even N) :
    0.0000000000000007954090205 * (H N + 0.99999999999 * (H N / log N)) -
      3 * totalErr N ≤ Article169.A76N13.missed005 N := by
  linarith only [fifth hn he,Article169.A76N13.joint_error hn he,Article169.A76N13.loss_nonneg N 4]

theorem lower004_log (hn : threshold ≤ N) (he : Even N) :
    0.0000306568604246 * (H N + 0.99999999999 * (H N / log N)) -
      3 * totalErr N ≤ Next75A02.missed004 N := by
  linarith only [fourth hn he,Article169.A76N13.joint_error hn he,Article169.A76N13.loss_nonneg N 5]

theorem lower004 (hn : threshold ≤ N) (he : Even N) :
    0.0000306568604246 * H N - 3 * totalErr N ≤ Next75A02.missed004 N := by
  linarith only [fourth hn he,Article169.A76N13.joint_error hn he,Article169.A76N13.loss_nonneg N 5,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The two disjoint late keys share their progression charge. -/
theorem joint45 (hn : threshold ≤ N) (he : Even N) :
    (2891/6792 * 0.0000306568604246 + 2711/6792 * 0.0000000000000007954090205) *
        (H N + 0.99999999999 * (H N / log N)) - (2891/2264) * totalErr N ≤
      (2891/6792) * Next75A02.missed004 N + (2711/6792) * Article169.A76N13.missed005 N := by
  linarith only [fourth hn he,fifth hn he,Article169.A76N13.joint_error hn he,Article169.A76N13.loss_nonneg N 5]



-- Actual coefficients of B76N16.aggregate, with just the increment over R76 displayed.
theorem fee45 (hn : threshold ≤ N) (he : Even N) :
    (2891/5094 * 0.000030553912 + 2711/5094 * 0.00000000000000069961 +
      0.0000000584263635214) * (H N + 0.99999999999 * (H N / log N)) -
        (2891/1698) * totalErr N ≤
      (2891/5094) * Next75A02.missed004 N + (2711/5094) * A76N13.missed005 N := by
  linarith only [joint45 hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

open Base57 BQ16 Anchor57

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.60626399746139262 * H N + 0.61375927919693792 * (H N / Real.log N) +
      3 * Base58.triples N - (3592432402273/119878800000) * totalErr N -
      Short76.cost N < ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ha,B76N16.aggregate hn,B76N16.mixed12 hn he,B76N16.mixed1 hn he,
    B76N16.mixed3 hn he,fee45 hn he,Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.62876356919756262 * H N + 0.63625885093288292 * (H N / Real.log N) -
      (3592432402273/119878800000 + 9) * totalErr N -
      Short76.cost N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]


-- Share one distribution error also with the disjoint family 003.
private theorem valid (hn : threshold ≤ N) (hk : k = 3 ∨ k = 4 ∨ k = 5) :
    (∀ t ∈ Article169.A76N13.family N k, ∃ l, t ∈ Scheme53.eligible N l) ∧
    (∀ t ∈ Article169.A76N13.family N k, (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ)^(0.499899:ℝ)) := by
  have hs : ∀ t ∈ Article169.A76N13.family N k, ∃ k, t ∈ Scheme53.eligible N k := by
    intro t ht
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    refine Article169.R66A14.valid hn fun a ha ↦ ?_
    change a ∈ insert q u at ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨(mem_filter.mp hq).1,((mem_filter.mp hq).2.trans_lt (by omega : k < 16))⟩
    · have h := mem_filter.mp ((mem_powersetCard.mp hu).1 ha)
      exact ⟨h.1,h.2.trans_lt (by decide)⟩
  have hu : ∀ t ∈ Article169.A76N13.family N k, (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hu',hc⟩ := mem_powersetCard.mp hu
    change u.card = 2 at hc
    obtain ⟨p,r,hpr,rfl⟩ := card_eq_two.mp hc
    exact (lev hn hk hq (hu' (mem_insert_self _ _))
      (hu' (mem_insert_of_mem (mem_singleton_self _))) hpr).1
  exact ⟨hs,hu⟩


private theorem separate (N : ℕ) {i j : ℕ} (hij : i ≠ j) (hi : i ≠ 0) :
    Disjoint (Article169.A76N13.family N i) (Article169.A76N13.family N j) := by
  refine disjoint_left.mpr fun t ht ht' => ?_
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨⟨r,v⟩,hy,hy'⟩ := mem_image.mp ht'
  have hq : q ∈ J12a.band N i := (mem_product.mp hx).1
  have hr : r ∈ J12a.band N j := (mem_product.mp hy).1
  have h : q ∈ insert r v := by
    change insert r v = insert q u at hy'
    rw [hy']
    exact mem_insert_self _ _
  rcases mem_insert.mp h with rfl|h
  · exact disjoint_left.mp (Article169.BQ13.bands_disjoint hij) hq hr
  · exact disjoint_left.mp (Article169.BQ13.bands_disjoint hi) hq
      ((mem_powersetCard.mp (mem_product.mp hy).2).1 h)

private theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    Article169.A76N13.loss N 3 + Article169.A76N13.loss N 4 + Article169.A76N13.loss N 5 ≤ 3 * totalErr N := by
  have h34 : Disjoint (Article169.A76N13.family N 3) (Article169.A76N13.family N 4) := separate N (by decide) (by decide)
  have h345 : Disjoint (Article169.A76N13.family N 3 ∪ Article169.A76N13.family N 4) (Article169.A76N13.family N 5) :=
    disjoint_union_left.mpr ⟨separate N (by decide) (by decide),separate N (by decide) (by decide)⟩
  obtain ⟨h3,h3'⟩ := valid hn (k:=3) (by decide)
  obtain ⟨h4,h4'⟩ := valid hn (k:=4) (by decide)
  obtain ⟨h5,h5'⟩ := valid hn (k:=5) (by decide)
  unfold Article169.A76N13.loss
  rw [← sum_union h34,← sum_union h345,show (3:ℝ) = 1 + 2 by norm_num]
  apply BM17.mixed_abs_sum (D := BE07.radius N) hn _ _ false
    (by norm_num) (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  · intro t ht
    rcases mem_union.mp ht with hx|hx
    · exact (mem_union.mp hx).elim (h3 t) (h4 t)
    · exact h5 t hx
  · intro t ht
    rcases mem_union.mp ht with hx|hx
    · exact (mem_union.mp hx).elim (h3' t) (h4' t)
    · exact h5' t hx

theorem lower003_log (hn : threshold ≤ N) (he : Even N) :
    0.0003709963429726 * (H N + 0.99999999999 * (H N / log N)) -
      3 * totalErr N ≤ Side75A13.missed003 N := by
  linarith only [third hn he,joint_error hn he,Article169.A76N13.loss_nonneg N 4,Article169.A76N13.loss_nonneg N 5]

/-- Substitute once for both mixed3 and joint45 in the R76 first-band ledger. -/
theorem fee345 (hn : threshold ≤ N) (he : Even N) :
    (2999/5094 * 0.0003709963429726 +
     2891/5094 * 0.0000306568604246 + 2711/5094 * 0.0000000000000007954090205) *
        (H N + 0.99999999999 * (H N / log N)) - (2999/1698) * totalErr N ≤
      (2999/5094) * Side75A13.missed003 N + (2891/5094) * Next75A02.missed004 N +
      (2711/5094) * A76N13.missed005 N := by
  linarith only [third hn he,fourth hn he,fifth hn he,joint_error hn he,
    Article169.A76N13.loss_nonneg N 4,Article169.A76N13.loss_nonneg N 5]

theorem before345 (hn : threshold ≤ N) (he : Even N) :
    0.60628614399719599 * H N + 0.61378142573274107 * (H N / Real.log N) +
      3 * Base58.triples N - (3388327802273/119878800000) * totalErr N -
      Short76.cost N < ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [ha,B76N16.aggregate hn,B76N16.mixed12 hn he,B76N16.mixed1 hn he,
    fee345 hn he,Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]

theorem short345 (hn : threshold ≤ N) (he : Even N) :
    0.62878571573336599 * H N + 0.63628099746868607 * (H N / Real.log N) -
      (3388327802273/119878800000 + 9) * totalErr N -
      Short76.cost N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [before345 hn he,R71A13.triples_with_log_finer hn he,hq]

theorem joined345 (hn : threshold ≤ N) (he : Even N) :
    3.36432016628628523 * H N + 3.32002220496216 * (H N / Real.log N) -
      48.367 * totalErr N - Short76.cost N <
        Clip76.mass N + ((Band59.short N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [hp,ht,div_nonneg hp.le (Real.log_natCast_nonneg N),
    Fusion76.weighted hn he,before345 hn he,R71A13.triples_with_log_finer hn he]

theorem count345 (hn : threshold ≤ N) (he : Even N) :
    3.36432016628628523 * H N + 3.32002220496216 * (H N / Real.log N) -
      48.367 * totalErr N - Short76.cost N - Clip76.burden N < (D b170 N:ℝ) := by
  linarith only [joined345 hn he,Clip76.alone hn]

theorem combined345 (hn : threshold ≤ N) (he : Even N) :
    5.13118890156718319 * H N + 3.32002220496216 * (H N / Real.log N) -
      67.788 * totalErr N - Short76.combined N < (D b170 N:ℝ) := by
  have ht : 0 ≤ totalErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold Short76.combined
  linarith only [joined345 hn he,Clip76.combine hn,A76N18.short_lower hn he,ht,P13.hpos (above hn)]


#print axioms lower003_log
#print axioms lower004_log
#print axioms lower005_log
#print axioms joint45
#print axioms fee45
#print axioms short
#print axioms fee345
#print axioms short345
#print axioms joined345
#print axioms combined345

end Article169.A77N13
