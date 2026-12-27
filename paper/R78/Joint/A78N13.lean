import Pair77

/-!
Price the three pair classes of Pair77 on the nine oriented subrectangles
of each class. We use the first logarithmic moments and recompute the BN05 bilinear
majorants using BP15.constant_upper with the actual (unweighted) price of each pair. The
diagonal is removed before we divide the ordered sum by two.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000
open scoped Classical
namespace Article169.A78N13
open Finset Real Sift Charge55 BQ16
open private Article169.BQ16.keys Article169.BQ16.cross_eq Article169.BQ16.diag_eq
  Article169.BQ16.apart Article169.BQ16.inject Article169.BQ16.acts
  Article169.BQ16.early from Route60.Q16
open private Article169.BQ15.split3 Article169.BQ15.tile Article169.BQ15.cell from Route60.Q15
open private Article169.BF15.local_nonneg from Route56.F15
open private Article169.A76N18.base_nn from A76N18
open private Article169.A77N04.tiny from A77N04
open private Article169.BG17.fits from Route57.G17
variable {N i j p q : ℕ} {t : Finset ℕ}
open private Article169.BN05.tile
  Article169.BN05.tile_early
  Article169.BN05.gap
  Article169.BN05.gap_bounds
  Article169.BN05.moments_bound
  Article169.BN05.first
  Article169.BN05.zero
  Article169.BN05.width
  Article169.BN05.limit from Route58.N05


namespace Grid
open GoldbachBelowTwo.Sieve
open BE07 (radius)
open private Article169.BE15.J from Route56.E15
open private Article169.BN05.edge
  Article169.BN05.spanQ
  Article169.BN05.start
  Article169.BN05.stepQ
  Article169.BN05.area
  Article169.BN05.idx
  Article169.BN05.integral_cap
  Article169.BN05.data_valid from Route58.N05

private theorem segment {r u l m b : ℝ} (hm : 0 ≤ m)
    (hu : 0 ≤ u) (hb : u ≤ b) (hr : 2 ≤ r - 11.49*b)
    (ha : buchstabF cBuchstab r + 1/10^12 ≤ l)
    (hz : buchstabF cBuchstab (r - 11.49*b) + 1/10^12 ≤ l + m*b) :
    buchstabF cBuchstab (r - 11.49*u) + 1/10^12 ≤ l + m*u := by
  have h := BE15.secant (u := (100/1149)*m) (v := l + (100/1149)*m*r - 1/10^12)
    (by positivity) hr (s := r-11.49*u) (b := r) (by linarith only [hb])
    (by linarith only [hu]) (by linarith only [hz]) (by linarith only [ha])
  linarith only [h]

attribute [local irreducible] Mertens52.eps
private theorem ordinary_le {a s y D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^a ≤ D)
    (hs : 0 < s) (hsa : s * ordinary ≤ a) (hF : buchstabF cBuchstab s ≤ y) :
    Kernel53.factor true N ordinary D ≤ y + 1/10^12 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hz : 0 < log (Core53.z N ordinary) := by
    rw [Core53.z, log_rpow hp]
    exact mul_pos (by norm_num [ordinary]) (log_pos hN)
  have hl : s ≤ log (Kernel53.level N ordinary D) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ hz]
    refine le_trans ?_ (log_le_log (rpow_pos_of_pos hp a) (hD.trans (le_max_right _ _)))
    rw [Core53.z, log_rpow hp, log_rpow hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsa (log_pos hN).le
  have h := buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr hs)
    (Set.mem_Ioi.mpr (hs.trans_le hl)) hl
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  exact add_le_add (h.trans hF) he

-- Recompute the four corners before interpolation. This avoids rounding
-- both the leading constant and the tabulated macroscopic cap.
def panelBound (i j : ℕ) := 3.5621452 / Article169.BN05.start i j * (1 + Article169.BN05.area (Article169.BN05.idx i j))
def A (i j : ℕ) : ℚ := panelBound i j + 1/10^12

theorem upper (hi : i < 10) (hj : j < 10) :
    buchstabF cBuchstab (Article169.BN05.start i j) ≤ (panelBound i j : ℝ) := by
  obtain ⟨ha,hb,hj,hn,he,_⟩ := Article169.BN05.data_valid i (mem_range.mpr hi) j (mem_range.mpr hj)
  have ha' : (2:ℝ) ≤ Article169.BN05.start i j := by exact_mod_cast ha
  have hp : (0:ℝ) < Article169.BN05.start i j := by linarith only [ha']
  have hy : (0:ℝ) ≤ Article169.BN05.area (Article169.BN05.idx i j) := by exact_mod_cast hn
  unfold panelBound
  push_cast
  by_cases h : Article169.BN05.start i j ≤ 3
  · rw [buchstabF_on_zero_three _ hp (by exact_mod_cast h)]
    exact (div_le_div_of_nonneg_right BP15.constant_upper hp.le).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hy))
  · have h3 := lt_of_not_ge h
    have hJ := Article169.BN05.integral_cap (Article169.BN05.idx i j) hj
    rw [he h3, Rat.cast_sub, Rat.cast_one] at hJ
    rw [buchstabF_eq_on_3_5 _ (by exact_mod_cast h3.le) (by exact_mod_cast hb)]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ)
      (div_nonneg cBuchstab_pos.le hp.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right BP15.constant_upper hp.le)
          (by positivity))

def B (i j : ℕ) := (A (i+1) j - A i j)/Article169.BN05.spanQ i
def C (i j : ℕ) := (A i (j+1) - A i j)/Article169.BN05.spanQ j
def D (i j : ℕ) :=
  (A (i+1) (j+1) - A (i+1) j - A i (j+1) + A i j)/(Article169.BN05.spanQ i * Article169.BN05.spanQ j)
def corner (i j : ℕ) (a v : ℚ) : Prop :=
  2 ≤ a ∧ i < 10 ∧ j < 10 ∧ a = Article169.BN05.start i j ∧ A i j ≤ v
private instance (i j : ℕ) (a v : ℚ) : Decidable (corner i j a v) := by
  unfold corner
  infer_instance

theorem table : ∀ i ∈ range 9, ∀ j ∈ range 9,
    0 ≤ (1:ℚ) ∧ 0 ≤ A i j ∧ 0 ≤ B i j ∧ 0 ≤ C i j ∧ 0 ≤ D i j ∧
    corner i j (Article169.BN05.start i j) (A i j) ∧
    corner (i+1) j (Article169.BN05.start i j - Article169.BN05.stepQ i) (A i j + B i j * Article169.BN05.spanQ i) ∧
    corner i (j+1) (Article169.BN05.start i j - Article169.BN05.stepQ j) (A i j + C i j * Article169.BN05.spanQ j) ∧
    corner (i+1) (j+1) (Article169.BN05.start i j - Article169.BN05.stepQ i - Article169.BN05.stepQ j)
      (A i j + B i j * Article169.BN05.spanQ i + (C i j + D i j * Article169.BN05.spanQ i) * Article169.BN05.spanQ j) := by
  decide +kernel

theorem corner_le {a v : ℚ} (h : corner i j a v) :
    buchstabF cBuchstab (a:ℝ) + 1/10^12 ≤ (v:ℝ) := by
  obtain ⟨_,hi,hj,rfl,hv⟩ := h
  have ht := (Rat.cast_le (K := ℝ)).mpr hv
  unfold A at ht
  push_cast at ht
  exact (add_le_add (upper hi hj) le_rfl).trans ht

def plane (i j : ℕ) (x y : ℝ) :=
  (A i j:ℝ) + (B i j:ℝ)*x + ((C i j:ℝ) + (D i j:ℝ)*x)*y

theorem interpolate (hi : i < 9) (hj : j < 9) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ Article169.BN05.spanQ i) (hy : 0 ≤ y) (hy' : y ≤ Article169.BN05.spanQ j) :
    buchstabF cBuchstab ((Article169.BN05.start i j:ℝ) - 11.49*x - 11.49*y) + 1/10^12 ≤ plane i j x y := by
  obtain ⟨_,_,hb,hc,hd,h00,h10,h01,h11⟩ := table i (mem_range.mpr hi) j (mem_range.mpr hj)
  have b := (Rat.cast_le (K := ℝ)).mpr hb
  have c := (Rat.cast_le (K := ℝ)).mpr hc
  have d := (Rat.cast_le (K := ℝ)).mpr hd
  have h₀ := corner_le h00
  have h₁ := corner_le h10
  have h₂ := corner_le h01
  have h₃ := corner_le h11
  have r₁ := (Rat.cast_le (K := ℝ)).mpr h10.1
  have r₃ := (Rat.cast_le (K := ℝ)).mpr h11.1
  unfold Article169.BN05.stepQ at h₁ h₂ h₃ r₁ r₃
  push_cast at b c d h₁ h₂ h₃ r₁ r₃
  rw [show (1149:ℝ)/100 = 11.49 by norm_num] at h₁ h₂ h₃ r₁ r₃
  refine segment (b := (Article169.BN05.spanQ j:ℝ)) (m := (C i j:ℝ) + (D i j:ℝ)*x)
    (l := (A i j:ℝ) + (B i j:ℝ)*x) (by positivity) hy hy'
    (by linarith only [r₃,hx']) (segment b hx hx' r₁ h₀ h₁) ?_
  have last := segment (m := (B i j:ℝ) + (D i j:ℝ)*(Article169.BN05.spanQ j:ℝ))
    (add_nonneg b (mul_nonneg d (hy.trans hy'))) hx hx' (by linarith only [r₃] :
      2 ≤ (Article169.BN05.start i j:ℝ) - 11.49*Article169.BN05.spanQ j - 11.49*Article169.BN05.spanQ i) h₂
    (by rw [sub_right_comm]; linarith only [h₃])
  rw [sub_right_comm]
  linarith only [last]


theorem factor (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9)
    (hp : p ∈ Article169.BN05.tile N i) (hq : q ∈ Article169.BN05.tile N j) (hne : p ≠ q) :
    Kernel53.factor true N ordinary (radius N {p,q}) ≤ plane i j (Article169.BN05.gap N i p) (Article169.BN05.gap N j q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (BD05.early_prime N p (Article169.BN05.tile_early hn hi hp)).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (BD05.early_prime N q (Article169.BN05.tile_early hn hj hq)).pos
  obtain ⟨hx,hx'⟩ := Article169.BN05.gap_bounds hn hi hp
  obtain ⟨hy,hy'⟩ := Article169.BN05.gap_bounds hn hj hq
  have h := interpolate hi hj hx hx' hy hy'
  have hr := (Rat.cast_le (K := ℝ)).mpr
    (table i (mem_range.mpr hi) j (mem_range.mpr hj)).2.2.2.2.2.2.2.2.1
  unfold Article169.BN05.stepQ at hr
  push_cast at hr
  let t := (Article169.BN05.start i j:ℝ) - 11.49 * Article169.BN05.gap N i p - 11.49 * Article169.BN05.gap N j q
  have ht : 0 < t := by unfold t; linarith only [hx',hy',hr]
  have hd : (N:ℝ)^(0.499899 - (log p/log N + log q/log N)) ≤ radius N {p,q} := by
    rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul, rpow_sub h0, rpow_add h0,
      rpow_def_of_pos h0 (log p/log N), rpow_def_of_pos h0 (log q/log N),
      mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne', exp_log hp',exp_log hq']
  refine (ordinary_le hn hd ht ?_ le_rfl).trans h
  unfold t Article169.BN05.start Article169.BN05.gap ordinary
  push_cast
  exact le_of_eq (by ring)

theorem coeffs (hi : i < 9) (hj : j < 9) :
    0 ≤ (1:ℝ) ∧ 0 ≤ (A i j:ℝ) ∧ 0 ≤ (B i j:ℝ) ∧
      0 ≤ (C i j:ℝ) ∧ 0 ≤ (D i j:ℝ) := by
  obtain ⟨hf,ha,hb,hc,hd,_⟩ := table i (mem_range.mpr hi) j (mem_range.mpr hj)
  exact ⟨by exact_mod_cast hf, by exact_mod_cast ha, by exact_mod_cast hb,
    by exact_mod_cast hc, by exact_mod_cast hd⟩

end Grid

private def point (N p q : ℕ) := if p = q then (0:ℝ) else BG17.main N {p,q}
private def piece (N i j : ℕ) (x : ℕ × ℕ) :=
  Grid.plane i j (Article169.BN05.gap N i x.1) (Article169.BN05.gap N j x.2) * Z13.a x.1 * Z13.a x.2

private theorem price_le (hn : threshold ≤ N) (he : Even N) (hi : i < 9) (hj : j < 9)
    (hp : p ∈ Article169.BN05.tile N i) (hq : q ∈ Article169.BN05.tile N j) :
    point N p q ≤ BE11.base N * piece N i j (p,q) := by
  have ha := Article169.BN05.tile_early hn hi hp
  have hb := Article169.BN05.tile_early hn hj hq
  have hx := Article169.A76N18.base_nn N he
  have hp0 := Article169.BF15.local_nonneg ha
  have hq0 := Article169.BF15.local_nonneg hb
  unfold point
  split
  · obtain ⟨_,a,b,c,d⟩ := Grid.coeffs hi hj
    have h1 := (Article169.BN05.gap_bounds hn hi hp).1
    have h2 := (Article169.BN05.gap_bounds hn hj hq).1
    simp only [piece,Grid.plane]
    positivity
  · rename_i hne
    have hv : (1:ℝ) / (modulus {p,q}).totient = Z13.a p * Z13.a q := by
      have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
        intro r hr
        rcases mem_insert.mp hr with rfl | hr
        · exact BD05.early_prime N _ ha
        · rw [mem_singleton.mp hr]
          exact BD05.early_prime N _ hb
      rw [← Z13.rho_eq pr, Y05.rho, prod_pair hne]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Grid.factor hn hi hj hp hq hne) hx) (mul_nonneg hp0 hq0)
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · rw [← hv]
      unfold BG17.main Ideal53.price BE11.base
      ring
    · simp only [piece]
      ring

private def budget (i j : ℕ) : ℚ :=
  ((Grid.A i j * Article169.BN05.width i + Grid.B i j * Article169.BN05.limit i) * Article169.BN05.width j +
    (Grid.C i j * Article169.BN05.width i + Grid.D i j * Article169.BN05.limit i) * Article169.BN05.limit j)

private theorem rectangle (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9) :
    (∑ q ∈ Article169.BN05.tile N j, ∑ p ∈ Article169.BN05.tile N i, piece N i j (p,q)) ≤ (budget i j:ℝ) := by
  have he :
      (∑ q ∈ Article169.BN05.tile N j, ∑ p ∈ Article169.BN05.tile N i, piece N i j (p,q)) =
      (((Grid.A i j:ℝ)*Article169.BN05.zero N i + (Grid.B i j:ℝ)*Article169.BN05.first N i)*Article169.BN05.zero N j +
        ((Grid.C i j:ℝ)*Article169.BN05.zero N i + (Grid.D i j:ℝ)*Article169.BN05.first N i)*Article169.BN05.first N j) := by
    unfold Article169.BN05.zero Article169.BN05.first
    rw [mul_sum (s := Article169.BN05.tile N j),mul_sum (s := Article169.BN05.tile N j),← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [mul_sum,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    simp only [piece,Grid.plane]
    ring
  rw [he]
  obtain ⟨_,ha,hb,hc,hd⟩ := Grid.coeffs hi hj
  obtain ⟨hi0,hiu,hi1,hiv⟩ := Article169.BN05.moments_bound hn hi
  obtain ⟨hj0,hju,hj1,hjv⟩ := Article169.BN05.moments_bound hn hj
  unfold budget
  push_cast
  exact (add_le_add
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu ha)
      (mul_le_mul_of_nonneg_left hiv hb)) hju hj0
        (add_nonneg (mul_nonneg ha (hi0.trans hiu)) (mul_nonneg hb (hi1.trans hiv))))
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu hc)
      (mul_le_mul_of_nonneg_left hiv hd)) hjv hj1
        (add_nonneg (mul_nonneg hc (hi0.trans hiu)) (mul_nonneg hd (hi1.trans hiv)))))


private theorem one (hn : threshold ≤ N) (he : Even N) (hi : i < 9) (hj : j < 9) :
    (∑ q ∈ Article169.BN05.tile N j, ∑ p ∈ Article169.BN05.tile N i, point N p q) ≤ BE11.base N * (budget i j:ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rectangle hn hi hj)
    (Article169.A76N18.base_nn N he))
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun p hp ↦ price_le hn he hi hj hp hq

private theorem splitBand (hn : threshold ≤ N) (hi : i < 3) (f : ℕ → ℝ) :
    (∑ p ∈ J12a.band N i, f p) = (∑ p ∈ Article169.BN05.tile N (3*i), f p) +
      (∑ p ∈ Article169.BN05.tile N (3*i+1), f p) + ∑ p ∈ Article169.BN05.tile N (3*i+2), f p := by
  rw [Article169.BQ15.split3 hn hi,
    Article169.BQ15.tile (by omega : 3*i < 9),Article169.BQ15.tile (by omega : 3*i+1 < 9),
    Article169.BQ15.tile (by omega : 3*i+2 < 9)]

private def column (i j : ℕ) := budget (3*i) j + budget (3*i+1) j + budget (3*i+2) j
private def pairCost (i j : ℕ) := column i (3*j) + column i (3*j+1) + column i (3*j+2)

private theorem col (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 9) :
    (∑ q ∈ Article169.BN05.tile N j, ∑ p ∈ J12a.band N i, point N p q) ≤
      BE11.base N * (column i j:ℝ) := by
  simp_rw [splitBand hn hi]
  unfold column
  push_cast
  rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
  exact add_le_add (add_le_add (one hn he (by omega) hj) (one hn he (by omega) hj))
    (one hn he (by omega) hj)

private theorem ordered (hn : threshold ≤ N) (he : Even N) (hi : i < 3) (hj : j < 3) :
    (∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i, point N p q) ≤
      BE11.base N * (pairCost i j:ℝ) := by
  rw [splitBand hn hj]
  unfold pairCost
  push_cast
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (col hn he hi (by omega)) (col hn he hi (by omega)))
    (col hn he hi (by omega))

private theorem table :
    12.902339539813 * pairCost 1 1 / 2 ≤ 0.12232840399739012 ∧
    12.902339539813 * pairCost 1 2 ≤ 0.23476659548959147 ∧
    12.902339539813 * pairCost 2 2 / 2 ≤ 0.11367554412060370 := by decide +kernel

-- Reuse the disjoint third moment codes, filling the missing 222 quadrature.
open private Article169.Fine66.divisors from Fine66Bounds
open private Article169.R70A16.code
  Article169.R70A16.cells
  Article169.R70A16.value
  Article169.R70A16.inner
  Article169.R70A16.compression
  Article169.R70A16.align2
  Article169.R70A16.code_band
  Article169.R70A16.local_sieve
  Article169.R70A16.cover
  Article169.R70A16.main_le
  Article169.R70A16.loss
  Article169.R70A16.cube1_local
  Article169.R70A16.tri12_local
  Article169.R70A16.tri21_local from R70A16

private def row22 (t : ℕ) : ℚ :=
  (([27376864059914449, 27479579787087651, 27583070004808152, 27687343515325193, 27792409254925952,
    27898276296499434, 28004953852159507, 28112451275928672, 28220778066484236, 28329943869968558,
    28439958482865152, 28550831854942440, 28662574092267023, 28775195460288395, 28888706386997094,
    29003117466158325, 29118439460623188, 29234683305719679, 29351860112725728, 29469981172426601,
    29589057958759061, 29709102132544781, 29830125545315568, 29952140243233040, 30075158471105504,
    30199192676504854, 30324255513986408, 30450359849414713, 30577518764398431, 30705745560837537,
    30835053765586164, 30965457135234550, 31096969661013641, 31229605573826068, 31363379349407293,
    31498305713620885, 31634399647892024, 31771676394783451, 31910151463718263, 32049840636854076,
    32190759975113264, 32332925824374138, 32476354821828105, 32621063902508031, 32767070305993214,
    32914391583296583, 33063045603939935, 33213050563223219, 33364424989694149, 33517187752824582,
    33671358070900425, 33826955519132003, 33984000037992155, 34142511941789533, 34302511927484925,
    34464021083758659, 34627060900337517, 34791653277589842, 34957820536397937, 35125585428317119,
    35294971146031252] : List ℕ).getD (t-166) 0 : ℚ) / 10^17

private theorem rows22 : ∀ t ∈ Icc 166 226, Article169.R70A16.inner (Article169.R70A16.cells 2) t ≤ row22 t := by
  decide +kernel

private theorem num22 : Article169.R70A16.value (Article169.R70A16.cells 2) (Article169.R70A16.cells 2) ≤ 0.00431233374363028 := by
  refine (Article169.R70A16.compression (by decide) Article169.R70A16.align2 rows22).trans ?_
  decide +kernel

open Duo55 Fine66

private theorem cube2_local (hn : threshold ≤ N) (he : Even N) :
    cube N 2 ≤ 0.00927319902821847 * H N + Article169.R70A16.loss N (fun k ↦ k = 0) := by
  have hs := Article169.R70A16.cover hn (by decide : 2 < 3)
  have heq : cube N 2 = ∑ t ∈ (J12a.band N 2).powersetCard 3,
      V04.restricted N ordinary (fun _ => 1) (modulus t) := by
    simp only [cube,BQ16.countAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm (s := (J12a.band N 2).powersetCard 3)]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [sum_boole,Article169.Fine66.divisors hs.2.1,card_powersetCard]
  rw [heq]
  have sub : (J12a.band N 2).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs.2.1,hc⟩
  have hk : ∀ t ∈ (J12a.band N 2).powersetCard 3, Article169.R70A16.code N t = 0 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    rw [Article169.R70A16.code_band h,hc]
    decide
  refine (Article169.R70A16.local_sieve hn he sub (P := fun k ↦ k = 0) hk).trans (add_le_add ?_ le_rfl)
  refine (Article169.R70A16.main_le hn he hs (K := 0.00431233374363028/6) ?_).trans ?_
  · have h := (Rat.cast_le (K := ℝ)).mpr num22
    norm_num at h ⊢
    exact h
  · refine (mul_le_mul_of_nonneg_left (R66A10.scale hn he) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le


private def same (N i : ℕ) := (J12a.band N i).powersetCard 2
private def mixed (N : ℕ) := Article169.BQ16.keys N 1 2
private def debit (N : ℕ) (s : Finset (Finset ℕ)) := ∑ t ∈ s, BG17.err N t

private theorem sieve (hn : threshold ≤ N) (he : Even N) (s : Finset (Finset ℕ)) :
    (∑ t ∈ s, Article169.BQ16.acts N t) ≤ (∑ t ∈ s, BG17.main N t) + debit N s := by
  unfold debit
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

private theorem twice (N i : ℕ) :
    (∑ q ∈ J12a.band N i, ∑ p ∈ J12a.band N i, point N p q) =
      2 * ∑ t ∈ same N i, BG17.main N t := by
  let S := J12a.band N i ×ˢ J12a.band N i
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hm : ∀ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), g z ∈ (J12a.band N i).powersetCard 2 := by
    rintro ⟨p,q⟩ h
    obtain ⟨hz,hne⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mem_powersetCard.mpr ⟨by
      intro b hb
      rcases mem_insert.mp hb with h | h
      · rw [h]; exact hp
      · rw [mem_singleton.mp h]; exact hq,card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
  have ho : (∑ q ∈ J12a.band N i, ∑ p ∈ J12a.band N i, point N p q) =
      ∑ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), BG17.main N (g z) := by
    rw [sum_comm,sum_filter,sum_product]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
    simp [point,g,ite_not]
  rw [ho,← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_congr rfl ?_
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
  rw [he,sum_pair (show (p,q) ≠ (q,p) by simp [hpq]),two_mul]
  simp only [g,pair_comm q p]

private theorem diag_local (hn : threshold ≤ N) (he : Even N) (hi : i < 3) :
    BQ16.diag N i ≤ (pairCost i i:ℝ) / 2 * BE11.base N + debit N (same N i) := by
  rw [Article169.BQ16.diag_eq N hi]
  refine (sieve hn he (same N i)).trans (add_le_add ?_ le_rfl)
  have h := ordered hn he hi hi
  rw [twice] at h
  linarith only [h]

private theorem cross_local (hn : threshold ≤ N) (he : Even N) :
    cross N 1 2 ≤ (pairCost 1 2:ℝ) * BE11.base N + debit N (mixed N) := by
  rw [Article169.BQ16.cross_eq (by decide : 1 < 3) (by decide : 2 < 3) (by decide)]
  refine (sieve hn he (mixed N)).trans (add_le_add ?_ le_rfl)
  rw [mixed,Article169.BQ16.keys,sum_image (Article169.BQ16.inject (by decide : 1 ≠ 2) N),
    sum_product,sum_comm,mul_comm]
  refine le_trans (le_of_eq ?_) (ordered hn he (by decide : 1 < 3) (by decide : 2 < 3))
  refine sum_congr rfl fun q hq ↦ sum_congr rfl fun p hp ↦ ?_
  simp only [point,ite_eq_right (Article169.BQ16.apart (by decide : 1 ≠ 2) hp hq)]

private theorem main_bounds (hn : threshold ≤ N) (he : Even N) :
    BQ16.diag N 1 ≤ 0.12232840399739012 * H N + debit N (same N 1) ∧
    cross N 1 2 ≤ 0.23476659548959147 * H N + debit N (mixed N) ∧
    BQ16.diag N 2 ≤ 0.11367554412060370 * H N + debit N (same N 2) := by
  have h : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have hp := (P13.hpos (above hn)).le
  have h1 := (Rat.cast_le (K:=ℝ)).mpr table.1
  have h2 := (Rat.cast_le (K:=ℝ)).mpr table.2.1
  have h3 := (Rat.cast_le (K:=ℝ)).mpr table.2.2
  push_cast at h1 h2 h3
  have hp1 : 0 ≤ (pairCost 1 1:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have hp2 : 0 ≤ (pairCost 1 2:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  have hp3 : 0 ≤ (pairCost 2 2:ℝ) := Rat.cast_nonneg.mpr (by decide +kernel)
  refine ⟨?_,?_,?_⟩
  · linarith only [diag_local hn he (by decide : 1 < 3),mul_le_mul_of_nonneg_right h1 hp,
      mul_le_mul_of_nonneg_left h hp1]
  · linarith only [cross_local hn he,mul_le_mul_of_nonneg_right h2 hp,
      mul_le_mul_of_nonneg_left h hp2]
  · linarith only [diag_local hn he (by decide : 2 < 3),mul_le_mul_of_nonneg_right h3 hp,
      mul_le_mul_of_nonneg_left h hp3]

/- All three unordered pair families have distinct level profiles. The
   four triple predicates are disjoint even on the full early family. -/
private theorem nn (N : ℕ) (S : Finset (Finset ℕ)) : 0 ≤ debit N S :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem pair_debits (N : ℕ) :
    debit N (same N 1) + debit N (mixed N) + debit N (same N 2) ≤ debit N (duo N) := by
  have diff {p : ℕ} (h : p ∈ J12a.band N 1) (g : p ∈ J12a.band N 2) : False :=
    Article169.BQ16.apart (by decide : 1 ≠ 2) h g rfl
  have h1 : Disjoint (same N 1) (mixed N) := by
    refine disjoint_left.mpr fun t ht hm ↦ ?_
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hm
    exact diff ((mem_powersetCard.mp ht).1 (mem_insert_of_mem (mem_singleton_self _)))
      (mem_product.mp hpq).2
  have h2 : Disjoint (same N 1 ∪ mixed N) (same N 2) := by
    refine disjoint_left.mpr fun t ht ht' ↦ ?_
    rcases mem_union.mp ht with h|h
    · obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
      obtain ⟨p,q,_,rfl⟩ := card_eq_two.mp hc
      exact diff (hs (mem_insert_self _ _)) ((mem_powersetCard.mp ht').1 (mem_insert_self _ _))
    · obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp h
      exact diff (mem_product.mp hpq).1 ((mem_powersetCard.mp ht').1 (mem_insert_self _ _))
  have sub (i : ℕ) (hi : i < 3) : same N i ⊆ duo N := by
    intro t ht
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hp ↦ Article169.BQ16.early hi (ha hp),hc⟩
  have hx : mixed N ⊆ duo N := by
    intro t ht
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr
      ⟨p,q,Article169.BQ16.apart (by decide : 1 ≠ 2) hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h|h
    · rw [h]; exact Article169.BQ16.early (by decide : 1 < 3) hp
    · rw [mem_singleton.mp h]; exact Article169.BQ16.early (by decide : 2 < 3) hq
  unfold debit
  rw [← sum_union h1,← sum_union h2]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (union_subset (sub 1 (by decide)) hx) (sub 2 (by decide)))
    (fun _ _ _ ↦ abs_nonneg _)

private def codeErr (N i : ℕ) := Article169.R70A16.loss N (fun k ↦ k = i)

private theorem code_nn (N i : ℕ) : 0 ≤ codeErr N i := by
  unfold codeErr Article169.R70A16.loss
  exact sum_nonneg fun _ _ ↦ by split <;> first | exact abs_nonneg _ | exact le_rfl

private theorem triple_debits (N : ℕ) :
    codeErr N 3 + codeErr N 2 + codeErr N 1 + codeErr N 0 ≤
      debit N ((early N).powersetCard 3) := by
  simp only [codeErr,Article169.R70A16.loss,debit,← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ ?_
  generalize Article169.R70A16.code N t = k
  by_cases h : k ≤ 3
  · interval_cases k <;> norm_num
  · simp only [ite_eq_right (show k ≠ 3 by omega),ite_eq_right (show k ≠ 2 by omega),
      ite_eq_right (show k ≠ 1 by omega),ite_eq_right (show k ≠ 0 by omega),add_zero]
    exact abs_nonneg _

private theorem joint (hn : threshold ≤ N) (he : Even N) :
    debit N (duo N) + debit N ((early N).powersetCard 3) ≤
      1.00000000000001 * R70A12.markedErr N := by
  have hd : Disjoint (duo N) ((early N).powersetCard 3) := by
    refine disjoint_left.mpr fun t ht ht' ↦ ?_
    have ha := (mem_powersetCard.mp ht).2
    have hb := (mem_powersetCard.mp ht').2
    omega
  unfold debit
  rw [← sum_union hd]
  refine Article169.A77N04.tiny hn he ?_ ?_ ?_ true
  · intro t ht
    rcases mem_union.mp ht with h|h <;> rw [(mem_powersetCard.mp h).2] <;> decide
  · intro t ht
    rcases mem_union.mp ht with h|h
    · exact BD08.fits_some hn h
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨l,hl⟩
  · intro t ht
    rcases mem_union.mp ht with h|h
    · exact BE07.support hn h
    · exact BG17.support hn h


/-- The unweighted error on all three pair prices is shared. The witnesses can
be used with different nonnegative weights without paying three times. -/
theorem pair_prices (hn : threshold ≤ N) (he : Even N) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a + b + c ≤ 1.00000000000001 * R70A12.markedErr N ∧
      BQ16.diag N 1 ≤ 0.12232840399739012 * H N + a ∧
      cross N 1 2 ≤ 0.23476659548959147 * H N + b ∧
      BQ16.diag N 2 ≤ 0.11367554412060370 * H N + c := by
  exact ⟨debit N (same N 1),debit N (mixed N),debit N (same N 2),
    nn N _,nn N _,nn N _,(pair_debits N).trans
      ((le_add_of_nonneg_right (nn N ((early N).powersetCard 3))).trans (joint hn he)),
    main_bounds hn he⟩

def pairs (N : ℕ) :=
  0.0555 * BQ16.diag N 1 + 0.0405 * cross N 1 2 + 0.0255 * BQ16.diag N 2

private theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    pairs N ≤ 0.019195999914259001 * H N + 0.0555 * debit N (duo N) := by
  obtain ⟨h1,h2,h3⟩ := main_bounds hn he
  unfold pairs
  linarith only [h1,h2,h3,pair_debits N,nn N (mixed N),nn N (same N 2),P13.hpos (above hn)]

theorem pair_upper (hn : threshold ≤ N) (he : Even N) :
    pairs N ≤ 0.019195999914259001 * H N + 0.055500000000000555 * totalErr N := by
  linarith only [pair_price hn he,joint hn he,nn N ((early N).powersetCard 3),R70A12.marked_le N]

private theorem triple_price (hn : threshold ≤ N) (he : Even N) :
    0.0115 * Fine66.cube N 1 + 0.0415 * Fine66.tri N 2 1 +
      0.0715 * Fine66.tri N 1 2 + 0.1015 * Fine66.cube N 2 ≤
    0.004083521040566948 * H N + 0.1015 * debit N ((early N).powersetCard 3) := by
  have h1 := Article169.R70A16.cube1_local hn he
  have h2 := Article169.R70A16.tri21_local hn he
  have h3 := Article169.R70A16.tri12_local hn he
  have h4 := cube2_local hn he
  have h5 := triple_debits N
  have a := code_nn N 3
  have b := code_nn N 2
  have c := code_nn N 1
  unfold codeErr at h5 a b c
  linarith only [h1,h2,h3,h4,h5,a,b,c,P13.hpos (above hn)]

theorem marked_upper (hn : threshold ≤ N) (he : Even N) :
    Pair77.spent N ≤ 0.023279520954825949 * H N +
      0.101500000000001015 * R70A12.markedErr N := by
  have hp := pair_price hn he
  unfold pairs at hp
  rw [Pair77.spent_eq]
  linarith only [hp,triple_price hn he,joint hn he,nn N (duo N)]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    Pair77.spent N ≤ 0.023279520954825949 * H N + 0.101500000000001015 * totalErr N := by
  linarith only [marked_upper hn he,R70A12.marked_le N]

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.28195216604138017 * H N + 5.963748024437799 * (H N / Real.log N) -
      42.89822471910113 * totalErr N - Pair77.cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Surplus77.count hn he
  unfold Surplus77.cost at h
  unfold Pair77.cost
  linarith only [h,Pair77.strip hn he,Pair77.separate hn,upper hn he,Band55.total_nonneg N,
    P13.hpos (above hn)]


open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.02851375735601086 * H N + 5.963748024437799 * (H N / Real.log N) -
      Pair77.cost N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms pair_prices
#print axioms pair_upper
#print axioms marked_upper
#print axioms upper
#print axioms count
#print axioms eventual

end Article169.A78N13
