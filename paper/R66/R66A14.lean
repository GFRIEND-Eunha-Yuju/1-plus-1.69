import R64A04
import R64A03

/-! Five additional bands of single-anchor debit.  The lower pair and upper
triple use the same product radius and Euler mass.  Subtract the triple
before integrating the exact payment of the distinguished outside prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.R66A14
open Finset Real Sift Anchor57 Base60 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ11.poly Article169.BQ11.poly_le Article169.BQ11.product_eq
  Article169.BQ11.orientation from Route60.Q11
open private Article169.BP08.c_lower Article169.BP08.eps_le from Route59.P08
open private Article169.BM06.facts from Route57.M06
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique
  Article169.BQ14.twice from Route60.Q14
open private Article169.BQ04.pair_cover from Route60.Q04
open private Article169.BN16.length_le from Route58.N16
open private Article169.BQ13.bands_disjoint from Route60.Q13
attribute [local irreducible] Mertens52.eps
variable {N p q r i j : ℕ}

private def ids := Ico 3 8
private def edge (i : ℕ) := Tables.edges.getD i 0
private def width (i : ℕ) := edge (i+1) - edge i
private def lo (i : ℕ) := BL09.width i - 2/10^9
private def avg (i : ℕ) : ℚ :=
  (([9264753,7406260,7647773,4165921,4545848,7617805,8637506,5840040] :
    List ℕ).getD i 0 : ℚ) / 10^9
private def gap (N i q : ℕ) := (edge (i+1) : ℝ) - V04.size N q
private def wt (N i : ℕ) := ∑ q ∈ J12a.band N i, Z13.a q
private def X (N : ℕ) := T09.X N * Q11.density (small N ordinary)

private def A (i : ℕ) : ℚ := (([78735134,74503114,65674757,52115076,39944746] :
  List ℕ).getD (i-3) 0 : ℚ)/10^8
private def B (i : ℕ) : ℚ := (([368334273,434516835,573364422,790697070,991029520] :
  List ℕ).getD (i-3) 0 : ℚ)/10^8
private def E1 (i : ℕ) : ℚ := (([401244302,470224491,588557135,797628312,1052569088] :
  List ℕ).getD (i-3) 0 : ℚ)/10^8
private def F1 (i : ℕ) : ℚ := (([6281621239,7353617931,9256505853,12784273389,17326049710] :
  List ℕ).getD (i-3) 0 : ℚ)/10^8
private def C (i : ℕ) : ℚ := (([210711510,224438744,251776206,292098729,327805638] :
  List ℕ).getD (i-3) 0 : ℚ)/10^8
private def D (i : ℕ) : ℚ := (([1276136111,1437633521,1784168914,2353418165,2912422197] :
  List ℕ).getD (i-3) 0 : ℚ)/10^8
private def G (i : ℕ) : ℚ := (([1355938639,1525248164,1822497480,2371913107,3088165090] :
  List ℕ).getD (i-3) 0 : ℚ)/10^8
private def I (i : ℕ) : ℚ := (([13940398477,16516493178,22430442146,33126999411,44627266708] :
  List ℕ).getD (i-3) 0 : ℚ)/10^8
private def J (i : ℕ) : ℚ := (([15182115508,17944156638,23102359523,33485250088,48346294639] :
  List ℕ).getD (i-3) 0 : ℚ)/10^8
private def K (i : ℕ) : ℚ := (([231555768665,286232744565,394263264506,629209250871,994617712199] :
  List ℕ).getD (i-3) 0 : ℚ)/10^8
private def L (i : ℕ) := (0.394899 - edge (i+1)) * 11.49
private def U (i : ℕ) := (0.289899 - edge (i+1)) * 11.49
private def T (i : ℕ) := 2 * width 0 + width i
private def floorPay (i : ℕ) := 0.2945 - edge (i+1)
private def intercept (i : ℕ) :=
  A i + B i * avg 0 - BL09.width 0 * (C i - D i * (2 * avg 0) + I i * avg 0 * avg 0)
private def slope (i : ℕ) := E1 i - F1 i * avg 0 +
  BL09.width 0 * (G i - J i * (2 * avg 0) + K i * avg 0 * avg 0)
private def mean (i : ℕ) := (floorPay i + avg i) * (intercept i + slope i * avg i)
private def coeff (i : ℕ) := 12.9023388 * lo 0 * lo i * mean i

private theorem idx (hi : i ∈ ids) : 3 ≤ i ∧ i < 8 := mem_Ico.mp hi
private theorem small (hi : i ∈ ids) : i < 16 := (idx hi).2.trans (by decide)
private theorem ap {j : ℕ} (hq : q ∈ J12a.band N j) : 0 ≤ Z13.a q :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by
    exact_mod_cast (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1.one_le))
private theorem x0 (he : Even N) : 0 ≤ X N :=
  mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
private theorem mass (hn : threshold ≤ N) (hi : i < 8) :
    0 ≤ (lo i : ℝ) ∧ (lo i : ℝ) ≤ wt N i ∧ wt N i ≤ (BL09.width i : ℝ) ∧
    (avg i : ℝ) * wt N i ≤ ∑ q ∈ J12a.band N i, gap N i q * Z13.a q := by
  have ht : ∀ j ∈ range 8, 0 ≤ lo j ∧ 0 ≤ avg j ∧ 0 ≤ edge (j+1) ∧
      avg j * BL09.width j ≤ edge (j+1) * lo j - (width j + 1/10^12) := by decide +kernel
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ht i (mem_range.mpr hi)
  have hc := (Rat.cast_le (K := ℝ)).mpr h₃
  unfold width at hc
  push_cast at hc
  have hi' : i < 16 := by omega
  have hl : (lo i : ℝ) ≤ wt N i := by
    unfold lo
    push_cast
    exact BD11.band_numeric hn hi'
  have hu : wt N i ≤ (BL09.width i : ℝ) := BL09.band_numeric hn hi'
  refine ⟨Rat.cast_nonneg.mpr h₀,hl,hu,?_⟩
  refine (mul_le_mul_of_nonneg_left hu (Rat.cast_nonneg.mpr h₁)).trans (hc.trans ?_)
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hl (Rat.cast_nonneg.mpr h₂))
    (BE15.moment hn hi')) ?_
  simp only [gap,wt,sub_mul,sum_sub_distrib,← mul_sum]
  simp only [Z13.a,V04.size,mul_one_div,le_refl]

private theorem range_gap (hi : i < 8) (hq : q ∈ J12a.band N i) :
    0 ≤ gap N i q ∧ gap N i q ≤ (width i : ℝ) := by
  have hl : Tables.level N q = i := (mem_filter.mp hq).2
  have ha : (edge i : ℝ) ≤ V04.size N q := by
    by_cases h : i = 0
    · rw [h] at hq ⊢
      rw [show (edge 0 : ℝ) = ordinary by norm_num [edge,Tables.edges,List.getD,ordinary]]
      exact (BM19.band_size hq).1
    exact (V18.le_level_iff (by omega : 1 ≤ i) (by omega)).mp hl.ge
  have hb : V04.size N q < (edge (i+1) : ℝ) :=
    lt_of_not_ge fun h ↦ (show Tables.level N q < i+1 by omega).not_ge
      ((V18.le_level_iff (by omega : 1 ≤ i+1) (by omega)).mpr h)
  unfold gap width
  push_cast
  exact ⟨sub_nonneg.mpr hb.le, sub_le_sub_left ha _⟩

private def certified (s v : ℚ) : Prop :=
  2 ≤ s ∧ s ≤ 4 ∧ v + 1/10^10 ≤ 3.5621447 * Article169.BQ11.poly s / s
private instance (s v : ℚ) : Decidable (certified s v) := by unfold certified; infer_instance

private theorem vertex {s v : ℚ} (h : certified s v) :
    (v : ℝ) ≤ buchstabf cBuchstab (s : ℝ) - 1/10^10 := by
  obtain ⟨hl,hu,hv⟩ := h
  have hl' : 2 ≤ (s:ℝ) := by exact_mod_cast hl
  have hu' : (s:ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at h'
  rw [buchstabf_eq_on_2_4 _ hl' hu',le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl')
    (by norm_num : (0:ℝ) ≤ 3.5621447)).trans
    (mul_le_mul_of_nonneg_right Article169.BP08.c_lower (log_nonneg (by linarith only [hl'])))

/-- Bilinear pair minorant and trilinear collision majorant in the endpoint gaps. -/
private def pf (i : ℕ) (x y : ℝ) :=
  (A i : ℝ) + B i * x + E1 i * y - F1 i * x * y
private def tf (i : ℕ) (x y z : ℝ) :=
  (C i : ℝ) - D i * (x+y) - G i * z + I i * x * y + J i * (x+y) * z - K i * x * y * z

private theorem posw (hi : i < 8) : 0 < (width i : ℝ) := by
  have h : ∀ j ∈ range 8, 0 < width j := by decide +kernel
  exact Rat.cast_pos.mpr (h i (mem_range.mpr hi))

private theorem chord {s x w : ℝ} (hs : 2 ≤ s) (hw : 0 < w) (hx : 0 ≤ x) (hu : x ≤ w)
    (f : ℝ → ℝ) (hf : (w-x) * f 0 + x * f w = w * f x)
    (he : ∀ z : ℝ, z = 0 ∨ z = w → f z ≤ buchstabf cBuchstab (s + z * 11.49) - 1/10^10) :
    f x ≤ buchstabf cBuchstab (s + x * 11.49) - 1/10^10 := by
  have e₁ := he 0 (.inl rfl)
  simp only [zero_mul,add_zero] at e₁
  have e₂ := he w (.inr rfl)
  have h₁ : s ≤ s + x * 11.49 := by linarith only [hx]
  have h₂ : s + x * 11.49 ≤ s + w * 11.49 := by linarith only [hu]
  have hm := buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr (by linarith only [hs] : 0 < s))
    (Set.mem_Ioi.mpr (by linarith only [hs,h₁,h₂])) (h₁.trans h₂)
  have h₃ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos hs h₁).1
    (sub_nonneg.mpr hu)
  have h₄ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos (hs.trans h₁) h₂).2 hx
  have h₅ := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hu)) (sub_nonneg.mpr hm)
  apply le_of_mul_le_mul_left _ hw
  have mid : (w-x) * buchstabf cBuchstab s + x * buchstabf cBuchstab (s + w*11.49) ≤
      w * buchstabf cBuchstab (s + x*11.49) := by
    apply le_of_mul_le_mul_left _ (show 0 < s + x*11.49 by linarith only [hs,h₁])
    linarith only [h₃,h₄,h₅]
  linarith only [hf,mid,mul_le_mul_of_nonneg_left e₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left e₂ hx]

private theorem endpt {w : ℚ} {x : ℝ} (h : x = 0 ∨ x = (w : ℝ)) :
    ∃ z ∈ ({0,w} : Finset ℚ), x = (z : ℝ) := by
  rcases h with rfl | rfl
  · exact ⟨0,by simp,by simp⟩
  · exact ⟨w,by simp,rfl⟩

private theorem lower_line (hi : i ∈ ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (width 0 : ℝ)) (hy : 0 ≤ y ∧ y ≤ (width i : ℝ)) :
    pf i x y ≤ buchstabf cBuchstab ((L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have ht : ∀ i ∈ ids, 2 ≤ L i ∧ ∀ a ∈ ({0,width 0} : Finset ℚ),
      ∀ b ∈ ({0,width i} : Finset ℚ), certified (L i + (a+b)*11.49)
        (A i + B i * a + E1 i * b - F1 i * a * b) := by decide +kernel
  obtain ⟨hl,hh⟩ := ht i hi
  have hl' : 2 ≤ (L i : ℝ) := by exact_mod_cast hl
  rw [show (L i : ℝ) + (x+y)*11.49 = (L i : ℝ) + x*11.49 + y*11.49 by ring]
  refine chord (by linarith only [hl',hx.1]) (posw (idx hi).2) hy.1 hy.2
    (pf i x) (by unfold pf; ring) ?_
  intro b hb
  obtain ⟨b,hb1,rfl⟩ := endpt hb
  rw [add_right_comm]
  refine chord (by linarith only [hl',show (0:ℝ) ≤ b from
    (by rcases mem_insert.mp hb1 with h|h
        · rw [h]; simp
        · rw [mem_singleton.mp h]; exact (posw (idx hi).2).le)])
    (posw (by decide : 0 < 8)) hx.1 hx.2 (fun a ↦ pf i a b) (by unfold pf; ring) ?_
  intro a ha
  obtain ⟨a,ha1,rfl⟩ := endpt ha
  have h := vertex (hh a ha1 b hb1)
  push_cast at h
  rw [show (L i : ℝ) + (b:ℝ)*11.49 + (a:ℝ)*11.49 =
    (L i : ℝ) + ((a:ℝ)+b)*11.49 by ring]
  exact h

private theorem reciprocal {s x w : ℝ} (hs : 0 < s) (hw : 0 < w) (hx : 0 ≤ x) (hu : x ≤ w)
    (f : ℝ → ℝ) (hf : (w-x) * f 0 + x * f w = w * f x)
    (he : ∀ z : ℝ, z = 0 ∨ z = w → 3.562588 / (s + z * 11.49) + 1/10^10 ≤ f z) :
    3.562588 / (s + x * 11.49) + 1/10^10 ≤ f x := by
  have h₁ := he 0 (.inl rfl)
  simp only [zero_mul,add_zero] at h₁
  have h₂ := he w (.inr rfl)
  have h : w * (3.562588 / (s+x*11.49)) ≤
      (w-x) * (3.562588/s) + x * (3.562588/(s+w*11.49)) := by
    field_simp
    linarith only [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hu)) hw.le]
  apply le_of_mul_le_mul_left _ hw
  linarith only [hf,h,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₂ hx]

private theorem upper_line (hi : i ∈ ids) {x y z : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (width 0 : ℝ)) (hy : 0 ≤ y ∧ y ≤ (width 0 : ℝ))
    (hz : 0 ≤ z ∧ z ≤ (width i : ℝ)) :
    1 ≤ (U i : ℝ) + (x+y+z)*11.49 ∧
    buchstabF cBuchstab ((U i : ℝ) + (x+y+z)*11.49) + 1/10^10 ≤ tf i x y z ∧
    0 ≤ tf i x y z := by
  have ht : ∀ i ∈ ids, 1 ≤ U i ∧ U i + T i * 11.49 ≤ 3 ∧
      ∀ a ∈ ({0,width 0} : Finset ℚ), ∀ b ∈ ({0,width 0} : Finset ℚ),
      ∀ c ∈ ({0,width i} : Finset ℚ), 3.562588 / (U i + (a+b+c)*11.49) + 1/10^10 ≤
        C i - D i * (a+b) - G i * c + I i * a * b + J i * (a+b)*c - K i * a*b*c := by
    decide +kernel
  obtain ⟨hl,hu,hc⟩ := ht i hi
  have hl' : 1 ≤ (U i : ℝ) := by exact_mod_cast hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  unfold T at hu'
  push_cast at hu'
  have hs : 1 ≤ (U i : ℝ) + (x+y+z)*11.49 := by linarith only [hl',hx.1,hy.1,hz.1]
  have hp := zero_lt_one.trans_le hs
  have h : 3.562588 / ((U i : ℝ) + (x+y+z)*11.49) + 1/10^10 ≤ tf i x y z := by
    have hw := posw (by decide : 0 < 8)
    rw [show (U i : ℝ) + (x+y+z)*11.49 = (U i : ℝ) + x*11.49 + y*11.49 + z*11.49 by ring]
    refine reciprocal (by linarith only [hl',hx.1,hy.1]) (posw (idx hi).2) hz.1 hz.2
      (tf i x y) (by unfold tf; ring) ?_
    intro c hc'
    have hc0 : 0 ≤ c := by rcases hc' with rfl|rfl; exact le_rfl; exact (posw (idx hi).2).le
    rw [add_right_comm _ (y*11.49)]
    refine reciprocal (by linarith only [hl',hx.1,hc0]) hw hy.1 hy.2
      (fun b ↦ tf i x b c) (by unfold tf; ring) ?_
    intro b hb
    have hb0 : 0 ≤ b := by rcases hb with rfl|rfl; exact le_rfl; exact hw.le
    rw [show (U i : ℝ) + x*11.49 + c*11.49 + b*11.49 =
      (U i : ℝ) + c*11.49 + b*11.49 + x*11.49 by ring]
    refine reciprocal (by linarith only [hl',hb0,hc0]) hw hx.1 hx.2
      (fun a ↦ tf i a b c) (by unfold tf; ring) ?_
    intro a ha
    rw [show (U i : ℝ) + c*11.49 + b*11.49 + a*11.49 = (U i : ℝ) + (a+b+c)*11.49 by ring]
    obtain ⟨a,ha1,rfl⟩ := endpt ha
    obtain ⟨b,hb1,rfl⟩ := endpt hb
    obtain ⟨c,hc1,rfl⟩ := endpt hc'
    have hv := (Rat.cast_le (K := ℝ)).mpr (hc a ha1 b hb1 c hc1)
    push_cast at hv
    exact hv
  refine ⟨hs,?_,le_trans (by positivity) h⟩
  rw [buchstabF_on_zero_three _ hp (by linarith only [hu',hx.2,hy.2,hz.2])]
  exact le_trans (add_le_add (div_le_div_of_nonneg_right BD07.constant_upper hp.le) le_rfl) h

private theorem params (hi : i ∈ ids) :
    0 ≤ (B i : ℝ) ∧ 0 ≤ (D i : ℝ) ∧ 0 ≤ (C i : ℝ) - (D i : ℝ) * (T i : ℝ) ∧
    0 ≤ (avg 0 : ℝ) ∧ (avg 0 : ℝ) ≤ (width 0 : ℝ) ∧ 0 ≤ (avg i : ℝ) ∧
    0 ≤ (floorPay i : ℝ) ∧ 0 ≤ (slope i : ℝ) ∧ 0 ≤ (mean i : ℝ) ∧
    0 ≤ (intercept i : ℝ) + (slope i : ℝ) * (floorPay i + 2 * (avg i : ℝ)) := by
  have ht : ∀ i ∈ ids, 0 ≤ B i ∧ 0 ≤ D i ∧ 0 ≤ C i - D i * T i ∧
      0 ≤ avg 0 ∧ avg 0 ≤ width 0 ∧ 0 ≤ avg i ∧ 0 ≤ floorPay i ∧
      0 ≤ slope i ∧ 0 ≤ mean i ∧ 0 ≤ intercept i + slope i * (floorPay i + 2 * avg i) := by
    decide +kernel
  exact_mod_cast ht i hi

private theorem ps (hn : threshold ≤ N) (hq : q ∈ J12a.band N i) :
    (N:ℝ) ^ V04.size N q = q := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [rpow_def_of_pos (zero_lt_one.trans hN),V04.size,mul_div_cancel₀ _ (log_pos hN).ne',
    exp_log (by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos)]

private theorem level (hn : threshold ≤ N) {t : Finset ℕ} {s v : ℝ}
    (he : (N:ℝ)^v = modulus t) (hs : s = (0.499899-v)*11.49) (hl : 1 ≤ s) :
    (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) ∧
    log (Kernel53.level N ordinary (BE07.radius N t)) / log (Core53.z N ordinary) = s := by
  have hN : (1 : ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hv : ordinary ≤ 0.499899-v := by unfold ordinary; linarith only [hs,hl]
  rw [Kernel53.level,BE07.radius,← he,← rpow_sub h0,Core53.z,
    max_eq_right (rpow_le_rpow_of_exponent_le hN.le hv),← rpow_add h0,
    log_rpow h0,log_rpow h0]
  constructor
  · rw [add_sub_cancel]
  · rw [div_eq_iff (mul_pos (by norm_num [ordinary]) (log_pos hN)).ne',hs,ordinary]
    ring

private theorem pair_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ J12a.band N 0) :
    X N * Z13.a q * (pf i (gap N 0 p) (gap N i q) * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hne : p ≠ q := by
    have h := idx hi
    exact fun h' ↦ disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : 0 ≠ i))
      hp (h' ▸ hq)
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,ps hn hp,ps hn hq,modulus,prod_pair hne,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := range_gap (by decide) hp
  obtain ⟨hq₁,hq₂⟩ := range_gap (idx hi).2 hq
  have hf := lower_line hi ⟨hp₁,hp₂⟩ ⟨hq₁,hq₂⟩
  have ht : ∀ i ∈ ids, 1 ≤ L i := by decide +kernel
  have hl : 1 ≤ (L i : ℝ) := by exact_mod_cast ht i hi
  have hd := (level hn hm (s := (L i : ℝ) + (gap N 0 p + gap N i q) * 11.49)
    (by unfold L gap; push_cast; rw [show (edge (0+1) : ℝ) = 0.105 by
          norm_num [edge,Tables.edges,List.getD]]; ring)
    (by linarith only [hl,hp₁,hq₁])).2
  have hh := hf.trans (sub_le_sub le_rfl Article169.BP08.eps_le)
  rw [← hd] at hh
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (x0 he))
    (mul_nonneg (ap hp) (ap hq))
  refine le_trans (le_of_eq (by ring)) (hh'.trans_eq ?_)
  rw [← hv]
  simp only [X,Ideal53.price,Kernel53.factor,Bool.false_eq_true,ite_false]
  ring

private theorem triple_level (hn : threshold ≤ N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0)
    (hpr : p ≠ r) :
    (modulus {q,p,r}:ℝ) * Kernel53.level N ordinary (BE07.radius N {q,p,r}) ≤
      (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N {q,p,r}) ≤
      tf i (gap N 0 p) (gap N 0 r) (gap N i q) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have h := idx hi
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : i ≠ 0)) hq
  have hm : (N:ℝ)^(V04.size N q + (V04.size N p + V04.size N r)) = modulus {q,p,r} := by
    rw [rpow_add hN,rpow_add hN,ps hn hp,ps hn hq,ps hn hr,modulus,
      prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
        show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),
      prod_pair hpr,Nat.cast_mul,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := range_gap (by decide) hp
  obtain ⟨hr₁,hr₂⟩ := range_gap (by decide) hr
  obtain ⟨hq₁,hq₂⟩ := range_gap h.2 hq
  obtain ⟨hl,hf,_⟩ := upper_line hi ⟨hp₁,hp₂⟩ ⟨hr₁,hr₂⟩ ⟨hq₁,hq₂⟩
  obtain ⟨hs,hd⟩ := level hn hm (by
    unfold U gap; push_cast
    rw [show (edge (0+1) : ℝ) = 0.105 by norm_num [edge,Tables.edges,List.getD]]
    ring) hl
  refine ⟨hs,?_⟩
  simp only [Kernel53.factor,ite_true,hd]
  exact (add_le_add le_rfl Article169.BP08.eps_le).trans hf

private def pairsAt (N q : ℕ) := ∑ p ∈ J12a.band N 0, actual N (p,q)
private def lossAt (N q : ℕ) :=
  ∑ p ∈ J12a.band N 0, BG08.loss N (BE07.radius N) {p,q}
private def triplesAt (N q : ℕ) :=
  ∑ t ∈ (J12a.band N 0).powersetCard 2,
    V04.restricted N ordinary (fun _ ↦ 1) (modulus (insert q t))
private def errAt (N q : ℕ) :=
  ∑ t ∈ (J12a.band N 0).powersetCard 2, BG17.err N (insert q t)

private theorem pair_integral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) :
    X N * Z13.a q * (wt N 0 * pf i (avg 0) (gap N i q)) ≤
    pairsAt N q + lossAt N q := by
  have hm := (mass hn (by decide : 0 < 8)).2.2.2
  refine le_trans (b := X N * Z13.a q * ∑ p ∈ J12a.band N 0,
    pf i (gap N 0 p) (gap N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (x0 he) (ap hq))
    have tab : ∀ i ∈ ids, 0 ≤ F1 i ∧ F1 i * width i ≤ B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (B i : ℝ) - F1 i * gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (range_gap (idx hi).2 hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : pf i y (gap N i q) = pf i 0 (gap N i q) +
        ((B i : ℝ) - F1 i * gap N i q) * y := by unfold pf; ring
    simp_rw [show ∀ p, pf i (gap N 0 p) (gap N i q) = pf i 0 (gap N i q) +
        ((B i : ℝ) - F1 i * gap N i q) * gap N 0 p from fun p ↦ eq _]
    rw [eq (avg 0)]
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold wt at *
    linarith only [mul_le_mul_of_nonneg_left hm h]
  rw [mul_sum,pairsAt,lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (pair_bound hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

private theorem triple_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0)
    (hpr : p ≠ r) :
    BG17.main N {q,p,r} ≤ X N * Z13.a q *
      ((tf i (gap N 0 p) (gap N 0 r) (gap N i q)) * Z13.a p * Z13.a r) := by
  have h := idx hi
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : i ≠ 0)) hq
  have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
    have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hq).1).1,(Prime55.facts hn (mem_filter.mp hp).1).1,
        (Prime55.facts hn (mem_filter.mp hr).1).1]
    rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
        show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (triple_level hn hi hq hp hr hpr).2 (x0 he))
    (mul_nonneg (ap hq) (mul_nonneg (ap hp) (ap hr)))
  refine le_trans ?_ (ha.trans_eq (by ring))
  rw [← hv]
  unfold X BG17.main Ideal53.price
  exact le_of_eq (by ring)

private theorem t_axis (hn : threshold ≤ N) (hi : i ∈ ids) {x z : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (width 0 : ℝ)) (hz : 0 ≤ z ∧ z ≤ (width i : ℝ)) :
    (∑ r ∈ J12a.band N 0, tf i (gap N 0 r) x z * Z13.a r) ≤
    wt N 0 * tf i (avg 0) x z := by
  have tab : ∀ i ∈ ids, 0 ≤ I i ∧ 0 ≤ J i ∧ 0 ≤ K i ∧
      I i * width 0 + J i * width i ≤ D i := by decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄⟩ := tab i hi
  have hh := (Rat.cast_le (K := ℝ)).mpr h₄
  push_cast at hh
  let d := (D i : ℝ) - I i * x - J i * z + K i * x * z
  have hd : 0 ≤ d := by
    unfold d
    linarith only [hh,mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left hz.2 (Rat.cast_nonneg.mpr h₂),
      mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr h₃ : (0:ℝ) ≤ K i) hx.1) hz.1]
  have eq (y : ℝ) : tf i y x z = tf i 0 x z - d * y := by unfold tf d; ring
  simp_rw [show ∀ r, tf i (gap N 0 r) x z = tf i 0 x z - d * gap N 0 r from fun r ↦ eq _]
  rw [eq (avg 0)]
  have hm := mul_le_mul_of_nonneg_left (mass hn (by decide : 0 < 8)).2.2.2 hd
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  unfold wt at *
  linarith only [hm]
private theorem triple_integral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) :
    2 * triplesAt N q ≤ X N * Z13.a q * (wt N 0 * ((BL09.width 0 : ℝ) *
      tf i (avg 0) (avg 0) (gap N i q))) + 2 * errAt N q := by
  let f (p r : ℕ) := X N * Z13.a q *
      ((tf i (gap N 0 p) (gap N 0 r) (gap N i q)) * Z13.a p * Z13.a r)
  have hx := mul_nonneg (x0 he) (ap hq)
  have hw := sum_nonneg (s := J12a.band N 0) (fun _ hp ↦ ap hp)
  have hq' := range_gap (idx hi).2 hq
  have h0 : 0 ≤ (avg 0 : ℝ) ∧ (avg 0 : ℝ) ≤ (width 0 : ℝ) :=
    ⟨(params hi).2.2.2.1,(params hi).2.2.2.2.1⟩
  have hf (p : ℕ) (hp : p ∈ J12a.band N 0) (r : ℕ) (hr : r ∈ J12a.band N 0) :
      0 ≤ f p r := by
    exact mul_nonneg hx (mul_nonneg (mul_nonneg
      (upper_line hi (range_gap (by decide) hp) (range_gap (by decide) hr) hq').2.2
      (ap hp)) (ap hr))
  have hs : triplesAt N q ≤
      (∑ t ∈ (J12a.band N 0).powersetCard 2, BG17.main N (insert q t)) + errAt N q := by
    rw [triplesAt,errAt,← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus (insert q t)) (BE07.radius N (insert q t))).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_add]
  refine add_le_add (le_trans (Article169.BQ14.twice _ (fun t ↦ BG17.main N (insert q t)) f hf
    (fun _ hp _ hr hpr ↦ triple_bound hn he hi hq hp hr hpr)) ?_) le_rfl
  simp only [f,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hx
  calc
    _ ≤ ∑ p ∈ J12a.band N 0, wt N 0 *
        (tf i (gap N 0 p) (avg 0) (gap N i q) * Z13.a p) := by
      refine sum_le_sum fun p hp ↦ ?_
      have ht := mul_le_mul_of_nonneg_right (t_axis hn hi (range_gap (by decide) hp) hq') (ap hp)
      rw [sum_mul] at ht
      refine le_trans ?_ (ht.trans_eq (by unfold tf; ring))
      exact le_of_eq (sum_congr rfl fun r _ ↦ by unfold tf; ring)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((t_axis hn hi h0 hq').trans ?_) hw
      exact mul_le_mul_of_nonneg_right (mass hn (by decide : 0 < 8)).2.2.1
        (upper_line hi h0 h0 hq').2.2

/-- Subtract the actual collision cost before pricing the distinguished prime. -/
private theorem comparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ J12a.band N i) :
    X N * wt N 0 * Z13.a q * ((intercept i : ℝ) + (slope i : ℝ) * gap N i q) ≤
      (pairsAt N q - 2 * triplesAt N q) + (lossAt N q + 2 * errAt N q) := by
  unfold intercept slope
  push_cast
  have h₁ := pair_integral hn he hi hq
  have h₂ := triple_integral hn he hi hq
  unfold pf at h₁
  unfold tf at h₂
  linarith only [h₁,h₂]

private theorem valid (hn : threshold ≤ N) {t : Finset ℕ}
    (hs : ∀ a ∈ t, a ∈ G19.late N ∧ Tables.level N a < 16) :
    ∃ k, t ∈ Scheme53.eligible N k := by
  let k := Core53.labels (Tables.level N) t
  have hk : ∀ j ∈ k, j < 16 := by
    intro j hj
    simp only [k,Core53.labels,List.mem_insertionSort,List.mem_map,mem_toList] at hj
    obtain ⟨p,hp,rfl⟩ := hj
    exact (hs p hp).2
  have hh : k.headD 0 < 100 := by
    revert hk
    generalize k = l
    cases l with
    | nil => intro; decide
    | cons a l => exact fun h ↦ (h a (by simp)).trans (by decide)
  have he : Core53.tag N k = Tables.level N := by
    funext p
    exact ite_eq_right (not_le_of_gt hh)
  refine ⟨k,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩,?_⟩⟩
  · exact fun p hp ↦ mem_filter.mpr ⟨(Article169.BM06.facts hn (hs p hp).1).1,(hs p hp).2⟩
  · exact congrArg (fun f ↦ Core53.labels f t) he
  · exact fun p hp ↦ (Article169.BM06.facts hn (hs p hp).1).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun p hp ↦ (Article169.BM06.facts hn (hs p hp).1).2.2

private theorem errors (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids) :
    (∑ q ∈ J12a.band N i, (lossAt N q + 2 * errAt N q)) ≤ 9 * totalErr N := by
  have hi' := small hi
  have h₁ := idx hi
  have hp : (∑ q ∈ J12a.band N i, lossAt N q) ≤ 3 * totalErr N := by
    have hb : (∑ t ∈ bag N i, BG08.loss N (BE07.radius N) t) ≤ (1 + 2) * totalErr N :=
      BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht ↦ ⟨[0,i],BM06.eligible hn hi' ht⟩)
        (fun _ ht ↦ BM15.support hn hi' ht) false (by norm_num)
        (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    rw [bag,sum_image (fun _ hx _ hy h ↦
      Article169.BQ11.orientation (by omega : 1 ≤ i) hx hy h),
      Article169.BQ11.product_eq N (by omega : 1 ≤ i),sum_product,sum_comm] at hb
    norm_num only [show (1:ℝ) + 2 = 3 by norm_num] at hb
    exact hb
  have ht : (∑ q ∈ J12a.band N i, errAt N q) ≤ 3 * totalErr N := by
    let s := (Article169.BQ14.rows (J12a.band N i) (J12a.band N 0)).image Article169.BQ14.pack
    have hd : Disjoint (J12a.band N i) (J12a.band N 0) :=
      Article169.BQ13.bands_disjoint (by omega)
    have hs : ∀ t ∈ s, ∃ k, t ∈ Scheme53.eligible N k := by
      intro t ht
      obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hq,hu⟩ := mem_product.mp hx
      refine valid hn fun a ha ↦ ?_
      change a ∈ insert q u at ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨(mem_filter.mp hq).1,((mem_filter.mp hq).2.trans_lt hi')⟩
      · have h := mem_filter.mp ((mem_powersetCard.mp hu).1 ha)
        exact ⟨h.1,h.2.trans_lt (by decide)⟩
    have hu : ∀ t ∈ s, (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
        (N:ℝ)^(0.499899:ℝ) := by
      intro t ht
      obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hq,hu⟩ := mem_product.mp hx
      obtain ⟨hu',hc⟩ := mem_powersetCard.mp hu
      change u.card = 2 at hc
      obtain ⟨p,r,hpr,rfl⟩ := card_eq_two.mp hc
      exact (triple_level hn hi hq (hu' (mem_insert_self _ _))
        (hu' (mem_insert_of_mem (mem_singleton_self _))) hpr).1
    have hb : (∑ t ∈ s, BG17.err N t) ≤ (1+2) * totalErr N :=
      BM17.mixed_abs_sum (D := BE07.radius N) hn hs hu true (by norm_num)
        (fun _ _ ↦ BL17.beta_le_two hn he _ _)
    unfold s at hb
    rw [sum_image (Article169.BQ14.unique hd),Article169.BQ14.rows,sum_product,
      show (1:ℝ)+2 = 3 by norm_num] at hb
    exact hb
  rw [sum_add_distrib,← mul_sum]
  linarith only [hp,ht]

private theorem payment (hi : i ∈ ids) (hq : q ∈ J12a.band N i) :
    Base57.pay N q = (floorPay i : ℝ) + gap N i q ∧ Base57.pay N q ≤ 1 := by
  have hg := (range_gap (idx hi).2 hq).1
  have hv := (params hi).2.2.2.2.2.2.1
  have hq' := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hs : 0 ≤ V04.size N q := div_nonneg
    (log_nonneg (by exact_mod_cast hq'.one_le)) (by
      rcases Nat.eq_zero_or_pos N with h|h
      · simp [h]
      · exact log_nonneg (by exact_mod_cast h))
  unfold Base57.pay Base57.y
  unfold gap at hg ⊢
  unfold floorPay at hv ⊢
  push_cast at hv ⊢
  rw [max_eq_right (by linarith only [hv,hg] : (0:ℝ) ≤ 0.2945 - V04.size N q)]
  exact ⟨by ring,by linarith only [hs]⟩

/-- Tangent at the certified mean gap. The remainder is slope times a square. -/
private theorem tangent (hn : threshold ≤ N) (hi : i ∈ ids) :
    (lo i : ℝ) * (mean i : ℝ) ≤ ∑ q ∈ J12a.band N i,
      Base57.pay N q * ((intercept i : ℝ) + (slope i : ℝ) * gap N i q) * Z13.a q := by
  obtain ⟨_,hl,_,hm⟩ := mass hn (idx hi).2
  obtain ⟨_,_,_,_,_,_,_,hs,hv,ht⟩ := params hi
  let m := (intercept i : ℝ) + (slope i : ℝ) * (floorPay i + 2 * (avg i : ℝ))
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ m from ht)
  have hd : wt N i * (mean i : ℝ) ≤ ∑ q ∈ J12a.band N i,
      ((mean i : ℝ) + m * (gap N i q - avg i)) * Z13.a q := by
    simp only [add_mul,mul_assoc,sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum]
    unfold wt at *
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right hl hv).trans (hd.trans (sum_le_sum fun q hq ↦ ?_))
  apply mul_le_mul_of_nonneg_right _ (ap hq)
  rw [(payment hi hq).1]
  unfold m mean
  push_cast
  linarith only [mul_nonneg hs (sq_nonneg (gap N i q - (avg i : ℝ)))]

private def net (N i : ℕ) :=
  ∑ q ∈ J12a.band N i, Base57.pay N q * (pairsAt N q - 2 * triplesAt N q)

private theorem net_lower (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids) :
    (coeff i : ℝ) * H N - 9 * totalErr N ≤ net N i := by
  have hm := mass hn (by decide : 0 < 8)
  have ha := mass hn (idx hi).2
  have hv := (params hi).2.2.2.2.2.2.2.2.1
  have h₀ : 0 ≤ wt N 0 := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (BG08.base_lower hn he) hm.2.1 hm.1 (x0 he))
    (tangent hn hi) (mul_nonneg ha.1 hv) (mul_nonneg (x0 he) h₀)
  refine le_trans (b := _ - ∑ q ∈ J12a.band N i, (lossAt N q + 2 * errAt N q))
    (sub_le_sub (le_trans (le_of_eq ?_) hb) (errors hn he hi)) ?_
  · unfold coeff
    push_cast
    ring
  rw [sub_le_iff_le_add,net,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (comparison hn he hi hq) (BG01.pay_nonneg N q)
  have h₁ : 0 ≤ lossAt N q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ errAt N q := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold X at h
  linarith only [h,mul_le_of_le_one_left (add_nonneg h₁ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₂))
    (payment hi hq).2]

/-- For anchor multiplicity k, the signed multiplicity k - 2 choose(k,2)
is at most the indicator of exactly one anchor. -/
private theorem transpose (hi : i ∈ ids) (hq : q ∈ J12a.band N i) :
    pairsAt N q - 2 * triplesAt N q ≤
      ∑ p ∈ V20.survivors N with a N p = 1, if q ∣ N-p then (1 : ℝ) else 0 := by
  have hp (r : ℕ) (hr : r ∈ J12a.band N 0) : (r,q) ∈ pairs N i := by
    rw [Article169.BQ11.product_eq N (by have := idx hi; omega)]
    exact mem_product.mpr ⟨hr,hq⟩
  have pair : pairsAt N q = ∑ p ∈ V20.survivors N, if q ∣ N-p then (a N p : ℝ) else 0 := by
    rw [pairsAt,sum_congr rfl (fun r hr ↦ BM13.actual_of_pair (hp r hr)),sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hd : q ∣ N-p <;> simp [hd,a,start]
  have triple (p : ℕ) :
      ((J12a.band N 0).powersetCard 2).filter (fun t ↦ modulus (insert q t) ∣ N-p) =
        if q ∣ N-p then (start N p).powersetCard 2 else ∅ := by
    ext t
    rw [mem_filter]
    have hf (ht : t ∈ (J12a.band N 0).powersetCard 2) :
        modulus (insert q t) ∣ N-p ↔ q ∣ N-p ∧ ∀ r ∈ t, r ∣ N-p := by
      have hall : ∀ r ∈ insert q t, r.Prime := by
        intro r hr
        rcases mem_insert.mp hr with rfl|hr
        · exact (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        exact (F18.mem_late.mp (mem_filter.mp
          (mem_filter.mp ((mem_powersetCard.mp ht).1 hr)).1).1).1
      exact (Q10.forall_dvd_iff_prod_dvd _ _ hall).symm.trans (by simp)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd]
      conv_rhs => rw [mem_powersetCard]
      constructor
      · rintro ⟨ht,h⟩
        exact ⟨fun r hr ↦ mem_filter.mpr ⟨(mem_powersetCard.mp ht).1 hr,
          ((hf ht).mp h).2 r hr⟩,(mem_powersetCard.mp ht).2⟩
      · rintro ⟨hs,hc⟩
        have ht : t ∈ (J12a.band N 0).powersetCard 2 :=
          mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),hc⟩
        exact ⟨ht,(hf ht).mpr ⟨hd,fun _ hr ↦ (mem_filter.mp (hs hr)).2⟩⟩
    · rw [ite_eq_right hd,iff_false_intro (notMem_empty _),iff_false]
      exact fun h ↦ hd ((hf h.1).mp h.2).1
  have tr : triplesAt N q = ∑ p ∈ V20.survivors N,
      if q ∣ N-p then ((a N p).choose 2 : ℝ) else 0 := by
    simp only [triplesAt,← Prime55.count_eq,S14.count,← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_boole,triple]
    split <;> simp [a]
  rw [pair,tr,mul_sum,← sum_sub_distrib,sum_filter]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases hd : q ∣ N-p
  · by_cases ha : a N p = 1
    · simp [hd,ha]
    · simp only [ite_eq_left hd,ite_eq_right ha,sub_nonpos]
      exact Article169.BQ04.pair_cover ha
  · simp [hd]

private def hit (N p i : ℕ) := (J12a.band N i).filter fun q ↦ q ∣ N-p
private def value (N p i : ℕ) := ∑ q ∈ hit N p i, Base57.pay N q

private theorem isolate (hn : threshold ≤ N) (hi : i ∈ ids) :
    net N i ≤ (∑ p ∈ Base59.single N, value N p i) + 22 * (H N / 10^150) := by
  have h : net N i ≤ ∑ p ∈ V20.survivors N with a N p = 1, value N p i := by
    refine le_trans (sum_le_sum (s := J12a.band N i) fun q hq ↦
      mul_le_mul_of_nonneg_left (transpose hi hq) (BG01.pay_nonneg N q)) ?_
    simp only [mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    simp only [value,hit,sum_filter,le_refl]
  have hc : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have he : (∑ p ∈ V20.survivors N \ Base57.clean N,
      if a N p = 1 then value N p i else 0) ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (11:ℝ) := by
    refine sum_le_sum fun p hp ↦ ?_
    have hv := (mem_sdiff.mp hp).1
    split
    · refine le_trans (sum_le_sum fun q hq ↦ (payment hi (mem_filter.mp hq).1).2) ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      have hu : (hit N p i).card ≤ 11 := by
        rw [hit,BN01.band_card hv (small hi)]
        exact (List.count_le_length).trans (Article169.BN16.length_le hv)
      exact_mod_cast hu
    · norm_num
  rw [sum_sdiff_eq_sub hc,sum_const,nsmul_eq_mul] at he
  rw [sum_filter] at h
  rw [Base59.single,sum_filter]
  unfold a at h he
  linarith only [he,h,BN09.exceptional_card hn]

/-- Exact payment on the five new outside bands, with no contribution from the first three. -/
def extra (N : ℕ) := ∑ i ∈ ids, ∑ p ∈ Base59.single N, value N p i

theorem extra_explicit (hn : threshold ≤ N) (he : Even N) :
    0.03822915434129 * H N - 45 * totalErr N - 110 * (H N / 10^150) ≤ extra N := by
  have ht : (0.03822915434129 : ℚ) ≤ ∑ i ∈ ids, coeff i := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).mpr ht
  push_cast at hc
  have h := sum_le_sum (s := ids) fun i hi ↦ (net_lower hn he hi).trans (isolate hn hi)
  rw [sum_sub_distrib,← sum_mul,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    show ids.card = 5 by decide,Nat.cast_ofNat] at h
  unfold extra
  linarith only [h,mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le]

theorem extra_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.03822915434128 * H N < extra N := by
  linarith only [extra_explicit hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- Payment on all remaining prime divisors. It can be added to the short price
without overlapping either R64A04 or the five new bands. -/
def remainder (N : ℕ) := ∑ p ∈ Base59.single N,
  ∑ q ∈ Base59.rest N p \ (off N p ∪ ids.biUnion (hit N p)), Base57.pay N q

theorem remainder_nonneg (N : ℕ) : 0 ≤ remainder N :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _

theorem combined_tail (N : ℕ) :
    0.16 * hitsOne N + Side60.centre N + extra N + remainder N ≤ debit N := by
  unfold extra
  rw [sum_comm,hitsOne,Side60.centre,mul_sum,← sum_add_distrib,← sum_add_distrib,
    remainder,← sum_add_distrib,debit]
  refine sum_le_sum fun p hp ↦ ?_
  have hv := (mem_inter.mp (mem_filter.mp hp).1).1
  have hdis : (↑ids : Set ℕ).PairwiseDisjoint (hit N p) := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨q,hq⟩
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hq
    exact (mem_filter.mp (mem_filter.mp h₁).1).2.symm.trans (mem_filter.mp (mem_filter.mp h₂).1).2
  have sep : Disjoint (off N p) (ids.biUnion (hit N p)) := by
    refine disjoint_left.mpr fun q hq ht ↦ ?_
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ht
    have hu : Tables.level N q < 3 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hq).1).1).2
    exact (idx hi).1.not_gt (((mem_filter.mp (mem_filter.mp h).1).2).symm.trans_lt hu)
  have sub : ids.biUnion (hit N p) ⊆ Base59.rest N p := by
    refine biUnion_subset.mpr fun i hi q hq ↦ ?_
    obtain ⟨hb,hd⟩ := mem_filter.mp hq
    have hpr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
    have hm : 1 < N-p := (mem_filter.mp hv).2.1
    refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,(zero_lt_one.trans hm).ne'⟩,?_⟩
    intro h
    have he : i = 0 := (mem_filter.mp hb).2.symm.trans (mem_filter.mp (mem_filter.mp h).1).2
    have := idx hi
    omega
  rw [sum_sdiff_eq_sub (union_subset (BQ03.off_subset_rest hv) sub),
    sum_union sep,sum_biUnion hdis,← add_sub_assoc,add_comm _ (∑ q ∈ Base59.rest N p, _),
    add_sub_assoc]
  refine add_le_of_nonpos_right (sub_nonpos.mpr (add_le_add ?_ le_rfl))
  rw [BQ01.card hv,mul_comm,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  rw [← add_sub_assoc,show (0.16:ℝ) + 0.1345 = 0.2945 by norm_num]
  exact le_max_right _ _

/-- The full R64A04 distance credit survives the addition of bands 3 through 7. -/
theorem combined (N : ℕ) :
    0.16 * hitsOne N + Side60.centre N + extra N ≤ debit N :=
  (le_add_of_nonneg_right (remainder_nonneg N)).trans (combined_tail N)

theorem debit_tail (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.09918626827336 * H N + remainder N < Base60.debit N := by
  linarith only [combined_tail N,Direct60.off_weight hn he hb,R64A04.centre_explicit hn he,
    extra_explicit hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem debit_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.09918626827336 * H N < Base60.debit N := by
  linarith only [debit_tail hn he hb,remainder_nonneg N]

theorem signed_tail (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Shift59.shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) +
      remainder N < 1.07794152495539 * H N := by
  linarith only [debit_tail hn he hb,BQ10.lower hn he hb,BQ09.upper_sharp hn,
    Window59.upper hn he hb]

theorem signed_cap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Shift59.shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) <
      1.07794152495539 * H N := by
  linarith only [debit_lower hn he hb,BQ10.lower hn he hb,BQ09.upper_sharp hn,
    Window59.upper hn he hb]

open Filter in
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    0.09918626827336 * H N < Base60.debit N ∧
    Shift59.shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) <
      1.07794152495539 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨debit_lower hn he hb,signed_cap hn he hb⟩

/-- A sufficient condition for the count, keeping the unused debit on the left. -/
theorem count_of_payment (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hs : 0.344648006303328800768060 * H N ≤
      (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) + remainder N) :
    (3439258:ℝ)/10^12 * H N < (Article169.D b170 N:ℝ) := by
  refine R64A03.count hn he hb ?_ (by norm_num [Band59.index,b170])
  linarith only [hs,signed_tail hn he hb]

/-- Short complements alone also suffice at the displayed price. -/
theorem count_of_short (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hs : 0.344648006303328800768060 * H N ≤
      (0.4725 + 100/1149) * ((Band59.short N).card : ℝ)) :
    (3439258:ℝ)/10^12 * H N < (Article169.D b170 N:ℝ) := by
  refine R64A03.count hn he hb ?_ (by norm_num [Band59.index,b170])
  linarith only [hs,signed_cap hn he hb]

#print axioms extra_explicit
#print axioms combined
#print axioms debit_lower
#print axioms signed_cap
#print axioms signed_tail
#print axioms count_of_payment
#print axioms count_of_short
#print axioms main
end Article169.R66A14

