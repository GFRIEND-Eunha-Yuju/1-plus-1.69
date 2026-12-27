import Sieve76

/-! Adaptive pair levels. Keep every credit, including the unused part of the
old tariff. On each rectangle interpolate in both logarithmic coordinates.
Above 3 integrate a supporting line on a single Buchstab panel.
The early pairs, mixed pairs, middle pairs and early triples use one
discrepancy estimate. The fee on level 12 is paid separately.
The arguments for interpolation, incidence and ordered pairs follow
R64A09, B76N06, R66A20 and Route60.Q05. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000
open scoped Classical
namespace Article169.A77N06
open Filter Finset Real Sift Thin Tables Angle Pricing Charge55 GoldbachBelowTwo.Sieve BQ16
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.acts from Route60.Q16
variable {N i j p q : ℕ} {t : Finset ℕ}
open private Article169.BP15.location from Route59.P15
open private Article169.BM15.chord from Route57.M15

open private Article169.BE15.panel Article169.BE15.J from Route56.E15
open private Article169.B76N06.pr Article169.B76N06.cross_eq Article169.B76N06.fits
  Article169.B76N06.support Article169.B76N06.hd Article169.B76N06.mixed_eq
  Article169.B76N06.coeff Article169.B76N06.mulFee Article169.B76N06.prices
  Article169.B76N06.fee Article169.B76N06.unitsDue
  Article169.B76N06.point from B76N06
open private Article169.BQ12.counts from Route60.Q12
open B76N06
private def edge (i : ℕ) := Tables.edges.getD i 0
private def spanQ (i : ℕ) := edge (i+1) - edge i
private def start (i j : ℕ) := (0.499899 - edge i - edge j)*1149/100
private def stepQ (i : ℕ) := (1149/100:ℚ) * spanQ i

private def value (x : ℚ) := 3.5621452 / x *
  (1 + (if 3 < x then (x-3)^2/(x+1) else 0)) + 1/10^6
private def A (i j : ℕ) := value (start i j)
private def B (i j : ℕ) := (A (i+1) j - A i j)/spanQ i
private def C (i j : ℕ) := (A i (j+1) - A i j)/spanQ j
private def D (i j : ℕ) :=
  (A (i+1) (j+1) - A (i+1) j - A i (j+1) + A i j)/(spanQ i * spanQ j)

private def corner (a v : ℚ) : Prop :=
  1 ≤ a ∧ a ≤ 4 ∧ value a ≤ v
private instance (a v : ℚ) : Decidable (corner a v) := by
  unfold corner
  infer_instance

private theorem table : ∀ i ∈ range 3, ∀ j ∈ range 12,
    0 ≤ A i j ∧ 0 ≤ B i j ∧ 0 ≤ C i j ∧ 0 ≤ D i j ∧
    corner (start i j) (A i j) ∧
    corner (start i j - stepQ i) (A i j + B i j * spanQ i) ∧
    corner (start i j - stepQ j) (A i j + C i j * spanQ j) ∧
    corner (start i j - stepQ i - stepQ j)
      (A i j + B i j * spanQ i + (C i j + D i j * spanQ i) * spanQ j) := by
  decide +kernel

private theorem area_bound {x : ℝ} (hx : 3 ≤ x) (hx' : x ≤ 4) :
    Article169.BE15.J (x-1) ≤ (x-3)^2/(x+1) := by
  let m := (2+(x-1))/2
  have hm : 2 ≤ m := by unfold m; linarith
  have h' : m ≤ 3 := by unfold m; linarith
  have h := Article169.BE15.panel (a := 2) (b := x-1) (y := m-2)
    le_rfl (by linarith)
    ((Real.log_le_sub_one_of_pos (by linarith : 0 < m-1)).trans (by linarith))
    ((mul_le_mul_of_nonneg_right (by linarith : m-2 ≤ 1)
      (by linarith : 0 ≤ m-1)).trans (by change 1*(m-1) ≤ m; linarith))
  rw [show Article169.BE15.J 2 = 0 by simp [Article169.BE15.J]] at h
  refine h.trans_eq ?_
  unfold m
  rw [zero_add,← mul_div_assoc,div_eq_div_iff (by linarith) (by linarith)]
  ring

private theorem stable : ∀ i ∈ range 3, ∀ j ∈ range 12,
    2 ≤ start i j - stepQ i - stepQ j ∨ start i j ≤ 3 := by decide +kernel

private theorem corner_le {a v : ℚ} (h : corner a v) :
    buchstabF cBuchstab (a:ℝ) + 1/10^6 ≤ (v:ℝ) := by
  obtain ⟨ha,hb,hv⟩ := h
  have ha' : (0:ℝ) < a := by exact_mod_cast (zero_lt_one.trans_le ha)

  apply le_trans _ ((Rat.cast_le (K := ℝ)).mpr hv)
  unfold value
  split
  · rename_i h3
    have h3' : (3:ℝ) ≤ a := by exact_mod_cast h3.le
    have h4' : (a:ℝ) ≤ 4 := by exact_mod_cast hb
    rw [buchstabF_eq_on_3_5 _ h3' (by linarith)]
    push_cast
    exact add_le_add ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (area_bound h3' h4'))
      (div_nonneg cBuchstab_pos.le ha'.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right BP15.constant_upper ha'.le)
          (by positivity))) le_rfl
  · rename_i h3
    rw [buchstabF_on_zero_three _ ha' (by exact_mod_cast le_of_not_gt h3),add_zero,mul_one]
    push_cast
    exact add_le_add (div_le_div_of_nonneg_right BP15.constant_upper ha'.le) le_rfl

private theorem segment {r u l m b : ℝ} (hm : 0 ≤ m)
    (hu : 0 ≤ u) (hb : u ≤ b) (hr : 1 ≤ r - 11.49*b) (hr' : 2 ≤ r - 11.49*b ∨ r ≤ 3)
    (ha : buchstabF cBuchstab r + 1/10^6 ≤ l)
    (hz : buchstabF cBuchstab (r - 11.49*b) + 1/10^6 ≤ l + m*b) :
    buchstabF cBuchstab (r - 11.49*u) + 1/10^6 ≤ l + m*u := by
  have h := Article169.BM15.chord (u := (100/1149)*m) (v := l + (100/1149)*m*r - 1/10^6)
    (by positivity) (zero_lt_one.trans_le hr) hr' (s := r-11.49*u)
    (by linarith only [hb]) (by linarith only [hu]) (by linarith only [hz]) (by linarith only [ha])
  linarith only [h]

private def plane (i j : ℕ) (x y : ℝ) :=
  (A i j:ℝ) + (B i j:ℝ)*x + ((C i j:ℝ) + (D i j:ℝ)*x)*y

private theorem interpolate (hi : i ∈ range 3) (hj : j ∈ range 12) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ spanQ i) (hy : 0 ≤ y) (hy' : y ≤ spanQ j) :
    buchstabF cBuchstab ((start i j:ℝ) - 11.49*x - 11.49*y) + 1/10^6 ≤ plane i j x y := by
  obtain ⟨_,hb,hc,hd,h00,h10,h01,h11⟩ := table i hi j hj
  have b := (Rat.cast_le (K := ℝ)).mpr hb
  have c := (Rat.cast_le (K := ℝ)).mpr hc
  have d := (Rat.cast_le (K := ℝ)).mpr hd

  have top : 2 ≤ (start i j:ℝ) - 11.49*spanQ i - 11.49*spanQ j ∨ (start i j:ℝ) ≤ 3 := by
    rcases stable i hi j hj with h|h
    · have k := (Rat.cast_le (K := ℝ)).mpr h
      unfold stepQ at k
      push_cast at k
      left
      linarith only [k]
    · right
      exact_mod_cast h
  have subcase {a b : ℝ} (ha : (start i j:ℝ)-11.49*spanQ i-11.49*spanQ j ≤ a)
      (hb : b ≤ start i j) : 2 ≤ a ∨ b ≤ 3 := top.imp (·.trans ha) (hb.trans ·)
  have h₀ := corner_le h00
  have h₁ := corner_le h10
  have h₂ := corner_le h01
  have h₃ := corner_le h11
  have r₁ := (Rat.cast_le (K := ℝ)).mpr h10.1
  have r₃ := (Rat.cast_le (K := ℝ)).mpr h11.1
  unfold stepQ at h₁ h₂ h₃ r₁ r₃
  push_cast at b c d h₁ h₂ h₃ r₁ r₃
  rw [show (1149:ℝ)/100 = 11.49 by norm_num] at h₁ h₂ h₃ r₁ r₃
  refine segment (b := (spanQ j:ℝ)) (m := (C i j:ℝ) + (D i j:ℝ)*x)
    (l := (A i j:ℝ) + (B i j:ℝ)*x) (by positivity) hy hy'
    (by linarith only [r₃,hx']) (subcase (by linarith only [hx']) (by linarith only [hx])) (segment b hx hx' r₁ (subcase (by linarith only [hy,hy']) le_rfl) h₀ h₁) ?_
  have last := segment (m := (B i j:ℝ) + (D i j:ℝ)*(spanQ j:ℝ))
    (add_nonneg b (mul_nonneg d (hy.trans hy'))) hx hx' (by linarith only [r₃] :
      1 ≤ (start i j:ℝ) - 11.49*spanQ j - 11.49*spanQ i) (subcase (by linarith only) (by linarith only [hy,hy'])) h₂
    (by rw [sub_right_comm]; linarith only [h₃])
  rw [sub_right_comm]
  linarith only [last]

private theorem rate_nn (hi : i < 12) (hp : p ∈ J12a.band N i) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (Article169.B76N06.pr hi hp).one_le))

private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (hi : i < 12) (hp : p ∈ J12a.band N i) :
    0 ≤ gap N i p ∧ gap N i p ≤ spanQ i := by
  unfold gap spanQ
  rw [Rat.cast_sub, sub_le_sub_iff_right,sub_nonneg]
  exact Article169.BP15.location hn (hi.trans (by decide)) hp

private theorem lt12 (hi : i ∈ range 3) : i < 12 := (mem_range.mp hi).trans (by decide)

private theorem factor (hn : threshold ≤ N) (hi : i ∈ range 3) (hj : j ∈ range 12)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hne : p ≠ q) :
    Kernel53.factor true N ordinary (BE07.radius N {p,q}) ≤ plane i j (gap N i p) (gap N j q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (Article169.B76N06.pr (lt12 hi) hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (Article169.B76N06.pr (mem_range.mp hj) hq).pos
  obtain ⟨hx,hx'⟩ := gap_bounds hn (lt12 hi) hp
  obtain ⟨hy,hy'⟩ := gap_bounds hn (mem_range.mp hj) hq
  have h := interpolate hi hj hx hx' hy hy'
  have hr := (Rat.cast_le (K := ℝ)).mpr
    (table i hi j hj).2.2.2.2.2.2.2.1
  unfold stepQ at hr
  push_cast at hr
  let t := (start i j:ℝ) - 11.49 * gap N i p - 11.49 * gap N j q
  have ht : 0 < t := by unfold t; linarith only [hx',hy',hr]
  have hd : (N:ℝ)^(0.499899 - (log p/log N + log q/log N)) ≤ BE07.radius N {p,q} := by
    rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul, rpow_sub h0, rpow_add h0,
      rpow_def_of_pos h0 (log p/log N), rpow_def_of_pos h0 (log q/log N),
      mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne', exp_log hp',exp_log hq']
  refine (BL07.ordinary_le hn hd ht ?_ le_rfl).trans h
  unfold t start gap ordinary
  push_cast
  exact le_of_eq (by ring)

private def first (N i : ℕ) := ∑ p ∈ J12a.band N i, gap N i p * Z13.a p
private def zero (N i : ℕ) := ∑ p ∈ J12a.band N i, Z13.a p
private def limit (i : ℕ) : ℚ :=
  spanQ i + 1/10^12 - edge i * (BL09.width i - 2/10^9)

private theorem moments_bound (hn : threshold ≤ N) (hi : i < 12) :
    0 ≤ zero N i ∧ zero N i ≤ (BL09.width i : ℝ) ∧
    0 ≤ first N i ∧ first N i ≤ (limit i : ℝ) := by
  have hu : i < 16 := hi.trans (by decide)
  have h0 : ∀ p ∈ J12a.band N i, 0 ≤ Z13.a p := fun _ hp ↦ rate_nn hi hp
  refine ⟨sum_nonneg h0, BL09.band_numeric hn hu, sum_nonneg fun p hp ↦
    mul_nonneg (gap_bounds hn hi hp).1 (h0 p hp), ?_⟩
  have h : 0 ≤ (edge i:ℝ) := le_trans (by norm_num : (0:ℝ) ≤ 0.01) (BL09.endpoints hu).1
  have ht := sub_le_sub (BE15.moment hn hu)
    (mul_le_mul_of_nonneg_left (BD11.band_numeric hn hu) h)
  unfold first gap Z13.a limit spanQ
  push_cast
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [mul_one_div]
  exact ht

private def piece (N i j : ℕ) (x : ℕ × ℕ) :=
  plane i j (gap N i x.1) (gap N j x.2) * Z13.a x.1 * Z13.a x.2

private theorem coeffs (hi : i ∈ range 3) (hj : j ∈ range 12) :
    0 ≤ (A i j:ℝ) ∧ 0 ≤ (B i j:ℝ) ∧
      0 ≤ (C i j:ℝ) ∧ 0 ≤ (D i j:ℝ) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := table i hi j hj
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb,
    by exact_mod_cast hc, by exact_mod_cast hd⟩

private def priceQ (i j : ℕ) : ℚ :=
  ((A i j * BL09.width i + B i j * limit i) * BL09.width j +
    (C i j * BL09.width i + D i j * limit i) * limit j)

private theorem rectangle (hn : threshold ≤ N) (hi : i ∈ range 3) (hj : j ∈ range 12) :
    (∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i, piece N i j (p,q)) ≤ (priceQ i j:ℝ) := by
  have he :
      (∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i, piece N i j (p,q)) =
      (((A i j:ℝ)*zero N i + (B i j:ℝ)*first N i)*zero N j +
        ((C i j:ℝ)*zero N i + (D i j:ℝ)*first N i)*first N j) := by
    unfold zero first
    rw [mul_sum (s := J12a.band N j),mul_sum (s := J12a.band N j),← sum_add_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [mul_sum,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [piece,plane]
    ring
  rw [he]
  obtain ⟨ha,hb,hc,hd⟩ := coeffs hi hj
  obtain ⟨hi0,hiu,hi1,hiv⟩ := moments_bound hn (lt12 hi)
  obtain ⟨hj0,hju,hj1,hjv⟩ := moments_bound hn (mem_range.mp hj)
  unfold priceQ
  push_cast
  exact add_le_add
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu ha)
      (mul_le_mul_of_nonneg_left hiv hb)) hju hj0
        (add_nonneg (mul_nonneg ha (hi0.trans hiu)) (mul_nonneg hb (hi1.trans hiv))))
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu hc)
      (mul_le_mul_of_nonneg_left hiv hd)) hjv hj1
        (add_nonneg (mul_nonneg hc (hi0.trans hiu)) (mul_nonneg hd (hi1.trans hiv))))

private def boundQ (i j : ℕ) := 12.902339539813 * priceQ i j

private theorem price_nn : ∀ i ∈ range 3, ∀ j ∈ range 12, 0 ≤ priceQ i j := by decide +kernel

private theorem pair_point (hn : threshold ≤ N) (he : Even N)
    (hi : i ∈ range 3) (hj : j ∈ range 12)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hne : p ≠ q) :
    Ideal53.price true N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) ≤
      (T09.X N * Q11.density (small N ordinary)) * piece N i j (p,q) := by
  have h0 := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hv : (1:ℝ) / (modulus {p,q}).totient = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Article169.B76N06.pr (lt12 hi) hp
      · exact Article169.B76N06.pr (mem_range.mp hj) hq
    rw [← Z13.rho_eq pr, Y05.rho, prod_pair hne]
  have hm : Ideal53.price true N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) = (T09.X N * Q11.density (small N ordinary)) *
      (Kernel53.factor true N ordinary (BE07.radius N {p,q}) * (1 / ((modulus {p,q}).totient:ℝ))) := by
    unfold Ideal53.price
    ring
  rw [hm,hv]
  apply mul_le_mul_of_nonneg_left _ h0
  unfold piece
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (factor hn hi hj hp hq hne) (rate_nn (lt12 hi) hp)) (rate_nn (mem_range.mp hj) hq)

private theorem support_dynamic (hn : threshold ≤ N) (hi : i ∈ range 3)
    (hj : j ∈ Ico 3 12) (ht : t ∈ Article169.BQ16.keys N i j) :
    (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨_,hk⟩ := Article169.B76N06.fits hn (Article169.B76N06.support hn hi hj ht).1
  have hp : 0 < (modulus t : ℝ) := by exact_mod_cast T02.modulus_pos hk
  rw [mul_comm, ← le_div_iff₀ hp]
  refine max_le ?_ le_rfl
  rw [le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le).trans
    (Article169.B76N06.support hn hi hj ht).2

private theorem cross_charge (hn : threshold ≤ N) (he : Even N) (hi : i ∈ range 3)
    (hj : j ∈ Ico 3 12) :
    cross N i j ≤ (boundQ i j:ℝ) * H N + ∑ t ∈ Article169.BQ16.keys N i j, BG17.err N t := by
  obtain ⟨h1,h2,hne⟩ := Article169.B76N06.hd hi hj
  let S := Article169.BQ16.keys N i j
  have hj' := mem_range.mpr h2
  have h0 := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hmain : (∑ t ∈ S, Ideal53.price true N (modulus t) ordinary (BE07.radius N t) (T09.X N))
      ≤ (boundQ i j:ℝ) * H N := by
    unfold S
    rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N),sum_product,sum_comm]
    refine le_trans (b := ∑ q ∈ J12a.band N j, ∑ p ∈ J12a.band N i,
        (T09.X N * Q11.density (small N ordinary)) * piece N i j (p,q))
      (sum_le_sum fun q hq ↦ sum_le_sum fun p hp ↦ pair_point hn he hi hj' hp hq
        (Article169.BQ16.apart hne hp hq)) ?_
    simp only [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (rectangle hn hi hj') h0).trans ?_
    have hz : 0 ≤ (priceQ i j:ℝ) := by exact_mod_cast price_nn i hi j hj'
    have h := mul_le_mul_of_nonneg_right (R66A10.scale hn he) hz
    unfold boundQ
    push_cast
    linarith only [h]
  rw [Article169.B76N06.cross_eq h1 h2 hne]
  refine le_trans ?_ (add_le_add hmain le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (Test53.tests hn he
    (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

open private Article169.BG17.fits from Route57.G17
open private Article169.BQ05.subset Article169.BQ05.ordered Article169.BQ05.price_sum
  Article169.BQ05.base_nonneg from Route60.Q05

private def grid := range 3 ×ˢ Ico 3 12
private def fibers (N : ℕ) (z : ℕ × ℕ) := Article169.BQ16.keys N z.1 z.2
private def blocks (N : ℕ) := grid.biUnion (fibers N)
private def doubles (N : ℕ) := blocks N ∪ Duo55.duo N
private def triples (N : ℕ) := (Duo55.early N).powersetCard 3
def loss (N : ℕ) (S : Finset (Finset ℕ)) := ∑ t ∈ S, BG17.err N t

private theorem loss_mono {S T : Finset (Finset ℕ)} (hs : S ⊆ T) : loss N S ≤ loss N T :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ abs_nonneg _

private theorem unique_cell (N : ℕ) :
    Set.PairwiseDisjoint (↑grid) (fibers N) := by
  rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl hne
  obtain ⟨hi,hj⟩ := mem_product.mp (show (i,j) ∈ grid from hij)
  obtain ⟨hk,hl⟩ := mem_product.mp (show (k,l) ∈ grid from hkl)
  apply disjoint_left.mpr
  intro t ht hu
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp ht
  obtain ⟨⟨u,v⟩,huv,heq⟩ := mem_image.mp hu
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  change ({u,v} : Finset ℕ) = {p,q} at heq
  have hu' : u ∈ ({p,q} : Finset ℕ) := heq ▸ mem_insert_self _ _
  have hv' : v ∈ ({p,q} : Finset ℕ) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at hu' hv'
  have a : Tables.level N p = i := (mem_filter.mp hp).2
  have b : Tables.level N q = j := (mem_filter.mp hq).2
  have c : Tables.level N u = k := (mem_filter.mp hu).2
  have d : Tables.level N v = l := (mem_filter.mp hv).2
  simp only [mem_range,mem_Ico] at hi hj hk hl
  apply hne
  apply Prod.ext <;> dsimp <;> rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl <;> omega

open private Article169.BQ12.fits from Route60.Q12
open private Article169.R64A09.in_strip Article169.R64A09.support
  Article169.R64A09.budget from R64A09
open private Article169.R66A20.diag_eq Article169.R66A20.cross_eq Article169.R66A20.ordered
  Article169.R66A20.box Article169.R66A20.cell Article169.R66A20.cmp from R66A20

private theorem separate (N : ℕ) : Disjoint (doubles N) (BQ12.pairs N) := by
  refine disjoint_left.mpr fun t ht hu ↦ ?_
  have h (p : ℕ) (hp : p ∈ t) : 3 ≤ Tables.level N p :=
    (mem_filter.mp ((mem_powersetCard.mp hu).1 hp)).2.1
  rcases mem_union.mp ht with ha|ha
  · obtain ⟨⟨i,j⟩,hz,ht'⟩ := mem_biUnion.mp ha
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp ht'
    have hp : Tables.level N p = i := (mem_filter.mp (mem_product.mp hpq).1).2
    have hi : i < 3 := mem_range.mp (mem_product.mp hz).1
    exact hi.not_ge (hp ▸ h p (mem_insert_self _ _))
  · obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < t.card by omega)
    exact (not_lt.mpr (h p hp)) (mem_filter.mp (hs hp)).2

private theorem pool (hn : threshold ≤ N) (he : Even N) :
    loss N (doubles N) + loss N (BQ12.pairs N) + loss N (triples N) ≤ 3 * totalErr N := by
  have ok : ∀ t ∈ doubles N, t.card = 2 ∧ (∃ k, t ∈ Scheme53.eligible N k) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨⟨i,j⟩,hz,ht'⟩ := mem_biUnion.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      have hs := (Article169.B76N06.support hn hi hj ht').1
      exact ⟨(mem_powersetCard.mp hs).2,Article169.B76N06.fits hn hs,support_dynamic hn hi hj ht'⟩
    · exact ⟨(mem_powersetCard.mp h).2,BD08.fits_some hn h,BE07.support hn h⟩
  have ok2 : ∀ t ∈ doubles N ∪ BQ12.pairs N, t.card = 2 ∧ (∃ k, t ∈ Scheme53.eligible N k) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact ok t h
    · exact ⟨(mem_powersetCard.mp h).2,Article169.BQ12.fits hn h,Article169.R64A09.support hn h⟩
  have hd : Disjoint (doubles N ∪ BQ12.pairs N) (triples N) := by
    refine disjoint_left.mpr fun t ht hu ↦ ?_
    exact (by decide : (2:ℕ) ≠ 3) ((ok2 t ht).1.symm.trans (mem_powersetCard.mp hu).2)
  unfold loss
  rw [← sum_union (separate N),← sum_union hd,show (3:ℝ) = 1+2 by norm_num]
  refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num)
    (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  · intro t ht
    rcases mem_union.mp ht with h|h
    · exact (ok2 t h).2.1
    obtain ⟨k,_,hk⟩ := Article169.BG17.fits hn h
    exact ⟨k,hk⟩
  · intro t ht
    exact (mem_union.mp ht).elim (fun h ↦ (ok2 t h).2.2) (fun h ↦ BG17.support hn h)

private theorem mixed (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (R66A20.word N p):ℝ) / 10^7) ≤
      6.051200052032 * H N + 2.6436559 * loss N (doubles N) := by
  have h : (∑ i ∈ range 3, ∑ j ∈ Ico 3 12, Article169.B76N06.coeff j * boundQ i j) ≤
      6.051200052032 := by decide +kernel
  have cap : ∀ j ∈ Ico 3 12, Article169.B76N06.coeff j ≤ 2.6436559 := by decide +kernel
  have h1 := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h1
  have h2 : loss N (blocks N) ≤ loss N (doubles N) := loss_mono subset_union_left
  rw [Article169.B76N06.mixed_eq]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h1 (P13.hpos (above hn)).le)
    (mul_le_mul_of_nonneg_left h2 (by norm_num)))
  unfold loss blocks
  rw [sum_biUnion (unique_cell N),grid,sum_product]
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
  have hc := (Rat.cast_le (K := ℝ)).mpr (cap j hj)
  push_cast at hc
  have hh := mul_le_mul_of_nonneg_left (cross_charge hn he hi hj)
    (show 0 ≤ (Article169.B76N06.coeff j:ℝ) by unfold Article169.B76N06.coeff; positivity)
  have hx := mul_le_mul_of_nonneg_right hc (show 0 ≤ ∑ t ∈ Article169.BQ16.keys N i j,
    BG17.err N t from sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [mul_add,← mul_assoc] at hh
  exact hh.trans (add_le_add le_rfl (by rw [← mul_sum]; exact hx))

open private Article169.BQ12.single Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
open R66A20

open private Article169.R66A20.label from R66A20

/- The 9 x 9 grid covers all early pairs. Remove the tariff on each
window, then charge a single discrepancy sum across all levels. -/
namespace Early
open Duo55
open private Article169.BF15.main from Route56.F15
open private Article169.BN05.fee Article169.BN05.budget Article169.BN05.piece
  Article169.BN05.coeffs Article169.BN05.grid Article169.BN05.entry Article169.BN05.weight
  Article169.BN05.tile  Article169.BN05.tile_band Article169.BN05.tile_early Article169.BN05.rectangle
  Article169.BN05.entry_nonneg Article169.BN05.pair_point from Route58.N05

private def cell (i j : ℕ) : ℚ :=
  Article169.BN05.budget i j / Article169.BN05.fee i j

private def gridPrice : ℚ := (∑ i ∈ range 9, ∑ j ∈ range 9, cell i j) / 2

private def rate (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  (Base58.tariff [Tables.level N x.1, Tables.level N x.2] : ℝ) / 10^7

private theorem rate_pos (hp : p ∈ early N) (hq : q ∈ early N) : 0 < rate N (p,q) := by
  have h : ∀ a b : Fin 3, 0 < Base58.tariff [a.val,b.val] := by decide +kernel
  have ht : 0 < Base58.tariff [Tables.level N p,Tables.level N q] :=
    h ⟨_,(mem_filter.mp hp).2⟩ ⟨_,(mem_filter.mp hq).2⟩
  exact div_pos (Int.cast_pos.mpr ht) (by norm_num)

private theorem tile_rate (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9)
    {x : ℕ × ℕ} (hx : x ∈ Article169.BN05.tile N i ×ˢ Article169.BN05.tile N j) :
    rate N x = (Article169.BN05.fee i j : ℝ) := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  rw [rate, (mem_filter.mp (Article169.BN05.tile_band hn hi hp)).2,
    (mem_filter.mp (Article169.BN05.tile_band hn hj hq)).2]
  simp only [Article169.BN05.fee, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]

private theorem rectangle (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9) :
    (∑ x ∈ early N ×ˢ early N, Article169.BN05.entry N x (i,j) / rate N x) ≤
      (cell i j : ℝ) := by
  let T := Article169.BN05.tile N i ×ˢ Article169.BN05.tile N j
  change (∑ x ∈ early N ×ˢ early N,
    (if x ∈ T then Article169.BN05.piece N i j x else 0) / rate N x) ≤ _
  simp only [ite_div, zero_div, ← sum_filter]

  have he : (early N ×ˢ early N).filter (· ∈ T) = T := by
    ext x
    rw [mem_filter, and_iff_right_of_imp (fun hx ↦ mem_product.mpr
      ⟨Article169.BN05.tile_early hn hi (mem_product.mp hx).1,
        Article169.BN05.tile_early hn hj (mem_product.mp hx).2⟩)]
  have hf := (Article169.BN05.coeffs hi hj).1
  rw [he, cell, Rat.cast_div]
  refine le_trans (le_of_eq (sum_congr rfl (fun x hx ↦
    congrArg (Article169.BN05.piece N i j x / ·) (tile_rate hn hi hj hx)))) ?_
  rw [← Finset.sum_div, sum_product, sum_comm]
  exact div_le_div_of_nonneg_right (Article169.BN05.rectangle hn hi hj) hf

private def price (N : ℕ) (x : ℕ × ℕ) := Article169.BN05.weight N x / rate N x

private theorem price_sum (hn : threshold ≤ N) :
    (∑ x ∈ early N ×ˢ early N, price N x) ≤ 2 * (gridPrice : ℝ) := by
  unfold price Article169.BN05.weight Article169.BN05.grid gridPrice
  rw [Rat.cast_div, Rat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [Finset.sum_div, Rat.cast_sum]
  rw [sum_comm, sum_product]
  exact sum_le_sum fun _ hi ↦ sum_le_sum fun _ hj ↦ rectangle hn (mem_range.mp hi) (mem_range.mp hj)

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ early N) (hq : q ∈ early N) (hne : p ≠ q) :
    Article169.BF15.main N {p,q} ≤ BE11.base N * price N (p,q) := by
  have h := Article169.BN05.pair_point hn he hp hq hne
  rw [BN04.pair hne] at h
  rw [price, ← mul_div_assoc, le_div_iff₀ (rate_pos hp hq), mul_comm]
  exact h

private theorem base_nonneg (N : ℕ) (he : Even N) : 0 ≤ BE11.base N :=
  mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le

/-- The two orientations are distinct even when both primes have the same label. -/
private theorem ordered (hn : threshold ≤ N) (he : Even N) :
    2 * (∑ t ∈ (early N).powersetCard 2, Article169.BF15.main N t) ≤
      BE11.base N * ∑ x ∈ early N ×ˢ early N, price N x := by
  let S := early N ×ˢ early N
  let f := fun x : ℕ × ℕ ↦ BE11.base N * price N x
  let g := fun x : ℕ × ℕ ↦ ({x.1,x.2} : Finset ℕ)
  have h0 : ∀ x ∈ S, 0 ≤ f x := by
    intro x hx
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact mul_nonneg (base_nonneg N he)
      (div_nonneg (sum_nonneg (Article169.BN05.entry_nonneg hn x)) (rate_pos hp hq).le)
  rw [mul_sum, mul_sum]
  refine le_trans (b := ∑ t ∈ (early N).powersetCard 2, ∑ x ∈ S with g x = t, f x)
    (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun x ↦ g x = {p,q}) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hx]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) sub
      (fun x h _ ↦ h0 x (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]), two_mul]
    refine add_le_add (point hn he hp hq hpq) ?_
    rw [pair_comm p q]
    exact point hn he hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x h _ ↦ h0 x h

private theorem cap (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ duo N, Article169.BF15.main N t) ≤ 1.376523965693 * H N := by
  have hc : gridPrice ≤ 0.106687935272913 := by decide +kernel
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  push_cast at hc'
  have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  have h := (ordered hn he).trans (mul_le_mul_of_nonneg_left (price_sum hn) (base_nonneg N he))
  change 2 * (∑ t ∈ duo N, Article169.BF15.main N t) ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_left hc' (base_nonneg N he),hs,P13.hpos (above hn)]

theorem pairs (hn : threshold ≤ N) (he : Even N) :
    Duo55.moments N ≤ 1.376523965693 * H N + 3 * totalErr N := by
  have herr := BM17.mixed_abs_sum (s := duo N) (D := BE07.radius N) hn
    (fun _ ht ↦ BD08.fits_some hn ht) (fun _ ht ↦ BE07.support hn ht)
    true (by norm_num : (0:ℝ) ≤ 2) (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  rw [BD03.moments_eq hn,Duo55.pairSum,show (3:ℝ) = 1+2 by norm_num]
  refine le_trans ?_ (add_le_add (cap hn he) herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (Test53.tests hn he
    (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

end Early
#print axioms Early.pairs

private theorem sum_cost (hn : threshold ≤ N) (he : Even N) (S : Finset (Finset ℕ)) :
    (∑ t ∈ S, V04.restricted N ordinary (fun _ ↦ 1) (modulus t)) ≤
      (∑ t ∈ S, BG17.main N t) + loss N S := by
  unfold loss
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (Test53.tests hn he
    (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

private theorem early_cost (hn : threshold ≤ N) (he : Even N) :
    Duo55.moments N ≤ 1.376523965693 * H N + loss N (doubles N) := by
  rw [BD03.moments_eq hn]
  exact (sum_cost hn he (Duo55.duo N)).trans
    (add_le_add (Early.cap hn he) (loss_mono subset_union_right))

private theorem side_cost (hn : threshold ≤ N) (he : Even N) :
    Base60.sidePairs N ≤ 0.470829461466 * H N + loss N (doubles N) := by
  rw [BQ01.pairs]
  refine (sum_cost hn he ((Base60.other N).powersetCard 2)).trans
    (add_le_add ?_ (loss_mono ((Article169.BQ05.subset N).trans subset_union_right)))
  have h := (Article169.BQ05.ordered hn he).trans (mul_le_mul_of_nonneg_left
    (Article169.BQ05.price_sum hn) (Article169.BQ05.base_nonneg N he))
  have hc := (Rat.cast_le (K := ℝ)).mpr BQ05.grid_bounds.2
  push_cast at hc
  have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  change 2 * (∑ t ∈ (Base60.other N).powersetCard 2, BG17.main N t) ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_left hc (Article169.BQ05.base_nonneg N he),
    hs,P13.hpos (above hn)]

private theorem triple_cost (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ)) ≤
      0.3246756359371 * H N + loss N (triples N) := by
  rw [BG17.moments_eq hn]
  refine (sum_cost hn he (triples N)).trans (add_le_add ?_ le_rfl)
  unfold triples
  linarith only [R71A11.main_all_refined hn he, R66A10.scale hn he,P13.hpos (above hn)]

/-- All early triples and the 27 cross cells, plus both early pair
moments. A double can cost at most 4.1294826, a triple costs 5.0519545. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    5.0519545 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ)) +
      1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N +
      (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (word N p):ℝ) / 10^7) +
      5.0519545 * loss N (BQ12.pairs N) ≤
        9.42912824056060231215 * H N + 15.1558635 * totalErr N := by
  have hp : 0 ≤ loss N (doubles N) := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [mixed hn he,early_cost hn he,side_cost hn he,triple_cost hn he,
    pool hn he,hp,P13.hpos (above hn)]

private def sectionLoss (N i j : ℕ) :=
  loss N ((BQ12.pairs N).filter fun t ↦ t.image (Tables.level N) = {i,j})

private theorem diag_charge (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 3 7)
    {B : ℚ} (hb : 0 ≤ Article169.R64A09.budget i i ∧
      12.902339539813 * Article169.R64A09.budget i i ≤ 2 * B) :
    BQ16.diag N i ≤ (B:ℝ) * H N + sectionLoss N i i := by
  rw [Article169.R66A20.diag_eq N hi]
  refine (sum_cost hn he _).trans (add_le_add ?_ (loss_mono ?_))
  · have hh := (Article169.R66A20.ordered hn he hi).trans (mul_le_mul_of_nonneg_right
      (R66A10.scale hn he) (Rat.cast_nonneg.mpr hb.1))
    change 2 * (∑ t ∈ (J12a.band N i).powersetCard 2, BG17.main N t) ≤ _ at hh
    have hu := (Rat.cast_le (K := ℝ)).mpr hb.2
    push_cast at hu
    linarith only [hh,mul_le_mul_of_nonneg_right hu (P13.hpos (above hn)).le]
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨fun _ hp ↦ Article169.R64A09.in_strip hi (hs hp),hc⟩,?_⟩
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    rw [image_insert,image_singleton,(mem_filter.mp (hs (mem_insert_self _ _))).2,
      (mem_filter.mp (hs (mem_insert_of_mem (mem_singleton_self _)))).2]

private theorem mid_charge (hn : threshold ≤ N) (he : Even N)
    (hi : i ∈ Ico 3 7) (hj : j ∈ Ico 3 7) (hne : i ≠ j)
    {B : ℚ} (hb : 0 ≤ Article169.R64A09.budget i j ∧
      12.902339539813 * Article169.R64A09.budget i j ≤ B) :
    cross N i j ≤ (B:ℝ) * H N + sectionLoss N i j := by
  rw [Article169.R66A20.cross_eq hi hj hne]
  refine (sum_cost hn he _).trans (add_le_add ?_ (loss_mono ?_))
  · rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
    have hh := (Article169.R66A20.box hn he hi hj).trans (mul_le_mul_of_nonneg_right
      (R66A10.scale hn he) (Rat.cast_nonneg.mpr hb.1))
    have hu := (Rat.cast_le (K := ℝ)).mpr hb.2
    push_cast at hu
    refine le_trans ?_ (show (∑ x ∈ J12a.band N i ×ˢ J12a.band N j,
        Article169.R66A20.cell N x) ≤ (B:ℝ)*H N by
      linarith only [hh,mul_le_mul_of_nonneg_right hu (P13.hpos (above hn)).le])
    refine sum_le_sum fun x hx ↦ ?_
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    exact Article169.R66A20.cmp hn he hi hj hp hq (Article169.BQ16.apart hne hp hq)
  · intro t ht
    obtain ⟨⟨p,q⟩,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,card_eq_two.mpr
      ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩,?_⟩
    · intro r hr
      change r ∈ ({p,q} : Finset ℕ) at hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Article169.R64A09.in_strip hi hp
      · exact Article169.R64A09.in_strip hj hq
    · change ({p,q} : Finset ℕ).image (Tables.level N) = _
      rw [image_insert,image_singleton,(mem_filter.mp hp).2,(mem_filter.mp hq).2]

private theorem middle_sum (N : ℕ) :
    sectionLoss N 3 3 +
      sectionLoss N 3 4 +
      sectionLoss N 3 5 +
      sectionLoss N 3 6 +
      sectionLoss N 4 4 +
      sectionLoss N 4 5 +
      sectionLoss N 4 6 +
      sectionLoss N 5 5 +
      sectionLoss N 5 6 +
      sectionLoss N 6 6 ≤ loss N (BQ12.pairs N) := by
  let L : Finset (Finset ℕ) := {{3,3},{3,4},{3,5},{3,6},{4,4},{4,5},{4,6},{5,5},{5,6},{6,6}}
  have h : (∑ x ∈ L, ∑ t ∈ BQ12.pairs N with t.image (Tables.level N) = x, BG17.err N t)
      ≤ loss N (BQ12.pairs N) := by
    rw [sum_fiberwise_eq_sum_filter]
    exact loss_mono (filter_subset _ _)
  unfold L at h
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
      sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
      sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton] at h
  simp only [← add_assoc] at h
  exact h

/-- Only level 12 carries a singleton fee. Its error multiplier is the
actual fee times three, charged once. -/
private theorem singleton_cost (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, Article169.BQ12.single (Article169.B76N06.fee ∘ BG12.bin)
      (Article169.BQ12.labels N p)) ≤
      12.902339539813 * H N * 0.012988371 + 0.6792447 * totalErr N := by
  let w := Article169.B76N06.fee ∘ BG12.bin
  have eq : (∑ p ∈ V20.survivors N, Article169.BQ12.single w (Article169.BQ12.labels N p)) =
      ∑ i ∈ range 16, (w i:ℝ) / 10^7 * J12a.bandCount N i := by
    rw [BD13.by_level hn]
    simp only [S14.count,← sum_boole,mul_sum]
    rw [sum_comm (s := latePrimes N)]
    refine sum_congr rfl fun p hp ↦ ?_
    have hr := (mem_filter.mp hp).2
    have h := ((F09.low_perm hn hr).map w).sum_eq
    have ht : ((N-p).primeFactors.filter fun q ↦ q ∈ latePrimes N) =
        (latePrimes N).filter fun q ↦ q ∣ N-p := by
      ext q
      simp only [mem_filter]
      exact ⟨fun h ↦ ⟨h.2,Nat.dvd_of_mem_primeFactors h.1⟩,fun h ↦
        ⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp h.1).1,h.2,(zero_lt_one.trans hr.1).ne'⟩,h.1⟩⟩
    rw [Article169.BQ12.single,Article169.BQ12.labels,h,ht,List.map_map,sum_map_toList,Nat.cast_sum,sum_div,sum_filter]
    simp only [Function.comp_apply,mul_ite,mul_one,mul_zero]
  rw [eq,sum_eq_single_of_mem 12 (by decide : 12 ∈ range 16)]
  · have hw : w 12 = 2264149 := by unfold w; decide +kernel
    have hb : (2264149:ℚ) / 10^7 * BE15.budget 12 ≤ 0.012988371 := by decide +kernel
    have hr := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at hr
    have h0 := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
    rw [hw]
    push_cast
    linarith only [Integrated56.price hn he (by decide : 12 < 16),
      mul_le_mul_of_nonneg_left hr h0, R66A10.scale hn he]
  · intro i hi hne
    have hz : ∀ j ∈ range 16, j ≠ 12 → w j = 0 := by unfold w; decide +kernel
    rw [hz i hi hne,Nat.cast_zero,zero_div,zero_mul]

theorem budget (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, due N p) ≤
      11.547849499005938446173 * H N + 15.8351082 * totalErr N := by
  have eq : (∑ p ∈ V20.survivors N, due N p) = tariff Article169.B76N06.prices (10^7) N +
      (∑ p ∈ V20.survivors N, Article169.BQ12.single (Article169.B76N06.fee ∘ BG12.bin) (Article169.BQ12.labels N p)) +
        1.146204 * Duo55.moments N + 0.3396227 * Base60.sidePairs N +
        (∑ p ∈ V20.survivors N, (Article169.B76N06.mulFee (word N p):ℝ) / 10^7) := by
    rw [← sum_price,Duo55.moments,Base60.sidePairs,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    have hh : Duo55.hits (word N p) = Base60.h N p := (Article169.BQ12.counts _).1
    have ha : (word N p).count 0 = Base60.a N p :=
      Article169.R66A20.label hp (by decide : 0 < 8)
    rw [due,Article169.B76N06.unitsDue,hh,ha]
    simp only [Base60.b,Base60.h,word,Article169.BQ12.single,Article169.BQ12.labels,
      List.map_map,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [eq]
  have h33 := diag_charge hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441432791) (by decide +kernel)
  have h34 := mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516254061) (by decide +kernel)
  have h35 := mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112169099745) (by decide +kernel)
  have h36 := mid_charge hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244715089469) (by decide +kernel)
  have h44 := diag_charge hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364166838088) (by decide +kernel)
  have h45 := mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193395074008) (by decide +kernel)
  have h46 := mid_charge hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340894113131) (by decide +kernel)
  have h55 := diag_charge hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981721468833) (by decide +kernel)
  have h56 := mid_charge hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220103335908) (by decide +kernel)
  have h66 := diag_charge hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267595576599) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  have hn0 (i j : ℕ) : 0 ≤ sectionLoss N i j := by
    unfold sectionLoss loss
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  norm_num [tariff,Article169.B76N06.prices]
  linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,joint hn he,middle_sum N,
    hn0 3 3,hn0 3 4,hn0 3 5,hn0 3 6,hn0 4 4,hn0 4 5,hn0 4 6,hn0 5 5,hn0 5 6,hn0 6 6,
     singleton_cost hn he, P13.hpos (above hn)]

theorem ranks (hn : threshold ≤ N) (he : Even N) :
    (∑ i ∈ Ico 5 8, reduced N (charge N) i) + refund N + B76N06.unused N ≤
      11.547849499005938446173 * H N + 15.8351082 * totalErr N := by
  have hs : rows N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.BQ12.incl hn)
  refine le_trans ?_ (budget hn he)
  rw [← sum_sdiff hs,add_comm (∑ p ∈ V20.survivors N \ rows N, due N p)]
  refine add_le_add ?_ le_rfl
  unfold reduced
  rw [sum_fiberwise_eq_sum_filter (live N) (Ico 5 8) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
  change (∑ p ∈ rows N, U20.residual N (N-p)) + refund N ≤ _
  rw [refund,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  rw [← add_assoc,V17.residual_add_min]
  exact Article169.B76N06.point hp

theorem high (hn : threshold ≤ N) (he : Even N) :
    Top.total N - low N + B76N06.credits N ≤
      12.894847965775938446173 * H N + 20.589825 * totalErr N := by
  have hv : ∑ i ∈ Ico 3 8, reduced N (charge N) i =
      ∑ i ∈ Ico 3 11, reduced N (charge N) i := by
    refine sum_subset (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (by decide)⟩) (fun i hi ho => ?_)
    simp only [mem_Ico] at hi ho
    exact Five.vanish N (by omega) (by omega)
  rw [Top.total,← hv,← sum_Ico_consecutive _ (by decide : 3 ≤ (5:ℕ)) (by decide : 5 ≤ (8:ℕ))]
  unfold low Next75A10.low B76N06.credits
  linarith only [ranks hn he,R70A11.all_fees hn he]

theorem bill (hn : threshold ≤ N) (he : Even N) :
    Sharp54.bill N + B76N06.credits N ≤ low N + 18 * (OffDiagonal.count N : ℝ) -
      J07a.credit N - V17.saving N + 12.894847965775938446173 * H N + 20.589825 * totalErr N := by
  unfold Sharp54.bill
  linarith only [high hn he]

open Base57 Anchor57
theorem low_count (hn : threshold ≤ N) (he : Even N) :
    52.164148087705374426827 * H N - 61.093877400000585040524 * totalErr N -
      Sieve76.low N < 18 * (Article169.D b170 N:ℝ) := by
  have h := Sieve76.count hn he
  have hh := bill hn he
  unfold B76N06.low at hh
  unfold Pool76.bill at h
  unfold Sieve76.low
  linarith only [h,hh]

theorem marked_count (hn : threshold ≤ N) (he : Even N) :
    19.533166297705374426827 * H N - 73.563104610000585040524 * totalErr N -
      Sieve76.marked N < 18 * (Article169.D b170 N:ℝ) := by
  have h := low_count hn he
  rw [Sieve76.low,A76N10.split_low] at h
  unfold Sieve76.marked
  linarith only [h,B76N10.empty_upper hn he]

/-- Eventual form with both original R76 residuals unchanged. -/
theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    52.164148087705374426826 * H N - Sieve76.low N < 18 * (Article169.D b170 N:ℝ) ∧
    19.533166297705374426826 * H N - Sieve76.marked N < 18 * (Article169.D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have herr := Band55.small_error hn hb
  have hpos := P13.hpos (above hn)
  constructor
  · linarith only [low_count hn he,herr,hpos]
  · linarith only [marked_count hn he,herr,hpos]

#print axioms eventual_count
#print axioms joint
#print axioms mixed
#print axioms budget
#print axioms ranks
#print axioms high
#print axioms bill
#print axioms low_count
#print axioms marked_count
end Article169.A77N06
