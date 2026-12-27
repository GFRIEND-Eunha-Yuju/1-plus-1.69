import Bridge65
import Finish64
import Route59.P15
import Route59.P17

/-! First-band quadrature with 144 cells. Adapted from R66A10.
All width, Taylor, row and summation checks are rational kernel reductions. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
open scoped Classical
namespace Article169.TripleGrid74
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN17.first_sub Article169.BN17.ap_nonneg
  from Route58.N17
open private Article169.BP17.size_bounds from Route59.P17
attribute [local irreducible] Mertens52.eps
variable {N p q r n i : ℕ} {S : Finset ℕ}

private def edge (i : ℕ) : ℚ :=
  if i = 0 then 100/1149 else 0.087 + (i : ℚ) / 8000
private def spanQ (i : ℕ) := edge (i+1) - edge i

-- The two Taylor certificates below check every entry against its own endpoints.
private def width (i : ℕ) : ℚ :=
  (([106568196022, 143369200285, 143163947244, 142959281060, 142755199219, 142551699223, 142348778586,
    142146434838, 141944665523, 141743468198, 141542840434, 141342779815, 141143283941, 140944350424,
    140745976889, 140548160974, 140350900333, 140154192629, 139958035543, 139762426764, 139567363998,
    139372844961, 139178867383, 138985429006, 138792527585, 138600160888, 138408326694, 138217022796,
    138026246996, 137835997113, 137646270973, 137457066417, 137268381298, 137080213478, 136892560835,
    136705421254, 136518792635, 136332672887, 136147059933, 135961951705, 135777346147, 135593241214,
    135409634874, 135226525102, 135043909888, 134861787230, 134680155138, 134499011634, 134318354747,
    134138182521, 133958493006, 133779284267, 133600554375, 133422301414, 133244523478, 133067218671,
    132890385106, 132714020907, 132538124207, 132362693151, 132187725892, 132013220593, 131839175426,
    131665588575, 131492458232, 131319782597, 131147559882, 130975788307, 130804466102, 130633591506,
    130463162767, 130293178142, 130123635898, 129954534309, 129785871661, 129617646245, 129449856365,
    129282500331, 129115576463, 128949083088, 128783018543, 128617381175, 128452169336, 128287381390,
    128123015705, 127959070663, 127795544650, 127632436061, 127469743301, 127307464780, 127145598920,
    126984144148, 126823098900, 126662461620, 126502230759, 126342404778, 126182982143, 126023961329,
    125865340820, 125707119106, 125549294684, 125391866060, 125234831747, 125078190266, 124921940144,
    124766079916, 124610608125, 124455523321, 124300824060, 124146508907, 123992576433, 123839025215,
    123685853840, 123533060900, 123380644993, 123228604727, 123076938714, 122925645574, 122774723933,
    122624172425, 122473989690, 122324174375, 122174725133, 122025640624, 121876919514, 121728560476,
    121580562190, 121432923341, 121285642622, 121138718730, 120992150372, 120845936257, 120700075104,
    120554565635, 120409406581, 120264596677, 120120134664, 119976019291, 119832249311, 119688823485,
    119545740578, 119402999361, 119260598613, 119118537116] : List ℕ).getD i 0 : ℚ) / 10^14
private def limit (i : ℕ) : ℚ :=
  spanQ i + 1/10^12 - edge i * (width i - 31/10^13)

private def hiWt (i : ℕ) : ℚ := limit i / spanQ i
private def loWt (i : ℕ) : ℚ := width i - hiWt i
private def node (i : ℕ) : ℝ := edge i
private def c : ℝ := 3.5621452 * ordinary
private def F (x y z : ℝ) := c / (0.499899 - (x+y+z)) + 1/10^12
private def quad (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range n, ((loWt i : ℝ) * f (node i) + (hiWt i : ℝ) * f (node (i+1)))
private def axis (N : ℕ) (S : Finset ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ S, f (V04.size N p) * Z13.a p

private def quadQ (n : ℕ) (f : ℚ → ℚ) : ℚ :=
  ∑ i ∈ range n, (loWt i * f (edge i) + hiWt i * f (edge (i+1)))
private def valueQ (n : ℕ) : ℚ :=
  quadQ n fun x ↦ quadQ n fun y ↦ quadQ n fun z ↦
    3.5621452 * (100/1149) / (0.499899 - (x+y+z)) + 1/10^12

private def tile (N i : ℕ) :=
  (primes (Cut.z N (edge (i+1))) \ primes (Cut.z N (edge i))).filter fun p => ¬ p ∣ N

private theorem endpoints (hi : i < 144) :
    0.01 ≤ (edge i : ℝ) ∧ (edge i : ℝ) ≤ edge (i+1) ∧ (edge (i+1) : ℝ) ≤ 0.1345 := by
  have h : ∀ j ∈ range 144, (0.01:ℚ) ≤ edge j ∧ edge j ≤ edge (j+1) ∧
      edge (j+1) ≤ 0.1345 := by decide +kernel
  rw [show (0.01:ℝ) = ((0.01:ℚ):ℝ) by norm_num,
    show (0.1345:ℝ) = ((0.1345:ℚ):ℝ) by norm_num]
  exact_mod_cast h i (mem_range.mpr hi)

private theorem prime (hp : p ∈ tile N i) : p.Prime :=
  (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2

private theorem tile_nonneg (hp : p ∈ tile N i) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (prime hp).one_le))

/-- Split at the first grid boundary above p. No band alignment needed. -/
private theorem covers (hp : p ∈ early N) (hu : p < Cut.z N (edge n)) :
    ∃ i ∈ range n, p ∈ tile N i := by
  obtain ⟨hl,hd⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hpr,hlo,_⟩ := F18.mem_late.mp hl
  induction n with
  | zero =>
    rw [show (edge 0 : ℝ) = ordinary by norm_num [edge, ordinary]] at hu
    exact (hlo.not_gt hu).elim
  | succ n ih =>
    by_cases h : p < Cut.z N (edge n)
    · obtain ⟨i,hi,hi'⟩ := ih h
      exact ⟨i,mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self n)),hi'⟩
    exact ⟨n,mem_range.mpr (Nat.lt_succ_self n),
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hu,hpr⟩,
        fun hm ↦ h (mem_range.mp (mem_filter.mp hm).1)⟩,hd⟩⟩

private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (hp : p ∈ tile N i) :
    0 ≤ gap N i p ∧ gap N i p ≤ spanQ i := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hpr := prime hp
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hp0 : Cut.z N ((edge i)) ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold gap spanQ
  rw [Rat.cast_sub, sub_le_sub_iff_right,sub_nonneg,le_div_iff₀ hl,div_le_iff₀ hl,
    ← log_rpow h0, ← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hp0),
    log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le⟩

private theorem moment (hn : threshold ≤ N) (hi : i < 144) :
    (∑ q ∈ tile N i, (log q / log N) / ((q:ℝ)-1)) ≤
      (edge (i+1) : ℝ) - edge i + 1/10^12 := by
  let a : ℝ := edge i
  let b : ℝ := edge (i+1)
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  obtain ⟨ha,hab,_⟩ := endpoints hi
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : a * log N ≤ log l + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have sub : tile N i ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ tile N i, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private def minor (x : ℚ) : ℚ := ∑ j ∈ range 10, x^j / (j.factorial : ℚ)

private theorem certified : ∀ j ∈ range 144, 0 ≤ width j - 1/10^12 ∧
    edge (j+1) / edge j ≤ minor (width j - 1/10^12) := by
  decide +kernel

/-- Each rational upper bound is certified by a lower Taylor bound for exp. -/
private theorem tile_upper (hn : threshold ≤ N) (hi : i < 144) :
    (∑ q ∈ tile N i, 1 / ((q : ℝ) - 1)) ≤ (width i : ℝ) := by
  obtain ⟨ha, hb,_⟩ := endpoints hi
  have ha0 : 0 < (edge i:ℝ) := by linarith only [ha]
  obtain ⟨hx, hy⟩ := certified i (mem_range.mpr hi)
  have hx' := (Rat.cast_le (K := ℝ)).mpr hx
  have hy' := (Rat.cast_le (K := ℝ)).mpr hy
  unfold minor at hy'
  push_cast at hx' hy'
  refine le_trans ?_ ((BL09.interval_sharp hn ha hb).trans ?_)
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ => ?_
    have hp : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  rw [← le_sub_iff_add_le, log_le_iff_le_exp (div_pos (ha0.trans_le hb) ha0)]
  exact hy'.trans (Real.sum_le_exp_of_nonneg hx' 10)

private def expMajor (x : ℚ) : ℚ :=
  (∑ j ∈ range 10, x^j / (j.factorial : ℚ)) +
    x^10 * ((10:ℕ)+1:ℚ) / (((10:ℕ).factorial:ℚ) * 10)

private theorem certificate : ∀ j ∈ range 144,
    let x := width j - 31/10^13 + 2/10^12
    0 ≤ x ∧ x ≤ 1 ∧ expMajor x ≤ edge (j+1) / edge j := by
  decide +kernel

/-- The upper and lower numerical estimates use the same table, with
a gap of 3.1 × 10⁻¹² in every band. -/
private theorem tile_lower (hn : threshold ≤ N) (hi : i < 144) :
    (width i:ℝ) - 31/10^13 ≤ ∑ p ∈ tile N i, 1/((p:ℝ)-1) := by
  obtain ⟨l,u,h⟩ := certificate i (mem_range.mpr hi)
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  unfold expMajor at h'
  push_cast at l' u' h'
  obtain ⟨ha,hb,hc⟩ := endpoints hi
  have ha0 : 0 < (edge i:ℝ) := by linarith
  refine le_trans ?_ (BD11.interval_lower hn ha hb (hc.trans (by norm_num)))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (div_pos (ha0.trans_le hb) ha0)]
  exact (Real.exp_bound' l' u' (n:=10) (by decide)).trans h'

private def first (N i : ℕ) := ∑ p ∈ tile N i, gap N i p * Z13.a p
private def zero (N i : ℕ) := ∑ p ∈ tile N i, Z13.a p
private theorem moments_bound (hn : threshold ≤ N) (hi : i < 144) :
    0 ≤ zero N i ∧ zero N i ≤ (width i : ℝ) ∧
    0 ≤ first N i ∧ first N i ≤ (limit i : ℝ) := by
  have h0 : ∀ p ∈ tile N i, 0 ≤ Z13.a p := fun p hp =>
    tile_nonneg hp
  refine ⟨sum_nonneg h0, tile_upper hn hi, sum_nonneg fun p hp =>
    mul_nonneg (gap_bounds hn hp).1 (h0 p hp), ?_⟩
  have h : 0 ≤ (edge i:ℝ) := le_trans (by norm_num : (0:ℝ) ≤ 0.01) (endpoints hi).1
  have ht := sub_le_sub (moment hn hi)
    (mul_le_mul_of_nonneg_left (tile_lower hn hi) h)
  unfold first gap Z13.a limit spanQ
  push_cast
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [mul_one_div]
  exact ht

private theorem weights (hi : i < 144) :
    0 < (spanQ i : ℝ) ∧ 0 ≤ (loWt i : ℝ) ∧ 0 ≤ (hiWt i : ℝ) ∧
    node i ≤ 0.1345 ∧ node (i+1) ≤ 0.1345 := by
  have h : ∀ j ∈ range 144, 0 < spanQ j ∧ 0 ≤ loWt j ∧ 0 ≤ hiWt j ∧
      edge j ≤ 0.1345 ∧ edge (j+1) ≤ 0.1345 := by decide +kernel
  unfold node
  rw [show (0.1345:ℝ) = ((0.1345:ℚ):ℝ) by norm_num]
  exact_mod_cast h i (mem_range.mpr hi)

variable {a s y : ℝ}

/-- A certified value of the upper function applies to every larger level. -/
private theorem ordinary_le {D : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^a ≤ D)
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

private theorem f_nonneg {x y z : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345)
    (hz : z ≤ 0.1345) : 0 ≤ F x y z := by
  have h : 0 < 0.499899 - (x+y+z) := by linarith only [hx,hy,hz]
  have hc : 0 < c := by norm_num [c,ordinary]
  unfold F
  positivity

/-- The secant slope is positive, so upper bounds for both moments suffice. -/
private theorem secant {x y a b : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345)
    (hb : b ≤ 0.1345) (hab : a ≤ b) :
    ∃ m : ℝ, 0 ≤ m ∧ F x y b = F x y a + m * (b-a) ∧
      ∀ z, a ≤ z → z ≤ b → F x y z ≤ F x y a + m * (z-a) := by
  let d := 0.499899 - (x+y)
  have db : 0 < d-b := by unfold d; linarith only [hx,hy,hb]
  have da : 0 < d-a := by linarith only [hab,db]
  have hc : 0 < c := by norm_num [c,ordinary]
  let m := c / ((d-a)*(d-b))
  have hm : 0 ≤ m := by unfold m; positivity
  have he (z : ℝ) (hz : z ≤ b) :
      F x y a + m * (z-a) - F x y z = m * (z-a) * (b-z) / (d-z) := by
    have dz : 0 < d-z := by linarith only [hz,db]
    unfold F
    rw [← sub_sub _ _ a,← sub_sub _ _ z]
    change c / (d-a) + _ + _ - (c / (d-z) + _) = _
    unfold m
    field_simp
    ring
  refine ⟨m,hm,?_,fun z ha hz ↦ sub_nonneg.mp ((he z hz).symm ▸ ?_)⟩
  · have h := he b le_rfl
    rw [sub_self,mul_zero,zero_div] at h
    exact (sub_eq_zero.mp h).symm
  · exact div_nonneg (mul_nonneg (mul_nonneg hm (sub_nonneg.mpr ha)) (sub_nonneg.mpr hz))
      (by linarith only [hz,db])

private theorem window (hn : threshold ≤ N) (hi : i < 144) {x y : ℝ}
    (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) :
    axis N (tile N i) (F x y) ≤
      (loWt i : ℝ) * F x y (node i) + (hiWt i : ℝ) * F x y (node (i+1)) := by
  obtain ⟨hs,_,_,ha,hb⟩ := weights hi
  have sp : (spanQ i : ℝ) = node (i+1) - node i := by simp only [spanQ,node,Rat.cast_sub]
  obtain ⟨m,hm,he,h⟩ := secant hx hy hb (show node i ≤ node (i+1) from
    sub_nonneg.mp (sp ▸ hs.le))
  obtain ⟨_,h0,_,h1⟩ := moments_bound hn hi
  calc
    _ ≤ F x y (node i) * zero N i + m * first N i := by
      unfold axis zero first
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl,hu⟩ := gap_bounds hn hp
      rw [sp] at hu
      change 0 ≤ V04.size N p - node i at hl
      change V04.size N p - node i ≤ _ at hu
      rw [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right
        (h _ (sub_nonneg.mp hl) (by linarith only [hu]))
        (tile_nonneg hp)
    _ ≤ F x y (node i) * (width i:ℝ) + m * (limit i:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (f_nonneg hx hy ha))
        (mul_le_mul_of_nonneg_left h1 hm)
    _ = _ := by
      rw [he,← sp]
      unfold loWt hiWt
      push_cast
      field_simp
      ring

private def Cover (N : ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  n ≤ 144 ∧ S ⊆ early N ∧ ∀ p ∈ S, ∃ i ∈ range n, p ∈ tile N i

private theorem axis_le (hn : threshold ≤ N) (hs : Cover N S n)
    {x y : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) :
    axis N S (F x y) ≤ quad n (F x y) := by
  let g (p : ℕ) := F x y (V04.size N p) * Z13.a p
  have hg (p : ℕ) (hp : p ∈ early N) : 0 ≤ g p :=
    mul_nonneg (f_nonneg hx hy (Article169.BP17.size_bounds hn hp).2) (Article169.BN17.ap_nonneg hp)
  calc
    _ ≤ ∑ p ∈ S, ∑ i ∈ range n, if p ∈ tile N i then g p else 0 := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨j,hj,ht⟩ := hs.2.2 p hp
      have h := single_le_sum (s := range n)
        (f := fun i ↦ if p ∈ tile N i then g p else 0)
        (fun i _ ↦ ite_nonneg (hg p (hs.2.1 hp)) le_rfl) hj
      rw [ite_eq_left ht] at h
      exact h
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi ↦ ?_
      have hi' := (mem_range.mp hi).trans_le hs.1
      rw [← sum_filter]
      refine le_trans ?_ (window hn hi' hx hy)
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p hp _ ↦ by
          have hb := (endpoints hi').2.2
          have hgap := (gap_bounds hn hp).2
          unfold gap spanQ at hgap
          rw [Rat.cast_sub, sub_le_sub_iff_right] at hgap
          exact mul_nonneg (f_nonneg hx hy
            (show V04.size N p ≤ 0.1345 from hgap.trans hb))
            (tile_nonneg hp))

private theorem axis_mono (hs : Cover N S n) (hn : threshold ≤ N) {f g : ℝ → ℝ}
    (h : ∀ x, x ≤ 0.1345 → f x ≤ g x) : axis N S f ≤ axis N S g :=
  sum_le_sum fun _ hp ↦ mul_le_mul_of_nonneg_right
    (h _ (Article169.BP17.size_bounds hn (hs.2.1 hp)).2) (Article169.BN17.ap_nonneg (hs.2.1 hp))

private theorem quad_mono (hn : n ≤ 144) {f g : ℝ → ℝ}
    (h : ∀ x, x ≤ 0.1345 → f x ≤ g x) : quad n f ≤ quad n g := by
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨_,hl,hu,ha,hb⟩ := weights ((mem_range.mp hi).trans_le hn)
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ ha) hl)
    (mul_le_mul_of_nonneg_left (h _ hb) hu)

private theorem exchange (N : ℕ) (S : Finset ℕ) (n : ℕ) (f : ℝ → ℝ → ℝ) :
    axis N S (fun x ↦ quad n (f x)) = quad n (fun y ↦ axis N S (fun x ↦ f x y)) := by
  unfold axis quad
  simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
  rw [sum_comm]

private theorem integrated (hn : threshold ≤ N) (hs : Cover N S n) :
    axis N S (fun x ↦ axis N S (fun y ↦ axis N S (F x y))) ≤ (valueQ n : ℝ) := by
  have flip (x y z : ℝ) : F x y z = F x z y := by unfold F; rw [add_right_comm x y z]
  have turn (x y z : ℝ) : F x y z = F z x y := by
    unfold F
    rw [add_comm (x+y) z, ← add_assoc]
  calc
    _ ≤ axis N S (fun x ↦ axis N S (fun y ↦ quad n (F x y))) :=
      axis_mono hs hn fun x hx ↦ axis_mono hs hn fun y hy ↦ axis_le hn hs hx hy
    _ ≤ axis N S (fun x ↦ quad n (fun z ↦ quad n (F x z))) := by
      refine axis_mono hs hn fun x hx ↦ ?_
      rw [exchange]
      refine quad_mono hs.1 fun z hz ↦ ?_
      simp_rw [show (fun y ↦ F x y z) = F x z from funext fun y ↦ flip x y z]
      exact axis_le hn hs hx hz
    _ ≤ quad n (fun z ↦ quad n (fun y ↦ quad n (F z y))) := by
      rw [exchange N S n (fun x z ↦ quad n (F x z))]
      refine quad_mono hs.1 fun z hz ↦ ?_
      rw [exchange]
      refine quad_mono hs.1 fun y hy ↦ ?_
      rw [show (fun x ↦ F x z y) = F z y from funext fun x ↦ (turn z y x).symm]
      exact axis_le hn hs hz hy
    _ = _ := by
      unfold valueQ quadQ quad F c ordinary node
      push_cast
      norm_num only [Rat.cast_ofScientific]

/-- Evaluate the sieve at the actual product, before interpolation. -/
private theorem factor (hn : threshold ≤ N) (hp : p ∈ early N)
    (hq : q ∈ early N) (hr : r ∈ early N) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Kernel53.factor true N ordinary (BE07.radius N {p,q,r}) ≤
      F (V04.size N p) (V04.size N q) (V04.size N r) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  let d := 0.499899 - (V04.size N p + V04.size N q + V04.size N r)
  obtain ⟨pl,pu⟩ := Article169.BP17.size_bounds hn hp
  obtain ⟨ql,qu⟩ := Article169.BP17.size_bounds hn hq
  obtain ⟨rl,ru⟩ := Article169.BP17.size_bounds hn hr
  have hd : 0 < d := by unfold d; linarith only [pu,qu,ru]
  have hD : d ≤ 3 * ordinary := by
    unfold d
    linarith only [pl,ql,rl,show (0.499899:ℝ) ≤ 6 * ordinary by norm_num [ordinary]]
  have exp_eq (t : ℕ) (ht : t ∈ early N) : (N:ℝ)^V04.size N t = t := by
    have ht' : 0 < (t:ℝ) := by exact_mod_cast (BD05.early_prime N _ ht).pos
    rw [V04.size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',exp_log ht']
  have hd' : (N:ℝ)^d ≤ BE07.radius N {p,q,r} := by
    unfold d
    rw [BE07.radius,modulus,prod_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),
      prod_pair hqr,Nat.cast_mul,Nat.cast_mul,rpow_sub h0,rpow_add h0,rpow_add h0,
      exp_eq p hp,exp_eq q hq,exp_eq r hr,mul_assoc]
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hs := div_pos hd ho
  refine ordinary_le hn hd' hs (div_mul_cancel₀ _ ho.ne').le ?_
  rw [buchstabF_on_zero_three _ hs ((div_le_iff₀ ho).mpr hD)]
  exact (div_le_div_of_nonneg_right BP15.constant_upper hs.le).trans_eq
    (div_div_eq_mul_div _ _ _)

private def major (N : ℕ) (z : BG17.Triple) :=
  F (V04.size N z.1) (V04.size N z.2.1) (V04.size N z.2.2) *
    Z13.a z.1 * Z13.a z.2.1 * Z13.a z.2.2

private theorem main_le (hn : threshold ≤ N) (he : Even N) (hs : Cover N S n)
    {K : ℝ} (hk : (valueQ n:ℝ) ≤ 6*K) :
    (∑ t ∈ S.powersetCard 3, BG17.main N t) ≤
      K * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hw : ∀ z ∈ S ×ˢ S ×ˢ S, 0 ≤ X * major N z := by
    rintro ⟨p,q,r⟩ hz
    simp only [mem_product] at hz
    obtain ⟨hp,hq,hr⟩ := hz
    have h (t : ℕ) (ht : t ∈ S) := (Article169.BP17.size_bounds hn (hs.2.1 ht)).2
    have a (t : ℕ) (ht : t ∈ S) := Article169.BN17.ap_nonneg (hs.2.1 ht)
    exact mul_nonneg hX (mul_nonneg (mul_nonneg (mul_nonneg
      (f_nonneg (h p hp) (h q hq) (h r hr)) (a p hp)) (a q hq)) (a r hr))
  have h := BG17.ordered S (BG17.main N) (fun z ↦ X * major N z) hw
    (fun _ hp _ hq _ hr hpq hpr hqr ↦ BG17.price_le he (hs.2.1 hp) (hs.2.1 hq)
      (hs.2.1 hr) hpq hpr hqr (factor hn (hs.2.1 hp) (hs.2.1 hq) (hs.2.1 hr) hpq hpr hqr))
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, major N z) ≤ 6*K := by
    refine le_trans (le_of_eq ?_) ((integrated hn hs).trans hk)
    simp only [sum_product,axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [major]
    ring
  rw [← mul_sum] at h
  change _ ≤ K * X
  linarith only [h,mul_le_mul_of_nonneg_left hi hX]

private theorem cover000 (hn : threshold ≤ N) : Cover N (J12a.band N 0) 144 := by
  refine ⟨by decide,Article169.BN17.first_sub N,fun p hp ↦ ?_⟩
  apply covers (Article169.BN17.first_sub N hp)
  have h := BL09.band_subset hn (by decide : 0 < 16) hp
  rw [show (edge 144 : ℝ) = Range52.edge (0+1) by
    norm_num [edge,List.getD,Range52.edge,Tables.edges]]
  exact mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1

/- Equal sums of two interior nodes share one remaining one-dimensional quadrature.
The irregular first node is kept separate. All rounded rows are independently checked below. -/
private def address (n i j : ℕ) :=
  if i = 0 then j else if j = 0 then i else
  n+(i+j)

private def shift (n t : ℕ) : ℚ :=
  if t ≤ n then edge 0 + edge t else
  0.174 + (↑(t-n) : ℚ) / 8000

private def inner (n : ℕ) (s : ℚ) :=
  quadQ n fun z ↦ 3.5621452 * (100/1149) / (0.499899 - (s+z)) + 1/10^12

private def weighted (n : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ range n, (loWt i * f i + hiWt i * f (i+1))

private theorem weighted_mono {f g : ℕ → ℚ} (hn : n ≤ 144)
    (h : ∀ i, i ≤ n → f i ≤ g i) : weighted n f ≤ weighted n g := by
  refine sum_le_sum fun i hi ↦ ?_
  have h' := mem_range.mp hi
  obtain ⟨_,hl,hu,_⟩ := weights (h'.trans_le hn)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h i h'.le) (by exact_mod_cast hl))
    (mul_le_mul_of_nonneg_left (h (i+1) h') (by exact_mod_cast hu))

private def cost (n : ℕ) (row : ℕ → ℚ) :=
  weighted n fun i ↦ weighted n fun j ↦ row (address n i j)

private theorem compression (row : ℕ → ℚ) (hn : n ≤ 144)
    (hidx : ∀ i ∈ range (n+1), ∀ j ∈ range (n+1),
      address n i j ≤ 3*n ∧ edge i + edge j = shift n (address n i j))
    (hrow : ∀ t ∈ range (3*n+1), inner n (shift n t) ≤ row t) :
    valueQ n ≤ cost n row := by
  change (weighted n fun i ↦ weighted n fun j ↦ inner n (edge i + edge j)) ≤ _
  refine weighted_mono hn fun i hi ↦ weighted_mono hn fun j hj ↦ ?_
  obtain ⟨ht,he⟩ := hidx i (mem_range.mpr (Nat.lt_succ_of_le hi))
    j (mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [he]
  exact hrow _ (mem_range.mpr (Nat.lt_succ_of_le ht))


private def row000 (t : ℕ) : ℚ :=
  (([2529998368420190, 2531020158763283, 2532397827150316, 2533776996889560, 2535157670437823,
    2536539850257280, 2537923538815484, 2539308738585386, 2540695452045346, 2542083681679149,
    2543473429976021, 2544864699430642, 2546257492543161, 2547651811819214, 2549047659769934,
    2550445038911971, 2551843951767505, 2553244400864260, 2554646388735522, 2556049917920152,
    2557454990962603, 2558861610412933, 2560269778826824, 2561679498765595, 2563090772796217,
    2564503603491332, 2565917993429265, 2567333945194040, 2568751461375400, 2570170544568818,
    2571591197375514, 2573013422402472, 2574437222262456, 2575862599574026, 2577289556961553,
    2578718097055235, 2580148222491115, 2581579935911096, 2583013239962959, 2584448137300375,
    2585884630582926, 2587322722476120, 2588762415651407, 2590203712786195, 2591646616563869,
    2593091129673806, 2594537254811390, 2595984994678033, 2597434351981189, 2598885329434371,
    2600337929757168, 2601792155675265, 2603248009920455, 2604705495230659, 2606164614349945,
    2607625370028540, 2609087765022854, 2610551802095492, 2612017484015273, 2613484813557248,
    2614953793502718, 2616424426639252, 2617896715760700, 2619370663667219, 2620846273165283,
    2622323547067705, 2623802488193654, 2625283099368673, 2626765383424696, 2628249343200068,
    2629734981539563, 2631222301294400, 2632711305322263, 2634201996487318, 2635694377660236,
    2637188451718204, 2638684221544949, 2640181690030756, 2641680860072483, 2643181734573586,
    2644684316444131, 2646188608600817, 2647694613966997, 2649202335472688, 2650711776054602,
    2652222938656155, 2653735826227491, 2655250441725503, 2656766788113847, 2658284868362965,
    2659804685450105, 2661326242359336, 2662849542081575, 2664374587614599, 2665901381963069,
    2667429928138549, 2668960229159526, 2670492288051429, 2672026107846650, 2673561691584564,
    2675099042311548, 2676638163081002, 2678179056953369, 2679721726996158, 2681266176283958,
    2682812407898465, 2684360424928500, 2685910230470029, 2687461827626183, 2689015219507282,
    2690570409230853, 2692127399921652, 2693686194711685, 2695246796740228, 2696809209153849,
    2698373435106430, 2699939477759186, 2701507340280690, 2703077025846890, 2704648537641132,
    2706221878854186, 2707797052684259, 2709374062337026, 2710952911025644, 2712533601970779,
    2714116138400625, 2715700523550930, 2717286760665011, 2718874852993785, 2720464803795783,
    2722056616337178, 2723650293891806, 2725245839741186, 2726843257174548, 2728442549488848,
    2730043719988798, 2731646771986886, 2733251708803396, 2734858533766436, 2736467250211959,
    2738077861483784, 2739690370933622, 2741304781921100, 2742921097813779, 2744539321987186,
    2530665493189927, 2532042775202959, 2533421557936159, 2534801843844955, 2536183635390136,
    2537566935037869, 2538951745259714, 2540338068532635, 2541725907339019, 2543115264166687,
    2544506141508915, 2545898541864440, 2547292467737483, 2548687921637760, 2550084906080498,
    2551483423586452, 2552883476681915, 2554285067898739, 2555688199774348, 2557092874851752,
    2558499095679564, 2559906864812015, 2561316184808972, 2562727058235948, 2564139487664121,
    2565553475670352, 2566969024837195, 2568386137752918, 2569804817011516, 2571225065212727,
    2572646884962050, 2574070278870757, 2575495249555914, 2576921799640392, 2578349931752889,
    2579779648527939, 2581210952605934, 2582643846633139, 2584078333261706, 2585514415149693,
    2586952094961080, 2588391375365784, 2589832259039678, 2591274748664604, 2592718846928394,
    2594164556524883, 2595611880153929, 2597060820521428, 2598511380339330, 2599963562325657,
    2601417369204523, 2602872803706144, 2604329868566862, 2605788566529159, 2607248900341675,
    2608710872759225, 2610174486542815, 2611639744459662, 2613106649283212, 2614575203793153,
    2616045410775436, 2617517273022293, 2618990793332254, 2620465974510164, 2621942819367201,
    2623421330720895, 2624901511395145, 2626383364220238, 2627866892032865, 2629352097676142,
    2630838983999625, 2632327553859332, 2633817810117758, 2635309755643894, 2636803393313248,
    2638298726007862, 2639795756616326, 2641294488033807, 2642794923162057, 2644297064909438,
    2645800916190939, 2647306479928196, 2648813759049508, 2650322756489860, 2651833475190939,
    2653345918101156, 2654860088175661, 2656375988376366, 2657893621671964, 2659412991037948,
    2660934099456628, 2662456949917153, 2663981545415533, 2665507888954653, 2667035983544297,
    2668565832201166, 2670097437948900, 2671630803818094, 2673165932846322, 2674702828078156,
    2676241492565186, 2677781929366037, 2679324141546395, 2680868132179025, 2682413904343789,
    2683961461127671, 2685510805624794, 2687061940936442, 2688614870171081, 2690169596444378,
    2691726122879226, 2693284452605761, 2694844588761384, 2696406534490782, 2697970292945951,
    2699535867286216, 2701103260678251, 2702672476296102, 2704243517321208, 2705816386942424,
    2707391088356040, 2708967624765803, 2710545999382941, 2712126215426185, 2713708276121787,
    2715292184703545, 2716877944412827, 2718465558498587, 2720055030217394, 2721646362833451,
    2723239559618616, 2724834623852428, 2726431558822126, 2728030367822677, 2729631054156790,
    2731233621134949, 2732838072075427, 2734444410304314, 2736052639155540, 2737662761970895,
    2739274782100055, 2740888702900605, 2742504527738062, 2744122259985896, 2745741903025557,
    2747363460246499, 2748986935046200, 2750612330830189, 2752239651012067, 2753868899013534,
    2755500078264413, 2757133192202671, 2758768244274445, 2760405237934068, 2762044176644089,
    2763685063875303, 2765327903106772, 2766972697825850, 2768619451528207, 2770268167717858,
    2771918849907182, 2773571501616951, 2775226126376355, 2776882727723025, 2778541309203059,
    2780201874371049, 2781864426790106, 2783528970031881, 2785195507676600, 2786864043313079,
    2788534580538758, 2790207122959724, 2791881674190736, 2793558237855252, 2795236817585455,
    2796917417022282, 2798600039815444, 2800284689623459, 2801971370113676, 2803660084962301,
    2805350837854424, 2807043632484048, 2808738472554113, 2810435361776525, 2812134303872181,
    2813835302571000, 2815538361611947, 2817243484743063, 2818950675721488, 2820659938313495,
    2822371276294513, 2824084693449158, 2825800193571258, 2827517780463884, 2829237457939374,
    2830959229819367, 2832683099934827, 2834409072126073, 2836137150242808, 2837867338144146,
    2839599639698643, 2841334058784325, 2843070599288715, 2844809265108866, 2846550060151389,
    2848292988332478, 2850038053577946, 2851785259823251, 2853534611013525, 2855286111103607,
    2857039764058069, 2858795573851250, 2860553544467280, 2862313679900119, 2864075984153579,
    2865840461241360, 2867607115187077, 2869375950024293, 2871146969796549, 2872920178557394,
    2874695580370417, 2876473179309280, 2878252979457744, 2880034984909706, 2881819199769226,
    2883605628150562, 2885394274178201, 2887185141986888, 2888978235721662, 2890773559537884,
    2892571117601274, 2894370914087940, 2896172953184408, 2897977239087663, 2899783776005170,
    2901592568154919, 2903403619765449, 2905216935075884, 2907032518335966, 2908850373806089,
    2910670505757334, 2912492918471496, 2914317616241127, 2916144603369560, 2917973884170952,
    2919805462970311, 2921639344103535, 2923475531917444, 2925314030769813, 2927154845029411,
    2928997979076031, 2930843437300528, 2932691224104852, 2934541343902086, 2936393801116476,
    2938248600183472, 2940105745549760, 2941965241673300, 2943827093023358, 2945691304080547,
    2947557879336858, 2949426823295700, 2951298140471935, 2953171835391914, 2955047912593514,
    2956926376626174, 2958807232050934, 2960690483440468, 2962576135379128, 2964464192462973,
    2966354659299811, 2968247540509239, 2970142840722676, 2972040564583400, 2973940716746594,
    2975843301879375, 2977748324660837, 2979655789782089, 2981565701946294, 2983478065868707,
    2985392886276711, 2987310167909864, 2989229915519929, 2991152133870919, 2993076827739137,
    2995004001913210, 2996933661194137, 2998865810395320] : List ℕ).getD t 0 : ℚ) / 10^16

/-- A single rounded row of the cubic tensor. -/
def rowOk (t : ℕ) : Prop := inner 144 (shift 144 t) ≤ row000 t
instance (t : ℕ) : Decidable (rowOk t) := by unfold rowOk; infer_instance

def costCheck : Prop := cost 144 row000 ≤ 6 * 0.00160891918284432
instance : Decidable costCheck := by unfold costCheck; infer_instance
def indexCheck : Prop :=
  ∀ i ∈ range (144+1), ∀ j ∈ range (144+1),
    address 144 i j ≤ 3*144 ∧ edge i + edge j = shift 144 (address 144 i j)
instance : Decidable indexCheck := by unfold indexCheck; infer_instance

private theorem numeric000 (hc : costCheck) (hi : indexCheck) (rows : ∀ t ∈ range 433, rowOk t) : valueQ 144 ≤ 6 * 0.00160891918284432 := by
  refine (compression row000 (by decide : 144 ≤ 144) hi rows).trans hc

theorem main_of_rows (hc : costCheck) (hi : indexCheck) (rows : ∀ t ∈ range 433, rowOk t) (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) ≤
      0.00160891918284432 * (T09.X N * Q11.density (small N ordinary)) := by
  refine main_le hn he (cover000 hn) ?_
  have h := (Rat.cast_le (K := ℝ)).mpr (numeric000 hc hi rows)
  norm_num at h ⊢
  exact h

#print axioms main_of_rows
end Article169.TripleGrid74
