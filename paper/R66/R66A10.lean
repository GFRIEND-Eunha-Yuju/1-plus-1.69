import Bridge65
import Finish64
import Route59.P15
import Route59.P17

/-! Finer positive endpoint quadrature for the entire third binomial moment.
The 95 cells cover all three bands. The first 36 cells end at 0.105.
Adapted from BN05, BP17 and Pool64. BP15 supplies the improved Buchstab constant. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.R66A10
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN17.first_sub Article169.BN17.ap_nonneg
  from Route58.N17
open private Article169.BP17.size_bounds from Route59.P17
attribute [local irreducible] Mertens52.eps
variable {N p q r n i : ℕ} {S : Finset ℕ}

private def edge (i : ℕ) : ℚ :=
  ([100/1149, 0.0875, 0.088, 0.0885, 0.089, 0.0895, 0.090, 0.0905, 0.091,
    0.0915, 0.092, 0.0925, 0.093, 0.0935, 0.094, 0.0945, 0.095, 0.0955,
    0.096, 0.0965, 0.097, 0.0975, 0.098, 0.0985, 0.099, 0.0995, 0.100,
    0.1005, 0.101, 0.1015, 0.102, 0.1025, 0.103, 0.1035, 0.104, 0.1045,
    0.105, 0.1055, 0.106, 0.1065, 0.107, 0.1075, 0.108, 0.1085, 0.109,
    0.1095, 0.110, 0.1105, 0.111, 0.1115, 0.112, 0.1125, 0.113, 0.1135,
    0.114, 0.1145, 0.115, 0.1155, 0.116, 0.1165, 0.117, 0.1175, 0.118,
    0.1185, 0.119, 0.1195, 0.120, 0.1205, 0.121, 0.1215, 0.122, 0.1225,
    0.123, 0.1235, 0.124, 0.1245, 0.125, 0.1255, 0.126, 0.1265, 0.127,
    0.1275, 0.128, 0.1285, 0.129, 0.1295, 0.130, 0.1305, 0.131, 0.1315,
    0.132, 0.1325, 0.133, 0.1335, 0.134, 0.1345] : List ℚ).getD i 0
private def spanQ (i : ℕ) := edge (i+1) - edge i

-- The two Taylor certificates below check every entry against its own endpoints.
private def width (i : ℕ) : ℚ :=
  (([536060625, 569802112, 566573754, 563381772, 560225555, 557104506, 554018038,
    550965582, 547946577, 544960477, 542006748, 539084864, 536194315, 533334598,
    530505224, 527705711, 524935589, 522194399, 519481688, 516797016, 514139951,
    511510067, 508906951, 506330196, 503779404, 501254183, 498754152, 496278935,
    493828165, 491401481, 488998530, 486618966, 484262448, 481928644, 479617227,
    477327876, 475060276, 472814120, 470589104, 468384932, 466201311, 464037956,
    461894586, 459770925, 457666703, 455581654, 453515517, 451468036, 449438959,
    447428040, 445435036, 443459707, 441501822, 439561148, 437637461, 435730537,
    433840160, 431966115, 430108191, 428266180, 426439879, 424629089, 422833612,
    421053254, 419287827, 417537142, 415801015, 414079267, 412371719, 410678196,
    408998526, 407332539, 405680070, 404040954, 402415031, 400802140, 399202128,
    397614839, 396040122, 394477830, 392927815, 391389933, 389864042, 388350003,
    386847678, 385356932, 383877631, 382409644, 380952842, 379507097, 378072285,
    376648280, 375234962, 373832212, 372439910] : List ℕ).getD i 0 : ℚ) / 10^11
private def limit (i : ℕ) : ℚ :=
  spanQ i + 1/10^12 - edge i * (width i - 2/10^11)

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

private theorem endpoints (hi : i < 95) :
    0.01 ≤ (edge i : ℝ) ∧ (edge i : ℝ) ≤ edge (i+1) ∧ (edge (i+1) : ℝ) ≤ 0.1345 := by
  have h : ∀ j ∈ range 95, (0.01:ℚ) ≤ edge j ∧ edge j ≤ edge (j+1) ∧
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
    rw [show (edge 0 : ℝ) = ordinary by norm_num [edge, List.getD, ordinary]] at hu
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

private theorem moment (hn : threshold ≤ N) (hi : i < 95) :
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

private theorem certified : ∀ j ∈ range 95, 0 ≤ width j - 1/10^12 ∧
    edge (j+1) / edge j ≤ minor (width j - 1/10^12) := by
  decide +kernel

/-- Each rational upper bound is certified by a lower Taylor bound for exp. -/
private theorem tile_upper (hn : threshold ≤ N) (hi : i < 95) :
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

private theorem certificate : ∀ j ∈ range 95,
    let x := width j - 2/10^11 + 2/10^12
    0 ≤ x ∧ x ≤ 1 ∧ expMajor x ≤ edge (j+1) / edge j := by
  decide +kernel

/-- The upper and lower numerical estimates use the same table, with
a gap of two hundred-billionths in every band. -/
private theorem tile_lower (hn : threshold ≤ N) (hi : i < 95) :
    (width i:ℝ) - 2/10^11 ≤ ∑ p ∈ tile N i, 1/((p:ℝ)-1) := by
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
private theorem moments_bound (hn : threshold ≤ N) (hi : i < 95) :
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

private theorem weights (hi : i < 95) :
    0 < (spanQ i : ℝ) ∧ 0 ≤ (loWt i : ℝ) ∧ 0 ≤ (hiWt i : ℝ) ∧
    node i ≤ 0.1345 ∧ node (i+1) ≤ 0.1345 := by
  have h : ∀ j ∈ range 95, 0 < spanQ j ∧ 0 ≤ loWt j ∧ 0 ≤ hiWt j ∧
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

private theorem window (hn : threshold ≤ N) (hi : i < 95) {x y : ℝ}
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
  n ≤ 95 ∧ S ⊆ early N ∧ ∀ p ∈ S, ∃ i ∈ range n, p ∈ tile N i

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

private theorem quad_mono (hn : n ≤ 95) {f g : ℝ → ℝ}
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

private theorem cover000 (hn : threshold ≤ N) : Cover N (J12a.band N 0) 36 := by
  refine ⟨by decide,Article169.BN17.first_sub N,fun p hp ↦ ?_⟩
  apply covers (Article169.BN17.first_sub N hp)
  have h := BL09.band_subset hn (by decide : 0 < 16) hp
  rw [show (edge 36 : ℝ) = Range52.edge (0+1) by
    norm_num [edge,List.getD,Range52.edge,Tables.edges]]
  exact mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1

private theorem coverAll (hn : threshold ≤ N) : Cover N (early N) 95 := by
  refine ⟨le_rfl,Subset.refl _,fun p hp ↦ covers hp ?_⟩
  rw [show (edge 95 : ℝ) = 0.1345 by norm_num [edge,List.getD]]
  exact Nat.lt_ceil.mpr (BD06.label hn hp)


/- Equal sums of two interior nodes share one remaining one-dimensional quadrature.
The irregular first node is kept separate. All rounded rows are independently checked below. -/
private def address (n i j : ℕ) :=
  if i = 0 then j else if j = 0 then i else
  n+(i+j)

private def shift (n t : ℕ) : ℚ :=
  if t ≤ n then edge 0 + edge t else
  0.174 + (↑(t-n) : ℚ) / 2000

private def inner (n : ℕ) (s : ℚ) :=
  quadQ n fun z ↦ 3.5621452 * (100/1149) / (0.499899 - (s+z)) + 1/10^12

private def weighted (n : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ range n, (loWt i * f i + hiWt i * f (i+1))

private theorem weighted_mono {f g : ℕ → ℚ} (hn : n ≤ 95)
    (h : ∀ i, i ≤ n → f i ≤ g i) : weighted n f ≤ weighted n g := by
  refine sum_le_sum fun i hi ↦ ?_
  have h' := mem_range.mp hi
  obtain ⟨_,hl,hu,_⟩ := weights (h'.trans_le hn)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h i h'.le) (by exact_mod_cast hl))
    (mul_le_mul_of_nonneg_left (h (i+1) h') (by exact_mod_cast hu))

private def cost (n : ℕ) (row : ℕ → ℚ) :=
  weighted n fun i ↦ weighted n fun j ↦ row (address n i j)

private theorem compression (row : ℕ → ℚ) (hn : n ≤ 95)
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
  (([2530000229509100, 2535159542955160, 2540697336881537, 2546259389806537, 2551845861567590,
    2557456913410130, 2563092708003147, 2568753409454935, 2574439183329056, 2580150196660516,
    2585886617972157, 2591648617291269, 2597436366166423, 2603250037684536, 2609089806488158,
    2614955848793003, 2620848342405708, 2626767466741840, 2632713402844145, 2638686333401048,
    2644686442765403, 2650713916973505, 2656768943764358, 2662851712599213, 2668962414681371,
    2675101242976266, 2681268392231821, 2687464058999090, 2693688441653189, 2699941740414514,
    2706224157370261, 2712535896496248, 2718877163679041, 2725248166738394, 2731649115450004,
    2738080221568594, 2744541698851318, 2534803715572595, 2540339952572194, 2545900438324170,
    2551485332575801, 2557094796481375, 2562728992617726, 2568388084999973, 2574072239097467,
    2579781621849957, 2585516401683965, 2591276748529383, 2597062833836295, 2602874830592023,
    2608712913338404, 2614577258189300, 2620468042848348, 2626385446626947, 2632329650462490,
    2638300836936853, 2644299190295124, 2650324896464600, 2656378143074039, 2662459119473178,
    2668568016752522, 2674705027763407, 2680870347138337, 2687064171311611, 2693286698540231,
    2699538128925105, 2705818664432547, 2712128508916076, 2718467868138526, 2724836949794464,
    2731235963532926, 2737665120980475, 2744124635764590, 2750614723537377, 2757135601999634,
    2763687490925247, 2770270612185943, 2776885189776395, 2783531449839688, 2790209620693161,
    2796919932854611, 2803662619068884, 2810437914334853, 2817246055932790, 2824087283452130,
    2830961838819654, 2837869966328078, 2844811912665063, 2851787926942657, 2858798260727171,
    2865843168069497, 2872922905535875, 2880037732239129, 2887187909870355, 2894373702731091,
    2901595377765978, 2908853204595895, 2916147455551611, 2923478405707938, 2930846332918402,
    2938251517850445, 2945694244021160, 2953174797833578, 2960693468613504, 2968250548646924,
    2975846333217987, 2983481120647574, 2991155212332465, 2998868912785112] : List ℕ).getD t 0 : ℚ) / 10^16

private theorem numeric000 : valueQ 36 ≤ 6 * 0.00160892336601 := by
  refine (compression row000 (by decide : 36 ≤ 95) ?_ ?_).trans ?_
  all_goals decide +kernel

private def rowAll (t : ℕ) : ℚ :=
  (([6250189707545586, 6263816872536930, 6278448219986520, 6293148367689330, 6307917804113927,
    6322757022383473, 6337666520331528, 6352646800558671, 6367698370489935, 6382821742433085,
    6398017433637737, 6413285966355354, 6428627867900110, 6444043670710658, 6459533912412801,
    6475099135883098, 6490739889313400, 6506456726276356, 6522250205791889, 6538120892394661,
    6554069356202560, 6570096172986197, 6586201924239463, 6602387197251145, 6618652585177623,
    6634998687116670, 6651426108182379, 6667935459581223, 6684527358689285, 6701202429130667,
    6717961300857104, 6734804610228806, 6751733000096545, 6768747119885018, 6785847625677500,
    6803035180301814, 6820310453417648, 6837674121605236, 6855126868455426, 6872669384661171,
    6890302368110466, 6908026523980745, 6925842564834786, 6943751210718136, 6961753189258090,
    6979849235764257, 6998040093330736, 7016326512939934, 7034709253568063, 7053189082292340,
    7071766774399925, 7090443113498634, 7109218891629455, 7128094909380904, 7147071976005261,
    7166150909536710, 7185332536911439, 7204617694089716, 7224007226179993, 7243501987565083,
    7263102842030429, 7282810662894532, 7302626333141559, 7322550745556184, 7342584802860715,
    7362729417854528, 7382985513555876, 7403354023346118, 7423835891116400, 7444432071416855,
    7465143529608371, 7485971242016964, 7506916196090826, 7527979390560097, 7549161835599408,
    7570464552993267, 7591888576304333, 7613434951044642, 7635104734849853, 7656898997656562,
    7678818821882764, 7700865302611511, 7723039547777852, 7745342678359110, 7767775828568567,
    7790340146052641, 7813036792091607, 7835866941803969, 7858831784354523, 7881932523166222,
    7905170376135908, 7928546575853998, 7952062369828206, 7975719020711399, 7999517806533663,
    8023460020938681, 6262876904480295, 6277503837563996, 6292199539599908, 6306964498758720,
    6321799207862147, 6336704164438683, 6351679870780173, 6366726833999190, 6381845566087258,
    6397036583973923, 6412300409586684, 6427637569911807, 6443048597056030, 6458534028309179,
    6474094406207707, 6489730278599178, 6505442198707705, 6521230725200363, 6537096422254594,
    6553039859626618, 6569061612720877, 6585162262660514, 6601342396358925, 6617602606592381,
    6633943492073763, 6650365657527410, 6666869713765108, 6683456277763245, 6700125972741139,
    6716879428240581, 6733717280206589, 6750640171069422, 6767648749827854, 6784743672133744,
    6801925600377928, 6819195203777436, 6836553158464095, 6854000147574499, 6871536861341418,
    6889163997186627, 6906882259815220, 6924692361311413, 6942595021235867, 6960590966724571,
    6978680932589304, 6996865661419702, 7015145903686976, 7033522417849295, 7051995970458875,
    7070567336270810, 7089237298353662, 7108006648201866, 7126876185849962, 7145846719988712,
    7164919068083115, 7184094056492378, 7203372520591867, 7222755304897078, 7242243263189677,
    7261837258645635, 7281538163965516, 7301346861506942, 7321264243419293, 7341291211780676,
    7361428678737219, 7381677566644723, 7402038808212729, 7422513346651044, 7443102135818778,
    7463806140375942, 7484626335937652, 7505563709231006, 7526619258254677, 7547793992441273,
    7569088932822544, 7590505112197463, 7612043575303266, 7633705378989492, 7655491592395109,
    7677403297128761, 7699441587452228, 7721607570467142, 7743902366305057, 7766327108320905,
    7788882943289948, 7811571031608273, 7834392547496919, 7857348679209706, 7880440629244848,
    7903669614560438, 7927036866793872, 7950543632485316, 7974191173305283, 7997980766286432,
    8021913704059664, 8045991295094612, 8070214863944628, 8094585751496360, 8119105315224020,
    8143774929448454, 8168595985601110, 8193569892493023, 8218698076588920, 8243981982286573,
    8269423072201501, 8295022827457158, 8320782747980724, 8346704352804621, 8372789180373896,
    8399038788859601, 8425454756478304, 8452038681817875, 8478792184169697, 8505716903867441,
    8532814502632570, 8560086663926719, 8587535093311119, 8615161518813230, 8642967691300746,
    8670955384863165, 8699126397201079, 8727482550023392, 8756025689452640, 8784757686438619,
    8813680437180512, 8842795863557729, 8872105913569670, 8901612561784622, 8931317809798030,
    8961223686700351, 8991332249554750, 9021645583884865, 9052165804172897, 9082895054368293,
    9113835508407265, 9144989370743444, 9176358876889930, 9207946293973037, 9239753921298030,
    9271784090927156, 9304039168270292, 9336521552688525, 9369233678111011, 9402178013665445,
    9435357064322504, 9468773371554630, 9502429514009526, 9536328108198754, 9570471809201831,
    9604863311386250, 9639505349143831, 9674400697643855, 9709552173603421, 9744962636075511,
    9780634987255213, 9816572173304629, 9852777185196959, 9889253059580294, 9926002879661661,
    9963029776111888, 10000336927991855, 10037927563700742, 10075804961946883, 10113972452741872,
    10152433418418565, 10191191294673676, 10230249571635652, 10269611794958566, 10309281566942771,
    10349262547683087, 10389558456245329, 10430173071871998, 10471110235217992, 10512373849617224,
    10553967882381055, 10595896366129497, 10638163400156159, 10680773151827949, 10723729858020583,
    10767037826590981, 10810701437887682, 10854725146300421, 10899113481850094, 10943871051820346,
    10989002542432070, 11034512720562160, 11080406435507901, 11126688620798434, 11173364296054786,
    11220438568899997] : List ℕ).getD t 0 : ℚ) / 10^16

-- Split the longer kernel checks to bound peak memory.
private def rowOk (t : ℕ) : Prop := inner 95 (shift 95 t) ≤ rowAll t
private instance (t : ℕ) : Decidable (rowOk t) := by unfold rowOk; infer_instance

private theorem rows0 : ∀ u ∈ range 96, rowOk (u + 0) := by decide +kernel
private theorem rows95 : ∀ u ∈ range 96, rowOk (u + 95) := by decide +kernel
private theorem rows190 : ∀ u ∈ range 96, rowOk (u + 190) := by decide +kernel

private theorem rows : ∀ t ∈ range (3*95+1), inner 95 (shift 95 t) ≤ rowAll t := by
  intro t ht
  have h := mem_range.mp ht
  change rowOk t
  by_cases h₁ : t < 96
  · exact rows0 t (mem_range.mpr h₁)
  by_cases h₂ : t < 191
  · have hh := rows95 (t-95) (mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega : 95 ≤ t)] at hh
  have hh := rows190 (t-190) (mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel (by omega : 190 ≤ t)] at hh

private theorem numericAll : valueQ 95 ≤ 6 * 0.02516409019738 := by
  refine (compression rowAll (by decide : 95 ≤ 95) ?_ rows).trans ?_
  all_goals decide +kernel

open private Article169.BL01.split_mass from Route55.L01

/-- Use the full threshold margin in the split at N / log² N. -/
private theorem cutoff (hn : threshold ≤ N) :
    0.9999999999999 * log N ≤ log ((N : ℝ) / (log N)^2) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h := log_le_sub_one_of_pos (show 0 < log N / 100000000000000 by positivity)
  rw [log_div hl.ne' (by norm_num)] at h
  rw [log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat]
  linarith only [h, K15.huge hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100000000000000)]

/-- Explicit upper bound from the project threshold onward. -/
theorem mass_le (hn : threshold ≤ N) :
    T09.X N ≤ 1.000000000001 * (N : ℝ) / log N := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hm : ((N - 2 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [BL01.mass_eq]
  refine (Article169.BL01.split_mass (N - 2) (by positivity) (by positivity) (cutoff hn)).trans ?_
  calc
    _ ≤ (N : ℝ) / (log N)^2 * 2 + N * (1 / (0.9999999999999 * log N)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (by positivity))
    _ = (N : ℝ) / log N * (2 / log N + 1 / 0.9999999999999) := by
      field_simp
    _ ≤ (N : ℝ) / log N * 1.000000000001 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht : 2 / log N ≤ 0.0000000000005 :=
        (div_le_iff₀ hl).mpr (by linarith only [K15.huge hn])
      linarith only [ht]
    _ = _ := by ring


/-- The same normalization is used for triples and singles. -/
theorem scale (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) ≤ 12.902339539813 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd : Q11.density (small N ordinary) ≤ 12.9023395398 * CN N / log N := by
    rw [le_div_iff₀ hl]
    exact (BD10.density_upper hn he (by norm_num [ordinary] : 0.01 ≤ ordinary)
      (by norm_num [ordinary])).trans (mul_le_mul_of_nonneg_right
        (by norm_num [ordinary]) hc.le)
  refine ((mul_le_mul_of_nonneg_left hd (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (mass_le hn) (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num : (1.000000000001:ℝ) * 12.9023395398 ≤ 12.902339539813)
    (P13.hpos (above hn)).le)
  unfold H
  exact le_of_eq (by ring)

theorem singles (hn : threshold ≤ N) (he : Even N) :
    Duo55.singles N ≤ (13.6821527 * 12.902339539813) * H N +
      44.4905661 * totalErr N := by
  linarith only [BE15.singles_upper hn he,scale hn he]

private theorem actual (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ early N)
    {K Y : ℝ} (hk : 0 ≤ K)
    (hm : (∑ t ∈ S.powersetCard 3, BG17.main N t) ≤
      K * (T09.X N * Q11.density (small N ordinary))) (hy : K * 12.902339539813 ≤ Y) :
    (∑ t ∈ S.powersetCard 3, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤
      Y * H N + 3 * totalErr N := by
  have hsub : S.powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs,hc⟩

  refine (BM17.sieve hn he hsub).trans (add_le_add (hm.trans ?_) le_rfl)
  refine (mul_le_mul_of_nonneg_left (scale hn he) hk).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy (P13.hpos (above hn)).le

theorem main000 (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) ≤
      0.00160892336601 * (T09.X N * Q11.density (small N ordinary)) := by
  refine main_le hn he (cover000 hn) ?_
  have h := (Rat.cast_le (K := ℝ)).mpr numeric000
  norm_num at h ⊢
  exact h

theorem main_all (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, BG17.main N t) ≤
      0.02516409019738 * (T09.X N * Q11.density (small N ordinary)) := by
  refine main_le hn he (coverAll hn) ?_
  have h := (Rat.cast_le (K := ℝ)).mpr numericAll
  norm_num at h ⊢
  exact h

theorem explicit000 (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.020758875562 * H N + 3 * totalErr N := by
  rw [Base58.triples,BM17.anchor_eq]
  exact actual hn he (Article169.BN17.first_sub N) (by norm_num)
    (main000 hn he) (by norm_num)

theorem explicit_all (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.324675635938 * H N + 3 * totalErr N := by
  rw [BG17.moments_eq hn]
  exact actual hn he (Subset.refl _) (by norm_num) (main_all hn he) (by norm_num)

theorem bound000 (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Base58.triples N ≤ 0.020758875563 * H N := by
  linarith only [explicit000 hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.324675635939 * H N := by
  linarith only [explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

open private Article169.R64A10.shared Article169.R64A10.balance from R64A10
open private Article169.BQ12.incl from Route60.Q12

theorem net (hn : threshold ≤ N) (he : Even N) :
    6.6742781545602800660 * H N - 250 * totalErr N ≤ BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn,Pool64.first_cross,Pool60.second]
  have hm := R64A02.moments hn
  rw [Pool64.first_cross,Pool60.second] at hm
  linarith only [hm, BP08.explicit_lower hn he, BQ11.explicit_one hn he,
    BQ11.explicit_two hn he, Rect64.pair11 hn he, Rect64.pair12 hn he,
    Rect64.pair22 hn he, explicit000 hn he, explicit_all hn he,
    P13.hpos (above hn), show 0 ≤ totalErr N by unfold totalErr; positivity]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.150126598877 * H N + 5.3207547 * Third58.refund N <
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [Integrated56.root hn he hb,
    singles hn he, net hn he,
    explicit000 hn he, Band55.small_error hn hb, P13.hpos (above hn)]

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.150126598877 * H N < sumAP N (small N ordinary) (Joint.combined N) := by
  have h : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith only [full hn he hb,h]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.788681815056 := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  unfold R
  linarith only [lower hn he hb,P13.hpos (above hn)]

theorem gap_with_credit (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      sumAP N (small N ordinary) (Joint.combined N) +
      (∑ p ∈ V20.survivors N \ Angle.live N, R64A10.reserve N p) < 110.406981644323 * H N := by
  have hr := sum_sdiff (f := R64A10.reserve N) (Article169.BQ12.incl hn)
  have hm := Article169.R64A10.balance hn
  rw [Pool64.first_cross,Pool60.second] at hm
  rw [← BP16.ledger hn,R64A01.price hn,Pool64.first_cross,Pool60.second]
  linarith only [Article169.R64A10.shared hn he,hr,hm,Integrated56.root hn he hb,
    singles hn he,
    BP08.explicit_lower hn he,BQ11.explicit_one hn he,BQ11.explicit_two hn he,
    Rect64.pair11 hn he,Rect64.pair12 hn he,Rect64.pair22 hn he,
    explicit000 hn he,explicit_all hn he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- Increment in the R64 balance, retaining the actual third-order refund. -/
theorem improvement (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Budget64.available N + 0.000167893011 < Budget64.balance N := by
  have hp := P13.hpos (above hn)
  have hh : 62.150126598877 + 5.3207547 * Third58.refund N / H N < Budget64.S N / H N := by
    rw [lt_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    exact full hn he hb
  unfold Budget64.available Budget64.balance Budget64.rowFee
  linarith only [hh]

/-- BP17's full third moment, with no extra analytic input. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.324675635939 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact bound hn he hb

/-- Consequences for the same signed ledger as Pool64. -/
theorem ledger : ∀ᶠ N : ℕ in atTop, Even N →
    Base58.triples N ≤ 0.020758875563 * H N ∧
    62.150126598877 * H N + 5.3207547 * Third58.refund N < Budget64.S N ∧
    Joint.Pooled N 1.788681815056 ∧
    Budget64.available N + 0.000167893011 < Budget64.balance N ∧
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N -
      Budget64.S N + (∑ p ∈ V20.survivors N \ Angle.live N, R64A10.reserve N p) <
        110.406981644323 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨bound000 hn he hb, full hn he hb, pooled hn he hb, improvement hn he hb,
    gap_with_credit hn he hb⟩

#print axioms scale
#print axioms main_all
#print axioms explicit_all
#print axioms main
#print axioms full
#print axioms gap_with_credit
#print axioms ledger
end Article169.R66A10
