import Route59.Base59
import Route58.N16

/-! Lower sieve for the 00 moment. On each of 81 rectangles we charge the
deficit from 0.961, interpolating in the two actual logarithmic prime sizes.
All vertex, sign and integration certificates are checked over the rationals. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.BP08
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN08.tangent from Route58.N08
open private Article169.BM17.in_early from Route57.M17
open private Article169.BF15.local_nonneg from Route56.F15
attribute [local irreducible] Mertens52.eps

variable {N p q i j : ℕ}

/-- A secant for the deficit follows by comparing the concave logarithm
with the convex product of two decreasing affine functions. -/
private def good (a v : ℝ) : Prop :=
  3 ≤ a ∧ a ≤ 4 ∧ a * (0.961 + 1/10^10 - v) ≤ 3.5621447 * log (a-1)

private theorem segment {r u l m b : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) (hb : u ≤ b)
    (ha : good r l) (hz : good (r - 11.49*b) (l + m*b)) :
    good (r - 11.49*u) (l + m*u) := by
  rcases (hu.trans hb).eq_or_lt with h | h
  · rw [show u = 0 by linarith only [hu,hb,h], mul_zero, mul_zero, sub_zero, add_zero]
    exact ha
  obtain ⟨hr,hr',ha⟩ := ha
  obtain ⟨hs,_,hz⟩ := hz
  have ht : 3 ≤ r - 11.49*u := by linarith only [hb,hs]
  refine ⟨ht, by linarith only [hu,hr'], ?_⟩
  have hp : 0 < r - 11.49*u - 1 := by linarith only [ht]
  have hl : (b-u)*log (r-1) + u*log (r-11.49*b-1) ≤ b*log (r-11.49*u-1) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left
      (Article169.BN08.tangent hp (by linarith only [hr] : 0 < r-1)) (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left
        (Article169.BN08.tangent hp (by linarith only [hs] : 0 < r-11.49*b-1)) hu]
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left hz hu,hl,
    mul_nonneg (mul_nonneg (mul_nonneg hm hu) (sub_nonneg.mpr hb)) h.le]

private def logFloor (a : ℚ) : ℚ :=
  let x := (a-3)/(a+1)
  0.693147180 + 2*(x + x^3/3 + x^5/5 + x^7/7 + x^9/9 + x^11/11)

private theorem log_lower {a : ℚ} (ha : 3 ≤ (a:ℝ)) : (logFloor a : ℝ) ≤ log ((a:ℝ)-1) := by
  let x : ℝ := (a-3 : ℝ)/(a+1)
  have hd : 0 < (a:ℝ)+1 := by linarith
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) hd.le
  have hx' : x < 1 := (div_lt_one hd).mpr (by linarith)
  have he : (1+x)/(1-x) = ((a:ℝ)-1)/2 := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  have hl := Real.sum_range_le_log_div hx hx' 6
  rw [he, log_div (by linarith only [ha]) (by norm_num)] at hl
  norm_num [sum_range_succ] at hl
  unfold logFloor
  dsimp only
  push_cast
  unfold x at hl
  linarith only [hl,log_two_gt_d9]

private def edge (i : ℕ) : ℚ :=
  ([100/1149,0.089,0.091,0.093,0.095,0.097,0.099,0.101,0.103,0.105] : List ℚ).getD i 0
private def spanQ (i : ℕ) := edge (i+1) - edge i
private def start (i j : ℕ) := (0.499899 - edge i - edge j)*1149/100
private def stepQ (i : ℕ) := (1149/100:ℚ) * spanQ i

-- Outward-rounded deficits in billionths. The vertex inequalities certify each entry.
private def A (i j : ℕ) : ℚ :=
  ((([
    [627628,2713135,4927044,7238941,9651897,12169092,14793820,17529496,20379656,23347971],
    [2713135,4890630,7200925,9612229,12127720,14750690,17484551,20332840,23299222,26387499],
    [4927044,7200925,9612229,12127720,14750690,17484551,20332840,23299222,26387499,29601613],
    [7238941,9612229,12127720,14750690,17484551,20332840,23299222,26387499,29601613,32945654],
    [9651897,12127720,14750690,17484551,20332840,23299222,26387499,29601613,32945654,36423866],
    [12169092,14750690,17484551,20332840,23299222,26387499,29601613,32945654,36423866,40040654],
    [14793820,17484551,20332840,23299222,26387499,29601613,32945654,36423866,40040654,43800590],
    [17529496,20332840,23299222,26387499,29601613,32945654,36423866,40040654,43800590,47708424],
    [20379656,23299222,26387499,29601613,32945654,36423866,40040654,43800590,47708424,51769087],
    [23347971,26387499,29601613,32945654,36423866,40040654,43800590,47708424,51769087,55987705]
  ] : List (List ℕ)).getD i []).getD j 0 : ℚ) / 10^9

private def B (i j : ℕ) := (A (i+1) j - A i j)/spanQ i
private def C (i j : ℕ) := (A i (j+1) - A i j)/spanQ j
private def D (i j : ℕ) :=
  (A (i+1) (j+1) - A (i+1) j - A i (j+1) + A i j)/(spanQ i * spanQ j)

private theorem vertices : ∀ i ∈ range 10, ∀ j ∈ range 10,
    3 ≤ start i j ∧ start i j ≤ 4 ∧
    start i j * (0.961 + 1/10^10 - A i j) ≤ 3.5621447 * logFloor (start i j) := by
  decide +kernel

private def corner (i j : ℕ) (a v : ℚ) : Prop :=
  2 ≤ a ∧ i < 10 ∧ j < 10 ∧ a = start i j ∧ A i j ≤ v
private instance (i j : ℕ) (a v : ℚ) : Decidable (corner i j a v) := by
  unfold corner
  infer_instance

private theorem table : ∀ i ∈ range 9, ∀ j ∈ range 9,
    0 ≤ A i j ∧ 0 ≤ B i j ∧ 0 ≤ C i j ∧ 0 ≤ D i j ∧
    corner i j (start i j) (A i j) ∧
    corner (i+1) j (start i j - stepQ i) (A i j + B i j * spanQ i) ∧
    corner i (j+1) (start i j - stepQ j) (A i j + C i j * spanQ j) ∧
    corner (i+1) (j+1) (start i j - stepQ i - stepQ j)
      (A i j + B i j * spanQ i + (C i j + D i j * spanQ i) * spanQ j) := by
  decide +kernel

private theorem corner_le {a v : ℚ} (h : corner i j a v) : good (a:ℝ) (v:ℝ) := by
  obtain ⟨_,hi,hj,rfl,hv⟩ := h
  obtain ⟨hl,hu,hd⟩ := vertices i (mem_range.mpr hi) j (mem_range.mpr hj)
  have h3 : 3 ≤ (start i j:ℝ) := by exact_mod_cast hl
  refine ⟨h3,by exact_mod_cast hu,?_⟩
  have h' := (Rat.cast_le (K := ℝ)).mpr hd
  push_cast at h'
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl ((Rat.cast_le (K := ℝ)).mpr hv)) (by linarith only [h3])) ?_
  exact h'.trans (mul_le_mul_of_nonneg_left (log_lower h3) (by norm_num))

private def plane (i j : ℕ) (x y : ℝ) :=
  (A i j:ℝ) + (B i j:ℝ)*x + ((C i j:ℝ) + (D i j:ℝ)*x)*y

private theorem interpolate (hi : i < 9) (hj : j < 9) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ spanQ i) (hy : 0 ≤ y) (hy' : y ≤ spanQ j) :
    good ((start i j:ℝ) - 11.49*x - 11.49*y) (plane i j x y) := by
  obtain ⟨_,hb,hc,hd,h00,h10,h01,h11⟩ := table i (mem_range.mpr hi) j (mem_range.mpr hj)
  have b := (Rat.cast_le (K := ℝ)).mpr hb
  have c := (Rat.cast_le (K := ℝ)).mpr hc
  have d := (Rat.cast_le (K := ℝ)).mpr hd
  have h₀ := corner_le h00
  have h₁ := corner_le h10
  have h₂ := corner_le h01
  have h₃ := corner_le h11
  unfold stepQ at h₁ h₂ h₃
  push_cast at b c d h₁ h₂ h₃
  rw [show (1149:ℝ)/100 = 11.49 by norm_num] at h₁ h₂ h₃
  refine segment (b := (spanQ j:ℝ)) (m := (C i j:ℝ) + (D i j:ℝ)*x)
    (l := (A i j:ℝ) + (B i j:ℝ)*x) (by positivity) hy hy' (segment b hx hx' h₀ h₁) ?_
  rw [sub_right_comm, show (A i j:ℝ) + B i j*x + (C i j + (D i j:ℝ)*x)*(spanQ j:ℝ) =
    (A i j:ℝ) + C i j*(spanQ j:ℝ) + (B i j + (D i j:ℝ)*(spanQ j:ℝ))*x by ring]
  refine segment (add_nonneg b (mul_nonneg d (hy.trans hy'))) hx hx' h₂ ?_
  rw [sub_right_comm, show (A i j:ℝ) + C i j*(spanQ j:ℝ) +
      (B i j + (D i j:ℝ)*(spanQ j:ℝ))*(spanQ i:ℝ) =
      (A i j:ℝ) + B i j*(spanQ i:ℝ) + (C i j + (D i j:ℝ)*(spanQ i:ℝ))*(spanQ j:ℝ) by ring]
  exact h₃

private def tile (N i : ℕ) :=
  (primes (Cut.z N (edge (i+1))) \ primes (Cut.z N (edge i))).filter fun p => ¬ p ∣ N

private theorem endpoints (hi : i < 9) :
    0.01 ≤ (edge i : ℝ) ∧ (edge i : ℝ) ≤ edge (i+1) ∧ (edge (i+1) : ℝ) ≤ 1 ∧
    Range52.edge 0 ≤ edge i ∧ (edge (i+1) : ℝ) ≤ Range52.edge (0+1) := by
  have h : ∀ i ∈ range 9, (0.01:ℚ) ≤ edge i ∧ edge i ≤ edge (i+1) ∧ edge (i+1) ≤ 1 ∧
      Tables.edges.getD 0 0 ≤ edge i ∧ edge (i+1) ≤ Tables.edges.getD (0+1) 0 := by
    decide +kernel
  have t := h _ (mem_range.mpr hi)
  unfold Range52.edge
  rw [show (0.01:ℝ) = ((0.01:ℚ):ℝ) by norm_num]
  exact_mod_cast t

private theorem tile_band (hn : threshold ≤ N) (hi : i < 9) :
    tile N i ⊆ J12a.band N 0 := by
  rw [BD11.band_eq hn (by decide : 0 < 16)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  obtain ⟨_,_,_,hl,hu⟩ := endpoints hi
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr (hz hu) h,fun h' => g (hpr (hz hl) h')⟩,hd⟩

private theorem tile_early (hn : threshold ≤ N) (hi : i < 9) :
    tile N i ⊆ Duo55.early N := by
  intro p hp
  exact Article169.BM17.in_early (tile_band hn hi hp)

private theorem covers (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) :
    ∃ i ∈ range 9, p ∈ tile N i := by
  rw [BD11.band_eq hn (by decide)] at hp
  obtain ⟨hh,hd⟩ := mem_filter.mp hp
  obtain ⟨hu,hl⟩ := mem_sdiff.mp hh
  have aux (k : ℕ) (hk : p ∈ primes (Cut.z N (edge k))) : ∃ i ∈ range k, p ∈ tile N i := by
    induction k with
    | zero => exact (hl hk).elim
    | succ k ih =>
      by_cases h : p ∈ primes (Cut.z N (edge k))
      · obtain ⟨i,hi,hp'⟩ := ih h
        exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hp'⟩
      · exact ⟨k,mem_range.mpr (Nat.lt_succ_self _),mem_filter.mpr ⟨mem_sdiff.mpr ⟨hk,h⟩,hd⟩⟩
  rw [show Range52.edge (0+1) = (edge 9:ℝ) by
    norm_num [Range52.edge,Tables.edges,edge,List.getD]] at hu
  exact aux 9 hu

private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (hi : i < 9) (hp : p ∈ tile N i) :
    0 ≤ gap N i p ∧ gap N i p ≤ spanQ i := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hpr := (BD05.early_prime N p (tile_early hn hi hp))
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hp0 : Cut.z N ((edge i)) ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold gap spanQ
  rw [Rat.cast_sub, sub_le_sub_iff_right,sub_nonneg,le_div_iff₀ hl,div_le_iff₀ hl,
    ← log_rpow h0, ← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hp0),
    log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le⟩

/-- The first logarithmic moment has the length of the band as its main term. -/
private theorem moment (hn : threshold ≤ N) (hi : i < 9) :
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

private def width (i : ℕ) : ℚ :=
  (([22358183,22223137,21739987,21277399,20834087,20408872,20000667,19608472,19231362] : List ℕ).getD i 0 : ℚ) / 10^9

private def minor (x : ℚ) : ℚ := ∑ j ∈ range 10, x^j / (j.factorial : ℚ)

private theorem certified : ∀ j ∈ range 9, 0 ≤ width j - 1/10^12 ∧
    edge (j+1) / edge j ≤ minor (width j - 1/10^12) := by
  decide +kernel

/-- Each rational upper bound is certified by a lower Taylor bound for exp. -/
private theorem tile_upper (hn : threshold ≤ N) (hi : i < 9) :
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

private def major (x : ℚ) : ℚ :=
  (∑ j ∈ range 10, x^j / (j.factorial : ℚ)) +
    x^10 * ((10:ℕ)+1:ℚ) / (((10:ℕ).factorial:ℚ) * 10)

private theorem certificate : ∀ j ∈ range 9,
    let x := width j - 2/10^9 + 2/10^12
    0 ≤ x ∧ x ≤ 1 ∧ major x ≤ edge (j+1) / edge j := by
  decide +kernel

/-- The upper and lower numerical estimates use the same table, with
a gap of two billionths in every band. -/
private theorem tile_lower (hn : threshold ≤ N) (hi : i < 9) :
    (width i:ℝ) - 2/10^9 ≤ ∑ p ∈ tile N i, 1/((p:ℝ)-1) := by
  obtain ⟨l,u,h⟩ := certificate i (mem_range.mpr hi)
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  unfold major at h'
  push_cast at l' u' h'
  obtain ⟨ha,hb,hc,_⟩ := endpoints hi
  have ha0 : 0 < (edge i:ℝ) := by linarith
  refine le_trans ?_ (BD11.interval_lower hn ha hb hc)
  rw [le_sub_iff_add_le,le_log_iff_exp_le (div_pos (ha0.trans_le hb) ha0)]
  exact (Real.exp_bound' l' u' (n:=10) (by decide)).trans h'

private def first (N i : ℕ) := ∑ p ∈ tile N i, gap N i p * Z13.a p
private def zero (N i : ℕ) := ∑ p ∈ tile N i, Z13.a p
private def limit (i : ℕ) : ℚ :=
  spanQ i + 1/10^12 - edge i * (width i - 2/10^9)

private theorem moments_bound (hn : threshold ≤ N) (hi : i < 9) :
    0 ≤ zero N i ∧ zero N i ≤ (width i : ℝ) ∧
    0 ≤ first N i ∧ first N i ≤ (limit i : ℝ) := by
  have h0 : ∀ p ∈ tile N i, 0 ≤ Z13.a p := fun p hp =>
    Article169.BF15.local_nonneg (tile_early hn hi hp)
  refine ⟨sum_nonneg h0, tile_upper hn hi, sum_nonneg fun p hp =>
    mul_nonneg (gap_bounds hn hi hp).1 (h0 p hp), ?_⟩
  have h : 0 ≤ (edge i:ℝ) := le_trans (by norm_num : (0:ℝ) ≤ 0.01) (endpoints hi).1
  have ht := sub_le_sub (moment hn hi)
    (mul_le_mul_of_nonneg_left (tile_lower hn hi) h)
  unfold first gap Z13.a limit spanQ
  push_cast
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [mul_one_div]
  exact ht

private theorem pr (hp : p ∈ J12a.band N 0) : p.Prime :=
  BD05.early_prime N p (Article169.BM17.in_early hp)

private theorem pos (hp : p ∈ J12a.band N 0) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (pr hp).one_le))

private def F (N : ℕ) (t : Finset ℕ) :=
  Kernel53.factor false N ordinary (BE07.radius N t)

/-- Interpolate separately in the two logarithmic prime coordinates. -/

private theorem c_lower : 3.5621447 ≤ cBuchstab := by
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721564) 10).trans
    (exp_le_exp.mpr BD10.gamma_lower)
  unfold cBuchstab
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  norm_num [sum_range_succ, Nat.factorial]

private theorem eps_le : 25000 * Mertens52.eps ≤ 1 / 10^10 := by
  rw [S12.preGen_error]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))

private theorem factor (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9)
    (hp : p ∈ tile N i) (hq : q ∈ tile N j) (hne : p ≠ q) :
    0.961 - F N {p,q} ≤ plane i j (gap N i p) (gap N j q) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (pr (tile_band hn hi hp)).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (pr (tile_band hn hj hq)).pos
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  obtain ⟨hx,hx'⟩ := gap_bounds hn hi hp
  obtain ⟨hy,hy'⟩ := gap_bounds hn hj hq
  let a := (start i j:ℝ) - 11.49 * gap N i p - 11.49 * gap N j q
  obtain ⟨h3,h4,hg⟩ := interpolate hi hj hx hx' hy hy'
  change 3 ≤ a at h3
  change a ≤ 4 at h4
  have ha : 0 < a := by linarith only [h3]
  have hs : a ≤
      log (Kernel53.level N ordinary (BE07.radius N {p,q})) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ (log_pos hz)]
    have hr : 0 < BE07.radius N {p,q} := by
      rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul]
      positivity
    refine le_trans ?_ (log_le_log hr (le_max_right _ _))
    rw [BE07.radius, modulus, prod_pair hne, Nat.cast_mul, log_div (by positivity) (by positivity),
      log_mul hp'.ne' hq'.ne', Core53.z, log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    unfold a start gap ordinary
    push_cast
    exact le_of_eq (by field_simp; ring)
  have hf : 0.961 + 1/10^10 - plane i j (gap N i p) (gap N j q) ≤ buchstabf cBuchstab a := by
    rw [buchstabf_eq_on_2_4 _ (show 2 ≤ a by linarith only [h3]) h4,le_div_iff₀ ha,mul_comm]
    exact hg.trans (mul_le_mul_of_nonneg_right c_lower (log_nonneg (by linarith only [h3] :
      1 ≤ a-1)))
  have h := sub_le_sub (hf.trans (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr (ha.trans_le hs)) hs)) eps_le
  rw [sub_le_comm]
  refine le_trans ?_ h
  linarith only

private def piece (N i j : ℕ) (x : ℕ × ℕ) :=
  plane i j (gap N i x.1) (gap N j x.2) * Z13.a x.1 * Z13.a x.2

private def grid := range 9 ×ˢ range 9
private def entry (N : ℕ) (x y : ℕ × ℕ) :=
  if x ∈ tile N y.1 ×ˢ tile N y.2 then piece N y.1 y.2 x else 0
private def weight (N : ℕ) (x : ℕ × ℕ) := ∑ y ∈ grid, entry N x y

private theorem coeffs (hi : i < 9) (hj : j < 9) :
    0 ≤ (A i j:ℝ) ∧ 0 ≤ (B i j:ℝ) ∧
      0 ≤ (C i j:ℝ) ∧ 0 ≤ (D i j:ℝ) := by
  obtain ⟨ha,hb,hc,hd,_⟩ := table i (mem_range.mpr hi) j (mem_range.mpr hj)
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb,
    by exact_mod_cast hc, by exact_mod_cast hd⟩

private theorem entry_nonneg (hn : threshold ≤ N) (x y : ℕ × ℕ) (hy : y ∈ grid) :
    0 ≤ entry N x y := by
  obtain ⟨hi,hj⟩ := mem_product.mp hy
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  unfold entry
  split
  · rename_i hx
    obtain ⟨hp,hq⟩ := mem_product.mp hx
    have hu := (gap_bounds hn hi hp).1
    have hv := (gap_bounds hn hj hq).1
    obtain ⟨ha,hb,hc,hd⟩ := coeffs hi hj
    refine mul_nonneg (mul_nonneg ?_
      (Article169.BF15.local_nonneg (tile_early hn hi hp)))
      (Article169.BF15.local_nonneg (tile_early hn hj hq))
    unfold plane
    positivity
  · exact le_rfl

private def delta (N : ℕ) (t : Finset ℕ) : ℝ :=
  (0.961 - F N t) * (1 / ((modulus t).totient : ℝ))

private theorem point (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0)
    (hq : q ∈ J12a.band N 0) (hne : p ≠ q) : delta N {p,q} ≤ weight N (p,q) := by
  obtain ⟨i,hi,hp'⟩ := covers hn hp
  obtain ⟨j,hj,hq'⟩ := covers hn hq
  have he' := single_le_sum (entry_nonneg hn (p,q))
    (show (i,j) ∈ grid from mem_product.mpr ⟨hi,hj⟩)
  change (if (p,q) ∈ tile N i ×ˢ tile N j then piece N i j (p,q) else 0) ≤ _ at he'
  rw [ite_eq_left (mem_product.mpr ⟨hp',hq'⟩)] at he'
  have hv : 1 / ((modulus {p,q}).totient : ℝ) = Z13.a p * Z13.a q := by
    have hpr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact pr hp
      · exact pr hq
    rw [← Z13.rho_eq hpr, Y05.rho, prod_pair hne]
  refine le_trans ?_ he'
  rw [delta,hv,piece,mul_assoc]
  exact mul_le_mul_of_nonneg_right (factor hn (mem_range.mp hi) (mem_range.mp hj) hp' hq' hne)
    (mul_nonneg (pos hp) (pos hq))

private def budget (i j : ℕ) : ℚ :=
  ((A i j * width i + B i j * limit i) * width j +
    (C i j * width i + D i j * limit i) * limit j)

private theorem rectangle (hn : threshold ≤ N) (hi : i < 9) (hj : j < 9) :
    (∑ q ∈ tile N j, ∑ p ∈ tile N i, piece N i j (p,q)) ≤ (budget i j:ℝ) := by
  have he :
      (∑ q ∈ tile N j, ∑ p ∈ tile N i, piece N i j (p,q)) =
      (((A i j:ℝ)*zero N i + (B i j:ℝ)*first N i)*zero N j +
        ((C i j:ℝ)*zero N i + (D i j:ℝ)*first N i)*first N j) := by
    unfold zero first
    rw [mul_sum (s := tile N j),mul_sum (s := tile N j),← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [mul_sum,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    simp only [piece,plane]
    ring
  rw [he]
  obtain ⟨ha,hb,hc,hd⟩ := coeffs hi hj
  obtain ⟨hi0,hiu,hi1,hiv⟩ := moments_bound hn hi
  obtain ⟨hj0,hju,hj1,hjv⟩ := moments_bound hn hj
  unfold budget
  push_cast
  exact add_le_add
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu ha)
      (mul_le_mul_of_nonneg_left hiv hb)) hju hj0
        (add_nonneg (mul_nonneg ha (hi0.trans hiu)) (mul_nonneg hb (hi1.trans hiv))))
    (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hiu hc)
      (mul_le_mul_of_nonneg_left hiv hd)) hjv hj1
        (add_nonneg (mul_nonneg hc (hi0.trans hiu)) (mul_nonneg hd (hi1.trans hiv))))

/-- The 81 oriented rectangles cover every unordered pair in both directions. -/
private theorem numeric :
    (∑ i ∈ range 9, ∑ j ∈ range 9, budget i j) ≤ (0.000822101126 : ℚ) := by
  decide +kernel

private theorem mass (hn : threshold ≤ N) :
    (∑ x ∈ J12a.band N 0 ×ˢ J12a.band N 0, weight N x) ≤ 0.000822101126 := by
  have h := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at h
  norm_num only [Rat.cast_ofScientific] at h ⊢
  unfold weight grid
  rw [sum_comm, sum_product]
  refine le_trans ?_ h
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  change (∑ x ∈ J12a.band N 0 ×ˢ J12a.band N 0,
    if x ∈ tile N i ×ˢ tile N j then piece N i j x else 0) ≤ _
  have hs : tile N i ×ˢ tile N j ⊆ J12a.band N 0 ×ˢ J12a.band N 0 :=
    fun x hx => mem_product.mpr ⟨tile_band hn (mem_range.mp hi) (mem_product.mp hx).1,
      tile_band hn (mem_range.mp hj) (mem_product.mp hx).2⟩
  rw [← sum_filter, show (J12a.band N 0 ×ˢ J12a.band N 0).filter (· ∈ tile N i ×ˢ tile N j) =
    tile N i ×ˢ tile N j by
      ext x
      rw [mem_filter, and_iff_right_of_imp (fun h => hs h)], sum_product, sum_comm]
  exact rectangle hn (mem_range.mp hi) (mem_range.mp hj)

/-- Both orders occur in the same fiber. The omitted diagonal has nonnegative cost. -/
private theorem ordered (hn : threshold ≤ N) :
    2 * (∑ t ∈ (J12a.band N 0).powersetCard 2, delta N t) ≤ 0.000822101126 := by
  let S := J12a.band N 0 ×ˢ J12a.band N 0
  let g := fun z : ℕ × ℕ => ({z.1,z.2} : Finset ℕ)
  have hz : ∀ z ∈ S, 0 ≤ weight N z := fun z _ => sum_nonneg (entry_nonneg hn z)
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ (J12a.band N 0).powersetCard 2,
    ∑ z ∈ S with g z = t, weight N z) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun z => g z = {p,q}) := by
      intro z hz'
      rcases mem_insert.mp hz' with rfl | hz'
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hz']
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := weight N) sub
      (fun z h _ => hz z (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]), two_mul]
    refine add_le_add (point hn hp hq hpq) ?_
    rw [pair_comm p q]
    exact point hn hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z h _ => hz z h)).trans
      (mass hn)

/-- The lower main term uses the unordered reciprocal mass with its diagonal removed. -/
theorem main00 (hn : threshold ≤ N) (he : Even N) :
    0.21307395496 * H N ≤ ∑ t ∈ (J12a.band N 0).powersetCard 2,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
  have h := ordered hn
  have hl := BD11.pair00 hn
  simp only [delta, sub_mul, sum_sub_distrib, ← mul_sum] at h
  unfold Z10.layer at hl
  have hm : 0.016514366757 ≤ ∑ t ∈ (J12a.band N 0).powersetCard 2,
      F N t * (1 / ((modulus t).totient : ℝ)) := by
    linarith only [h, hl]
  have hx := BG08.base_lower hn he
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num :
    (0.21307395496 : ℝ) ≤ 12.9023388 * 0.016514366757) (P13.hpos (above hn)).le) ?_
  rw [mul_right_comm]
  refine (mul_le_mul hx hm (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by unfold F Ideal53.price; ring

/-- The actual moment with the progression error left explicit. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.21307395496 * H N - 3 * totalErr N ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  have hs : (J12a.band N 0).powersetCard 2 ⊆ Duo55.duo N := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hp => Article169.BM17.in_early (h hp), hc⟩
  have he' : (∑ t ∈ (J12a.band N 0).powersetCard 2, BG08.loss N (BE07.radius N) t) ≤
      3 * totalErr N := by
    rw [show (3 : ℝ) = 1 + 2 by norm_num]
    exact BM17.mixed_abs_sum (D := BE07.radius N) hn (fun _ ht => BD08.fits_some hn (hs ht))
      (fun _ ht => BE07.support hn (hs ht)) false (by norm_num)
      (fun _ _ => BL17.beta_le_two hn he _ _)
  rw [BN08.anchor_eq]
  refine le_trans (sub_le_sub (main00 hn he) he') ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ => le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss, sub_le_comm, abs_sub_comm]
  exact le_abs_self _

/-- Same hypotheses and binomial moment as BN08.lower_strong, with a finer secant bound. -/
theorem lower_strong (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.21307395495 * H N < ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  linarith only [explicit_lower hn he, Band55.small_error hn hb, P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.21307395495 * H N < ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact lower_strong hn he hb

end Article169.BP08
