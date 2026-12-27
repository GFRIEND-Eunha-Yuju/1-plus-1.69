import Bridge65
import Finish64
import Route59.P15

/-! A finer positive quadrature for the 000 and inclusive triple debits of Pool64.
The two debits use the same progression error budget as BP17. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.R66A09
open Finset Filter Real Sift Duo55 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BN17.first_sub Article169.BN17.ap_nonneg
  from Route58.N17
open private Article169.BP17.axis Article169.BP17.size_bounds from Route59.P17
open private Article169.BL01.split_mass from Route55.L01
open private Article169.R64A10.shared Article169.R64A10.balance from R64A10
open private Article169.BQ12.incl from Route60.Q12
attribute [local irreducible] Mertens52.eps
variable {N p q r n i : ℕ} {S : Finset ℕ}

-- All edges except the two outer ones lie on the same arithmetic progression.
private def edge (i : ℕ) : ℚ :=
  if i = 0 then 100/1149 else if i = 32 then 0.1345 else (174 + 3 * (i : ℚ)) / 2000

private def spanQ (i : ℕ) := edge (i+1) - edge i

-- The table entries bound log (edge (i+1) / edge i) + 10⁻¹² from above.
-- Both directions needed below are certified by exponential bounds in Lean.
private def width (i : ℕ) : ℚ :=
  (([16724364894, 16807118318, 16529301953, 16260520873, 16000341348, 15748356970,
    15504186537, 15267472132, 15037877366, 14815085787, 14598799423, 14388737454,
    14184634993, 13986241976, 13793322134, 13605652057, 13423020334, 13245226752,
    13072081569, 12903404837, 12739025779, 12578782208, 12422520000, 12270092593,
    12121360534, 11976191048, 11834457649, 11696039765, 11560822403, 11428695825,
    11299555255, 7462721203] : List ℕ).getD i 0 : ℚ) / 10^12

private def limit (i : ℕ) : ℚ := spanQ i + 1/10^12 - edge i * (width i - 4/10^12)

private def hiWt (i : ℕ) : ℚ := limit i / spanQ i
private def loWt (i : ℕ) : ℚ := width i - hiWt i
private def node (i : ℕ) : ℝ := edge i
private def quad (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range n, ((loWt i : ℝ) * f (node i) + (hiWt i : ℝ) * f (node (i+1)))

private def quadQ (n : ℕ) (f : ℚ → ℚ) : ℚ :=
  ∑ i ∈ range n, (loWt i * f (edge i) + hiWt i * f (edge (i+1)))
private def valueQ (n : ℕ) : ℚ :=
  quadQ n fun x ↦ quadQ n fun y ↦ quadQ n fun z ↦
    3.5621452 * (100/1149) / (0.499899 - (x+y+z)) + 1/10^16

-- Merge the contributions at common endpoints before evaluating triples.
private def folded (m : ℕ) (f : ℚ → ℚ) : ℚ :=
  loWt 0 * f (edge 0) +
    (∑ i ∈ range m, (hiWt i + loWt (i+1)) * f (edge (i+1))) +
    hiWt m * f (edge (m+1))

private theorem fold_eq (m : ℕ) (f : ℚ → ℚ) : quadQ (m+1) f = folded m f := by
  unfold quadQ folded
  rw [sum_add_distrib, sum_range_succ' (fun i ↦ loWt i * f (edge i)),
    sum_range_succ (fun i ↦ hiWt i * f (edge (i+1)))]
  simp only [add_mul, sum_add_distrib]
  ring

private def foldedValue (m : ℕ) : ℚ :=
  folded m fun x ↦ folded m fun y ↦ folded m fun z ↦
    3.5621452 * (100/1149) / (0.499899 - (x+y+z)) + 1/10^16

private theorem folded_eq (m : ℕ) : valueQ (m+1) = foldedValue m := by
  unfold valueQ foldedValue
  simp only [fold_eq]

private theorem numeric000 : valueQ 12 ≤ 6 * 0.0016089591193098 := by
  rw [folded_eq 11]
  decide +kernel

private theorem numericAll : valueQ 32 ≤ 6 * 0.0251650089646623 := by
  rw [folded_eq 31]
  decide +kernel

private theorem weights (hi : i < 32) :
    0 < (spanQ i : ℝ) ∧ 0 ≤ (loWt i : ℝ) ∧ 0 ≤ (hiWt i : ℝ) ∧
    node i ≤ 0.1345 ∧ node (i+1) ≤ 0.1345 := by
  have h : ∀ j ∈ range 32, 0 < spanQ j ∧ 0 ≤ loWt j ∧ 0 ≤ hiWt j ∧
      edge j ≤ 0.1345 ∧ edge (j+1) ≤ 0.1345 := by decide +kernel
  unfold node
  rw [show (0.1345:ℝ) = ((0.1345:ℚ):ℝ) by norm_num]
  exact_mod_cast h i (mem_range.mpr hi)

private def tile (N i : ℕ) :=
  (primes (Cut.z N (edge (i+1))) \ primes (Cut.z N (edge i))).filter fun p => ¬ p ∣ N

private theorem endpoints (hi : i < 32) :
    0.01 ≤ (edge i : ℝ) ∧ (edge i : ℝ) ≤ edge (i+1) ∧ (edge (i+1) : ℝ) ≤ 1 := by
  have h : ∀ j ∈ range 32, (0.01:ℚ) ≤ edge j ∧ edge j ≤ edge (j+1) ∧ edge (j+1) ≤ 1 := by
    decide +kernel
  rw [show (0.01:ℝ) = ((0.01:ℚ):ℝ) by norm_num]
  exact_mod_cast h _ (mem_range.mpr hi)

private theorem tile_nonneg (hp : p ∈ tile N i) : 0 ≤ Z13.a p := by
  have h : p.Prime := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast h.one_le))

private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (_hi : i < 32) (hp : p ∈ tile N i) :
    0 ≤ gap N i p ∧ gap N i p ≤ spanQ i := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hpr : p.Prime := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hp0 : Cut.z N ((edge i)) ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold gap spanQ
  rw [Rat.cast_sub, sub_le_sub_iff_right,sub_nonneg,le_div_iff₀ hl,div_le_iff₀ hl,
    ← log_rpow h0, ← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hp0),
    log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le⟩

-- First logarithmic moment, by the two prime prefixes as in Route58.N05.
private theorem moment (hn : threshold ≤ N) (hi : i < 32) :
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

private theorem certified : ∀ j ∈ range 32, 0 ≤ width j - 1/10^12 ∧
    edge (j+1) / edge j ≤ minor (width j - 1/10^12) := by
  decide +kernel

/-- Each rational upper bound is certified by a lower Taylor bound for exp. -/
private theorem tile_upper (hn : threshold ≤ N) (hi : i < 32) :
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

private theorem certificate : ∀ j ∈ range 32,
    let x := width j - 4/10^12 + 2/10^12
    0 ≤ x ∧ x ≤ 1 ∧ expMajor x ≤ edge (j+1) / edge j := by
  decide +kernel

/-- The two mass certificates differ by four trillionths on each window. -/
private theorem tile_lower (hn : threshold ≤ N) (hi : i < 32) :
    (width i:ℝ) - 4/10^12 ≤ ∑ p ∈ tile N i, 1/((p:ℝ)-1) := by
  obtain ⟨l,u,h⟩ := certificate i (mem_range.mpr hi)
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  unfold expMajor at h'
  push_cast at l' u' h'
  obtain ⟨ha,hb,hc⟩ := endpoints hi
  have ha0 : 0 < (edge i:ℝ) := by linarith
  refine le_trans ?_ (BD11.interval_lower hn ha hb hc)
  rw [le_sub_iff_add_le,le_log_iff_exp_le (div_pos (ha0.trans_le hb) ha0)]
  exact (Real.exp_bound' l' u' (n:=10) (by decide)).trans h'

private def first (N i : ℕ) := ∑ p ∈ tile N i, gap N i p * Z13.a p
private def zero (N i : ℕ) := ∑ p ∈ tile N i, Z13.a p
private theorem moments_bound (hn : threshold ≤ N) (hi : i < 32) :
    0 ≤ zero N i ∧ zero N i ≤ (width i : ℝ) ∧
    0 ≤ first N i ∧ first N i ≤ (limit i : ℝ) := by
  have h0 : ∀ p ∈ tile N i, 0 ≤ Z13.a p := fun p hp =>
    tile_nonneg hp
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

-- A transition from absence to presence suffices. There is no rounding
-- assumption on the integer cutoffs and no primality assumption on their endpoints.
private theorem crossing {a : ℕ → Prop} (h0 : ¬ a 0) (hn : a n) :
    ∃ i ∈ range n, a (i+1) ∧ ¬ a i := by
  induction n with
  | zero => exact (h0 hn).elim
  | succ n ih =>
    by_cases h : a n
    · obtain ⟨i,hi,hp⟩ := ih h
      exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hp⟩
    · exact ⟨n,mem_range.mpr (Nat.lt_succ_self n),hn,h⟩

private def Cover (N : ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  n ≤ 32 ∧ S ⊆ early N ∧ ∀ p ∈ S, ∃ i ∈ range n, p ∈ tile N i

private theorem cover000 (hn : threshold ≤ N) : Cover N (J12a.band N 0) 12 := by
  refine ⟨by decide, Article169.BN17.first_sub N, fun p hp ↦ ?_⟩
  rw [BD11.band_eq hn (by decide : 0 < 16)] at hp
  have e0 : Range52.edge 0 = (edge 0 : ℝ) := by
    unfold Range52.edge
    exact congrArg Rat.cast (show Tables.edges.getD 0 0 = edge 0 by decide +kernel)
  have e1 : Range52.edge (0+1) = (edge 12 : ℝ) := by
    unfold Range52.edge
    exact congrArg Rat.cast (show Tables.edges.getD (0+1) 0 = edge 12 by decide +kernel)
  rw [e0,e1] at hp
  obtain ⟨h,hd⟩ := mem_filter.mp hp
  obtain ⟨hu,hl⟩ := mem_sdiff.mp h
  obtain ⟨i,hi,ht⟩ := crossing (a := fun j ↦ p ∈ primes (Cut.z N (edge j))) (n := 12) hl hu
  exact ⟨i,hi,mem_filter.mpr ⟨mem_sdiff.mpr ht,hd⟩⟩

private theorem coverAll (hn : threshold ≤ N) : Cover N (early N) 32 := by
  refine ⟨le_rfl, Subset.refl _, fun p hp ↦ ?_⟩
  obtain ⟨hlate,hd⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hp',hl,_⟩ := F18.mem_late.mp hlate
  have h0 : ¬ p ∈ primes (Cut.z N (edge 0)) := by
    rw [show (edge 0 : ℝ) = ordinary by norm_num [edge, ordinary]]
    exact fun h ↦ hl.not_gt (mem_range.mp (mem_filter.mp h).1)
  have h1 : p ∈ primes (Cut.z N (edge 32)) := by
    rw [show (edge 32 : ℝ) = 0.1345 by norm_num [edge]]
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (BD06.label hn hp)),hp'⟩
  obtain ⟨i,hi,ht⟩ := crossing (a := fun j ↦ p ∈ primes (Cut.z N (edge j))) (n := 32) h0 h1
  exact ⟨i,hi,mem_filter.mpr ⟨mem_sdiff.mpr ht,hd⟩⟩

private def c : ℝ := 3.5621452 * ordinary
private def F (x y z : ℝ) := c / (0.499899 - (x+y+z)) + 1/10^16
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

private theorem window (hn : threshold ≤ N) (hi : i < 32) {x y : ℝ}
    (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) :
    Article169.BP17.axis N (tile N i) (F x y) ≤
      (loWt i : ℝ) * F x y (node i) + (hiWt i : ℝ) * F x y (node (i+1)) := by
  obtain ⟨hs,_,_,ha,hb⟩ := weights hi
  have sp : (spanQ i : ℝ) = node (i+1) - node i := by simp only [spanQ,node,Rat.cast_sub]
  obtain ⟨m,hm,he,h⟩ := secant hx hy hb (show node i ≤ node (i+1) from
    sub_nonneg.mp (sp ▸ hs.le))
  obtain ⟨_,h0,_,h1⟩ := moments_bound hn hi
  calc
    _ ≤ F x y (node i) * zero N i + m * first N i := by
      unfold Article169.BP17.axis zero first
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl,hu⟩ := gap_bounds hn hi hp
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

private theorem axis_le (hn : threshold ≤ N) (hs : Cover N S n)
    {x y : ℝ} (hx : x ≤ 0.1345) (hy : y ≤ 0.1345) :
    Article169.BP17.axis N S (F x y) ≤ quad n (F x y) := by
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
        (fun p hp _ ↦ mul_nonneg (f_nonneg hx hy (by
          obtain ⟨_,_,_,_,hu⟩ := weights hi'
          have ht := (gap_bounds hn hi' hp).2
          unfold gap spanQ at ht
          rw [Rat.cast_sub] at ht
          exact (sub_le_sub_iff_right _).mp ht |>.trans hu)) (tile_nonneg hp))

private theorem axis_mono (hs : Cover N S n) (hn : threshold ≤ N) {f g : ℝ → ℝ}
    (h : ∀ x, x ≤ 0.1345 → f x ≤ g x) : Article169.BP17.axis N S f ≤ Article169.BP17.axis N S g :=
  sum_le_sum fun _ hp ↦ mul_le_mul_of_nonneg_right
    (h _ (Article169.BP17.size_bounds hn (hs.2.1 hp)).2) (Article169.BN17.ap_nonneg (hs.2.1 hp))

private theorem quad_mono (hn : n ≤ 32) {f g : ℝ → ℝ}
    (h : ∀ x, x ≤ 0.1345 → f x ≤ g x) : quad n f ≤ quad n g := by
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨_,hl,hu,ha,hb⟩ := weights ((mem_range.mp hi).trans_le hn)
  exact add_le_add (mul_le_mul_of_nonneg_left (h _ ha) hl)
    (mul_le_mul_of_nonneg_left (h _ hb) hu)

private theorem exchange (N : ℕ) (S : Finset ℕ) (n : ℕ) (f : ℝ → ℝ → ℝ) :
    Article169.BP17.axis N S (fun x ↦ quad n (f x)) =
      quad n (fun y ↦ Article169.BP17.axis N S (fun x ↦ f x y)) := by
  unfold Article169.BP17.axis quad
  simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
  rw [sum_comm]

private theorem integrated (hn : threshold ≤ N) (hs : Cover N S n) :
    Article169.BP17.axis N S (fun x ↦ Article169.BP17.axis N S (fun y ↦
      Article169.BP17.axis N S (F x y))) ≤ (valueQ n : ℝ) := by
  have flip (x y z : ℝ) : F x y z = F x z y := by unfold F; rw [add_right_comm x y z]
  have turn (x y z : ℝ) : F x y z = F z x y := by
    unfold F
    rw [add_comm (x+y) z, ← add_assoc]
  calc
    _ ≤ Article169.BP17.axis N S (fun x ↦ Article169.BP17.axis N S (fun y ↦ quad n (F x y))) :=
      axis_mono hs hn fun x hx ↦ axis_mono hs hn fun y hy ↦ axis_le hn hs hx hy
    _ ≤ Article169.BP17.axis N S (fun x ↦ quad n (fun z ↦ quad n (F x z))) := by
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

-- As in BL07, using the sharper error from S12 before applying BP15.
private theorem ordinary_le {D a s y : ℝ} (hn : threshold ≤ N) (hD : (N:ℝ)^a ≤ D)
    (hs : 0 < s) (hsa : s * ordinary ≤ a) (hF : buchstabF cBuchstab s ≤ y) :
    Kernel53.factor true N ordinary D ≤ y + 1/10^16 := by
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
  have he : 25000 * Mertens52.eps ≤ 1 / 10^16 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 9995))
  exact add_le_add (h.trans hF) he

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

/-- The product-grid contribution of triples with at least one repeated prime,
including triples where all three primes agree. Each ordered triple is counted once. -/
def diagonal (N : ℕ) (S : Finset ℕ) : ℝ :=
  (∑ z ∈ S ×ˢ S ×ˢ S, if z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2 then 0
    else T09.X N * Q11.density (small N ordinary) * major N z) / 6

private theorem weight_nonneg (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ early N)
    (z : BG17.Triple) (hz : z ∈ S ×ˢ S ×ˢ S) :
    0 ≤ T09.X N * Q11.density (small N ordinary) * major N z := by
  rcases z with ⟨p,q,r⟩
  simp only [mem_product] at hz
  obtain ⟨hp,hq,hr⟩ := hz
  have h (t : ℕ) (ht : t ∈ S) := (Article169.BP17.size_bounds hn (hs ht)).2
  have a (t : ℕ) (ht : t ∈ S) := Article169.BN17.ap_nonneg (hs ht)
  exact mul_nonneg (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
    (mul_nonneg (mul_nonneg (mul_nonneg
      (f_nonneg (h p hp) (h q hq) (h r hr)) (a p hp)) (a q hq)) (a r hr))

theorem diagonal_nonneg (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ early N) :
    0 ≤ diagonal N S := by
  exact div_nonneg (sum_nonneg fun z hz ↦
    ite_nonneg le_rfl (weight_nonneg hn he hs z hz)) (by norm_num)

private theorem main_le (hn : threshold ≤ N) (he : Even N) (hs : Cover N S n)
    {K : ℝ} (hk : (valueQ n:ℝ) ≤ 6*K) :
    (∑ t ∈ S.powersetCard 3, BG17.main N t) + diagonal N S ≤
      K * (T09.X N * Q11.density (small N ordinary)) := by
  let X := T09.X N * Q11.density (small N ordinary)
  let free (z : BG17.Triple) := z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2
  let price (z : BG17.Triple) := if free z then X * major N z else 0
  have hX : 0 ≤ X := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h := BG17.ordered S (BG17.main N) price
    (fun z hz ↦ ite_nonneg (weight_nonneg hn he hs.2.1 z hz) le_rfl)
    (by
      intro p hp q hq r hr hpq hpr hqr
      have hfree : free (p,q,r) := ⟨hpq,hpr,hqr⟩
      rw [show price (p,q,r) = X * major N (p,q,r) from ite_eq_left hfree]
      exact BG17.price_le he (hs.2.1 hp) (hs.2.1 hq) (hs.2.1 hr) hpq hpr hqr
        (factor hn (hs.2.1 hp) (hs.2.1 hq) (hs.2.1 hr) hpq hpr hqr))
  have hd : (∑ z ∈ S ×ˢ S ×ˢ S, price z) + 6 * diagonal N S =
      X * ∑ z ∈ S ×ˢ S ×ˢ S, major N z := by
    unfold diagonal
    rw [show ∀ x : ℝ, 6 * (x/6) = x by intro x; ring,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun z _ ↦ ?_
    change price z + (if free z then 0 else X * major N z) = _
    by_cases hz : free z <;> simp [price,hz]
  have hi : (∑ z ∈ S ×ˢ S ×ˢ S, major N z) ≤ 6*K := by
    refine le_trans (le_of_eq ?_) ((integrated hn hs).trans hk)
    simp only [sum_product,Article169.BP17.axis,sum_mul]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [major]
    ring
  change _ ≤ K * X
  linarith only [h,hd,mul_le_mul_of_nonneg_left hi hX]

-- Re-evaluate the split of BL01 with the full logarithmic threshold.
private theorem cutoff (hn : threshold ≤ N) :
    0.99999999999999999 * log N ≤ log ((N : ℝ) / (log N)^2) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have h := log_le_sub_one_of_pos (show 0 < log N / 1000000000000000000 by positivity)
  rw [log_div hl.ne' (by norm_num)] at h
  rw [log_div hN.ne' (by positivity), log_pow, Nat.cast_ofNat]
  linarith only [h, K15.huge hn, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000000000000000000)]

/-- Explicit upper bound from the project threshold onward. -/
private theorem mass_le (hn : threshold ≤ N) :
    T09.X N ≤ 1.0000000000000001 * (N : ℝ) / log N := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (above hn))
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hm : ((N - 2 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le _ _)
  rw [BL01.mass_eq]
  refine (Article169.BL01.split_mass (N - 2) (by positivity) (by positivity) (cutoff hn)).trans ?_
  calc
    _ ≤ (N : ℝ) / (log N)^2 * 2 + N * (1 / (0.99999999999999999 * log N)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (by positivity))
    _ = (N : ℝ) / log N * (2 / log N + 1 / 0.99999999999999999) := by
      field_simp
    _ ≤ (N : ℝ) / log N * 1.0000000000000001 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht : 2 / log N ≤ 0.00000000000000005 :=
        (div_le_iff₀ hl).mpr (by linarith only [K15.huge hn])
      linarith only [ht]
    _ = _ := by ring

private theorem actual (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ early N)
    {K Y : ℝ} (hk : 0 ≤ K)
    (hm : (∑ t ∈ S.powersetCard 3, BG17.main N t) + diagonal N S ≤
      K * (T09.X N * Q11.density (small N ordinary)))
    (hy : K * 1.0000000000000001 * (1.12291902 / ordinary) ≤ Y) :
    (∑ t ∈ S.powersetCard 3, V04.restricted N ordinary (fun _ ↦ 1) (modulus t)) +
      diagonal N S ≤ Y * H N + 3 * totalErr N := by
  have hsub : S.powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans hs,hc⟩
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hu := BD10.density_upper hn he (by norm_num [ordinary] : 0.01 ≤ ordinary)
    (by norm_num [ordinary])
  have h := mul_le_mul (mass_le hn) ((le_div_iff₀ hl).mpr hu)
    (positive_density he ordinary).le (by positivity)
  have hz : K * (T09.X N * Q11.density (small N ordinary)) ≤ Y * H N := by
    refine (mul_le_mul_of_nonneg_left h hk).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (P13.hpos (above hn)).le)
    unfold H
    exact le_of_eq (by ring)
  linarith only [BM17.sieve hn he hsub,hm,hz]

theorem main000 (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) + diagonal N (J12a.band N 0) ≤
      0.0016089591193098 * (T09.X N * Q11.density (small N ordinary)) := by
  refine main_le hn he (cover000 hn) ?_
  have h := (Rat.cast_le (K := ℝ)).mpr numeric000
  norm_num at h ⊢
  exact h

theorem main_all (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (early N).powersetCard 3, BG17.main N t) + diagonal N (early N) ≤
      0.0251650089646623 * (T09.X N * Q11.density (small N ordinary)) := by
  refine main_le hn he (coverAll hn) ?_
  have h := (Rat.cast_le (K := ℝ)).mpr numericAll
  norm_num at h ⊢
  exact h

theorem explicit000 (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N + diagonal N (J12a.band N 0) ≤ 0.020759336862993 * H N + 3 * totalErr N := by
  rw [Base58.triples,BM17.anchor_eq]
  exact actual hn he (Article169.BN17.first_sub N) (by norm_num)
    (main000 hn he) (by norm_num [ordinary])

theorem explicit_all (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) +
      diagonal N (early N) ≤
      0.324687490184184 * H N + 3 * totalErr N := by
  rw [BG17.moments_eq hn]
  exact actual hn he (Subset.refl _) (by norm_num) (main_all hn he) (by norm_num [ordinary])

theorem bound000 (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Base58.triples N ≤ 0.020759336862994 * H N := by
  linarith only [explicit000 hn he, diagonal_nonneg hn he (Article169.BN17.first_sub N),
    Band55.small_error hn hb, P13.hpos (above hn)]

theorem bound_all (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) ≤
      0.324687490184185 * H N := by
  linarith only [explicit_all hn he, diagonal_nonneg hn he (Subset.refl (early N)),
    Band55.small_error hn hb, P13.hpos (above hn)]

/-- Explicit pair refund less the six tariffs. This step does not require Uniform. -/
theorem net (hn : threshold ≤ N) (he : Even N) :
    6.674121466550131 * H N - 236.2416504 * totalErr N +
      5.6983482 * diagonal N (J12a.band N 0) + 12.9961327 * diagonal N (early N) ≤
        BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn, Pool64.first_cross, Pool60.second]
  have hm := R64A02.moments hn
  rw [Pool64.first_cross, Pool60.second] at hm
  linarith only [hm, BP08.explicit_lower hn he, BQ11.explicit_one hn he,
    BQ11.explicit_two hn he, Rect64.pair11 hn he, Rect64.pair12 hn he,
    Rect64.pair22 hn he, explicit000 hn he, explicit_all hn he, P13.hpos (above hn)]

/-- Preserve both observed triple counts for substitution into later bounds.
The 000 debit is the sum of 5.6983482 from R64A02 and 5.3207547 from BP16. -/
theorem retained (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    66.598215605756096 * H N + 5.3207547 * Third58.refund N <
      Budget64.S N + 11.0191029 * Base58.triples N +
        12.9961327 * (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) := by
  have hm := R64A02.moments hn
  rw [Pool64.first_cross, Pool60.second] at hm
  rw [Budget64.S, ← BP16.ledger hn, R64A01.price hn, Pool64.first_cross, Pool60.second]
  linarith only [hm, Integrated56.root hn he hb,
    BE15.singles_of_density hn he (by norm_num) (BD10.density hn he),
    BP08.explicit_lower hn he, BQ11.explicit_one hn he, BQ11.explicit_two hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    Band55.small_error hn hb, P13.hpos (above hn)]

/-- Change only the 000 estimate in Pool64, holding the inclusive BP17 price fixed. -/
theorem only000 (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.147219254922998 * H N + 5.3207547 * Third58.refund N +
      11.0191029 * diagonal N (J12a.band N 0) < Budget64.S N := by
  linarith only [retained hn he hb, explicit000 hn he, BP17.explicit_all hn he,
    Band55.small_error hn hb, P13.hpos (above hn)]

/-- The inclusive price is now paid. The first-band count is still available exactly. -/
theorem retain000 (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.378533897292492 * H N + 5.3207547 * Third58.refund N +
      12.9961327 * diagonal N (early N) < Budget64.S N + 11.0191029 * Base58.triples N := by
  linarith only [retained hn he hb, explicit_all hn he, Band55.small_error hn hb,
    P13.hpos (above hn)]

def credit (N : ℕ) : ℝ :=
  11.0191029 * diagonal N (J12a.band N 0) + 12.9961327 * diagonal N (early N)

theorem credit_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ credit N := by
  unfold credit
  linarith only [diagonal_nonneg hn he (Article169.BN17.first_sub N),
    diagonal_nonneg hn he (Subset.refl (early N))]

theorem full (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    62.149784628263409 * H N + 5.3207547 * Third58.refund N + credit N < Budget64.S N := by
  unfold credit
  linarith only [retained hn he hb, explicit000 hn he, explicit_all hn he,
    Band55.small_error hn hb, P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Joint.Pooled N 1.788700813423179 := by
  have hr : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  change (R - 18 * 1.788700813423179) * H N ≤ Budget64.S N
  unfold R
  linarith only [full hn he hb, hr, credit_nonneg hn he, P13.hpos (above hn)]

/-- Compare the two certified allowances with the same off-diagonal charge.
The positive third-order refund already occurs in Budget64.available. -/
theorem budget_gain (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Budget64.available N + 0.0001488946451338 + credit N / H N / 18 <
      Budget64.balance N := by
  have hp := P13.hpos (above hn)
  have hh : 62.149784628263409 + 5.3207547 * Third58.refund N / H N +
      credit N / H N < Budget64.S N / H N := by
    rw [lt_div_iff₀ hp, add_mul, add_mul, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
    exact full hn he hb
  unfold Budget64.available Budget64.balance Budget64.rowFee
  linarith only [hh]

/-- The reserve argument uses the original R64A10 coefficients. -/
theorem gap_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Top.total N + 18 * (OffDiagonal.count N:ℝ) + 5.3207547 * Third58.refund N +
      12.4339627 * diagonal N (J12a.band N 0) + 12.4301888 * diagonal N (early N) -
      Budget64.S N < 110.407317558774913 * H N := by
  have hr := sum_le_sum_of_subset_of_nonneg (f := Article169.R64A10.reserve N)
    (Article169.BQ12.incl hn) (fun _ hp _ ↦ Article169.R64A10.reserve_nonneg hp)
  have hm := Article169.R64A10.balance hn
  rw [Pool64.first_cross, Pool60.second] at hm
  rw [Budget64.S, ← BP16.ledger hn, R64A01.price hn, Pool64.first_cross, Pool60.second]
  linarith only [Article169.R64A10.shared hn he, hr, hm, Integrated56.root hn he hb,
    BE15.singles_of_density hn he (by norm_num) (BD10.density hn he),
    BP08.explicit_lower hn he, BQ11.explicit_one hn he, BQ11.explicit_two hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    explicit000 hn he, explicit_all hn he, Band55.small_error hn hb, P13.hpos (above hn)]

/-- This implication still requires a bound on the signed bill. -/
theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : Sharp54.bill N - 5.3207547 * Third58.refund N - credit N ≤ 62.149722721619408 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold Sharp54.bill at h
  have hS := full hn he hb
  unfold Budget64.S at hS
  exact lt_of_lt_of_le (by linarith only [h,hS,P13.hpos (above hn)]) (Sharp54.account hn)

/-- Unconditional estimates for every sufficiently large even N. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    Base58.triples N + diagonal N (J12a.band N 0) ≤ 0.020759336862993 * H N + 3 * totalErr N ∧
    (∑ p ∈ V20.survivors N, ((hits (V20.low N (N-p))).choose 3 : ℝ)) +
      diagonal N (early N) ≤ 0.324687490184184 * H N + 3 * totalErr N ∧
    0 ≤ credit N ∧
    62.149784628263409 * H N + 5.3207547 * Third58.refund N + credit N < Budget64.S N ∧
    Joint.Pooled N 1.788700813423179 := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  exact ⟨explicit000 hn he, explicit_all hn he, credit_nonneg hn he, full hn he hb,
    pooled hn he hb⟩

#print axioms explicit000
#print axioms explicit_all
#print axioms net
#print axioms budget_gain
#print axioms retained
#print axioms only000
#print axioms retain000
#print axioms gap_bound
#print axioms count
#print axioms main
end Article169.R66A09
