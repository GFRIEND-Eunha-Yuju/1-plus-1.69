import Fusion76

/-! Split the side charge by the actual exponent inside bands 1 and 2.
The quadratic integration adapts B76N13 and Next75A13 to the full first
two rectangles. The two side bands pay a single distribution error. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A77N16
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.R66A14.ap Article169.R66A14.ps Article169.R66A14.valid
  Article169.R66A14.level Article169.R66A14.X Article169.R66A14.x0 from R66A14
open private Article169.BD11.big Article169.BD11.block from Route55.D11
attribute [local irreducible] Mertens52.eps
variable {N p q r i k : ℕ} {t : Finset ℕ}

open Anchor57 Base59 Duo55
open BQ16 (countAt)
open Base60 (other b missed off)
open private Article169.BQ14.first Article169.BQ14.side_sub Article169.BQ14.apart
  Article169.BQ14.row_hits from Route60.Q14
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.R71A12.family Article169.R71A12.subset from R71A12
open private Article169.BG17.fits from Route57.G17

def weight (k : ℕ) (y : ℝ) : ℝ :=
  if k = 0 then 1 else
  (9773/16224) + (if k = 1 then 149150587/23862800000 else 0) +
    0.38*((if k = 1 then 0.1195 else 0.1345)-y)

private def num (_k : ℕ) := 12
private def edge (k i : ℕ) : ℚ :=
  if k = 0 then 0.087032202 + 0.0014973165*i
  else if k = 1 then 0.105 + (0.0145/12)*i else 0.1195 + 0.00125*i
private def node (k i : ℕ) : ℚ := (edge k i + edge k (i+1))/2 + 1/10^9
private def wt (k i : ℕ) : ℚ :=
  2*((edge k (i+1)-edge k i)/(edge k (i+1)+edge k i)) - 2/10^12
private def tile (N k i : ℕ) :=
  (primes (Cut.z N (edge k (i+1))) \ primes (Cut.z N (edge k i))).filter fun p => ¬ p ∣ N

private def rate (k i : ℕ) : ℚ :=
  if k = 0 then 1 else
  (9773/16224) + (if k = 1 then 149150587/23862800000 else 0) +
    0.38*((if k = 1 then 0.1195 else 0.1345)-edge k (i+1))

private def poly (t : ℝ) := 19.64548*t - 165.429*t*t
private def F (e x y z : ℝ) := max (poly (0.325834595 - (x+y+z)) - e) 0
private def grid (k : ℕ) (f : ℝ → ℝ) := ∑ i ∈ range (num k), f (node k i) * wt k i * rate k i
private def gridQ (k : ℕ) (f : ℚ → ℚ) := ∑ i ∈ range (num k), f (node k i) * wt k i * rate k i
private def value (k : ℕ) := gridQ 0 fun z => gridQ 0 fun y => gridQ k fun x =>
  let t := 0.325834595 - (z+y+x)
  max (19.64548*t - 165.429*t*t - (0+0.00009273+0.00009273+0.00009273)) 0

set_option maxHeartbeats 130000000 in
private theorem numeric1 : (0.00095678255886087 : ℚ) ≤ value 1 := by decide +kernel

set_option maxHeartbeats 130000000 in
private theorem numeric2 : (0.00036517701675470 : ℚ) ≤ value 2 := by decide +kernel

private theorem table (hk : k = 0 ∨ k = 1 ∨ k = 2) (hi : i ∈ range (num k)) :
    0.01 ≤ (edge k i : ℝ) ∧ (edge k i : ℝ) ≤ edge k (i+1) ∧
    (edge k (i+1) : ℝ) ≤ 1 ∧ Range52.edge k ≤ (edge k i : ℝ) ∧
    (edge k (i+1) : ℝ) ≤ Range52.edge (k+1) ∧ 0 ≤ (wt k i : ℝ) ∧
    0 ≤ (node k i : ℝ) ∧ (edge k (i+1):ℝ) - edge k i + 1/10^12 ≤
      (node k i : ℝ) * wt k i := by
  have h : ∀ k ∈ ({0,1,2} : Finset ℕ), ∀ i ∈ range (num k),
      0.01 ≤ edge k i ∧ edge k i ≤ edge k (i+1) ∧ edge k (i+1) ≤ 1 ∧
      Tables.edges.getD k 0 ≤ edge k i ∧ edge k (i+1) ≤ Tables.edges.getD (k+1) 0 ∧
      0 ≤ wt k i ∧ 0 ≤ node k i ∧ edge k (i+1) - edge k i + 1/10^12 ≤ node k i * wt k i :=
    by decide +kernel
  obtain ⟨a,b,c,d,e,f,g,h'⟩ := h k (by simpa using hk) i hi
  have ha := Rat.cast_le (K := ℝ) |>.mpr a
  have hh := Rat.cast_le (K := ℝ) |>.mpr h'
  push_cast at ha hh
  exact ⟨ha,Rat.cast_le.mpr b,by exact_mod_cast c,Rat.cast_le.mpr d,Rat.cast_le.mpr e,
    Rat.cast_nonneg.mpr f,Rat.cast_nonneg.mpr g,hh⟩

private theorem tile_sub (hn : threshold ≤ N) (hk : k = 0 ∨ k = 1 ∨ k = 2)
    (hi : i ∈ range (num k)) : tile N k i ⊆ J12a.band N k := by
  obtain ⟨_,_,_,hl,hu,_⟩ := table hk hi
  rw [BD11.band_eq hn (by omega : k < 16)]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  obtain ⟨h,g⟩ := mem_sdiff.mp hm
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr (hz hu) h,fun h' => g (hpr (hz hl) h')⟩,hd⟩

private theorem dis (hn : threshold ≤ N) (k : ℕ) :
    Set.PairwiseDisjoint (↑(range (num k))) (tile N k) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have aux {i j : ℕ} (h : i < j) : Disjoint (tile N k i) (tile N k j) := by
    have hu : (edge k (i+1):ℝ) ≤ edge k j := by
      have h' : (i:ℚ) + 1 ≤ j := by exact_mod_cast h
      apply Rat.cast_le.mpr
      unfold edge
      split_ifs <;> push_cast <;> linarith
    have hz : Cut.z N (edge k (i+1)) ≤ Cut.z N (edge k j) :=
      Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hu)
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨hu',hpr⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
    exact (mem_sdiff.mp (mem_filter.mp hq).1).2
      (mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hu').trans_le hz),hpr⟩)
  exact fun _ _ _ _ h => (lt_or_gt_of_ne h).elim aux (fun hh => (aux hh).symm)

private theorem mass (hn : threshold ≤ N) (hk : k = 0 ∨ k = 1 ∨ k = 2)
    (hi : i ∈ range (num k)) :
    (wt k i:ℝ) ≤ ∑ p ∈ tile N k i, Z13.a p := by
  obtain ⟨ha,hab,hb,_⟩ := table hk hi
  let a : ℝ := edge k i
  let b : ℝ := edge k (i+1)
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hb' : 0 < b := ha'.trans_le hab
  let x := (b-a)/(b+a)
  have h0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have h1 : x < 1 := (div_lt_one (by positivity : 0 < b+a)).mpr (by linarith)
  have h := sum_range_le_log_div h0 h1 1
  have eq : (1+x)/(1-x) = b/a := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  rw [eq] at h
  norm_num [sum_range_succ] at h
  refine le_trans ?_ (BD11.interval_lower hn ha hab hb)
  unfold wt
  push_cast
  have h2 : 2*x ≤ log (b/a) := by linarith only [h]
  exact sub_le_sub h2 le_rfl

private theorem moment (hn : threshold ≤ N) (hk : k = 0 ∨ k = 1 ∨ k = 2) (hi : i ∈ range (num k)) :
    (∑ q ∈ tile N k i, (log q / log N) / ((q:ℝ)-1)) ≤
      (edge k (i+1) : ℝ) - edge k i + 1/10^12 := by
  let a : ℝ := edge k i
  let b : ℝ := edge k (i+1)
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  obtain ⟨ha,hab,_⟩ := table hk hi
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
  have sub : tile N k i ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ tile N k i, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private theorem side_bounds (hk : k = 1 ∨ k = 2) (hq : q ∈ J12a.band N k) :
    0.105 ≤ V04.size N q ∧ V04.size N q ≤ 0.1345 := by
  have h : Tables.level N q = k := (mem_filter.mp hq).2
  have ha := (V18.le_level_iff (N := N) (q := q) (j := 1) (by decide) (by decide)).mp
    (show 1 ≤ Tables.level N q by omega)
  have hb := lt_of_not_ge (fun hh ↦ (show Tables.level N q < 3 by omega).not_ge
    ((V18.le_level_iff (N := N) (q := q) (j := 3) (by decide) (by decide)).mpr hh))
  change (((21/200:ℚ):ℝ)) ≤ V04.size N q at ha
  change V04.size N q < ((269/2000:ℚ):ℝ) at hb
  norm_num at ha hb
  constructor <;> linarith only [ha,hb]

private theorem lev (hn : threshold ≤ N) (hk : k = 1 ∨ k = 2) (hq : q ∈ J12a.band N k)
    (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0) (hpr : p ≠ r) :
    (modulus {q,p,r}:ℝ) * Kernel53.level N ordinary (BE07.radius N {q,p,r}) ≤
      (N:ℝ)^(0.499899:ℝ) ∧
    log (Kernel53.level N ordinary (BE07.radius N {q,p,r})) / log (Core53.z N ordinary) =
      (0.499899-(V04.size N q + V04.size N p + V04.size N r))*11.49 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : k ≠ 0)) hq
  have hm : (N:ℝ)^(V04.size N q + (V04.size N p + V04.size N r)) = modulus {q,p,r} := by
    rw [rpow_add hN,rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      Article169.R66A14.ps hn hr,modulus,
      prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
        show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),
      prod_pair hpr,Nat.cast_mul,Nat.cast_mul]
  exact Article169.R66A14.level hn hm (by ring)
    (by linarith only [(side_bounds hk hq).2,(BM19.band_size hp).2,(BM19.band_size hr).2])


private theorem w_bounds (hk : k = 1 ∨ k = 2) (hq : q ∈ J12a.band N k) :
    0 ≤ weight k (V04.size N q) ∧ weight k (V04.size N q) ≤ 0.6142 := by
  obtain ⟨hl,hu⟩ := side_bounds hk hq
  have h : Tables.level N q = k := (mem_filter.mp hq).2
  rcases hk with rfl|rfl
  · have hx := lt_of_not_ge (fun hh ↦ (show Tables.level N q < 2 by omega).not_ge
      ((V18.le_level_iff (N := N) (q := q) (j := 2) (by decide) (by decide)).mpr hh))
    change V04.size N q < ((239/2000:ℚ):ℝ) at hx
    norm_num [weight] at hx ⊢
    constructor <;> linarith only [hl,hx]
  · have hx := (V18.le_level_iff (N := N) (q := q) (j := 2) (by decide) (by decide)).mp h.ge
    change ((239/2000:ℚ):ℝ) ≤ V04.size N q at hx
    norm_num [weight] at hx ⊢
    constructor <;> linarith only [hx,hu]

private theorem w_pos (hk : k = 0 ∨ k = 1 ∨ k = 2) (hq : q ∈ J12a.band N k) :
    0 ≤ weight k (V04.size N q) := by
  rcases hk with rfl|hk
  · norm_num [weight]
  exact (w_bounds hk hq).1

private theorem rate_nonneg (hk : k = 0 ∨ k = 1 ∨ k = 2) (hi : i ∈ range (num k)) :
    0 ≤ (rate k i:ℝ) := by
  have h : ∀ k ∈ ({0,1,2}:Finset ℕ), ∀ i ∈ range (num k), 0 ≤ rate k i := by decide +kernel
  exact Rat.cast_nonneg.mpr (h k (by simpa using hk) i hi)

private def axis (N k : ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ J12a.band N k, f (V04.size N p) * Z13.a p * weight k (V04.size N p)
private theorem factor {s d : ℝ} (hs : s = (0.499899-d)*11.49)
    (hu : s ≤ 2.5374) (hd : d ≤ 0.325834595) :
    poly (0.325834595-d) ≤ buchstabf cBuchstab s - 25000 * Mertens52.eps := by
  have hl : 2 ≤ s := by linarith only [hs,hd]
  have hp : 0 < s := by linarith only [hl]
  let x := (s-2)/s
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) hp.le
  have h1 : x < 1 := (div_lt_one hp).mpr (by linarith)
  have h := sum_range_le_log_div hx h1 1
  have eq : (1+x)/(1-x) = s-1 := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0)]
    unfold x
    field_simp
    ring
  rw [eq] at h
  norm_num [sum_range_succ] at h
  have hlog : 2 * ((s-2)/s) ≤ log (s-1) := by
    change 2*x ≤ _
    linarith only [h]
  have hh := mul_le_mul Article169.BG08.constant_lower hlog
    (by have := sub_nonneg.mpr hl; positivity) cBuchstab_pos.le
  have he : 25000 * Mertens52.eps ≤ 1 / 10^10 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))
  -- The exact remainder in 4/s² after 1-(s-2) is (s-2)²(s+1)/s².
  have hc : 0 ≤ s+1-0.549*s^2 := by
    linarith only [hu,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hcub : 3.562144/2 * ((s-2) - (s-2)^2 + 0.549*(s-2)^3) ≤
      cBuchstab * log (s-1) / s := by
    rw [le_div_iff₀ hp]
    refine le_trans ?_ hh
    field_simp
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (s-2)))
      hc]
  -- Minorize the cubic by subtracting a nonnegative multiple of u(u-0.27)².
  have hq : 3.562144/2 * ((1-0.549*0.27^2)*(s-2) -
      (1-1.098*0.27)*(s-2)^2) ≤ cBuchstab * log (s-1) / s := by
    linarith only [hcub,mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (s-2-0.27))]
  rw [buchstabf_eq_on_2_4 _ hl (by linarith only [hu])]
  rw [show s-2 = 11.49*(0.325834595-d)+0.00000001345 by linarith only [hs]] at hq
  unfold poly
  linarith only [hq,he,hd,sq_nonneg (0.325834595-d)]

private def low (k : ℕ) : ℝ := if k = 0 then 0.087 else 0.105

private theorem nodes (hk : k = 0 ∨ k = 1 ∨ k = 2) (hi : i ∈ range (num k)) :
    low k ≤ (node k i:ℝ) ∧ (node k i:ℝ) - 0.00074866 ≤ edge k i ∧
      (edge k (i+1):ℝ) ≤ node k i + 0.00074866 := by
  have h : ∀ k ∈ ({0,1,2}:Finset ℕ), ∀ i ∈ range (num k),
      (if k = 0 then 0.087 else 0.105) ≤ node k i ∧
      node k i - 0.00074866 ≤ edge k i ∧ edge k (i+1) ≤ node k i + 0.00074866 :=
    by decide +kernel
  obtain ⟨a,b,c⟩ := h k (by simp [hk]) i hi
  have ha := (Rat.cast_le (K := ℝ)).mpr a
  have hb := (Rat.cast_le (K := ℝ)).mpr b
  have hc := (Rat.cast_le (K := ℝ)).mpr c
  push_cast at ha hb hc
  refine ⟨?_,hb,hc⟩
  rcases hk with rfl|rfl|rfl <;> norm_num [low] at ha ⊢ <;> exact ha

private theorem inside (hn : threshold ≤ N) (hp : p ∈ tile N k i) :
    (edge k i:ℝ) ≤ V04.size N p ∧ V04.size N p ≤ (edge k (i+1):ℝ) := by
  obtain ⟨hu,hl⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hpr := (mem_filter.mp hu).2
  have lo : Cut.z N (edge k i) ≤ p := le_of_not_gt (fun h =>
    hl (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩))
  have hi : p < Cut.z N (edge k (i+1)) := mem_range.mp (mem_filter.mp hu).1
  have hN : (1:ℝ)<N := by exact_mod_cast (show 1<N from above hn)
  have h0 := zero_lt_one.trans hN
  have hpp : (0:ℝ)<p := by exact_mod_cast hpr.pos
  rw [V04.size,le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),← log_rpow h0,← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp lo),log_le_log hpp (Nat.lt_ceil.mp hi).le⟩

private theorem integrate (hn : threshold ≤ N) (hk : k = 0 ∨ k = 1 ∨ k = 2)
    (e x y : ℝ) (hxy : 0.279 ≤ x+y+low k) :
    grid k (F (e+0.00009273) x y) ≤ axis N k (F e x y) := by
  have hsub : (range (num k)).biUnion (tile N k) ⊆ J12a.band N k := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact tile_sub hn hk hi hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun p =>
    F e x y (V04.size N p) * Z13.a p * weight k (V04.size N p)) hsub (fun _ hp _ =>
      mul_nonneg (mul_nonneg (le_max_right _ _) (Article169.R66A14.ap hp)) (w_pos hk hp)))
  rw [sum_biUnion (dis hn k)]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,_,_,_,_,hc,hm⟩ := table hk hi
  have ha (p : ℕ) (hp : p ∈ tile N k i) := Article169.R66A14.ap (tile_sub hn hk hi hp)

  refine le_trans (b := (∑ p ∈ tile N k i, F e x y (V04.size N p) * Z13.a p) * (rate k i:ℝ))
    (mul_le_mul_of_nonneg_right ?_ (rate_nonneg hk hi)) ?_
  swap
  ·
    rw [sum_mul]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (le_max_right _ _) (ha p hp))
    have hu := (inside hn hp).2
    rcases hk with rfl|rfl|rfl <;> norm_num [weight,rate] <;> linarith only [hu]
  obtain ⟨hnod,hlo,hhi⟩ := nodes hk hi
  let u := (node k i:ℝ)
  let t := 0.325834595 - (x+y+u)
  let a := poly t - (e+0.00009273)
  let m := 19.64548 - 330.858*t
  have hm0 : 0 ≤ m := by unfold m t u; linarith only [hxy,hnod]
  change max a 0 * (wt k i:ℝ) ≤ _
  by_cases h : a ≤ 0
  · rw [max_eq_right h,zero_mul]
    exact sum_nonneg fun p hp => mul_nonneg (le_max_right _ _) (ha p hp)
  rw [max_eq_left (le_of_not_ge h)]
  have hu := mul_le_mul_of_nonneg_left ((moment hn hk hi).trans hm) hm0
  have hd := mul_le_mul_of_nonneg_left (mass hn hk hi)
    (show 0 ≤ a+m*u from add_nonneg (le_of_not_ge h) (mul_nonneg hm0 hc))
  refine le_trans (b := ∑ p ∈ tile N k i, (a+m*u-m*V04.size N p) * Z13.a p) ?_ ?_
  · simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    unfold Z13.a at hd ⊢
    unfold V04.size
    simp only [mul_one_div] at hd ⊢
    unfold u at hd ⊢
    linarith only [hu,hd]
  · refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (ha p hp)
    refine le_trans ?_ (le_max_left _ _)
    have hl : u - 0.00074866 ≤ V04.size N p := hlo.trans (inside hn hp).1
    have hr : V04.size N p ≤ u + 0.00074866 := (inside hn hp).2.trans hhi
    have hs := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
    unfold a m t poly
    linarith only [hs]


private theorem exchange (N i j : ℕ) (f : ℝ → ℝ → ℝ) :
    grid i (fun x => axis N j (f x)) =
      axis N j (fun y => grid i (fun x => f x y)) := by
  unfold grid axis
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem mono {f g : ℝ → ℝ} (h : ∀ x, 0.087 ≤ x → f x ≤ g x) :
    grid 0 f ≤ grid 0 g := sum_le_sum fun _ hi =>
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h _ (nodes (Or.inl rfl) hi).1)
    (table (Or.inl rfl) hi).2.2.2.2.2.1) (rate_nonneg (Or.inl rfl) hi)

private theorem amono (N : ℕ) (hk : k = 0 ∨ k = 1 ∨ k = 2) {f g : ℝ → ℝ}
    (h : ∀ p ∈ J12a.band N k, f (V04.size N p) ≤ g (V04.size N p)) :
    axis N k f ≤ axis N k g := sum_le_sum fun p hp =>
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h p hp) (Article169.R66A14.ap hp))
    (w_pos hk hp)

private theorem integrated (hn : threshold ≤ N) (hk : k = 1 ∨ k = 2) :
    (value k:ℝ) ≤ axis N k (fun x => axis N 0 (fun y => axis N 0 (F 0 x y))) := by
  have flip (e x y z : ℝ) : F e x y z = F e x z y := by unfold F; rw [add_right_comm]
  have turn (e x y z : ℝ) : F e x y z = F e z y x := by
    unfold F; rw [add_comm (x+y),add_comm x,add_assoc]
  let e : ℝ := 0+0.00009273
  let e' := e+0.00009273
  have hs (p : ℕ) (hp : p ∈ J12a.band N k) : 0.105 ≤ V04.size N p :=
    (side_bounds hk hp).1
  calc
    (value k:ℝ) = grid 0 (fun z => grid 0 (fun y => grid k (F (e'+0.00009273) z y))) := by
      unfold value gridQ grid F poly e' e
      push_cast
      norm_num only [Rat.cast_ofScientific]
    _ ≤ grid 0 (fun z => grid 0 (fun y => axis N k (F e' z y))) :=
      mono fun z hz => mono fun y hy => integrate hn (Or.inr hk) e' z y
        (by rcases hk with rfl|rfl <;> norm_num [low] <;> linarith only [hz,hy])
    _ = axis N k (fun x => grid 0 (fun z => grid 0 (F e' x z))) := by
      simp_rw [exchange N 0 k (F e' _)]
      rw [exchange N 0 k (fun z x => grid 0 (fun y => F e' z y x))]
      have hh (x z : ℝ) : (fun y => F e' z y x) = F e' x z :=
        funext fun y => (turn e' z y x).trans (flip e' x y z)
      simp_rw [hh]
    _ ≤ axis N k (fun x => grid 0 (fun z => axis N 0 (F e x z))) :=
      amono N (Or.inr hk) fun p hp => mono fun z hz => integrate hn (Or.inl rfl) e _ z
        (by norm_num [low]; linarith only [hz,hs p hp])
    _ ≤ _ := by
      refine amono N (Or.inr hk) fun p hp => ?_
      rw [exchange]
      refine amono N (Or.inl rfl) fun q hq => ?_
      rw [show (fun z => F e (V04.size N p) z (V04.size N q)) = F e (V04.size N p)
        (V04.size N q) from funext fun z => flip _ _ _ _]
      refine integrate hn (Or.inl rfl) 0 _ _ ?_
      have h := (BM19.band_size hq).1
      unfold ordinary at h
      norm_num [low]
      linarith only [h,hs p hp]


private def cost (N : ℕ) (t : Finset ℕ) :=
  V04.restricted N ordinary (fun _ => 1) (modulus t) + BG08.loss N (BE07.radius N) t

private theorem mass_one (hn : threshold ≤ N) (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    (∑ p ∈ J12a.band N k, Z13.a p) ≤ 1 := by
  refine le_trans (BL09.band_numeric hn (by omega : k < 16)) ?_
  rcases hk with rfl|rfl|rfl <;> norm_num [BL09.width,List.getD]

private def scale (N : ℕ) := Article169.R66A14.X N
private def cell (N q : ℕ) (z : ℕ × ℕ) :=
  F 0 (V04.size N q) (V04.size N z.1) (V04.size N z.2) * Z13.a z.2 * Z13.a z.1

private theorem scale_pos (he : Even N) : 0 ≤ scale N := Article169.R66A14.x0 he

private theorem cell_le (hn : threshold ≤ N) (he : Even N) (hk : k = 1 ∨ k = 2) (hq : q ∈ J12a.band N k)
    (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0) (hpr : p ≠ r) :
    scale N * Z13.a q * cell N q (p,r) ≤ cost N {q,p,r} := by
  let d := V04.size N q + V04.size N p + V04.size N r
  by_cases hpos : 0 < poly (0.325834595-d)
  · have hd : d ≤ 0.325834595 := by
      unfold poly at hpos
      linarith only [hpos,sq_nonneg (0.325834595-d)]
    have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : k ≠ 0)) hq
    have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
      have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
        simp [(Prime55.facts hn (mem_filter.mp hq).1).1,(Prime55.facts hn (mem_filter.mp hp).1).1,
          (Prime55.facts hn (mem_filter.mp hr).1).1]
      rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
          show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
    have hu : (0.499899-d)*11.49 ≤ 2.5374 := by
      have h1 := (BM19.band_size hp).1
      have h2 := (BM19.band_size hr).1
      unfold d
      unfold ordinary at h1 h2
      linarith only [h1,h2,(side_bounds hk hq).1]
    have hf : poly (0.325834595-d) ≤ Kernel53.factor false N ordinary
        (BE07.radius N {q,p,r}) := by
      simp only [Kernel53.factor,Bool.false_eq_true,ite_false,(lev hn hk hq hp hr hpr).2]
      exact factor rfl hu hd
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
      (mul_nonneg (Article169.R66A14.ap hq)
        (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hr)))
    refine le_trans (b := Ideal53.price false N (modulus {q,p,r}) ordinary
      (BE07.radius N {q,p,r}) (T09.X N)) ?_ ?_
    · refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
      · change scale N * Z13.a q * (max (poly (0.325834595-d) - 0) 0 * Z13.a r * Z13.a p) = _
        rw [sub_zero,max_eq_left hpos.le,scale]
        ring
      · rw [← hv]
        unfold Article169.R66A14.X Ideal53.price
        ring
    · have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
        (modulus {q,p,r}) (BE07.radius N {q,p,r})).1
      rw [cost,← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
      exact (sub_le_sub_left h _).trans (le_abs_self _)
  · change scale N * Z13.a q * (max (poly (0.325834595-d) - 0) 0 * Z13.a r * Z13.a p) ≤ _
    rw [sub_zero,max_eq_right (le_of_not_gt hpos),zero_mul,zero_mul,mul_zero,cost,
      ← Prime55.count_eq,S14.count]
    exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)


private theorem repeats (hn : threshold ≤ N) (hk : k = 1 ∨ k = 2) (hq : q ∈ J12a.band N k) :
    (∑ p ∈ J12a.band N 0, cell N q (p,p)) ≤ 1/10^28 := by
  refine le_trans (b := (∑ p ∈ J12a.band N 0, Z13.a p) * (1/10^28)) ?_
    (by linarith only [mass_one hn (Or.inl rfl : 0 = 0 ∨ (0:ℕ) = 1 ∨ (0:ℕ) = 2)])
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  have hb := Article169.BD11.big hn (BL09.endpoints (by decide : 0 < 16)).1
    (BL09.band_subset hn (by decide : 0 < 16) hp)
  have hv : Z13.a p ≤ 1/10^28 := one_div_le_one_div_of_le (by norm_num) (by linarith [hb.1])
  have hf : F 0 (V04.size N q) (V04.size N p) (V04.size N p) ≤ 1 := by
    have h := (BM19.band_size hp).1
    unfold ordinary at h
    refine max_le ?_ zero_le_one
    unfold poly
    linarith only [h,(side_bounds hk hq).1,
      sq_nonneg (0.325834595-(V04.size N q + V04.size N p + V04.size N p))]
  have ha := Article169.R66A14.ap hp
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hf ha).trans_eq (one_mul _)) hv ha ha

private theorem square (hn : threshold ≤ N) (heven : Even N) (hk : k = 1 ∨ k = 2) (hr : r ∈ J12a.band N k) :
    scale N * Z13.a r * (∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0, cell N r z) ≤
      2 * (∑ t ∈ (J12a.band N 0).powersetCard 2, cost N (insert r t)) +
        scale N * Z13.a r * (1/10^28) := by
  let S := J12a.band N 0 ×ˢ J12a.band N 0
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have diag : S.filter (fun z ↦ ¬ z.1 ≠ z.2) = (J12a.band N 0).image (fun p ↦ (p,p)) := by
    ext ⟨a,b⟩
    simp only [S,mem_filter,mem_product,mem_image,Prod.mk.injEq,not_not]
    grind
  have hm : ∀ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), g z ∈ (J12a.band N 0).powersetCard 2 := by
    rintro ⟨p,q⟩ h
    obtain ⟨hz,hne⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mem_powersetCard.mpr ⟨by
      intro b hb
      rcases mem_insert.mp hb with h | h
      · rw [h]; exact hp
      · rw [mem_singleton.mp h]; exact hq,card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
  rw [← sum_filter_add_sum_filter_not S (fun z ↦ z.1 ≠ z.2),diag,
    sum_image (show Set.InjOn (fun p : ℕ ↦ (p,p)) ↑(J12a.band N 0) from
      fun a _ b _ h ↦ (Prod.mk.inj h).1),← sum_fiberwise_of_maps_to hm,mul_add, mul_sum]
  conv_rhs => rw [mul_sum]
  refine add_le_add (sum_le_sum ?_) (mul_le_mul_of_nonneg_left (repeats hn hk hr)
    (mul_nonneg (scale_pos heven) (Article169.R66A14.ap hr)))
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


private def W (N q : ℕ) := weight (Tables.level N q) (V04.size N q)
private def lineCost (N q : ℕ) :=
  W N q * ∑ u ∈ (J12a.band N 0).powersetCard 2, cost N (insert q u)

private theorem estimate (hn : threshold ≤ N) (he : Even N) (hk : k = 1 ∨ k = 2) :
    scale N * (value k : ℝ) ≤
      2 * (∑ q ∈ J12a.band N k, lineCost N q) + scale N * (1/10^28) := by
  have hx := scale_pos he
  refine (mul_le_mul_of_nonneg_left (integrated hn hk) hx).trans ?_
  have h : ∀ r ∈ J12a.band N k,
      scale N * (axis N 0 (fun y => axis N 0 (F 0 (V04.size N r) y)) *
        Z13.a r * weight k (V04.size N r)) ≤
      2 * lineCost N r + scale N * Z13.a r * (1/10^28) := by
    intro r hr
    have wh : W N r = weight k (V04.size N r) := by rw [W,(mem_filter.mp hr).2]
    have hw := w_bounds hk hr
    have hb := mul_le_mul_of_nonneg_right (square hn he hk hr) hw.1
    have h1 := mul_le_mul_of_nonneg_left (show weight k (V04.size N r) ≤ 1 by
      linarith only [hw.2]) (mul_nonneg (mul_nonneg hx (Article169.R66A14.ap hr))
        (by norm_num : (0:ℝ) ≤ 1/10^28))

    have hz (x : ℝ) : weight 0 x = 1 := by simp [weight]
    unfold lineCost
    have eh : axis N 0 (fun y => axis N 0 (F 0 (V04.size N r) y)) =
        ∑ z ∈ J12a.band N 0 ×ˢ J12a.band N 0, cell N r z := by
      rw [sum_product]
      simp only [axis,hz,mul_one,cell,sum_mul]
    rw [wh,eh]
    linarith only [h1,hb]
  have hh := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,← mul_sum] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (mass_one hn (Or.inr hk)) hx).trans_eq (mul_one _)) (by norm_num)))

/-- The mixed incidence moment, with the actual side exponent in each row. -/
def incidence (N p : ℕ) : ℝ :=
  ((start N p).card.choose 2 : ℝ) * ∑ q ∈ off N p, W N q

def mixed (N : ℕ) := ∑ p ∈ V20.survivors N, incidence N p

private theorem w_max (hq : q ∈ other N) : 0 ≤ W N q ∧ W N q ≤ 0.6142 := by
  unfold W
  rw [Article169.BQ01.other_eq] at hq
  rcases mem_union.mp hq with h|h
  · rw [(mem_filter.mp h).2]; exact w_bounds (Or.inl rfl) h
  · rw [(mem_filter.mp h).2]; exact w_bounds (Or.inr rfl) h

private theorem transpose (N : ℕ) :
    (∑ x ∈ Article169.BQ14.rows (other N) (J12a.band N 0),
      W N x.1 * V04.restricted N ordinary (fun _ => 1) (modulus (Article169.BQ14.pack x))) =
    mixed N := by
  simp only [mixed,← Prime55.count_eq,S14.count,← sum_boole,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm (s := Article169.BQ14.rows _ _)]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter,Article169.BQ14.row_hits (Article169.BQ14.side_sub N)
    (Article169.BQ14.first N) (Article169.BQ14.apart N).symm,sum_product]
  simp only [sum_const,nsmul_eq_mul,card_powersetCard,← mul_sum]
  rfl

private def loss (N : ℕ) (S : Finset (Finset ℕ)) := ∑ t ∈ S, BG08.loss N (BE07.radius N) t

private theorem loss_nn (N : ℕ) (S : Finset (Finset ℕ)) : 0 ≤ loss N S :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem sum_cost (N : ℕ) :
    (∑ q ∈ other N, lineCost N q) ≤ mixed N + 0.6142 * loss N (Article169.R71A12.family N) := by
  have herr : (∑ t ∈ Article169.R71A12.family N, BG08.loss N (BE07.radius N) t) ≤
      loss N (Article169.R71A12.family N) := le_rfl
  rw [Article169.R71A12.family,sum_image (Article169.BQ14.unique (Article169.BQ14.apart N).symm)] at herr
  have hh := mul_le_mul_of_nonneg_left herr (by norm_num : (0:ℝ) ≤ 0.6142)
  rw [mul_sum] at hh
  have hab := sum_le_sum (s := Article169.BQ14.rows (other N) (J12a.band N 0))
    fun x hx => mul_le_mul_of_nonneg_right (w_max (mem_product.mp hx).1).2
      (show 0 ≤ BG08.loss N (BE07.radius N) (Article169.BQ14.pack x) from abs_nonneg _)
  have h : (∑ q ∈ other N, lineCost N q) =
      ∑ x ∈ Article169.BQ14.rows (other N) (J12a.band N 0), W N x.1 * cost N (Article169.BQ14.pack x) := by
    rw [Article169.BQ14.rows,sum_product]
    simp only [lineCost,Article169.BQ14.pack,mul_sum]
  rw [h]
  simp only [cost,mul_add,sum_add_distrib,transpose]
  exact add_le_add le_rfl (hab.trans hh)

private theorem mixed_exact (hn : threshold ≤ N) (he : Even N) :
    0.00852818524929918 * (H N + 0.99999999999 * (H N / log N)) -
      0.6142 * loss N (Article169.R71A12.family N) ≤ mixed N := by
  have h := sum_cost N
  rw [Article169.BQ01.other_eq,sum_union (Article169.BQ13.bands_disjoint (by decide : 1 ≠ 2))] at h
  have h1 := estimate hn he (Or.inl rfl : (1:ℕ) = 1 ∨ 1 = 2)
  have h2 := estimate hn he (Or.inr rfl : (2:ℕ) = 1 ∨ 2 = 2)
  have n1 := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr numeric1) (scale_pos he)
  have n2 := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr numeric2) (scale_pos he)
  push_cast at n1 n2
  unfold scale Article169.R66A14.X at h1 h2 n1 n2
  have hp := P13.hpos (above hn)
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    h,h1,h2,n1,n2,R66A01.base_lower hn he]



open R70A15
open B76N16 (demand finite)
open Side75A15 (collisions)
open private Article169.B76N16.sides Article169.B76N16.Y Article169.B76N16.d5
  Article169.B76N16.js Article169.B76N16.limits Article169.B76N16.paid
  Article169.B76N16.panel Article169.B76N16.actual Article169.B76N16.bounds
  Article169.B76N16.mass Article169.B76N16.revenue Article169.B76N16.dense4
  Article169.B76N16.engel from B76N16
open private Article169.A76N16.sides Article169.A76N16.hit Article169.A76N16.d12
  Article169.A76N16.d34 Article169.A76N16.limits Article169.A76N16.pair11
  Article169.A76N16.kept11 Article169.A76N16.choose_cap from A76N16
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.Incidence75.cap Article169.Incidence75.kept
  Article169.Incidence75.bound Article169.Incidence75.separate Article169.Incidence75.margin
  Article169.Incidence75.paid_rows Article169.Incidence75.item Article169.Incidence75.core
  Article169.Incidence75.price from Incidence75
open private Article169.R70A15.budget from R70A15

local notation "sideSet" => Article169.B76N16.sides
local notation "hit" => Article169.A76N16.hit
local notation "Y" => Article169.B76N16.Y

def gap (N p : ℕ) : ℝ :=
  0.1345 * b N p - 0.015 * countAt N p 1 - ∑ q ∈ off N p, V04.size N q

theorem gap_bounds (hp : p ∈ V20.survivors N) :
    0 ≤ gap N p ∧ gap N p ≤ 0.0295 * (sideSet N p).card - 0.015 * countAt N p 1 := by
  have hb : 0.105 * (b N p:ℝ) ≤ ∑ q ∈ off N p, V04.size N q := by
    rw [BQ01.card hp,mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq => (Article169.A76N16.limits
      (mem_union_left _ hq : q ∈ Article169.A76N16.sides N p)).1
  unfold gap
  rw [Article169.B76N16.js hp]
  push_cast
  constructor
  · linarith only [Article169.Incidence75.margin hp]
  · linarith only [hb,Nat.cast_nonneg (α:=ℝ) (countAt N p 3),
      Nat.cast_nonneg (α:=ℝ) (countAt N p 4),Nat.cast_nonneg (α:=ℝ) (countAt N p 5)]

theorem incidence_eq (hp : p ∈ V20.survivors N) :
    incidence N p = ((start N p).card.choose 2 : ℝ) *
      ((9773/16224) * b N p + (149150587/23862800000) * countAt N p 1 + 0.38 * gap N p) := by
  have hi : (∑ q ∈ off N p, if Tables.level N q = 1 then (1:ℝ) else 0) =
      (countAt N p 1:ℝ) := by
    rw [sum_boole,countAt]
    congr 2
    ext q
    simp only [off,Article169.BQ01.other_eq,mem_filter,mem_union,J12a.band]
    tauto
  have eq : ∀ q ∈ off N p, W N q =
      (9773/16224) + (149150587/23862800000)*(if Tables.level N q = 1 then 1 else 0) +
        0.38*(0.1345 - 0.015*(if Tables.level N q = 1 then 1 else 0) - V04.size N q) := by
    intro q hq
    have h := (mem_filter.mp hq).1
    rw [Article169.BQ01.other_eq] at h
    rcases mem_union.mp h with h|h <;> rw [W,(mem_filter.mp h).2] <;> norm_num [weight]
  rw [incidence,sum_congr rfl eq]
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hi,← BQ01.card hp,gap]
  ring

private theorem margin (hp : p ∈ V20.survivors N) :
    Y N p + gap N p ≤ 0.1345 * (sideSet N p).card - 0.015 * countAt N p 1 +
      0.00825 * countAt N p 3 + 0.01725 * countAt N p 4 + 0.03225 * countAt N p 5 := by
  have h3 : (∑ q ∈ hit N p 3, V04.size N q) ≤ (countAt N p 3:ℝ) * 0.14275 := by
    rw [countAt,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq ↦ ?_
    have hv := (mem_filter.mp (mem_filter.mp hq).1).2
    have ha := lt_of_not_ge (fun h ↦ (show Tables.level N q < 4 by omega).not_ge
      ((V18.le_level_iff (N := N) (q := q) (j := 4) (by decide) (by decide)).mpr h))
    change V04.size N q < ((571/4000:ℚ):ℝ) at ha
    norm_num at ha
    linarith only [ha]
  have h4 : (∑ q ∈ hit N p 4, V04.size N q) ≤ (countAt N p 4:ℝ) * 0.15175 := by
    rw [countAt,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq ↦ (Article169.A76N16.limits (mem_union_right _ (mem_union_right _ hq) :
      q ∈ Article169.A76N16.sides N p)).2.le
  have h5 : (∑ q ∈ hit N p 5, V04.size N q) ≤ (countAt N p 5:ℝ) * 0.16675 := by
    rw [countAt,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun q hq ↦ (Article169.B76N16.limits (mem_union_right _ hq : q ∈ sideSet N p)).2.le

  rw [Article169.B76N16.js hp,Article169.B76N16.Y,Article169.B76N16.sides,
    sum_union (Article169.B76N16.d5 N p),Article169.A76N16.sides,
    sum_union (Article169.A76N16.d12 N p),sum_union (Article169.A76N16.d34 N p),gap]
  push_cast
  linarith only [h3,h4,h5]

/-- In the critical row the old denominator is charged at Y + gap.
Releasing the gap funds 3.8 times its value across ten anchor pairs. -/
theorem pivot {v w u z : ℕ} {y d : ℝ} (hc : v+w+u+z ≤ 4)
    (hy : y+d ≤ 0.1345*4 - 0.015*v + 0.00825*w + 0.01725*u + 0.03225*z)
    (hl : 0.42 ≤ y) (hd : 0 ≤ d) :
    0 ≤ demand 5 4 v w u z + 3.8*d ∧
    (demand 5 4 v w u z + 3.8*d) * (1.89-y) ≤ 25*(589/1500*4-y) := by
  obtain ⟨h0,h1⟩ := Article169.B76N16.dense4 hc hy
  have hb : demand 5 4 v w u z ≤ 19.4 := by
    have hv : (v:ℝ) ≤ 4 := by exact_mod_cast (show v ≤ 4 by omega)
    have ht := Article169.A76N16.choose_cap (show v ≤ 11 by omega)
    norm_num [demand,Nat.choose]
    linarith only [hv,ht,Nat.cast_nonneg (α:=ℝ) w,Nat.cast_nonneg (α:=ℝ) u,
      Nat.cast_nonneg (α:=ℝ) z]
  refine ⟨by linarith only [h0,hd],?_⟩
  linarith only [h1,hd,mul_le_mul_of_nonneg_right hb hd,mul_le_mul_of_nonneg_right hl hd]

private theorem bonus_cap {k : ℕ} (hk : k ≤ 11) :
    0.283 * 0.38 * (k.choose 2:ℝ) ≤ (k:ℝ) := by
  interval_cases k <;> norm_num [Nat.choose]

private theorem cover (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hk : 2 ≤ (start N p).card) :
    demand (start N p).card (sideSet N p).card (countAt N p 1) (countAt N p 3) (countAt N p 4) (countAt N p 5) +
      0.38 * ((start N p).card.choose 2:ℝ) * gap N p ≤
      Article169.B76N16.revenue N p := by
  obtain ⟨hb,hy,hm⟩ := Article169.B76N16.bounds hn hp
  have hv := Next75A15.one_le_side hp
  have hc : countAt N p 1 + countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ (sideSet N p).card := by
    rw [Article169.B76N16.js hp]; omega
  have hf := margin hp
  obtain ⟨hd,hg⟩ := gap_bounds hp
  by_cases he : (start N p).card = 5 ∧ 4 ≤ (sideSet N p).card
  · obtain ⟨h5,hj⟩ := he
    rw [h5]
    have hw : 0 < Article169.B76N16.mass N p := lt_of_lt_of_le (by
      have hx : (4:ℝ) ≤ (sideSet N p).card := by exact_mod_cast hj
      linarith only [hx]) hm
    rcases (show (sideSet N p).card = 4 ∨ (sideSet N p).card = 5 by omega) with h4|hj5
    · rw [h4] at hc hf ⊢
      push_cast at hf
      have hl : 0.42 ≤ Y N p := by
        have h := sum_le_sum (s := sideSet N p) fun q hq => (Article169.B76N16.limits hq).1
        rw [sum_const,nsmul_eq_mul,h4] at h
        unfold Article169.B76N16.Y
        push_cast at h
        linarith only [h]
      rw [show 0.38 * (Nat.choose 5 2 : ℝ) = 3.8 by norm_num [Nat.choose]]
      obtain ⟨h0,h1⟩ := pivot hc hf hl hd
      refine Article169.B76N16.engel hn hp h5 h0 hw ?_
      rw [Article169.B76N16.mass,h4]
      push_cast
      exact h1
    · rw [hj5] at hc hg ⊢
      push_cast at hg
      have hu := Article169.A76N16.choose_cap (show countAt N p 1 ≤ 11 by omega)
      have hx : (countAt N p 1:ℝ) ≤ 5 := by exact_mod_cast (show countAt N p 1 ≤ 5 by omega)
      refine le_trans (b := (25.9:ℝ)) ?_ (Article169.B76N16.engel hn hp h5 (by norm_num) hw ?_)
      · norm_num [demand,Nat.choose]
        linarith only [hu,hx,hg,Nat.cast_nonneg (α := ℝ) (countAt N p 3),
          Nat.cast_nonneg (α := ℝ) (countAt N p 4),Nat.cast_nonneg (α := ℝ) (countAt N p 5)]
      · rw [Article169.B76N16.mass,hj5]
        push_cast
        linarith only [hy]
  · have hm0 : 0 ≤ Article169.B76N16.mass N p := le_trans (by positivity) hm
    have h := sum_le_sum (s := start N p) fun r hr ↦
      div_le_div_of_nonneg_left hm0
        (show 0 < 0.178 + V04.size N r by
          have hh := (BM19.start_size hr).1
          unfold ordinary at hh
          linarith only [hh])
        (show 0.178 + V04.size N r ≤ 0.283 by linarith only [(BM19.start_size hr).2])
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc] at h
    refine le_trans ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.283)).mpr ?_) h
    rw [mul_comm _ (0.283:ℝ)]
    have h1 := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (start N p).card)
    have h2 := mul_le_mul_of_nonneg_right (bonus_cap (show (start N p).card ≤ 11 by omega)) hd
    unfold Article169.B76N16.mass
    linarith only [h1,h2,finite hk hb hc he]

local notation "pair11" => Article169.A76N16.pair11
private def bill (N p : ℕ) : ℝ := Article169.Incidence75.price N p
local notation "item" => Article169.Incidence75.item

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N \ single N) :
    incidence N p + (2999/5094) * item N p 3 +
      (2891/5094) * item N p 4 + (2711/5094) * item N p 5 + 0.00003 * pair11 N p +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) ≤
        Recovery67.extra N p + bill N p := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  have hv := (mem_inter.mp hc).1
  rw [incidence_eq hv]
  unfold Article169.Incidence75.item Article169.A76N16.pair11 bill Article169.Incidence75.price
  by_cases hk : 2 ≤ (start N p).card
  · have hr := cover hn hv hk
    rw [Article169.B76N16.js hv,demand,Article169.B76N16.revenue] at hr
    push_cast at hr
    simp only [← Article169.B76N16.actual,sum_add_distrib] at hr
    have h := sum_le_sum (s := start N p) fun r hq ↦ sub_le_sub_left (Article169.B76N16.paid hq) (1:ℝ)
    rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    rw [Recovery67.extra,R66A11.slack]
    linarith only [hr,hi,h,Article169.B76N16.panel hv]
  · have hn1 : (start N p).card ≠ 1 := fun he ↦ hs (mem_filter.mpr ⟨hc,he⟩)
    have hz : (start N p).card = 0 := by omega
    norm_num [hz,Nat.choose]
    exact add_nonneg (Recovery67.nonnegative hn hc) (Article169.R66A12.row_nonneg _ _ _)

/-- A single charge on each of 001, 002, 003, 004, 005 and 011. The 011 coefficient
on a singleton is 0.106, of which 0.00003 funds the unrestricted moment. -/
theorem aggregate (hn : threshold ≤ N) :
    mixed N - 1210 * (H N / 10^150) +
      (2999/5094) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/5094) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/5094) * (A76N13.missed005 N - 1210 * (H N / 10^150)) +
      0.00003 * (Fine66.tri N 0 1 - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N + 0.10597 * Next75A15.singlePairs N +
      0.13074 * ((collisions N).card:ℝ) + (589/1698) * Side75A15.unusedHits N ≤
      Finish67.spill N + Panel74.unused N := by
  have hw : mixed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, incidence N p := by
    refine Article169.Incidence75.kept hn (incidence N) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hc := Article169.R70A15.budget hp
      refine le_trans ?_ (Article169.Incidence75.bound hp (show b N p ≤ 11 by omega))
      unfold incidence
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h := sum_le_sum (s := off N p) fun q hq =>
        (w_max (mem_filter.mp hq).1).2.trans (show (0.6142:ℝ) ≤ 1 by norm_num)
      simpa only [sum_const,nsmul_eq_mul,mul_one,← BQ01.card hp] using h
    · simp [incidence,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [Article169.Incidence75.item,(mem_filter.mp hp).2])
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change A76N13.missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  change Side75A13.missed003 N - _ ≤ _ at h3
  have hh : (∑ p ∈ single N, ((start N p).card.choose 3:ℝ)) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    simp [(mem_filter.mp hp).2,Nat.choose]
  have ht := Coupled69.clean hn
  rw [BP14.cleanTriples,← sub_zero (∑ p ∈ Base57.clean N, ((start N p).card.choose 3:ℝ)),
    ← hh,← sum_sdiff_eq_sub (show single N ⊆ Base57.clean N from filter_subset _ _)] at ht
  have h4 : (∑ p ∈ Base57.clean N \ single N, ((start N p).card.choose 4:ℝ)) ≤
      Quartic70.fourth N := sum_le_sum_of_subset_of_nonneg
    (sdiff_subset.trans (show Base57.clean N ⊆ V20.survivors N from inter_subset_left))
    (fun _ _ _ ↦ Nat.cast_nonneg _)
  have hs : Base57.clean N \ single N ⊆ V20.survivors N \ R66A13.both N := by
    intro p hp
    refine mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).1,fun hb ↦ ?_⟩
    have hv : p ∈ BQ19.positive N :=
      (mem_union.mp hb).elim R64A06.active_positive R64A06.active_positive
    exact (mem_sdiff.mp hp).2 (mem_filter.mp hv).1
  have hp := Article169.Incidence75.separate N hs
  have hv := sum_le_sum (s := Base57.clean N \ single N) fun p hp ↦
    point hn hp
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold bill at hv
  have hs' := A76N16.single_refund hn
  unfold outside at hs'
  linarith only [hw,h3,h04,h05,ht,h4,hp,hv,Article169.A76N16.kept11 hn,hs']

/-- All the credits in Short76.cost are retained, including the singleton balance. -/
theorem rebates (N : ℕ) :
    Short76.cost N = Reduction74.cost N - (Panel74.surplus N +
      (589/1698) * Side75A15.unusedHits N + 0.13074 * ((Side75A15.collisions N).card:ℝ))
      - 0.10597 * Next75A15.singlePairs N := rfl


open private Article169.A76N13.family Article169.A76N13.loss Article169.A76N13.valid
  Article169.A76N13.fifth from A76N13
open private Article169.B76N13.fourth from B76N13
open private Article169.Next75A13.family Article169.Next75A13.cost Article169.Next75A13.lev
  Article169.Next75A13.estimate Article169.Next75A13.count_le Article169.Next75A13.scale from Next75A13
open private Article169.Dual69.early from Dual69

private def key (N : ℕ) (S : Finset ℕ) :=
  (Article169.BQ14.rows S (J12a.band N 0)).image Article169.BQ14.pack

private theorem separated {S T : Finset ℕ} (hs : Disjoint S (J12a.band N 0))
    (hd : Disjoint S T) : Disjoint (key N S) (key N T) := by
  refine disjoint_left.mpr fun t ht ht' => ?_
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨⟨r,v⟩,hy,hy'⟩ := mem_image.mp ht'
  have h : q ∈ insert r v := by
    change insert r v = insert q u at hy'
    rw [hy']
    exact mem_insert_self _ _
  rcases mem_insert.mp h with rfl|h
  · exact disjoint_left.mp hd (mem_product.mp hx).1 (mem_product.mp hy).1
  · exact disjoint_left.mp hs (mem_product.mp hx).1 ((mem_powersetCard.mp (mem_product.mp hy).2).1 h)

private theorem separate0 {S : Finset ℕ} (hs : Disjoint S (J12a.band N 0)) :
    Disjoint (key N S) (Triple67.window N) := by
  refine disjoint_left.mpr fun t ht ht' => ?_
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
  exact disjoint_left.mp hs (mem_product.mp hx).1
    ((mem_powersetCard.mp ht').1 (mem_insert_self q u))

private def Good (N : ℕ) (S : Finset (Finset ℕ)) : Prop :=
  (∀ t ∈ S, ∃ l, t ∈ Scheme53.eligible N l) ∧
  (∀ t ∈ S, (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
    (N:ℝ)^(0.499899:ℝ))

private theorem join {S T : Finset (Finset ℕ)} (hs : Good N S) (ht : Good N T) :
    Good N (S ∪ T) :=
  ⟨fun t h => (mem_union.mp h).elim (hs.1 t) (ht.1 t),
   fun t h => (mem_union.mp h).elim (hs.2 t) (ht.2 t)⟩

private theorem early_good (hn : threshold ≤ N) {S : Finset (Finset ℕ)}
    (hs : S ⊆ (early N).powersetCard 3) : Good N S := by
  refine ⟨?_,fun _ ht => BG17.support hn (hs ht)⟩
  intro t ht
  obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn (hs ht)
  exact ⟨l,hl⟩

private theorem good3 (hn : threshold ≤ N) : Good N (Article169.A76N13.family N 3) := by
  have hs : ∀ t ∈ Article169.A76N13.family N 3, ∃ k, t ∈ Scheme53.eligible N k := by
    intro t ht
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    refine Article169.R66A14.valid hn fun a ha ↦ ?_
    change a ∈ insert q u at ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨(mem_filter.mp hq).1,((mem_filter.mp hq).2.trans_lt (by decide : 3 < 16))⟩
    · have h := mem_filter.mp ((mem_powersetCard.mp hu).1 ha)
      exact ⟨h.1,h.2.trans_lt (by decide)⟩
  have hu : ∀ t ∈ Article169.A76N13.family N 3, (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro t ht
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    obtain ⟨hu',hc⟩ := mem_powersetCard.mp hu
    change u.card = 2 at hc
    obtain ⟨p,r,hpr,rfl⟩ := card_eq_two.mp hc
    exact (Article169.Next75A13.lev hn hq (hu' (mem_insert_self _ _))
      (hu' (mem_insert_of_mem (mem_singleton_self _))) hpr).1
  exact ⟨hs,hu⟩

private def shared (N : ℕ) :=
  loss N (Article169.R71A12.family N) + loss N (Article169.A76N13.family N 3) +
  loss N (Article169.A76N13.family N 4) + loss N (Article169.A76N13.family N 5)

/-- The 000 and 00i progressions, i = 1,...,5, use a single distribution budget. -/
private theorem common (hn : threshold ≤ N) (he : Even N) :
    shared N + loss N (Triple67.window N) ≤ 3 * totalErr N := by
  have hd (i : ℕ) (hi : 3 ≤ i) : Disjoint (Article169.R71A12.family N)
      (Article169.A76N13.family N i) := by
    refine separated (Article169.BQ14.apart N).symm ?_
    refine disjoint_left.mpr fun q h g => ?_
    have hx := (mem_filter.mp (mem_sdiff.mp h).1).2
    have hy := (mem_filter.mp g).2
    omega
  have hh (i j : ℕ) (hi : i ≠ 0) (h : i ≠ j) : Disjoint (Article169.A76N13.family N i)
      (Article169.A76N13.family N j) :=
    separated (Article169.BQ13.bands_disjoint hi) (Article169.BQ13.bands_disjoint h)
  have hz (i : ℕ) (hi : i ≠ 0) : Disjoint (Article169.A76N13.family N i) (Triple67.window N) :=
    separate0 (Article169.BQ13.bands_disjoint hi)
  have hz' : Disjoint (Article169.R71A12.family N) (Triple67.window N) :=
    separate0 (Article169.BQ14.apart N).symm
  have d4 := disjoint_union_left.mpr ⟨hd 4 (by decide),hh 3 4 (by decide) (by decide)⟩
  have d5 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hd 5 (by decide),hh 3 5 (by decide) (by decide)⟩,hh 4 5 (by decide) (by decide)⟩
  have d0 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨hz',hz 3 (by decide)⟩,hz 4 (by decide)⟩,hz 5 (by decide)⟩
  have h4 : Good N (Article169.A76N13.family N 4) := Article169.A76N13.valid hn (Or.inl rfl)
  have h5 : Good N (Article169.A76N13.family N 5) := Article169.A76N13.valid hn (Or.inr rfl)
  have h0 : Good N (Triple67.window N) := early_good hn (fun _ h => Article169.Dual69.early h)
  have h := join (join (join (join (early_good hn (Article169.R71A12.subset N)) (good3 hn)) h4) h5) h0
  unfold shared loss
  rw [← sum_union (hd 3 (by decide)),← sum_union d4,← sum_union d5,← sum_union d0,
    show (3:ℝ) = 1 + 2 by norm_num]
  exact BM17.mixed_abs_sum (D := BE07.radius N) hn h.1 h.2 false (by norm_num)
    (fun _ _ => BL17.beta_le_two hn he _ _)

private theorem exact3 (hn : threshold ≤ N) (he : Even N) :
    0.00033337898605950 * (H N + 0.99999999999 * (H N / log N)) ≤
      Side75A13.missed003 N + loss N (Article169.A76N13.family N 3) := by
  have h := Article169.Next75A13.estimate hn he
  unfold Article169.Next75A13.scale Article169.R66A14.X at h
  simp only [Article169.Next75A13.cost,sum_add_distrib] at h
  change _ ≤ _ + loss N (Article169.Next75A13.family N)
  unfold loss
  have hp := P13.hpos (above hn)
  linarith only [h,Article169.Next75A13.count_le N,R66A01.base_lower hn he,hp,
    div_nonneg hp.le (Real.log_natCast_nonneg N)]

private theorem exact0 (hn : threshold ≤ N) (he : Even N) :
    0.00749985724539 * (H N + 0.99999999999 * (H N / log N)) - loss N (Triple67.window N) ≤
      Base58.triples N := by
  rw [Base58.triples,BM17.anchor_eq,loss]
  refine le_trans (sub_le_sub (R71A13.main_with_log_finer hn he) le_rfl) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem shared_nn (N : ℕ) : 0 ≤ shared N :=
  add_nonneg (add_nonneg (add_nonneg (loss_nn _ _) (loss_nn _ _)) (loss_nn _ _)) (loss_nn _ _)

theorem mixed_lower (hn : threshold ≤ N) (he : Even N) :
    0.00852818524929918 * (H N + 0.99999999999 * (H N / log N)) -
      1.8426 * totalErr N ≤ mixed N := by
  have h := common hn he
  unfold shared at h
  linarith only [h,mixed_exact hn he,loss_nn N (Triple67.window N),
    loss_nn N (Article169.A76N13.family N 3),loss_nn N (Article169.A76N13.family N 4),
    loss_nn N (Article169.A76N13.family N 5)]

private theorem raw (hn : threshold ≤ N) (he : Even N) :
    0.60728025224482888 * H N + 0.61477553398036405 * (H N / Real.log N) +
      3 * Base58.triples N - (698232547/28300000) * totalErr N - 0.6142 * shared N -
      Short76.cost N < ((Band59.short N).card:ℝ) := by
  have ha := A76N04.short_raw hn he
  unfold Finish67.charge at ha
  unfold Short76.cost Count75.cost Rank75.credit
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  have h4 := Article169.B76N13.fourth hn he
  have h5 := Article169.A76N13.fifth hn he
  change _ ≤ _ + loss N (Article169.A76N13.family N 4) at h4
  change _ ≤ _ + loss N (Article169.A76N13.family N 5) at h5
  unfold shared
  linarith only [ha,aggregate hn,mixed_exact hn he,exact3 hn he,h4,h5,
    loss_nn N (Article169.A76N13.family N 3),loss_nn N (Article169.A76N13.family N 4),
    loss_nn N (Article169.A76N13.family N 5),Next75A19.mixed_lower_log hn he,
    QuarticEnvelope74.bound hn he,Rank75.priced hn he,P13.hpos (above hn),hq]

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.60728025224482888 * H N + 0.61477553398036405 * (H N / Real.log N) +
      3 * Base58.triples N - (750378127/28300000) * totalErr N -
      Short76.cost N < ((Band59.short N).card:ℝ) := by
  linarith only [raw hn he,common hn he,loss_nn N (Triple67.window N)]

theorem short (hn : threshold ≤ N) (he : Even N) :
    0.62977982398099888 * H N + 0.63727510571630905 * (H N / Real.log N) -
      (952932547/28300000) * totalErr N -
      Short76.cost N < ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (Real.log_natCast_nonneg N)
  linarith only [raw hn he,exact0 hn he,common hn he,shared_nn N,hq]

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.62977982398099888 * H N + 0.63727510571630905 * (H N / Real.log N) -
      (952932547/28300000) * totalErr N - Short76.cost N < (D b170 N:ℝ) :=
  (short hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))

/-- Eliminate the actual third moment before bounding either signed sum.
The pair and triple errors share the distribution estimate. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    3 * (65.788531854259731422 * (H N + 0.999999999999 * (H N / Real.log N)) +
      Count75.gain N - 31.982212400001351520237 * totalErr N - Sharp54.bill N) +
    35.7946184 * (0.60728025224482888 * H N + 0.61477553398036405 * (H N / Real.log N) -
      (750378127/28300000) * totalErr N - Short76.cost N) <
    89.7946184 * (D b170 N:ℝ) := by
  have h := Next75A17.tradeoff hn he
  have hs : ((Band59.short N).card:ℝ) ≤ D b170 N :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Budget64.S Next75A17.cap at h
  unfold Count75.gain Next75A17.cap Sharp54.bill
  linarith only [h,R70A12.marked_le N,R71A08.base_tight hn he,Sharp54.account hn,
    before hn he,hs,hp,hq]

#print axioms mixed_lower
#print axioms common
#print axioms pivot
#print axioms incidence_eq
#print axioms aggregate
#print axioms before
#print axioms floor_count
#print axioms joint
end Article169.A77N16
