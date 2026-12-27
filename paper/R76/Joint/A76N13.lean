import Close75

/-! The 004 and 005 moments with separate logarithmic grids.
For key 005, the positive region has total width only
0.499899 - 4 * (100/1149) - 0.15175. The two anchor grids therefore
use different meshes. The distribution error is charged once per key.
The affine minorant and the diagonal argument adapt Next75A13. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A76N13
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ14.rows Article169.BQ14.pack Article169.BQ14.unique from Route60.Q14
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.R66A14.ap Article169.R66A14.ps Article169.R66A14.valid
  Article169.R66A14.level Article169.R66A14.X Article169.R66A14.x0 from R66A14
open private Article169.BD11.big Article169.BD11.block from Route55.D11
attribute [local irreducible] Mertens52.eps
variable {N p q r i k : ℕ} {t : Finset ℕ}

private def codes : Finset ℕ := {40,4,50,5}
private def band (k : ℕ) := if 10 ≤ k then 0 else k
private def fine (k : ℕ) : Prop := k = 50 ∨ k = 5
private instance (k : ℕ) : Decidable (fine k) := by unfold fine; infer_instance
private def num (k : ℕ) := if fine k then 9 else 20
private def edge (k i : ℕ) : ℚ :=
  (if 10 ≤ k then 0.087032202 else if k = 4 then 0.14275 else 0.15175) +
    (if fine k then 0.00000201 else 0.00041) * i
private def node (k i : ℕ) : ℚ :=
  (edge k i + edge k (i+1))/2 + (if fine k then 3/10^8 else 1/10^9)
private def wt (k i : ℕ) : ℚ :=
  2*((edge k (i+1)-edge k i)/(edge k (i+1)+edge k i)) - 2/10^12
private def tile (N k i : ℕ) :=
  (primes (Cut.z N (edge k (i+1))) \ primes (Cut.z N (edge k i))).filter fun p => ¬ p ∣ N
private def F (x y z : ℝ) := max (0.325834595 - (x+y+z)) 0
private def grid (k : ℕ) (f : ℝ → ℝ) := ∑ i ∈ range (num k), f (node k i) * wt k i
private def gridQ (k : ℕ) (f : ℚ → ℚ) := ∑ i ∈ range (num k), f (node k i) * wt k i
private def value (k : ℕ) := gridQ (10*k) fun z => gridQ (10*k) fun y => gridQ k fun x =>
  max (0.325834595 - (z+y+x)) 0

set_option maxHeartbeats 60000000 in
private theorem numeric4 : (0.000000241347677 : ℚ) ≤ value 4 := by decide +kernel

private theorem numeric5 : (0.00000000000000000585805 : ℚ) ≤ value 5 := by decide +kernel

private theorem table (hk : k ∈ codes) (hi : i ∈ range (num k)) :
    0.01 ≤ (edge k i : ℝ) ∧ (edge k i : ℝ) ≤ edge k (i+1) ∧
    (edge k (i+1) : ℝ) ≤ 1 ∧ Range52.edge (band k) ≤ (edge k i : ℝ) ∧
    (edge k (i+1) : ℝ) ≤ Range52.edge (band k+1) ∧ 0 ≤ (wt k i : ℝ) ∧
    0 ≤ (node k i : ℝ) ∧ (edge k (i+1):ℝ) - edge k i + 1/10^22 ≤
      (node k i : ℝ) * wt k i := by
  have h : ∀ k ∈ codes, ∀ i ∈ range (num k),
      0.01 ≤ edge k i ∧ edge k i ≤ edge k (i+1) ∧ edge k (i+1) ≤ 1 ∧
      Tables.edges.getD (band k) 0 ≤ edge k i ∧ edge k (i+1) ≤ Tables.edges.getD (band k+1) 0 ∧
      0 ≤ wt k i ∧ 0 ≤ node k i ∧ edge k (i+1) - edge k i + 1/10^22 ≤ node k i * wt k i :=
    by decide +kernel
  obtain ⟨a,b,c,d,e,f,g,h'⟩ := h k hk i hi
  have ha := Rat.cast_le (K := ℝ) |>.mpr a
  have hh := Rat.cast_le (K := ℝ) |>.mpr h'
  push_cast at ha hh
  exact ⟨ha,Rat.cast_le.mpr b,by exact_mod_cast c,Rat.cast_le.mpr d,Rat.cast_le.mpr e,
    Rat.cast_nonneg.mpr f,Rat.cast_nonneg.mpr g,hh⟩

private theorem tile_sub (hn : threshold ≤ N) (hk : k ∈ codes)
    (hi : i ∈ range (num k)) : tile N k i ⊆ J12a.band N (band k) := by
  obtain ⟨_,_,_,hl,hu,_⟩ := table hk hi
  rw [BD11.band_eq hn (by unfold band; split <;> omega : band k < 16)]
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
      push_cast
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h' (by split <;> norm_num))
    have hz : Cut.z N (edge k (i+1)) ≤ Cut.z N (edge k j) :=
      Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hu)
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨hu',hpr⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
    exact (mem_sdiff.mp (mem_filter.mp hq).1).2
      (mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hu').trans_le hz),hpr⟩)
  exact fun _ _ _ _ h => (lt_or_gt_of_ne h).elim aux (fun hh => (aux hh).symm)

private theorem mass (hn : threshold ≤ N) (hk : k ∈ codes)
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

private theorem moment (hn : threshold ≤ N) (hk : k ∈ codes) (hi : i ∈ range (num k)) :
    (∑ q ∈ tile N k i, (log q / log N) / ((q:ℝ)-1)) ≤
      (edge k (i+1) : ℝ) - edge k i + 1/10^22 := by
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
    change _ ≤ (b-a+1/10^22)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private def axis (N k : ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ J12a.band N k, f (V04.size N p) * Z13.a p

private theorem integrate (hn : threshold ≤ N) (hk : k ∈ codes) (x y : ℝ) :
    grid k (F x y) ≤ axis N (band k) (F x y) := by
  have hsub : (range (num k)).biUnion (tile N k) ⊆ J12a.band N (band k) := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    exact tile_sub hn hk hi hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun p =>
    F x y (V04.size N p) * Z13.a p) hsub (fun _ hp _ =>
      mul_nonneg (le_max_right _ _) (Article169.R66A14.ap hp)))
  rw [sum_biUnion (dis hn k)]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨_,_,_,_,_,_,hc,hm⟩ := table hk hi
  have ha (p : ℕ) (hp : p ∈ tile N k i) := Article169.R66A14.ap (tile_sub hn hk hi hp)
  by_cases h : 0.325834595 - (x+y+(node k i:ℝ)) ≤ 0
  · rw [F,max_eq_right h,zero_mul]
    exact sum_nonneg fun p hp => mul_nonneg (le_max_right _ _) (ha p hp)
  rw [F,max_eq_left (le_of_not_ge h)]
  have hu := (moment hn hk hi).trans hm
  have hd := mul_le_mul_of_nonneg_left (mass hn hk hi)
    (show 0 ≤ 0.325834595 - (x+y) by linarith only [hc,h])
  refine le_trans (b := ∑ p ∈ tile N k i, (0.325834595 - (x+y) - V04.size N p) * Z13.a p) ?_ ?_
  · simp only [sub_mul,sum_sub_distrib,← mul_sum]
    unfold Z13.a at hd ⊢
    unfold V04.size
    simp only [mul_one_div] at hd ⊢
    linarith only [hu,hd]
  · refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (ha p hp)
    rw [sub_sub]
    exact le_max_left _ _

private theorem mono (hk : k ∈ codes) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    grid k f ≤ grid k g := sum_le_sum fun _ hi =>
  mul_le_mul_of_nonneg_right (h _) (table hk hi).2.2.2.2.2.1

private theorem exchange (N i j : ℕ) (f : ℝ → ℝ → ℝ) :
    grid i (fun x => axis N j (f x)) =
      axis N j (fun y => grid i (fun x => f x y)) := by
  unfold grid axis
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem amono (N k : ℕ) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    axis N k f ≤ axis N k g := sum_le_sum fun _ hp =>
  mul_le_mul_of_nonneg_right (h _) (Article169.R66A14.ap hp)

private theorem integrated (hn : threshold ≤ N) (hk : k = 4 ∨ k = 5) :
    (value k:ℝ) ≤ axis N k (fun x => axis N 0 (fun y => axis N 0 (F x y))) := by
  have flip (x y z : ℝ) : F x y z = F x z y := by unfold F; rw [add_right_comm]
  have turn (x y z : ℝ) : F x y z = F z y x := by unfold F; rw [add_comm (x+y),add_comm x,add_assoc]
  have ha : 10*k ∈ codes := by rcases hk with rfl|rfl <;> decide
  have hb : k ∈ codes := by rcases hk with rfl|rfl <;> decide
  have anchor (x y : ℝ) : grid (10*k) (F x y) ≤ axis N 0 (F x y) := by
    simpa only [show band (10*k) = 0 by unfold band; split <;> omega] using integrate hn ha x y
  have single (x y : ℝ) : grid k (F x y) ≤ axis N k (F x y) := by
    simpa only [show band k = k by unfold band; split <;> omega] using integrate hn hb x y
  calc
    (value k:ℝ) = grid (10*k) (fun z => grid (10*k) (fun y => grid k (F z y))) := by
      unfold value gridQ grid F
      push_cast
      norm_num only [Rat.cast_ofScientific]
    _ ≤ grid (10*k) (fun z => grid (10*k) (fun y => axis N k (F z y))) :=
      mono ha fun z => mono ha fun y => single z y
    _ = axis N k (fun x => grid (10*k) (fun z => grid (10*k) (F x z))) := by
      simp_rw [exchange N (10*k) k (F _)]
      rw [exchange N (10*k) k (fun z x => grid (10*k) (fun y => F z y x))]
      have hh (x z : ℝ) : (fun y => F z y x) = F x z :=
        funext fun y => (turn z y x).trans (flip x y z)
      simp_rw [hh]
    _ ≤ axis N k (fun x => grid (10*k) (fun z => axis N 0 (F x z))) :=
      amono N k fun x => mono ha fun z => anchor x z
    _ ≤ _ := by
      refine amono N k fun x => ?_
      rw [exchange]
      refine amono N 0 fun y => ?_
      rw [show (fun z => F x z y) = F x y from funext fun z => flip _ _ _]
      exact anchor x y

private theorem factor {s d : ℝ} (hs : s = (0.499899-d)*11.49)
    (hu : s ≤ 2.103643) (hd : d ≤ 0.325834595) :
    18.5126 * (0.325834595-d) ≤ buchstabf cBuchstab s - 25000 * Mertens52.eps := by
  have hl : 2 ≤ s := by linarith only [hs,hd]
  have hp : 0 < s := by linarith only [hl]
  have endpoint : 0.098616525 ≤ log (1.103643:ℝ) := by
    let x : ℝ := 0.103643 / 2.103643
    have h := sum_range_le_log_div (show 0 ≤ x by norm_num [x])
      (show x < 1 by norm_num [x]) 4
    rw [show (1+x)/(1-x) = 1.103643 by norm_num [x]] at h
    norm_num [x,sum_range_succ] at h
    linarith only [h]
  have hlog : 0.951502 * (s-2) ≤ log (s-1) := by
    let a := (s-2)/0.103643
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
    have hb : 0 ≤ 1-a := sub_nonneg.mpr
      ((div_le_iff₀ (by norm_num : (0:ℝ) < 0.103643)).mpr (by linarith only [hu]))
    have h := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1.103643:ℝ) ∈ Set.Ioi 0 by norm_num) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
      ha hb (by ring)
    simp only [smul_eq_mul,log_one,mul_zero,add_zero] at h
    rw [show a * 1.103643 + (1-a) * 1 = s-1 by unfold a; ring] at h
    have h' := (mul_le_mul_of_nonneg_left endpoint ha).trans h
    have heq : s-2 = a * 0.103643 := by unfold a; ring
    linarith only [h',ha,heq]
  have hh := mul_le_mul Article169.BG08.constant_lower hlog
    (by have := sub_nonneg.mpr hl; positivity) cBuchstab_pos.le
  have he : 25000 * Mertens52.eps ≤ 1 / 10^10 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 9995))
  rw [buchstabf_eq_on_2_4 _ hl (by linarith only [hu]),le_sub_iff_add_le,le_div_iff₀ hp]
  refine le_trans (mul_le_mul (add_le_add le_rfl he) hu hp.le
    (by have := sub_nonneg.mpr hd; positivity)) ?_
  linarith only [hh,hs,hd]

private def scale (N : ℕ) := Article169.R66A14.X N * 18.5126
private def cost (N : ℕ) (t : Finset ℕ) :=
  V04.restricted N ordinary (fun _ => 1) (modulus t) + BG08.loss N (BE07.radius N) t
private def cell (N q : ℕ) (z : ℕ × ℕ) :=
  F (V04.size N q) (V04.size N z.1) (V04.size N z.2) * Z13.a z.2 * Z13.a z.1

private theorem scale_pos (he : Even N) : 0 ≤ scale N :=
  mul_nonneg (Article169.R66A14.x0 he) (by norm_num)

private theorem side_bounds (hk : k = 4 ∨ k = 5) (hq : q ∈ J12a.band N k) :
    0.14275 ≤ V04.size N q ∧ V04.size N q ≤ 0.16675 := by
  have h : Tables.level N q = k := (mem_filter.mp hq).2
  have ha := (V18.le_level_iff (N := N) (q := q) (j := 4) (by decide) (by decide)).mp
    (show 4 ≤ Tables.level N q by omega)
  have hb := lt_of_not_ge (fun hh ↦ (show Tables.level N q < 6 by omega).not_ge
    ((V18.le_level_iff (N := N) (q := q) (j := 6) (by decide) (by decide)).mpr hh))
  change (((571/4000:ℚ):ℝ)) ≤ V04.size N q at ha
  change V04.size N q < ((667/4000:ℚ):ℝ) at hb
  norm_num at ha hb
  constructor <;> linarith only [ha,hb]

private theorem lev (hn : threshold ≤ N) (hk : k = 4 ∨ k = 5) (hq : q ∈ J12a.band N k)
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

private theorem cell_le (hn : threshold ≤ N) (he : Even N) (hk : k = 4 ∨ k = 5) (hq : q ∈ J12a.band N k)
    (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0) (hpr : p ≠ r) :
    scale N * Z13.a q * cell N q (p,r) ≤ cost N {q,p,r} := by
  let d := V04.size N q + V04.size N p + V04.size N r
  by_cases hd : d ≤ 0.325834595
  · have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : k ≠ 0)) hq
    have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
      have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
        simp [(Prime55.facts hn (mem_filter.mp hq).1).1,(Prime55.facts hn (mem_filter.mp hp).1).1,
          (Prime55.facts hn (mem_filter.mp hr).1).1]
      rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
          show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
    have hu : (0.499899-d)*11.49 ≤ 2.103643 := by
      have h1 := (BM19.band_size hp).1
      have h2 := (BM19.band_size hr).1
      unfold d
      unfold ordinary at h1 h2
      linarith only [h1,h2,(side_bounds hk hq).1]
    have hf : 18.5126 * (0.325834595-d) ≤ Kernel53.factor false N ordinary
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
      · change scale N * Z13.a q * (max (0.325834595-d) 0 * Z13.a r * Z13.a p) = _
        rw [max_eq_left (sub_nonneg.mpr hd),scale]
        ring
      · rw [← hv]
        unfold Article169.R66A14.X Ideal53.price
        ring
    · have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
        (modulus {q,p,r}) (BE07.radius N {q,p,r})).1
      rw [cost,← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
      exact (sub_le_sub_left h _).trans (le_abs_self _)
  · change scale N * Z13.a q * (max (0.325834595-d) 0 * Z13.a r * Z13.a p) ≤ _
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hd)),zero_mul,zero_mul,mul_zero,cost,
      ← Prime55.count_eq,S14.count]
    exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)


private theorem mass_one (hn : threshold ≤ N) (hk : k = 0 ∨ k = 4 ∨ k = 5) :
    (∑ p ∈ J12a.band N k, Z13.a p) ≤ 1 := by
  refine le_trans (BL09.band_numeric hn (by omega : k < 16)) ?_
  rcases hk with rfl|rfl|rfl <;> norm_num [BL09.width,List.getD]

private theorem repeats (hn : threshold ≤ N) (hk : k = 4 ∨ k = 5) (hq : q ∈ J12a.band N k) :
    (∑ p ∈ J12a.band N 0, cell N q (p,p)) ≤ 1/10^28 := by
  refine le_trans (b := (∑ p ∈ J12a.band N 0, Z13.a p) * (1/10^28)) ?_
    (by linarith only [mass_one hn (Or.inl rfl : 0 = 0 ∨ (0:ℕ) = 4 ∨ (0:ℕ) = 5)])
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  have hb := Article169.BD11.big hn (BL09.endpoints (by decide : 0 < 16)).1
    (BL09.band_subset hn (by decide : 0 < 16) hp)
  have hv : Z13.a p ≤ 1/10^28 := one_div_le_one_div_of_le (by norm_num) (by linarith [hb.1])
  have hf : F (V04.size N q) (V04.size N p) (V04.size N p) ≤ 1 := by
    have h := (BM19.band_size hp).1
    unfold ordinary at h
    exact max_le (by linarith only [h,(side_bounds hk hq).1]) zero_le_one
  have ha := Article169.R66A14.ap hp
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hf ha).trans_eq (one_mul _)) hv ha ha

private theorem square (hn : threshold ≤ N) (heven : Even N) (hk : k = 4 ∨ k = 5) (hr : r ∈ J12a.band N k) :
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

def mixed (N k : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, ((Base60.a N p).choose 2 : ℝ) * BQ16.countAt N p k

def missed005 (N : ℕ) := mixed N 5

private def family (N k : ℕ) :=
  (Article169.BQ14.rows (J12a.band N k) (J12a.band N 0)).image Article169.BQ14.pack

/-- Each triple is counted once. The family contains every unordered anchor pair. -/
private theorem count_le (N : ℕ) (hk : k = 4 ∨ k = 5) :
    (∑ t ∈ family N k, V04.restricted N ordinary (fun _ => 1) (modulus t)) ≤ mixed N k := by
  rw [family,sum_image (Article169.BQ14.unique (Article169.BQ13.bands_disjoint (by omega : k ≠ 0)))]
  simp only [mixed,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := Article169.BQ14.rows _ _)]
  refine sum_le_sum fun p _ => ?_
  simp only [sum_boole]
  have hsub : (Article169.BQ14.rows (J12a.band N k) (J12a.band N 0)).filter
      (fun x => modulus (Article169.BQ14.pack x) ∣ N-p) ⊆
      (J12a.band N k).filter (fun q => q ∣ N-p) ×ˢ (Anchor57.start N p).powersetCard 2 := by
    rintro ⟨r,u⟩ hx
    obtain ⟨hm,hd⟩ := mem_filter.mp hx
    obtain ⟨hr,hu⟩ := mem_product.mp hm
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    change modulus (insert r u) ∣ N-p at hd
    have h (q : ℕ) (hq : q ∈ insert r u) : q ∣ N-p :=
      dvd_trans (Finset.dvd_prod_of_mem (fun i : ℕ => i) hq) hd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hr,h r (mem_insert_self _ _)⟩,
      mem_powersetCard.mpr ⟨fun q hq => mem_filter.mpr
        ⟨hs hq,h q (mem_insert_of_mem hq)⟩,hc⟩⟩
  have hh := card_le_card hsub
  rw [card_product,card_powersetCard,mul_comm] at hh
  unfold Base60.a
  exact_mod_cast hh

private def loss (N k : ℕ) := ∑ t ∈ family N k, BG08.loss N (BE07.radius N) t
private theorem valid (hn : threshold ≤ N) (hk : k = 4 ∨ k = 5) :
    (∀ t ∈ family N k, ∃ l, t ∈ Scheme53.eligible N l) ∧
    (∀ t ∈ family N k, (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
      (N:ℝ)^(0.499899:ℝ)) := by
  have hs : ∀ t ∈ family N k, ∃ k, t ∈ Scheme53.eligible N k := by
    intro t ht
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hq,hu⟩ := mem_product.mp hx
    refine Article169.R66A14.valid hn fun a ha ↦ ?_
    change a ∈ insert q u at ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨(mem_filter.mp hq).1,((mem_filter.mp hq).2.trans_lt (by omega : k < 16))⟩
    · have h := mem_filter.mp ((mem_powersetCard.mp hu).1 ha)
      exact ⟨h.1,h.2.trans_lt (by decide)⟩
  have hu : ∀ t ∈ family N k, (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤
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

private theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    loss N 4 + loss N 5 ≤ 3 * totalErr N := by
  have hd : Disjoint (family N 4) (family N 5) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨⟨r,v⟩,hy,hy'⟩ := mem_image.mp ht'
    have hq : q ∈ J12a.band N 4 := (mem_product.mp hx).1
    have hr : r ∈ J12a.band N 5 := (mem_product.mp hy).1
    have h : q ∈ insert r v := by
      change insert r v = insert q u at hy'
      rw [hy']
      exact mem_insert_self _ _
    rcases mem_insert.mp h with rfl|h
    · exact disjoint_left.mp (Article169.BQ13.bands_disjoint (by decide : 4 ≠ 5)) hq hr
    · exact disjoint_left.mp (Article169.BQ13.bands_disjoint (by decide : 4 ≠ 0)) hq
        ((mem_powersetCard.mp (mem_product.mp hy).2).1 h)
  obtain ⟨h4,h4'⟩ := valid hn (k:=4) (Or.inl rfl)
  obtain ⟨h5,h5'⟩ := valid hn (k:=5) (Or.inr rfl)
  unfold loss
  rw [← sum_union hd,show (3:ℝ) = 1 + 2 by norm_num]
  exact BM17.mixed_abs_sum (D := BE07.radius N) hn
    (fun t ht ↦ (mem_union.mp ht).elim (h4 t) (h5 t))
    (fun t ht ↦ (mem_union.mp ht).elim (h4' t) (h5' t))
    false (by norm_num) (fun _ _ ↦ BL17.beta_le_two hn he _ _)

private theorem loss_nonneg (N k : ℕ) : 0 ≤ loss N k :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem estimate (hn : threshold ≤ N) (he : Even N) (hk : k = 4 ∨ k = 5) :
    scale N * (value k : ℝ) ≤
      2 * (∑ t ∈ family N k, cost N t) + scale N * (1/10^28) := by
  have hx := scale_pos he
  refine (mul_le_mul_of_nonneg_left (integrated hn hk) hx).trans ?_
  rw [family,sum_image (Article169.BQ14.unique (Article169.BQ13.bands_disjoint
    (by omega : k ≠ 0))),Article169.BQ14.rows,sum_product]
  have h := sum_le_sum (s := J12a.band N k) fun r hr => square hn he hk hr
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum] at h
  refine le_trans ?_ (h.trans (add_le_add le_rfl ?_))
  · rw [axis,mul_sum]
    refine sum_le_sum fun q _ => ?_
    rw [sum_product,mul_assoc,mul_comm (Z13.a q)]
    simp only [axis,cell,sum_mul,le_refl]
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mass_one hn (Or.inr hk : k = 0 ∨ k = 4 ∨ k = 5)) hx).trans_eq
        (mul_one _)) (by norm_num)

private theorem transfer (hn : threshold ≤ N) (he : Even N) (hk : k = 4 ∨ k = 5)
    {c : ℚ} (hc : c ≤ value k) :
    18.5126 * ((c:ℝ) - 1/10^28) / 2 *
      (T09.X N * Q11.density (small N ordinary)) ≤ mixed N k + loss N k := by
  have h := estimate hn he hk
  have hh := mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hc) (scale_pos he)
  unfold scale Article169.R66A14.X at hh h
  simp only [cost,sum_add_distrib] at h
  unfold loss
  linarith only [hh,h,count_le N hk]

private theorem fourth (hn : threshold ≤ N) (he : Even N) :
    0.000028823651 * (H N + 0.99999999999 * (H N / log N)) ≤
      Next75A02.missed004 N + loss N 4 := by
  change _ ≤ mixed N 4 + _
  have h := transfer hn he (Or.inl rfl) numeric4
  push_cast at h
  linarith only [h,R66A01.base_lower hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

private theorem fifth (hn : threshold ≤ N) (he : Even N) :
    0.00000000000000069961 * (H N + 0.99999999999 * (H N / log N)) ≤
      missed005 N + loss N 5 := by
  unfold missed005
  have h := transfer hn he (Or.inr rfl) numeric5
  push_cast at h
  linarith only [h,R66A01.base_lower hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem lower004 (hn : threshold ≤ N) (he : Even N) :
    0.000028823651 * H N - 3 * totalErr N ≤ Next75A02.missed004 N := by
  linarith only [fourth hn he,joint_error hn he,loss_nonneg N 5,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem lower005 (hn : threshold ≤ N) (he : Even N) :
    0.00000000000000069961 * H N - 3 * totalErr N ≤ missed005 N := by
  linarith only [fifth hn he,joint_error hn he,loss_nonneg N 4,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms lower004
#print axioms lower005

/- The late factors pay both the ordinary fee and the price on the unused
panel. The auxiliary late set is disjoint from the old off-anchor set. -/
open Anchor57 Base59 R70A15
open BQ16 (countAt)
open Base60 (b missed off)
open private Article169.R66A12.row Article169.R66A12.row_nonneg from R66A12
open private Article169.Refund74.pair from Refund74
open private Article169.R66A11.spent Article169.R66A11.term_nonneg from R66A11
open private Article169.BQ13.off_split from Route60.Q13
open private Article169.BQ04.low_floor from Route60.Q04
open private Article169.Incidence75.dense Article169.Incidence75.cap
  Article169.Incidence75.kept Article169.Incidence75.bound
  Article169.Incidence75.separate Article169.Incidence75.price from Incidence75
variable {s : ℕ}

private def late (N p : ℕ) :=
  (J12a.band N 3 ∪ J12a.band N 4 ∪ J12a.band N 5).filter fun q => q ∣ N-p

private theorem late_card (N p : ℕ) :
    (late N p).card = countAt N p 3 + countAt N p 4 + countAt N p 5 := by
  have d34 := Article169.BQ13.bands_disjoint (N:=N) (by decide : 3 ≠ 4)
  have d5 : Disjoint (J12a.band N 3 ∪ J12a.band N 4) (J12a.band N 5) :=
    disjoint_union_left.mpr ⟨Article169.BQ13.bands_disjoint (by decide),
      Article169.BQ13.bands_disjoint (by decide)⟩
  rw [late,filter_union,card_union_of_disjoint (disjoint_filter_filter d5),
    filter_union,card_union_of_disjoint (disjoint_filter_filter d34)]
  rfl

private theorem late_spec (hs : s ∈ late N p) :
    s ∈ G19.late N ∧ 3 ≤ Tables.level N s ∧ Tables.level N s < 6 := by
  have h := (mem_filter.mp hs).1
  simp only [mem_union,J12a.band,mem_filter] at h
  rcases h with ((⟨a,b⟩|⟨a,b⟩)|⟨a,b⟩) <;> exact ⟨a,by omega,by omega⟩

private theorem late_pair (hp : p ∈ V20.survivors N) (hr : r ∈ start N p)
    (hs : s ∈ late N p) :
    (r,s) ∈ R66A12.panel N (R70A04.price N) ∧ modulus {r,s} ∣ N-p ∧
      (589/1698:ℝ) ≤ R70A04.price N (r,s) := by
  obtain ⟨hl,hj,hi⟩ := late_spec hs
  have hd' := (mem_filter.mp hs).2
  have h1 := (V18.le_level_iff (N := N) (q := s) (j := 3) (by decide) (by decide)).mp hj
  have h3 := lt_of_not_ge (fun h ↦ hi.not_ge
    ((V18.le_level_iff (N := N) (q := s) (j := 6) (by decide) (by decide)).mpr h))
  change (((269/2000:ℚ):ℝ)) ≤ V04.size N s at h1
  change V04.size N s < ((667/4000:ℚ):ℝ) at h3
  norm_num at h1 h3
  obtain ⟨hm,ha⟩ := mem_filter.mp hp
  have hpp := (mem_filter.mp (mem_filter.mp hm).1).2
  have hN : s < N := (Nat.le_of_dvd (zero_lt_one.trans ha.1) hd').trans_lt
    (Nat.sub_lt (zero_lt_one.trans (ha.1.trans_le (Nat.sub_le N p))) hpp.pos)
  have hb : s ∈ V04.band N shifted (0.311545 + 0.089) :=
    V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hN,
      (F18.mem_late.mp (mem_filter.mp hl).1).1⟩,(mem_filter.mp hl).2,
      by unfold shifted; linarith only [h1],by linarith only [h3]⟩
  have hu : V04.size N s < 0.2945 := by linarith only [h3]
  obtain ⟨h0,hd⟩ := mem_filter.mp hr
  have hne : r ≠ s := by
    intro e
    have hx : Tables.level N s = 0 := (mem_filter.mp (show s ∈ J12a.band N 0 from e ▸ h0)).2
    omega
  have hpr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp h0).1).1).1
  have hps := (mem_filter.mp (V04.mem_band.mp hb).1).2
  have h := BM19.band_size h0
  unfold ordinary at h
  have hpos : 0 < 0.178 + V04.size N r := by linarith only [h.1]
  have hf : (589/1698:ℝ) ≤ R70A04.price N (r,s) := by
    unfold R70A04.price R70A04.share R66A12.high
    dsimp only
    rw [max_eq_left (sub_nonpos.mpr hu.le),le_div_iff₀ hpos]
    exact le_max_of_le_right (by linarith only [h.2])
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h0,hb⟩,hne⟩,
    lt_of_lt_of_le (by norm_num) hf⟩,?_,hf⟩
  rw [modulus,prod_pair hne]
  exact ((Nat.coprime_primes hpr hps).mpr hne).mul_dvd_of_dvd_of_dvd hd (mem_filter.mp hs).2

private theorem extended (hp : p ∈ V20.survivors N) :
    (∑ r ∈ start N p, ∑ q ∈ off N p, R70A04.price N (r,q)) +
      (589/1698:ℝ) * ((start N p).card * ((countAt N p 3:ℝ) + countAt N p 4 + countAt N p 5)) ≤
      Article169.R66A12.row N p (R70A04.price N) := by
  let A := start N p ×ˢ off N p
  let B := start N p ×ˢ late N p
  have hd : Disjoint A B := by
    refine disjoint_left.mpr fun x ha hb => ?_
    have hl := (late_spec (mem_product.mp hb).2).2.1
    exact hl.not_gt (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_product.mp ha).2).1).1).2
  have ha (x : ℕ × ℕ) (h : x ∈ A) :=
    Article169.Refund74.pair hp (mem_product.mp h).1 (mem_product.mp h).2
  have hb (x : ℕ × ℕ) (h : x ∈ B) :=
    late_pair hp (mem_product.mp h).1 (mem_product.mp h).2
  have hsub : A ∪ B ⊆ R66A12.panel N (R70A04.price N) :=
    union_subset (fun x hx => (ha x hx).1) (fun x hx => (hb x hx).1)
  rw [Article169.R66A12.row]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ hx _ ↦ ite_nonneg (mem_filter.mp hx).2.le le_rfl))
  rw [sum_union hd]
  refine add_le_add ?_ ?_
  · rw [show A = start N p ×ˢ off N p from rfl, sum_product]
    exact sum_le_sum fun r hr => sum_le_sum fun q hq =>
      (ite_eq_left (ha (r,q) (mem_product.mpr ⟨hr,hq⟩)).2.1).symm.le
  · have h : (∑ _x ∈ B, (589/1698:ℝ)) =
        (589/1698:ℝ) * ((start N p).card * ((countAt N p 3:ℝ) + countAt N p 4 + countAt N p 5)) := by
      rw [sum_const,nsmul_eq_mul,card_product,late_card,Nat.cast_mul,Nat.cast_add,Nat.cast_add,mul_comm]
    rw [← h]
    refine sum_le_sum fun x hx => ?_
    rw [ite_eq_left (hb x hx).2.1]
    exact (hb x hx).2.2

private theorem earlier (hp : p ∈ V20.survivors N) :
    (589/1698:ℝ) * ((start N p).card * (b N p:ℝ)) ≤
    ∑ r ∈ start N p, ∑ q ∈ off N p, R70A04.price N (r,q) := by
  refine le_trans ?_ (sum_le_sum fun r hr => sum_le_sum fun q hq =>
    (Article169.Refund74.pair hp hr hq).2.2)
  rw [BQ01.card hp,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

private theorem budget5 (hp : p ∈ V20.survivors N) :
    100 * (start N p).card + 120 * (b N p + (countAt N p 3 + countAt N p 4 + countAt N p 5)) ≤ 1148 := by
  have aux (s : List ℕ) : Duo55.hits s + (s.count 3 + s.count 4 + s.count 5) ≤ s.length := by
    unfold Duo55.hits
    induction s with
    | nil => simp
    | cons i s ih =>
      by_cases h : i < 3
      · have h3 : i ≠ 3 := by omega
        have h4 : i ≠ 4 := by omega
        have h5 : i ≠ 5 := by omega
        simp [h,h3,h4,h5]
        omega
      · by_cases h3 : i = 3
        · subst i; simp; omega
        by_cases h4 : i = 4
        · subst i; simp; omega
        by_cases h5 : i = 5 <;> simp [h,h3,h4,h5] <;> omega
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  have hf := Article169.BQ04.low_floor (V20.low N (N-p))
    (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
  have hz : (V20.low N (N-p)).count 0 = (start N p).card :=
    (BN01.band_card hp (by decide : 0 < 16)).symm
  have hl : Base60.h N p + (countAt N p 3 + countAt N p 4 + countAt N p 5) ≤ (V20.low N (N-p)).length := by
    unfold countAt
    rw [BN01.band_card hp (by decide : 3 < 16),BN01.band_card hp (by decide : 4 < 16),
      BN01.band_card hp (by decide : 5 < 16)]
    exact aux _
  have ha : (V20.low N (N-p)).count 0 ≤ Base60.h N p := by
    have he : ((V20.low N (N-p)).filter (· < 3)).count 0 = (V20.low N (N-p)).count 0 := by
      simp [List.count_filter]
    rw [← he]
    exact List.count_le_length
  unfold b Base60.a
  omega

private theorem finite (k j v w u t : ℕ) (hk : 2 ≤ k) (hc : 100*k + 120*(j+(w+u+t)) ≤ 1148)
    (hv : v ≤ j) (hn : ¬ (k = 5 ∧ 4 ≤ j)) :
    (9773/16224) * ((k.choose 2:ℝ) * j) +
      (0.00529) * ((k.choose 2:ℝ) * v) +
      (2999/6792) * ((k.choose 2:ℝ) * w) + (2891/6792) * ((k.choose 2:ℝ) * u) +
      (2711/6792) * ((k.choose 2:ℝ) * t) + 3 * (k.choose 3:ℝ) - 4 * (k.choose 4:ℝ) ≤
      (k:ℝ) * ((k:ℝ) - 2 + (1549/1698) * j + (15/283) * v + (2999/3396) * w + (2891/3396) * u + (2711/3396) * t) := by
  have hk' : k ≤ 11 := by omega
  have hu : 100 * (k:ℝ) + 120 * (j + ((w:ℝ) + u + t)) ≤ 1148 := by exact_mod_cast hc
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have hv' : (v:ℝ) ≤ j := by exact_mod_cast hv
  have hv0 : 0 ≤ (v:ℝ) := Nat.cast_nonneg _
  have hw : 0 ≤ (w:ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ (u:ℝ) := Nat.cast_nonneg _
  have ht5 : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  have hf : k = 5 → (j:ℝ) ≤ 3 := fun he ↦ by exact_mod_cast (show j ≤ 3 by omega)
  interval_cases k <;> norm_num [Nat.choose] at hu ⊢ <;>
    (first | linarith only [hj,hv',hv0,hw,ht,ht5,hu] | linarith only [hj,hv',hv0,hw,ht,ht5,hf rfl])

/-- The same off-band divisor pays in every anchor row. -/
private theorem paid_rows (hp : p ∈ V20.survivors N) (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 + (160/283:ℝ) * (Base60.b N p:ℝ) +
      (15/283:ℝ) * countAt N p 1 + (607/1132:ℝ) * countAt N p 3 + (571/1132:ℝ) * countAt N p 4 +
      (511/1132:ℝ) * countAt N p 5 ≤
      Article169.R66A11.spent N p r := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i,
    if r ≠ q ∧ q ∣ N-p then R66A11.fee N i r q else 0
  have pos (i : ℕ) : 0 ≤ row i := sum_nonneg fun q _ ↦
    Article169.R66A11.term_nonneg hr i q
  have h0 : row 0 = ((start N p).card:ℝ) - 1 := by
    have eq : ((J12a.band N 0).filter fun q ↦ r ≠ q ∧ q ∣ N-p) = (start N p).erase r := by
      ext q
      simp only [start,mem_filter,mem_erase]
      tauto
    simp only [row,R66A11.fee,ite_true,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem hr,Nat.cast_sub (card_pos.mpr ⟨r,hr⟩),Nat.cast_one]
  have side (i : ℕ) (hi : i ≠ 0) (hi' : i < 6)
      (c : ℝ) (hc : c * 0.283 ≤ 0.2945 - Range52.edge (i+1)) (hc0 : 0 ≤ c) :
      c * (((J12a.band N i).filter fun q ↦ q ∣ N-p).card:ℝ) ≤ row i := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have hq0 : q ∉ J12a.band N 0 :=
      fun h ↦ hi ((mem_filter.mp hq).2.symm.trans (mem_filter.mp h).2)
    have hne : r ≠ q := fun e ↦ hq0 (e ▸ (mem_filter.mp hr).1)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right hi]
      have huq : V04.size N q < Range52.edge (i+1) := by
        apply lt_of_not_ge
        intro ha
        have h := (V18.le_level_iff (N := N) (q := q) (j := i+1)
          (by omega) (by omega)).mpr ha
        have hiq := (mem_filter.mp hq).2
        omega
      obtain ⟨hl,hu⟩ := BM19.start_size hr
      unfold ordinary at hl
      rw [le_div_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N r)]
      unfold Base57.pay Base57.y
      exact le_trans (by linarith only [hc,huq,mul_le_mul_of_nonneg_left hu.le hc0])
        (le_max_right _ _)
    · simp only [hd,and_false,ite_false,le_refl]
  refine le_trans (b := ∑ i ∈ range 6, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 6 ≤ 16)) (fun i _ _ ↦ pos i))
  rw [BQ01.card hp,Article169.BQ13.off_split,Nat.cast_add]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0,countAt]
  have h1 := side 1 (by decide) (by decide) (175/283)
    (by change _ ≤ 0.2945 - ((239/2000:ℚ):ℝ); norm_num) (by norm_num)
  have h2 := side 2 (by decide) (by decide) (160/283)
    (by change _ ≤ 0.2945 - ((269/2000:ℚ):ℝ); norm_num) (by norm_num)
  have h3 := side 3 (by decide) (by decide) (607/1132)
    (by change _ ≤ 0.2945 - ((571/4000:ℚ):ℝ); norm_num) (by norm_num)
  have h4 := side 4 (by decide) (by decide) (571/1132)
    (by change _ ≤ 0.2945 - ((607/4000:ℚ):ℝ); norm_num) (by norm_num)
  have h5 := side 5 (by decide) (by decide) (511/1132)
    (by change _ ≤ 0.2945 - ((667/4000:ℚ):ℝ); norm_num) (by norm_num)
  linarith only [h1,h2,h3,h4,h5]



open private Article169.Next75A16.fee Article169.Next75A16.pair_tangent
  Article169.Next75A16.receipts Article169.Next75A16.panel from Next75A16
open private Article169.BQ01.other_eq from Route60.Q01

private theorem paid_exact (hr : r ∈ start N p) :
    ((start N p).card : ℝ) - 1 + (∑ q ∈ off N p, Article169.Next75A16.fee N r q) +
      (607/1132:ℝ) * countAt N p 3 + (571/1132:ℝ) * countAt N p 4 +
      (511/1132:ℝ) * countAt N p 5 ≤
      Article169.R66A11.spent N p r := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i,
    if r ≠ q ∧ q ∣ N-p then R66A11.fee N i r q else 0
  have pos (i : ℕ) : 0 ≤ row i := sum_nonneg fun q _ ↦
    Article169.R66A11.term_nonneg hr i q
  have h0 : row 0 = ((start N p).card:ℝ) - 1 := by
    have eq : ((J12a.band N 0).filter fun q ↦ r ≠ q ∧ q ∣ N-p) = (start N p).erase r := by
      ext q
      simp only [start,mem_filter,mem_erase]
      tauto
    simp only [row,R66A11.fee,ite_true,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem hr,Nat.cast_sub (card_pos.mpr ⟨r,hr⟩),Nat.cast_one]
  have side (i : ℕ) (hi : i ≠ 0) :
      (∑ q ∈ (J12a.band N i).filter (fun q ↦ q ∣ N-p), Article169.Next75A16.fee N r q) ≤ row i := by
    rw [sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have hq0 : q ∉ J12a.band N 0 :=
      fun h ↦ hi ((mem_filter.mp hq).2.symm.trans (mem_filter.mp h).2)
    have hne : r ≠ q := fun e ↦ hq0 (e ▸ (mem_filter.mp hr).1)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right hi]
      exact le_rfl
    · simp only [hd,and_false,ite_false,le_refl]
  have late (i : ℕ) (hi : i ≠ 0) (hi' : i < 6)
      (c : ℝ) (hc : c * 0.283 ≤ 0.2945 - Range52.edge (i+1)) (hc0 : 0 ≤ c) :
      c * (((J12a.band N i).filter fun q ↦ q ∣ N-p).card:ℝ) ≤ row i := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_le_sum fun q hq ↦ ?_
    have hq0 : q ∉ J12a.band N 0 :=
      fun h ↦ hi ((mem_filter.mp hq).2.symm.trans (mem_filter.mp h).2)
    have hne : r ≠ q := fun e ↦ hq0 (e ▸ (mem_filter.mp hr).1)
    by_cases hd : q ∣ N-p
    · rw [ite_eq_left hd,ite_eq_left ⟨hne,hd⟩,R66A11.fee,ite_eq_right hi]
      have huq : V04.size N q < Range52.edge (i+1) := by
        apply lt_of_not_ge
        intro ha
        have h := (V18.le_level_iff (N := N) (q := q) (j := i+1)
          (by omega) (by omega)).mpr ha
        have hiq := (mem_filter.mp hq).2
        omega
      obtain ⟨hl,hu⟩ := BM19.start_size hr
      unfold ordinary at hl
      rw [le_div_iff₀ (by linarith only [hl] : 0 < 0.178 + V04.size N r)]
      unfold Base57.pay Base57.y
      exact le_trans (by linarith only [hc,huq,mul_le_mul_of_nonneg_left hu.le hc0])
        (le_max_right _ _)
    · simp only [hd,and_false,ite_false,le_refl]
  refine le_trans (b := ∑ i ∈ range 6, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 6 ≤ 16)) (fun i _ _ ↦ pos i))
  have hd : Disjoint (J12a.band N 1) (J12a.band N 2) :=
    disjoint_left.mpr fun _ hx hy ↦ (by decide : (1 : ℕ) ≠ 2)
      ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  rw [Base60.off,Article169.BQ01.other_eq,filter_union,sum_union (disjoint_filter_filter hd)]
  simp only [sum_range_succ,sum_range_zero,zero_add,h0]
  have h3 := late 3 (by decide) (by decide) (607/1132)
    (by change _ ≤ 0.2945 - ((571/4000:ℚ):ℝ); norm_num) (by norm_num)
  have h4 := late 4 (by decide) (by decide) (571/1132)
    (by change _ ≤ 0.2945 - ((607/4000:ℚ):ℝ); norm_num) (by norm_num)
  have h5 := late 5 (by decide) (by decide) (511/1132)
    (by change _ ≤ 0.2945 - ((667/4000:ℚ):ℝ); norm_num) (by norm_num)
  unfold countAt
  linarith only [side 1 (by decide),side 2 (by decide),h3,h4,h5]


private def item (N p i : ℕ) : ℝ := ((start N p).card.choose 2:ℝ) * countAt N p i
private def core (N p : ℕ) : ℝ := ((start N p).card.choose 2:ℝ) * b N p

private theorem point (hn : threshold ≤ N) (hp : p ∈ Base57.clean N) :
    (9773/16224) * core N p + (0.00529) * item N p 1 + (2999/6792) * item N p 3 +
      (2891/6792) * item N p 4 + (2711/6792) * item N p 5 +
      2.4 * ((start N p).card.choose 3:ℝ) - 4 * ((start N p).card.choose 4:ℝ) ≤
        Recovery67.extra N p + Article169.Incidence75.price N p := by
  unfold core item Article169.Incidence75.price
  have hv := (mem_inter.mp hp).1
  by_cases hk : 2 ≤ (start N p).card
  · have h := sum_le_sum (s := start N p) fun r hr ↦
      sub_le_sub_left (paid_rows hv hr) (1:ℝ)
    rw [← R66A11.net,sum_const,nsmul_eq_mul] at h
    have hi : (0:ℝ) ≤ (if p ∈ BQ19.positive N then 1 else 0) := by split <;> norm_num
    have hv1 : countAt N p 1 ≤ b N p := by
      rw [BQ01.card hv,Article169.BQ13.off_split]
      exact Nat.le_add_right _ _
    rw [Recovery67.extra,R66A11.slack]
    by_cases hx : (start N p).card = 5 ∧ 4 ≤ b N p
    · have he := sum_le_sum (s := start N p) fun r hr ↦ sub_le_sub_left (paid_exact hr) (1:ℝ)
      rw [← R66A11.net,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
        sum_const,sum_const,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,hx.1] at he
      have ht := Article169.Incidence75.dense hn hv hx.1 hx.2
      simp only [Article169.Next75A16.receipts,sum_add_distrib] at ht
      have hpanel := extended hv
      rw [hx.1] at hpanel
      norm_num [hx.1,Nat.choose] at he hpanel ⊢
      linarith only [he,hi,ht,hpanel,
        Nat.cast_nonneg (α := ℝ) (countAt N p 3),Nat.cast_nonneg (α := ℝ) (countAt N p 4)]
    · have hf := finite _ _ _ (countAt N p 3) (countAt N p 4) (countAt N p 5) hk (budget5 hv) hv1 hx
      linarith only [hf,hi,h,earlier hv,extended hv]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 3),
      Nat.choose_eq_zero_of_lt (by omega : (start N p).card < 4)]
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,sub_zero]
    exact add_nonneg (Recovery67.nonnegative hn hp) (Article169.R66A12.row_nonneg _ _ _)

theorem aggregate (hn : threshold ≤ N) :
    (9773/16224) * (missed N - 1210 * (H N / 10^150)) +
      (0.00529) * (Fine66.tri N 1 0 - 1210 * (H N / 10^150)) +
      (2999/6792) * (Side75A13.missed003 N - 1210 * (H N / 10^150)) +
      (2891/6792) * (Next75A02.missed004 N - 1210 * (H N / 10^150)) +
      (2711/6792) * (missed005 N - 1210 * (H N / 10^150)) +
      2.4 * (Base58.triples N - 330 * (H N / 10^150)) -
      4 * Quartic70.fourth N ≤ outside N + Panel74.unused N - (589/1698) * Side75A15.unusedHits N := by
  have hw : missed N - 1210 * (H N / 10^150) ≤
      ∑ p ∈ Base57.clean N \ single N, core N p := by
    refine Article169.Incidence75.kept hn (core N) (fun p hp ↦ Article169.Incidence75.bound hp ?_) (fun p hp ↦ ?_)
    · have hc := budget5 hp
      omega
    · simp [core,(mem_filter.mp hp).2]
  have hi (i : ℕ) (hi : i < 16) := Article169.Incidence75.kept hn (fun p ↦ item N p i)
    (fun p hp ↦ Article169.Incidence75.bound hp (Article169.Incidence75.cap hp i hi))
    (fun p hp ↦ by simp [item,(mem_filter.mp hp).2])
  have h1 := hi 1 (by decide)
  have h3 := hi 3 (by decide)
  have h04 := hi 4 (by decide)
  have h05 := hi 5 (by decide)
  change missed005 N - _ ≤ _ at h05
  change Next75A02.missed004 N - _ ≤ _ at h04
  have h01 : (∑ p ∈ V20.survivors N, item N p 1) = Fine66.tri N 1 0 :=
    sum_congr rfl (fun p _ ↦ mul_comm _ _)
  rw [h01] at h1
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
    point hn (mem_sdiff.mp hp).1
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hv
  unfold outside
  linarith only [hw,h1,h3,h04,h05,ht,h4,hp,hv]

#print axioms aggregate

/-- The two disjoint late keys share their progression charge. -/
theorem joint45 (hn : threshold ≤ N) (he : Even N) :
    (2891/6792 * 0.000028823651 + 2711/6792 * 0.00000000000000069961) *
        (H N + 0.99999999999 * (H N / log N)) - (2891/2264) * totalErr N ≤
      (2891/6792) * Next75A02.missed004 N + (2711/6792) * missed005 N := by
  linarith only [fourth hn he,fifth hn he,joint_error hn he,loss_nonneg N 5]

theorem before (hn : threshold ≤ N) (he : Even N) :
    0.606066784913973281 * H N + 0.605966519182000586 * (H N / log N) +
      3 * Base58.triples N - (34790598331/1195675000) * totalErr N -
      Reduction74.cost N + Rank75.credit N < ((Band59.short N).card:ℝ) := by
  have hd := Side75A15.collision_refund hn
  have ha := Next75A14.short_raw hn he
  unfold Finish67.charge at ha
  unfold Rank75.credit
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (log_natCast_nonneg N)
  linarith only [ha,aggregate hn,R71A12.mixed_lower hn he,Moment75.mixed_lower hn he,
    Next75A13.mixed_lower hn he,joint45 hn he,QuarticEnvelope74.bound hn he,hd,
    Rank75.priced hn he,hp,hq]

theorem short_count (hn : threshold ≤ N) (he : Even N) :
    0.628566356650143281 * H N + 0.628466090917945590 * (H N / log N) -
      (45551673331/1195675000) * totalErr N - Count75.cost N <
      ((Band59.short N).card:ℝ) := by
  have hq := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  unfold Count75.cost
  linarith only [before hn he,R71A13.triples_with_log_finer hn he,hq]

theorem floor_count (hn : threshold ≤ N) (he : Even N) :
    0.628566356650143281 * H N + 0.628466090917945590 * (H N / log N) -
      (45551673331/1195675000) * totalErr N - Count75.cost N < (D b170 N:ℝ) :=
  (short_count hn he).trans_le (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.0000000000000006996 * H N < missed005 N ∧
    0.00002882365 * H N < Next75A02.missed004 N ∧
    0.62856635665014328 * H N - Count75.cost N < (D b170 N:ℝ) := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N hb hn he
  change totalErr N ≤ H N / 10^149 at hb
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (log_natCast_nonneg N)
  refine ⟨?_,?_,?_⟩
  · linarith only [lower005 hn he,hp,hb]
  · linarith only [lower004 hn he,hp,hb]
  · linarith only [floor_count hn he,hp,hq,hb]

#print axioms joint45
#print axioms before
#print axioms short_count
#print axioms floor_count
#print axioms eventual
end Article169.A76N13
