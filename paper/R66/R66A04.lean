import Bridge65
import Finish64
import Route55.L03

/-! A lower estimate for the actual ordinary [0,4] row.  Use the product radius
at every pair, with one discrepancy charge for the whole rectangle. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical

namespace Article169.R66A04
open Finset Real Filter Sift Anchor57 Charge55 GoldbachBelowTwo.Sieve
open private Article169.BQ11.arg Article169.BQ11.F Article169.BQ11.chord
  Article169.BQ11.nonneg Article169.BQ11.poly Article169.BQ11.poly_le
  Article169.BQ11.axis Article169.BQ11.neq Article169.BQ11.orientation
  Article169.BQ11.product_eq Article169.BQ11.main Article169.BQ11.ideal from Route60.Q11
open private Article169.BP08.c_lower Article169.BP08.eps_le from Route59.P08
open private Article169.BL03.cutoff from Route55.L03
open private Article169.BP15.location from Route59.P15
open private Article169.BD11.poly from Route55.D11
attribute [local irreducible] Mertens52.eps

variable {N p q i j : ℕ}

local notation "F" => Article169.BQ11.F
local notation "arg" => Article169.BQ11.arg
local notation "axis" => Article169.BQ11.axis

/-- The original row at zero-based position 27 in the signed table. -/
def row04 : Tables.Row := ⟨[0,4], 1, 27650137, 10170001713197900, 10170001713197900⟩

theorem marked04 : row04 ∈ Book52.marked := by
  refine List.mem_filter.mpr ⟨?_, by decide +kernel⟩
  exact List.getElem_mem (l := Tables.rows) (n := 27) (by decide +kernel)

theorem obs04 (N : ℕ) : Book52.obs N row04 = Core53.obsSum N [0,4] := by
  rw [Marked53.exact_obs marked04]
  change ((1:ℤ):ℝ) * Core53.obsSum N [0,4] = _
  rw [Int.cast_one, one_mul]

private theorem late (hn : threshold ≤ N) {t : Finset ℕ} {k : List ℕ}
    (ht : t ∈ Scheme53.eligible N k) (hp : p ∈ t) : p ∈ G19.late N := by
  obtain ⟨h, hc⟩ := mem_filter.mp ht
  obtain ⟨ch, hs⟩ := mem_filter.mp h
  have pr := S06.prime ch hp
  have hl := (mem_filter.mp (S06.subset_low ch hp)).2
  have hlow := (Article169.BL03.cutoff hn pr).mpr (hs p hp)
  have hcp := Nat.Coprime.of_dvd_right (S06.dvd_modulus hp) hc
  exact mem_filter.mpr ⟨F18.mem_late.mpr ⟨pr, hlow, (F18.low_iff (above hn) pr).mp hl⟩,
    pr.coprime_iff_not_dvd.mp hcp.symm⟩

/-- Each eligible fine key has exactly two distinct primes of the required labels. -/
theorem eligible_eq (hn : threshold ≤ N) (hi : 1 ≤ i) (hu : i < 16) :
    Scheme53.eligible N [0,i] = bag N i := by
  refine Subset.antisymm ?_ (BM06.eligible hn hu)
  intro t ht
  have ch := (mem_filter.mp (mem_filter.mp ht).1).1
  have hl := (mem_filter.mp ch).2
  have pick (r : ℕ) (hr : r ∈ [0,i]) : ∃ p ∈ t, Tables.level N p = r := by
    rw [← hl] at hr
    simp only [Core53.labels, List.mem_insertionSort, List.mem_map, mem_toList] at hr
    exact hr
  obtain ⟨p,hp,h0⟩ := pick 0 (by simp)
  obtain ⟨q,hq,h1⟩ := pick i (by simp)
  have ne : p ≠ q := fun he ↦ by subst q; omega
  refine mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨late hn ht hp,h0⟩,mem_filter.mpr ⟨late hn ht hq,h1⟩⟩,ne⟩,?_⟩
  change ({p,q} : Finset ℕ) = t
  refine eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq)) ?_
  rw [S06.card_choices ch,card_pair ne]
  exact le_rfl

theorem block_eq (hn : threshold ≤ N) : block N 4 = Book52.obs N row04 := by
  rw [obs04, Scheme53.restrict, eligible_eq hn (by decide : 1 ≤ 4) (by decide), bag, sum_image]
  · rfl
  · exact fun _ hx _ hy h ↦ Article169.BQ11.orientation (by decide : 1 ≤ 4) hx hy h

/-- Product-dependent main term, before subtracting any distribution error. -/
def productMain (N : ℕ) := ∑ x ∈ pairs N 4,
  Ideal53.price false N (modulus {x.1,x.2}) ordinary (BE07.radius N {x.1,x.2}) (T09.X N)

theorem transfer04 (hn : threshold ≤ N) (he : Even N) :
    productMain N - 3 * totalErr N ≤ Book52.obs N row04 := by
  have err : (∑ t ∈ bag N 4, BG08.loss N (BE07.radius N) t) ≤ 3 * totalErr N := by
    rw [show (3:ℝ) = 1 + 2 by norm_num]
    exact BL17.marks_abs_sum (D := BE07.radius N) hn (BM06.eligible hn (by decide : 4 < 16))
      (fun _ ht ↦ BM15.support hn (by decide : 4 < 16) ht) false (by norm_num)
      (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  have h := BQ11.transfer hn he 4
  rw [ite_eq_right (by decide : (4:ℕ) ≠ 0), one_mul] at h
  exact (sub_le_sub le_rfl err).trans (h.trans_eq (block_eq hn))

private theorem prime (hp : p ∈ J12a.band N i) : p.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

private theorem rate (hp : p ∈ J12a.band N i) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (prime hp).one_le))

private theorem size0 (hn : threshold ≤ N) (hp : p ∈ J12a.band N 0) :
    V04.size N p ≤ 0.105 := by
  refine (Article169.BP15.location hn (by decide : 0 < 16) hp).2.trans ?_
  change ((21/200:ℚ):ℝ) ≤ _
  norm_num

private theorem size4 (hn : threshold ≤ N) (hq : q ∈ J12a.band N 4) :
    0.14275 ≤ V04.size N q ∧ V04.size N q ≤ 0.15175 := by
  have h := Article169.BP15.location hn (by decide : 4 < 16) hq
  change ((571/4000:ℚ):ℝ) ≤ _ ∧ _ ≤ ((607/4000:ℚ):ℝ) at h
  norm_num at h ⊢
  exact h

/-- Translate along a line of constant sum to use the symmetric Q11 chord
on the asymmetric rectangle without replacing either prime by an endpoint. -/
private theorem translate (x z : ℝ) : F 0.1345 (x + z - 0.1345) = F x z := by
  unfold Article169.BQ11.F Article169.BQ11.arg
  rw [show (0.1345:ℝ) + (x + z - 0.1345) = x + z by ring]

private theorem chord {x a b : ℝ} (hab : a < b) (hs : x + b ≤ 0.269) :
    ∃ m : ℝ, 0 ≤ m ∧ F x b = F x a - m * (b-a) ∧
      ∀ z, a ≤ z → z ≤ b → F x a - m * (z-a) ≤ F x z := by
  obtain ⟨m,hm,he,h⟩ := Article169.BQ11.chord (le_refl (0.1345:ℝ))
    (show x + a - 0.1345 < x + b - 0.1345 by linarith only [hab]) (by linarith only [hs])
  have eq (z : ℝ) : x + z - 0.1345 - (x + a - 0.1345) = z-a := by ring
  rw [translate, translate, eq] at he
  refine ⟨m, hm, he, fun z hl hu ↦ ?_⟩
  have hz := h (x + z - 0.1345) (by linarith only [hl]) (by linarith only [hu])
  rwa [translate, translate, eq] at hz


/-- The lower secant bound uses a lower estimate for mass and an upper
estimate for the first moment measured from the *left* endpoint. -/
private theorem window {s : Finset ℕ} {x a b w u : ℝ} (hab : a < b)
    (hs : x + b ≤ 0.269)
    (h0 : w ≤ ∑ p ∈ s, Z13.a p)
    (h1 : (∑ p ∈ s, (V04.size N p - a) * Z13.a p) ≤ u)
    (hb : ∀ p ∈ s, a ≤ V04.size N p ∧ V04.size N p ≤ b ∧ 0 ≤ Z13.a p) :
    (w - u/(b-a)) * F x a + u/(b-a) * F x b ≤
      ∑ p ∈ s, F x (V04.size N p) * Z13.a p := by
  obtain ⟨m,hm,he,h⟩ := chord hab hs
  have ha : 0 ≤ F x a := by
    rw [← translate]
    exact Article169.BQ11.nonneg le_rfl (by linarith only [hs,hab])
  calc
    _ = F x a * w - m * u := by
      have hp := sub_pos.mpr hab
      rw [he]
      field_simp
      ring
    _ ≤ F x a * (∑ p ∈ s, Z13.a p) - m * ∑ p ∈ s, (V04.size N p - a) * Z13.a p :=
      sub_le_sub (mul_le_mul_of_nonneg_left h0 ha) (mul_le_mul_of_nonneg_left h1 hm)
    _ ≤ _ := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl,hu,hp'⟩ := hb p hp
      rw [← mul_assoc,← sub_mul]
      exact mul_le_mul_of_nonneg_right (h _ hl hu) hp'


/-- Ten intervals of equal log length in band 0 and five in band 4. -/
private def steps (i : ℕ) := if i = 0 then 10 else 5
private def g (i k : ℕ) : ℚ :=
  if i = 0 then 100/1149 + k * (0.105 - 100/1149)/10 else 0.14275 + k * 0.009/5
private def node (i k : ℕ) : ℝ := g i k
private def mass (i k : ℕ) : ℚ :=
  (((if i = 0 then
    [2043478037, 2002554873, 1963238653, 1925436548, 1889062741,
     1854037782, 1820288005, 1787745014, 1756345219, 1726029418]
    else [1253061991, 1237554466, 1222426087, 1207663116, 1193252473] : List ℕ).getD k 0:ℚ) / 10^11)
private def spanQ (i k : ℕ) := g i (k+1) - g i k
private def limQ (i k : ℕ) := spanQ i k + 1/10^12 - g i k * mass i k
private def rW (i k : ℕ) := limQ i k / spanQ i k
private def lW (i k : ℕ) := mass i k - rW i k
private def top (i : ℕ) : ℚ := if i = 0 then 0.105 else 0.15175

private theorem data : ∀ i ∈ ({0,4} : Finset ℕ), ∀ k ∈ range (steps i),
    0.01 ≤ g i k ∧ g i k < g i (k+1) ∧ g i (k+1) ≤ top i ∧ top i ≤ 1 ∧
    0 ≤ lW i k ∧ 0 ≤ rW i k ∧ 0 ≤ mass i k + 2/10^12 ∧ mass i k + 2/10^12 ≤ 1 ∧
    Article169.BD11.poly (mass i k + 2/10^12) ≤ g i (k+1) / g i k := by
  decide +kernel

variable {k : ℕ}
private theorem endpoints (hi : i ∈ ({0,4} : Finset ℕ)) (hk : k < steps i) :
    0.01 ≤ node i k ∧ node i k < node i (k+1) ∧ node i (k+1) ≤ (top i:ℝ) ∧
      (top i:ℝ) ≤ 1 := by
  obtain ⟨ha,hb,hc,hd,_⟩ := data i hi k (mem_range.mpr hk)
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  push_cast at ha'
  exact ⟨ha',Rat.cast_lt.mpr hb,Rat.cast_le.mpr hc,by exact_mod_cast hd⟩

private def tile (N i k : ℕ) :=
  (primes (Cut.z N (node i (k+1))) \ primes (Cut.z N (node i k))).filter
    (fun p ↦ ¬ p ∣ N)

private theorem tile_lower (hn : threshold ≤ N) (hi : i ∈ ({0,4} : Finset ℕ))
    (hk : k < steps i) : (mass i k:ℝ) ≤ ∑ p ∈ tile N i k, Z13.a p := by
  obtain ⟨_,_,_,_,_,_,l,u,h⟩ := data i hi k (mem_range.mpr hk)
  have l' := (Rat.cast_le (K:=ℝ)).mpr l
  have u' := (Rat.cast_le (K:=ℝ)).mpr u
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  unfold Article169.BD11.poly at h'
  push_cast at l' u' h'
  obtain ⟨ha,hb,hc,hd⟩ := endpoints hi hk
  have ha0 : 0 < node i k := by linarith only [ha]
  refine le_trans ?_ (BD11.interval_lower hn ha hb.le (hc.trans hd))
  rw [le_sub_iff_add_le,le_log_iff_exp_le (div_pos (ha0.trans hb) ha0)]
  exact (Real.exp_bound' l' u' (n:=10) (by decide)).trans h'

private theorem location (hn : threshold ≤ N) (hp : p ∈ tile N i k) :
    node i k ≤ V04.size N p ∧ V04.size N p ≤ node i (k+1) ∧ 0 ≤ Z13.a p := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  have hpr := (mem_filter.mp hr).2
  have hp0 : Cut.z N (node i k) ≤ p := le_of_not_gt fun h ↦
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold V04.size
  rw [le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),← log_rpow h0,← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hp0),
    log_le_log (by exact_mod_cast hpr.pos) (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le,
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hpr.one_le))⟩

/-- The endpoint rounding argument of Route58.N05.moment on either new grid. -/
private theorem moment (hn : threshold ≤ N) (hi : i ∈ ({0,4} : Finset ℕ))
    (hk : k < steps i) :
    (∑ q ∈ tile N i k, (log q / log N) / ((q:ℝ)-1)) ≤
      (node i (k+1) : ℝ) - node i k + 1/10^12 := by
  let a : ℝ := node i k
  let b : ℝ := node i (k+1)
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  obtain ⟨ha,hab,_⟩ := endpoints hi hk
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab.le)) 1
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
  have sub : tile N i k ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ tile N i k, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]


private def initial (N i k : ℕ) :=
  (primes (Cut.z N (node i k))).filter (fun p ↦ ¬ p ∣ N)

private theorem partition (hn : threshold ≤ N) (hi : i ∈ ({0,4} : Finset ℕ))
    (f : ℕ → ℝ) :
    (∑ p ∈ J12a.band N i, f p) = ∑ k ∈ range (steps i), ∑ p ∈ tile N i k, f p := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have sub {l u : ℕ} (h : node i l ≤ node i u) : initial N i l ⊆ initial N i u := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hr,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr).trans_le
      (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h))),hp⟩,hd⟩
  have swap (a b : Finset ℕ) :
      (a \ b).filter (fun p ↦ ¬ p ∣ N) =
      a.filter (fun p ↦ ¬ p ∣ N) \ b.filter (fun p ↦ ¬ p ∣ N) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    tauto
  have ends : node i 0 = Range52.edge i ∧ node i (steps i) = Range52.edge (i+1) := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num [node,g,steps,Range52.edge,Tables.edges,List.getD]
  have hu : i < 16 := by simp only [mem_insert,mem_singleton] at hi; omega
  have all : node i 0 ≤ node i (steps i) := by
    rw [ends.1,ends.2]
    exact (BL09.endpoints hu).2
  let S := fun j ↦ ∑ p ∈ initial N i j, f p
  have eq (k : ℕ) (hk : k ∈ range (steps i)) :
      (∑ p ∈ tile N i k, f p) = S (k+1) - S k := by
    rw [tile,swap]
    exact sum_sdiff_eq_sub (sub (endpoints hi (mem_range.mp hk)).2.1.le)
  rw [sum_congr rfl eq, sum_range_sub, BD11.band_eq hn hu, ← ends.1, ← ends.2, swap]
  exact sum_sdiff_eq_sub (sub all)

private def quad (i : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ range (steps i), ((lW i k:ℝ) * f k + (rW i k:ℝ) * f (k+1))

private def quadQ (i : ℕ) (f : ℕ → ℚ) :=
  ∑ k ∈ range (steps i), (lW i k * f k + rW i k * f (k+1))

private theorem quad_mono (hi : i ∈ ({0,4} : Finset ℕ)) {f h : ℕ → ℝ}
    (hof : ∀ k, k ≤ steps i → f k ≤ h k) : quad i f ≤ quad i h := by
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨_,_,_,_,hl,hr,_⟩ := data i hi k hk
  exact add_le_add (mul_le_mul_of_nonneg_left (hof k (mem_range.mp hk).le)
    (Rat.cast_nonneg.mpr hl)) (mul_le_mul_of_nonneg_left
    (hof (k+1) (mem_range.mp hk)) (Rat.cast_nonneg.mpr hr))

private theorem quadrature (hn : threshold ≤ N) (hi : i ∈ ({0,4} : Finset ℕ)) {x : ℝ}
    (hx : x + (top i:ℝ) ≤ 0.269) :
    quad i (fun k ↦ F x (node i k)) ≤ axis N i (F x) := by
  rw [Article169.BQ11.axis, partition hn hi]
  refine sum_le_sum fun k h ↦ ?_
  have hk := mem_range.mp h
  obtain ⟨ha,hab,hb,_⟩ := endpoints hi hk
  have h0 := tile_lower hn hi hk
  have h1 : (∑ p ∈ tile N i k, (V04.size N p - node i k) * Z13.a p) ≤ (limQ i k:ℝ) := by
    have hh := sub_le_sub (moment hn hi hk)
      (mul_le_mul_of_nonneg_left h0 (by linarith only [ha] : 0 ≤ node i k))
    unfold limQ spanQ
    push_cast
    simp only [sub_mul,sum_sub_distrib,← mul_sum]
    unfold Z13.a V04.size
    simp only [mul_one_div]
    exact hh
  unfold lW rW
  rw [Rat.cast_sub,Rat.cast_div,show (spanQ i k:ℝ) = node i (k+1)-node i k from Rat.cast_sub _ _]
  exact window hab (by linarith only [hx,hb]) h0 h1 (fun _ hp ↦ location hn hp)

/-- The 66 lower samples, in units of 10⁻¹², are checked by the odd-power series
for log. The integer proposals need no floating-point trust. -/
private def sample (i j : ℕ) : ℚ :=
  ((([
    [853532918476, 847842989122, 841961516224, 835882264770, 829598757414, 823104263152],
    [847853337584, 841972212853, 835893320934, 829610184923, 823116074282, 816403992894],
    [841982908848, 835904376443, 829621611756, 823127884714, 816416199684, 809479282872],
    [835915431299, 829633037915, 823139694448, 816428405755, 809491898547, 802322608074],
    [829644463398, 823151503485, 816440611104, 809504513477, 802335646387, 794926140103],
    [823163311825, 816452815733, 809517127662, 802348683929, 794939615363, 787281732426],
    [816465019641, 809529741102, 802361720701, 794953089826, 787295659527, 779380904770],
    [809542353797, 802374756703, 794966563493, 787309585805, 779395299219, 771214826606],
    [802387791935, 794980036364, 787323511259, 779409692816, 771229704552, 762774299663],
    [794993508439, 787337435890, 779424085561, 771244581618, 762789677932, 754049739402],
    [787351359697, 779438477455, 771259457801, 762805055289, 754065635528, 745031155375]
    ] : List (List ℕ)).getD i []).getD j 0 : ℚ) / 10^12
private def param (i j : ℕ) : ℚ := (0.499899 - (g 0 i + g 4 j))*11.49
private def integralQ : ℚ := quadQ 0 fun i ↦ quadQ 4 (sample i)

private theorem vertices : ∀ i ∈ range 11, ∀ j ∈ range 6,
    2 ≤ param i j ∧ param i j ≤ 4 ∧ sample i j + 1/10^10 ≤
      3.5621447 * Article169.BQ11.poly (param i j) / param i j := by
  decide +kernel

private theorem numeric : 0.11932894069078 ≤ 12.9023388 * integralQ := by
  decide +kernel

private theorem sample_le (hi : i ≤ steps 0) (hj : j ≤ steps 4) :
    (sample i j:ℝ) ≤ F (node 0 i) (node 4 j) := by
  change i ≤ 10 at hi
  change j ≤ 5 at hj
  obtain ⟨hl,hu,h⟩ := vertices i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega))
  have hl' : 2 ≤ (param i j:ℝ) := by exact_mod_cast hl
  have hu' : (param i j:ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  rw [Article169.BQ11.F, show arg (node 0 i) (node 4 j) = (param i j:ℝ) by
    unfold node Article169.BQ11.arg param
    push_cast
    rfl, buchstabf_eq_on_2_4 _ hl' hu', le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl') (by norm_num :
    (0:ℝ) ≤ 3.5621447)).trans (mul_le_mul_of_nonneg_right Article169.BP08.c_lower
      (log_nonneg (by linarith only [hl'])))

private theorem integrated (hn : threshold ≤ N) :
    (integralQ:ℝ) ≤ axis N 4 (fun y ↦ axis N 0 (F y)) := by
  have h0 : 0 ∈ ({0,4} : Finset ℕ) := by decide
  have h4 : 4 ∈ ({0,4} : Finset ℕ) := by decide
  have eq : (integralQ:ℝ) =
      quad 0 (fun i ↦ quad 4 (fun j ↦ (sample i j:ℝ))) := by
    simp only [integralQ,quadQ,quad,Rat.cast_sum,Rat.cast_add,Rat.cast_mul]
  rw [eq]
  calc
    _ ≤ quad 0 (fun i ↦ quad 4 (fun j ↦ F (node 0 i) (node 4 j))) :=
      quad_mono h0 fun _ hi ↦ quad_mono h4 fun _ hj ↦ sample_le hi hj
    _ ≤ quad 0 (fun i ↦ axis N 4 (F (node 0 i))) := by
      refine quad_mono h0 fun i hi ↦ quadrature hn h4 ?_
      have cert : ∀ k ∈ range 11, g 0 k + top 4 ≤ 0.269 := by decide +kernel
      change i ≤ 10 at hi
      have h := (Rat.cast_le (K := ℝ)).mpr (cert i (mem_range.mpr (by omega)))
      push_cast at h
      exact h
    _ = axis N 4 (fun y ↦ quad 0 (fun i ↦ F (node 0 i) y)) := by
      unfold Article169.BQ11.axis quad
      simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (rate hq)
      have h := quadrature hn h0 (x := V04.size N q) (by
        norm_num [top]
        linarith only [(size4 hn hq).2])
      have symm (x y : ℝ) : F x y = F y x := by
        rw [Article169.BQ11.F, Article169.BQ11.F, Article169.BQ11.arg,
          Article169.BQ11.arg, add_comm x y]
      simpa only [symm (V04.size N q) (node 0 _)] using h

/-- Pointwise comparison at the true level N^0.499899/(pq). -/
private theorem parameter (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N 4) :
    log (Kernel53.level N ordinary (BE07.radius N {p,q})) / log (Core53.z N ordinary) =
      arg (V04.size N q) (V04.size N p) := by
  have hne := Article169.BQ11.neq (by decide : 1 ≤ 4) hp hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp' : (0:ℝ) < p := by exact_mod_cast (prime hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (prime hq).pos
  have hL := log_pos hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  let a := arg (V04.size N q) (V04.size N p)
  have h0 : 1 ≤ a := by
    unfold a Article169.BQ11.arg
    linarith only [size0 hn hp, (size4 hn hq).2]
  have hpos : 0 < BE07.radius N {p,q} := by
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    positivity
  have h : log (BE07.radius N {p,q}) = a * log (Core53.z N ordinary) := by
    rw [Core53.z,BE07.radius,modulus,prod_pair hne,Nat.cast_mul,
      log_div (by positivity) (by positivity),log_mul hp'.ne' hq'.ne',
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    unfold a Article169.BQ11.arg V04.size ordinary
    field_simp
    ring
  have hz' := log_pos hz
  have hd : Core53.z N ordinary ≤ BE07.radius N {p,q} := by
    rw [← log_le_log_iff (zero_lt_one.trans hz) hpos, h]
    exact le_mul_of_one_le_left hz'.le h0
  rw [Kernel53.level,max_eq_right hd,h,mul_div_cancel_right₀ _ hz'.ne']

private theorem factor (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N 4) :
    F (V04.size N q) (V04.size N p) ≤
      Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, parameter hn hp hq]
  exact sub_le_sub le_rfl Article169.BP08.eps_le

theorem main_lower (hn : threshold ≤ N) (he : Even N) :
    0.11932894069078 * H N ≤ productMain N := by
  change _ ≤ Article169.BQ11.ideal N 4
  have hb := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hc := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at hc
  refine (mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul (BG08.base_lower hn he) (integrated hn)
    (by linarith only [hc]) hb).trans ?_
  rw [Article169.BQ11.ideal,Article169.BQ11.product_eq N (by decide : 1 ≤ 4),
    sum_product,sum_comm,Article169.BQ11.axis,mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  rw [Article169.BQ11.axis,sum_mul,mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have hpq := Article169.BQ11.neq (by decide : 1 ≤ 4) hp hq
  have hf := mul_le_mul_of_nonneg_left (factor hn hp hq) hb
  have hd : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by simp [prime hp,prime hq]
    rw [← Z13.rho_eq pr,Y05.rho,prod_pair hpq]
  change _ ≤ Article169.BQ11.main N {p,q}
  rw [mul_assoc (F _ _),← hd,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq ?_
  unfold Article169.BQ11.main Ideal53.price
  ring

/-- Explicit BV remainder for the original positive mixed row. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.11932894069078 * H N - 3 * totalErr N ≤ Book52.obs N row04 :=
  (sub_le_sub (main_lower hn he) le_rfl).trans (transfer04 hn he)

/-- Unconditional, with an eventual threshold supplied by Prefix54. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    0.11932894069077 * H N < Book52.obs N row04 := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  linarith only [explicit_lower hn he, Band55.small_error hn hb, P13.hpos (above hn)]


/-- A certified tangent bounding the lower sieve (not the observation) from above. -/
private def tangent (s : ℝ) :=
  let b : ℝ := 3.5621452 * 0.669110603 / 2.9525
  let m := (3.5621452 / 1.9525 - b) / 2.9525
  b + m * (s - 2.9525)

private theorem log_bound : log 1.9525 ≤ 0.669110603 := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 1.9525)).mpr
  have cert : (1.9525:ℚ) ≤ ∑ k ∈ range 13, (0.669110603:ℚ)^k / k.factorial := by
    decide +kernel
  have h := (Rat.cast_le (K := ℝ)).mpr cert
  push_cast at h
  exact h.trans (sum_le_exp_of_nonneg (by norm_num) 13)

private theorem tangent_bound {s : ℝ} (hl : 2 ≤ s) (hu : s ≤ 4) :
    buchstabf cBuchstab s ≤ tangent s := by
  have h1 : 0 < s-1 := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos h1 (by norm_num : (0:ℝ) < 1.9525))
  rw [log_div h1.ne' (by norm_num)] at hlog
  have h : log (s-1) ≤ 0.669110603 + (s-2.9525)/1.9525 := by
    refine (sub_le_iff_le_add.mp hlog).trans ((add_le_add le_rfl log_bound).trans_eq ?_)
    ring
  rw [buchstabf_eq_on_2_4 _ hl hu, div_le_iff₀ (by linarith : 0 < s)]
  refine (mul_le_mul_of_nonneg_right BP15.constant_upper
    (log_nonneg (by linarith : 1 ≤ s-1))).trans ?_
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3.5621452)).trans ?_
  unfold tangent
  dsimp
  rw [← sub_nonneg]
  refine (mul_nonneg (by norm_num : (0:ℝ) ≤
    (3.5621452/1.9525 - 3.5621452*0.669110603/2.9525)/2.9525)
    (sq_nonneg (s-2.9525))).trans_eq ?_
  ring



private def slope : ℝ :=
  11.49 * (3.5621452 / 1.9525 - 3.5621452 * 0.669110603 / 2.9525) / 2.9525
private def offset : ℝ := tangent (0.499899 * 11.49)
private def line (x y : ℝ) := offset - slope * y - slope * x

private theorem factor_ceiling (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N 4) :
    Kernel53.factor false N ordinary (BE07.radius N {p,q}) ≤
      line (V04.size N p) (V04.size N q) := by
  have hx := (Article169.BP15.location hn (by decide : 0 < 16) hp).1
  change ((100/1149:ℚ):ℝ) ≤ V04.size N p at hx
  push_cast at hx
  have hl : 2 ≤ arg (V04.size N q) (V04.size N p) := by
    unfold Article169.BQ11.arg
    linarith only [size0 hn hp, (size4 hn hq).2]
  have hu : arg (V04.size N q) (V04.size N p) ≤ 4 := by
    unfold Article169.BQ11.arg
    linarith only [hx, (size4 hn hq).1]
  have he : 0 ≤ 25000 * Mertens52.eps := by rw [S12.preGen_error]; positivity
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, parameter hn hp hq]
  refine (sub_le_self _ he).trans ((tangent_bound hl hu).trans_eq ?_)
  unfold line offset tangent Article169.BQ11.arg slope
  dsimp
  ring

private theorem line_sum (hn : threshold ≤ N) (hi : i < 16) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    axis N i (fun x ↦ a - b*x) ≤ (a * (BL09.width i:ℝ) -
      b * (Range52.edge (i+1) - Range52.edge i - 1/10^10)) := by
  have h := sub_le_sub (mul_le_mul_of_nonneg_left (BL09.band_numeric hn hi) ha)
    (mul_le_mul_of_nonneg_left (BG03.lower hn hi) hb)
  refine le_trans (le_of_eq ?_) h
  unfold Article169.BQ11.axis V04.size Z13.a
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring



private def upperMass := (0.11951645256:ℝ) / 12.902353

private theorem line_total (hn : threshold ≤ N) :
    axis N 4 (fun y ↦ axis N 0 (fun x ↦ line x y)) ≤ upperMass := by
  let a := offset * 0.187682164 - slope * (0.105 - 100/1149 - 1/10^10)
  let b := slope * 0.187682164
  have ha : 0 ≤ a := by norm_num [a,offset,tangent,slope]
  have hb : 0 ≤ b := by norm_num [b,slope]
  have hs : 0 ≤ slope := by norm_num [slope]
  refine le_trans (b := axis N 4 (fun y ↦ a - b*y)) ?_
    ((line_sum hn (by decide : 4 < 16) ha hb).trans ?_)
  · refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (rate hq)
    have hq' : 0 ≤ offset - slope * V04.size N q := by
      refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (size4 hn hq).2 hs).trans ?_)
      norm_num [offset,tangent,slope]
    refine (line_sum hn (by decide : 0 < 16) hq' hs).trans_eq ?_
    have h0 : (BL09.width 0:ℝ) = 0.187682164 := by norm_num [BL09.width,List.getD]
    have he : Range52.edge 0 = 100/1149 := by
      change ((100/1149:ℚ):ℝ) = _
      norm_num
    have he' : Range52.edge (0+1) = 0.105 := by
      change ((21/200:ℚ):ℝ) = _
      norm_num
    rw [h0,he,he']
    unfold a b
    ring
  · norm_num [a,b,offset,slope,tangent,upperMass,BL09.width,Range52.edge,Tables.edges,List.getD]

/-- The direct product main term cannot be raised to the table target by
refining the quadrature. This upper bound applies before the BV error. -/
theorem main_upper (hn : threshold ≤ N) (he : Even N) :
    productMain N ≤ 0.11951645256 * H N := by
  let base := T09.X N * Q11.density (small N ordinary)
  have hb : 0 ≤ base := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have h : base * upperMass ≤ 0.11951645256 * H N := by
    refine (mul_le_mul_of_nonneg_right (Integrated56.product hn he)
      (by norm_num [upperMass] : 0 ≤ upperMass)).trans_eq ?_
    unfold upperMass
    ring
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (line_total hn) hb).trans h)
  rw [productMain,Article169.BQ11.product_eq N (by decide : 1 ≤ 4),
    sum_product,sum_comm,Article169.BQ11.axis,mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  rw [Article169.BQ11.axis,sum_mul,mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have hpq := Article169.BQ11.neq (by decide : 1 ≤ 4) hp hq
  have hf := mul_le_mul_of_nonneg_left (factor_ceiling hn hp hq) hb
  have hd : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by simp [prime hp,prime hq]
    rw [← Z13.rho_eq pr,Y05.rho,prod_pair hpq]
  rw [mul_assoc (line _ _),← hd,← mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hf (by positivity))
  unfold base Ideal53.price
  ring

/-- Direct lower sieve with an arbitrary radius for each eligible product. -/
def direct (N : ℕ) (D : Finset ℕ → ℝ) :=
  ∑ t ∈ Scheme53.eligible N [0,4],
    Ideal53.price false N (modulus t) ordinary (D t) (T09.X N)

theorem direct_eq (hn : threshold ≤ N) : direct N (BE07.radius N) = productMain N := by
  rw [direct,eligible_eq hn (by decide : 1 ≤ 4) (by decide),bag,sum_image]
  · rfl
  · exact fun _ hx _ hy h ↦ Article169.BQ11.orientation (by decide : 1 ≤ 4) hx hy h

private theorem price_le (hn : threshold ≤ N) (he : Even N) {t : Finset ℕ}
    (ht : t ∈ Scheme53.eligible N [0,4]) {d : ℝ}
    (hs : (modulus t:ℝ) * Kernel53.level N ordinary d ≤ (N:ℝ)^(0.499899:ℝ)) :
    Ideal53.price false N (modulus t) ordinary d (T09.X N) ≤
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
  have hp : 0 < (modulus t:ℝ) := by exact_mod_cast T02.modulus_pos ht
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  have hl : 1 < Kernel53.level N ordinary d := hz.trans_le (le_max_left _ _)
  have h : Kernel53.level N ordinary d ≤
      Kernel53.level N ordinary (BE07.radius N t) := by
    have hh := hs
    rw [mul_comm, ← le_div_iff₀ hp] at hh
    exact hh.trans (le_max_right _ _)
  have hr := div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans hl) h) (log_pos hz).le
  have hpos := div_pos (log_pos hl) (log_pos hz)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (positive_density he ordinary).le)
    (div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg _))
  exact sub_le_sub (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr hpos)
    (Set.mem_Ioi.mpr (hpos.trans_le hr)) hr) le_rfl

/-- Any other allocation satisfying the same BV support is no larger. -/
theorem direct_le_product (hn : threshold ≤ N) (he : Even N) (D : Finset ℕ → ℝ)
    (hs : ∀ t ∈ Scheme53.eligible N [0,4],
      (modulus t:ℝ) * Kernel53.level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    direct N D ≤ productMain N := by
  rw [← direct_eq hn]
  refine sum_le_sum fun t ht ↦ ?_
  exact price_le hn he ht (hs t ht)

theorem target04 (six : Bool) :
    (R64A15.target six row04:ℝ) / Budget.den = 0.14528540875997 := by
  cases six <;> norm_num [R64A15.target,R64A15.merged,R64A15.free,R64A15.basic,row04,Budget.den]

/-- Obstruction only for this direct lower main term. There is no upper
bound on the observation itself here. -/
theorem direct_gap (hn : threshold ≤ N) (he : Even N) (six : Bool) (D : Finset ℕ → ℝ)
    (hs : ∀ t ∈ Scheme53.eligible N [0,4],
      (modulus t:ℝ) * Kernel53.level N ordinary (D t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    direct N D + 0.02576895619997 * H N ≤
      (R64A15.target six row04:ℝ) / Budget.den * H N := by
  rw [target04]
  linarith only [direct_le_product hn he D hs,main_upper hn he]

private theorem price_nonneg (hn : threshold ≤ N) (he : Even N) {t : Finset ℕ}
    (ht : t ∈ Scheme53.eligible N [0,4]) :
    0 ≤ Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
  rw [eligible_eq hn (by decide : 1 ≤ 4) (by decide)] at ht
  obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx).1
  change p ∈ J12a.band N 0 at hp
  change q ∈ J12a.band N 4 at hq
  have hf : 0 ≤ F (V04.size N q) (V04.size N p) := by
    rw [← translate]
    exact Article169.BQ11.nonneg le_rfl (by linarith only [size0 hn hp,(size4 hn hq).2])
  exact mul_nonneg (div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg _))
    (mul_nonneg (positive_density he ordinary).le (hf.trans (factor hn hp hq)))

/-- Even overlapping product windows cannot close the row by direct lower
prices alone when their total weight at each product is at most one.
A zero-weight term has no support requirement. -/
theorem windows_gap (hn : threshold ≤ N) (he : Even N) (six : Bool)
    {ι : Type*} (s : Finset ι) (w D : ι → Finset ℕ → ℝ)
    (hw : ∀ t ∈ Scheme53.eligible N [0,4], ∀ j ∈ s, 0 ≤ w j t)
    (hbudget : ∀ t ∈ Scheme53.eligible N [0,4], (∑ j ∈ s, w j t) ≤ 1)
    (hs : ∀ t ∈ Scheme53.eligible N [0,4], ∀ j ∈ s, 0 < w j t →
      (modulus t:ℝ) * Kernel53.level N ordinary (D j t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ j ∈ s, ∑ t ∈ Scheme53.eligible N [0,4],
      w j t * Ideal53.price false N (modulus t) ordinary (D j t) (T09.X N)) +
      0.02576895619997 * H N ≤ (R64A15.target six row04:ℝ) / Budget.den * H N := by
  suffices h : (∑ j ∈ s, ∑ t ∈ Scheme53.eligible N [0,4],
      w j t * Ideal53.price false N (modulus t) ordinary (D j t) (T09.X N)) ≤ productMain N by
    rw [target04]
    linarith only [h,main_upper hn he]
  rw [sum_comm,← direct_eq hn]
  refine sum_le_sum fun t ht ↦ ?_
  refine le_trans ?_ (mul_le_of_le_one_left (price_nonneg hn he ht) (hbudget t ht))
  rw [sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  rcases (hw t ht j hj).eq_or_lt with h | h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (price_le hn he ht (hs t ht j hj h)) h.le

/-- Signed contribution in the units used by the R64 ledger. -/
theorem margin : ∀ᶠ N : ℕ in atTop, Even N →
    -(0.02595646806920 * H N) < R64A15.marginAt N row04 := by
  filter_upwards [main] with N h he
  have ht : (R64A15.basic row04:ℝ) / Budget.den = 0.14528540875997 := target04 false
  rw [R64A15.marginAt,← mul_div_assoc, mul_comm (R64A15.basic row04:ℝ),
    mul_div_assoc, ht]
  linarith only [h he]

theorem obsSum_lower : ∀ᶠ N : ℕ in atTop, Even N →
    0.11932894069077 * H N < Core53.obsSum N [0,4] := by
  filter_upwards [main] with N h he
  rw [← obs04]
  exact h he

#print axioms main
#print axioms explicit_lower
#print axioms block_eq
#print axioms direct_gap
#print axioms windows_gap
#print axioms margin
#print axioms obsSum_lower
end Article169.R66A04

