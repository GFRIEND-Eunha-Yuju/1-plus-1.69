import Bridge65
import Finish64
import Route55.L18

/-! Lower sieve for the mixed 100 × 101 block. Extend the chord argument of
Route60.Q11 to the end of band 4. Integrate on the actual bands with the
moments of Route56.E15 and debit a common progression error on the union. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.R66A07
open Finset Real Sift Tables Book52 Charge55 Filter GoldbachBelowTwo.Sieve
open private Article169.BP08.c_lower Article169.BP08.eps_le from Route59.P08
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject from Route60.Q16
open private Article169.BM06.facts from Route57.M06
attribute [local irreducible] Mertens52.eps
variable {N i j k p q : ℕ}

private def edge (i : ℕ) := Tables.edges.getD i 0
private def spanQ (i : ℕ) := edge (i+1) - edge i
private def node (i : ℕ) : ℝ := edge i
private def limit (i : ℕ) := spanQ i + 1/10^12 - edge i * (BL09.width i - 2/10^9)
private def rightW (i : ℕ) := limit i / spanQ i
private def leftW (i : ℕ) := BL09.width i - 2/10^9 - rightW i
private def quad (i : ℕ) (f : ℕ → ℝ) := (leftW i:ℝ) * f i + (rightW i:ℝ) * f (i+1)
private def quadQ (i : ℕ) (f : ℕ → ℚ) := leftW i * f i + rightW i * f (i+1)

private def arg (x y : ℝ) := (0.499899 - (x+y))*11.49
private def F (x y : ℝ) := buchstabf cBuchstab (arg x y) - 1/10^10

private theorem weights (hi : i < 5) :
    0 < (spanQ i : ℝ) ∧ 0 ≤ (leftW i:ℝ) ∧ 0 ≤ (rightW i:ℝ) ∧
    node i ≤ 0.15175 ∧ node (i+1) ≤ 0.15175 := by
  have h : ∀ i ∈ range 5, 0 < spanQ i ∧ 0 ≤ leftW i ∧ 0 ≤ rightW i ∧
      edge i ≤ 0.15175 ∧ edge (i+1) ≤ 0.15175 := by
    decide +kernel
  unfold node
  rw [show (0.15175:ℝ) = ((0.15175:ℚ):ℝ) by norm_num]
  exact_mod_cast h i (mem_range.mpr hi)

private theorem quad_mono (hi : i < 5) {f g : ℕ → ℝ}
    (h : ∀ k, i ≤ k → k ≤ i+1 → f k ≤ g k) : quad i f ≤ quad i g := by
  obtain ⟨_,hl,hr,_⟩ := weights hi
  exact add_le_add (mul_le_mul_of_nonneg_left (h i le_rfl (by omega)) hl)
    (mul_le_mul_of_nonneg_left (h (i+1) (by omega) le_rfl) hr)

-- All 18 vertex inequalities are checked with the eleven-term log minorant.
private def sample (i j : ℕ) : ℚ :=
  ((([
    [87732405411,85353291847,82310426315],
    [82045401476,78735135969,74503115537],
    [75871422865,71548580461,66010706241],
    [67483922397,61761568655,54399016092],
    [61761568655,55062715725,46414379829],
    [54399016092,46414379829,36058180635]
  ] : List (List ℕ)).getD i []).getD (j-3) 0 : ℚ) / 10^11

private def param (i j : ℕ) : ℚ := (0.499899 - (edge i + edge j))*11.49

private theorem vertices : ∀ i ∈ range 6, ∀ j ∈ Icc 3 5,
    2 ≤ param i j ∧ param i j ≤ 4 ∧
    sample i j + 1/10^10 ≤ 3.5621447 * Article169.BQ11.poly (param i j) / param i j := by
  decide +kernel

private theorem sample_le (hi : i ≤ 5) (hj : 3 ≤ j) (hj' : j ≤ 5) :
    (sample i j:ℝ) ≤ F (node i) (node j) := by
  obtain ⟨hl,hu,h⟩ := vertices i (mem_range.mpr (by omega)) j (mem_Icc.mpr ⟨hj,hj'⟩)
  have hl' : 2 ≤ (param i j:ℝ) := by exact_mod_cast hl
  have hu' : (param i j:ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  rw [F,show arg (node i) (node j) = (param i j:ℝ) by
    unfold node arg param
    push_cast
    rfl,buchstabf_eq_on_2_4 _ hl' hu',le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl')
    (by norm_num : (0:ℝ) ≤ 3.5621447)).trans
    (mul_le_mul_of_nonneg_right Article169.BP08.c_lower (log_nonneg (by linarith only [hl'])))

private def integralQ (i j : ℕ) := quadQ i fun k ↦ quadQ j (sample k)

private theorem nodes (hi : i < 5) (hj : 3 ≤ j) (hj' : j < 5) :
    (integralQ i j:ℝ) ≤ quad i (fun a ↦ quad j (fun b ↦ F (node a) (node b))) := by
  have eq : (integralQ i j:ℝ) = quad i (fun a ↦ quad j (fun b ↦ (sample a b:ℝ))) := by
    simp only [integralQ,quadQ,quad,Rat.cast_add,Rat.cast_mul]
  rw [eq]
  refine quad_mono hi fun a _ ha ↦ quad_mono hj' fun b hb hb' ↦ ?_
  exact sample_le (by omega) (by omega) (by omega)

private theorem arg_lo {x y : ℝ} (hx : x ≤ 0.15175) (hy : y ≤ 0.15175) :
    2.25662451 ≤ arg x y := by
  unfold arg
  linarith only [hx,hy]

private theorem nonneg {x y : ℝ} (hx : x ≤ 0.15175) (hy : y ≤ 0.15175) : 0 ≤ F x y := by
  have h := arg_lo hx hy
  have h0 : 0 < (2.25662451:ℝ) := by norm_num
  have hl : 0.1 ≤ log (2.25662451 - 1) := by
    have ht := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num) 1
    norm_num [sum_range_succ] at ht
    have hu := log_le_log (by norm_num : (0:ℝ) < 11/9) (by norm_num : (11:ℝ)/9 ≤ 2.25662451-1)
    linarith only [ht,hu]
  rw [F,sub_nonneg]
  refine le_trans ?_ (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr h0) (Set.mem_Ioi.mpr (h0.trans_le h)) h)
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num),le_div_iff₀ h0]
  linarith only [mul_le_mul Article169.BP08.c_lower hl (by norm_num) cBuchstab_pos.le]

/-- The two sandwich bounds at the interior point have the same slope.
The denominator correction has a favorable sign by monotonicity of f. -/
private theorem chord {x a b : ℝ} (hx : x ≤ 0.15175) (hab : a < b) (hb : b ≤ 0.15175) :
    ∃ m : ℝ, 0 ≤ m ∧ F x b = F x a - m * (b-a) ∧
      ∀ z, a ≤ z → z ≤ b → F x a - m * (z-a) ≤ F x z := by
  have hB : 2 ≤ arg x b := le_trans (by norm_num) (arg_lo hx hb)
  have hBA : arg x b ≤ arg x a := by unfold arg; linarith only [hab]
  have h0 : 0 < arg x b := by linarith only [hB]
  have hm := buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr h0)
    (Set.mem_Ioi.mpr (h0.trans_le hBA)) hBA
  let m := (F x a - F x b) / (b-a)
  have he : m * (b-a) = F x a - F x b := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  refine ⟨m,div_nonneg (sub_nonneg.mpr (sub_le_sub hm le_rfl)) (sub_pos.mpr hab).le,
    by linarith only [he],?_⟩
  intro z ha hz
  have h₁ : arg x b ≤ arg x z := by unfold arg; linarith only [hz]
  have h₂ : arg x z ≤ arg x a := by unfold arg; linarith only [ha]
  have hl := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos hB h₁).1
    (sub_nonneg.mpr ha)
  have hr := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos (hB.trans h₁) h₂).2
    (sub_nonneg.mpr hz)
  have hd := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hz))
    (sub_nonneg.mpr hm)
  have hh : (b-z) * F x a + (z-a) * F x b ≤ (b-a) * F x z := by
    apply le_of_mul_le_mul_left _ (h0.trans_le h₁)
    unfold F
    unfold arg at hl hr hd ⊢
    linarith only [hl,hr,hd]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [hh,congrArg (fun t : ℝ ↦ t * (z-a)) he]

private def gap (N i p : ℕ) := log p / log N - (edge i:ℝ)
private theorem gap_bounds (hn : threshold ≤ N) (hi : i < 5) (hp : p ∈ J12a.band N i) :
    0 ≤ gap N i p ∧ gap N i p ≤ spanQ i := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hpr := (Prime55.facts hn (mem_filter.mp hp).1).1
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  obtain ⟨hr,ho⟩ := mem_sdiff.mp (BL09.band_subset hn (by omega : i < 16) hp)
  have hp0 : Cut.z N (Range52.edge i) ≤ p := le_of_not_gt fun h =>
    ho (mem_filter.mpr ⟨mem_range.mpr h,hpr⟩)
  unfold gap spanQ
  rw [Rat.cast_sub, sub_le_sub_iff_right,sub_nonneg,le_div_iff₀ hl,div_le_iff₀ hl,
    ← log_rpow h0, ← log_rpow h0]
  exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hp0),
    log_le_log hp' (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hr).1)).le⟩

private theorem prime (hp : p ∈ J12a.band N i) : p.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

private theorem ap (hp : p ∈ J12a.band N i) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (prime hp).one_le))

private theorem size_le (hn : threshold ≤ N) (hi : i < 5) (hp : p ∈ J12a.band N i) :
    V04.size N p ≤ 0.15175 := by
  have h := (gap_bounds hn hi hp).2
  unfold gap spanQ at h
  rw [Rat.cast_sub] at h
  exact ((sub_le_sub_iff_right _).mp h).trans (weights hi).2.2.2.2

private def first (N i : ℕ) := ∑ p ∈ J12a.band N i, gap N i p * Z13.a p
private def zero (N i : ℕ) := ∑ p ∈ J12a.band N i, Z13.a p

private theorem moment (hn : threshold ≤ N) (hi' : i < 16) : first N i ≤ (limit i : ℝ) := by
  have h : 0 ≤ (edge i:ℝ) := le_trans (by norm_num : (0:ℝ) ≤ 0.01) (BL09.endpoints hi').1
  have ht := sub_le_sub (BE15.moment hn hi')
    (mul_le_mul_of_nonneg_left (BD11.band_numeric hn hi') h)
  unfold first gap Z13.a limit spanQ
  push_cast
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  simp only [mul_one_div]
  exact ht

private def axis (N k : ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ J12a.band N k, f (V04.size N p) * Z13.a p

private theorem window (hn : threshold ≤ N) (hi : i < 5) {x : ℝ} (hx : x ≤ 0.15175) :
    (leftW i:ℝ) * F x (node i) + (rightW i:ℝ) * F x (node (i+1)) ≤
      ∑ p ∈ J12a.band N i, F x (V04.size N p) * Z13.a p := by
  obtain ⟨hs,_,_,ha,hb⟩ := weights hi
  have sp : (spanQ i:ℝ) = node (i+1) - node i :=
    Rat.cast_sub _ _
  obtain ⟨m,hm,he,h⟩ := chord hx (sub_pos.mp (sp ▸ hs)) hb
  have h0 : (BL09.width i:ℝ) - 2/10^9 ≤ zero N i :=
    BD11.band_numeric hn (by omega)
  have h1 := moment hn (by omega : i < 16)
  calc
    _ = F x (node i) * ((BL09.width i:ℝ) - 2/10^9) -
        m * (limit i:ℝ) := by
      rw [he,← sp]
      unfold leftW rightW
      push_cast
      field_simp
      ring
    _ ≤ F x (node i) * zero N i - m * first N i :=
      sub_le_sub (mul_le_mul_of_nonneg_left h0 (nonneg hx ha)) (mul_le_mul_of_nonneg_left h1 hm)
    _ ≤ _ := by
      unfold zero first
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl,hu⟩ := gap_bounds hn hi hp
      rw [sp] at hu
      rw [← mul_assoc,← sub_mul]
      exact mul_le_mul_of_nonneg_right
        (h _ (sub_nonneg.mp hl) ((sub_le_sub_iff_right _).mp hu))
        (ap hp)

private theorem integrated (hn : threshold ≤ N) (hi : i < 5) (hj : 3 ≤ j) (hj' : j < 5) :
    (integralQ i j:ℝ) ≤ axis N j (fun y ↦ axis N i (F y)) := by
  refine (nodes hi hj hj').trans ?_
  calc
    _ ≤ quad i (fun a ↦ axis N j (F (node a))) := by
      refine quad_mono hi fun a ha ha' ↦ window hn hj' ?_
      rcases show a = i ∨ a = i+1 by omega with rfl | rfl
      · exact (weights hi).2.2.2.1
      · exact (weights hi).2.2.2.2
    _ = axis N j (fun y ↦ quad i (fun a ↦ F (node a) y)) := by
      unfold axis quad
      simp only [add_mul,mul_sum,← sum_add_distrib,mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (ap hq)
      have h := window hn hi (size_le hn hj' hq)
      have hsym (x y : ℝ) : F x y = F y x := by rw [F,F,arg,arg,add_comm x y]
      simpa only [axis,quad,hsym (V04.size N q) (node _)] using h

private theorem factor (hn : threshold ≤ N) (hi : i < 5) (hj : j < 5)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j)
    (hne : p ≠ q) :
    F (V04.size N q) (V04.size N p) ≤
      Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp' : (0:ℝ) < p := by exact_mod_cast (prime hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (prime hq).pos
  have hL := log_pos hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  let a := arg (V04.size N q) (V04.size N p)
  have h0 : 0 < a := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2.25662451)
    (arg_lo (size_le hn hj hq) (size_le hn hi hp))
  have h : a ≤ log (Kernel53.level N ordinary (BE07.radius N {p,q})) /
      log (Core53.z N ordinary) := by
    apply (le_div_iff₀ (log_pos hz)).mpr
    have hpos : 0 < BE07.radius N {p,q} := by
      rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
      positivity
    refine le_trans (le_of_eq ?_) (log_le_log hpos (le_max_right _ _))
    rw [Core53.z,BE07.radius,modulus,prod_pair hne,Nat.cast_mul,
      log_div (by positivity) (by positivity),log_mul hp'.ne' hq'.ne',
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    unfold a arg V04.size ordinary
    field_simp
    ring
  exact sub_le_sub (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr h0)
    (Set.mem_Ioi.mpr (h0.trans_le h)) h) Article169.BP08.eps_le

private def price (N : ℕ) (t : Finset ℕ) :=
  Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N)

open private Article169.BD11.big Article169.BD11.block from Route55.D11

private def scaled (N : ℕ) (t : Finset ℕ) :=
  Kernel53.factor false N ordinary (BE07.radius N t) * (1 / ((modulus t).totient:ℝ))

private def cell (N : ℕ) (z : ℕ × ℕ) :=
  F (V04.size N z.2) (V04.size N z.1) * Z13.a z.1 * Z13.a z.2

private theorem cell_le (hn : threshold ≤ N) (hi : i < 5) (hj : j < 5)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hne : p ≠ q) :
    cell N (p,q) ≤ scaled N {p,q} := by
  have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by simp [prime hp,prime hq]
  rw [scaled,← Z13.rho_eq pr,Y05.rho,prod_pair hne,cell,mul_assoc]
  exact mul_le_mul_of_nonneg_right (factor hn hi hj hp hq hne) (mul_nonneg (ap hp) (ap hq))

private theorem area (hn : threshold ≤ N) (hi : i < 5) (hj : 3 ≤ j) (hj' : j < 5) :
    (integralQ i j:ℝ) ≤ ∑ z ∈ J12a.band N i ×ˢ J12a.band N j, cell N z := by
  rw [sum_product,sum_comm]
  simpa only [axis,sum_mul,cell] using integrated hn hi hj hj'

/-! A finer x-axis for the genuinely mixed block. The nine R58 tiles
partition bands 0–2, while the y-axis uses the actual bands 3 and 4. -/
open private Article169.BN05.edge Article169.BN05.spanQ Article169.BN05.tile
  Article169.BN05.tile_early Article169.BN05.gap Article169.BN05.gap_bounds
  Article169.BN05.width Article169.BN05.limit Article169.BN05.zero Article169.BN05.first
  Article169.BN05.tile_lower Article169.BN05.moments_bound from Route58.N05
open private Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BQ11.slots Article169.BQ11.partition Article169.BQ11.disjoint
  Article169.BQ11.weights Article169.BQ11.rightW Article169.BQ11.leftW
  Article169.BQ11.quad Article169.BQ11.quadQ Article169.BQ11.quad_mono
  Article169.BQ11.node from Route60.Q11

local notation "tNode" => Article169.BQ11.node
local notation "tQuad" => Article169.BQ11.quad
local notation "tQuadQ" => Article169.BQ11.quadQ
local notation "tLeft" => Article169.BQ11.leftW
local notation "tRight" => Article169.BQ11.rightW

private def tileSample (i j : ℕ) : ℚ :=
  ((([
    [87732405411,85353291847,82310426315],
    [86048111580,83392254085,79997202562],
    [84156978662,81191687551,77401593139],
    [82045401476,78735135969,74503115537],
    [80099272363,76470809706,71829801455],
    [77966183153,73988066780,68896176243],
    [75871422865,71548580461,66010706241],
    [73330712897,68587468076,62503806215],
    [70543449915,65335625345,58646467149],
    [67483922397,61761568655,54399016092]
  ] : List (List ℕ)).getD i []).getD (j-3) 0 : ℚ) / 10^11

private def tileParam (i j : ℕ) : ℚ :=
  (0.499899 - (Article169.BN05.edge i + edge j))*11.49

private theorem tileVertices : ∀ i ∈ range 10, ∀ j ∈ Icc 3 5,
    2 ≤ tileParam i j ∧ tileParam i j ≤ 4 ∧
    tileSample i j + 1/10^10 ≤
      3.5621447 * Article169.BQ11.poly (tileParam i j) / tileParam i j := by
  decide +kernel

private theorem tileSample_le (hi : i ≤ 9) (hj : 3 ≤ j) (hj' : j ≤ 5) :
    (tileSample i j:ℝ) ≤ F (tNode i) (node j) := by
  obtain ⟨hl,hu,h⟩ := tileVertices i (mem_range.mpr (by omega)) j (mem_Icc.mpr ⟨hj,hj'⟩)
  have hl' : 2 ≤ (tileParam i j:ℝ) := by exact_mod_cast hl
  have hu' : (tileParam i j:ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  rw [F,show arg (tNode i) (node j) = (tileParam i j:ℝ) by
    unfold Article169.BQ11.node node arg tileParam
    push_cast
    rfl,buchstabf_eq_on_2_4 _ hl' hu',le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl')
    (by norm_num : (0:ℝ) ≤ 3.5621447)).trans
    (mul_le_mul_of_nonneg_right Article169.BP08.c_lower (log_nonneg (by linarith only [hl'])))

private def tiledQ (i j : ℕ) := tQuadQ i fun k ↦ quadQ j (tileSample k)

private theorem tiled_nodes (hi : i < 3) (hj : 3 ≤ j) (hj' : j < 5) :
    (tiledQ i j:ℝ) ≤ tQuad i (fun a ↦ quad j (fun b ↦ F (tNode a) (node b))) := by
  have eq : (tiledQ i j:ℝ) = tQuad i (fun a ↦ quad j (fun b ↦ (tileSample a b:ℝ))) := by
    simp only [tiledQ,Article169.BQ11.quadQ,Article169.BQ11.quad,quadQ,quad,
      Rat.cast_sum,Rat.cast_add,Rat.cast_mul]
  rw [eq]
  refine Article169.BQ11.quad_mono fun a _ ha ↦ quad_mono hj' fun b hb hb' ↦ ?_
  exact tileSample_le (by omega) (by omega) (by omega)

private theorem tile_window (hn : threshold ≤ N) (hi : i < 9) {x : ℝ} (hx : x ≤ 0.15175) :
    (tLeft i:ℝ) * F x (tNode i) + (tRight i:ℝ) * F x (tNode (i+1)) ≤
      ∑ p ∈ Article169.BN05.tile N i, F x (V04.size N p) * Z13.a p := by
  obtain ⟨hs,_,_,ha,hb⟩ := Article169.BQ11.weights hi
  have ha : tNode i ≤ 0.15175 := ha.trans (by norm_num)
  have hb : tNode (i+1) ≤ 0.15175 := hb.trans (by norm_num)
  have sp : (Article169.BN05.spanQ i:ℝ) = tNode (i+1) - tNode i :=
    Rat.cast_sub _ _
  obtain ⟨m,hm,he,h⟩ := chord hx (sub_pos.mp (sp ▸ hs)) hb
  have h0 : (Article169.BN05.width i:ℝ) - 2/10^9 ≤ Article169.BN05.zero N i :=
    Article169.BN05.tile_lower hn hi
  have h1 := (Article169.BN05.moments_bound hn hi).2.2.2
  calc
    _ = F x (tNode i) * ((Article169.BN05.width i:ℝ) - 2/10^9) -
        m * (Article169.BN05.limit i:ℝ) := by
      rw [he,← sp]
      unfold Article169.BQ11.leftW Article169.BQ11.rightW
      push_cast
      field_simp
      ring
    _ ≤ F x (tNode i) * Article169.BN05.zero N i - m * Article169.BN05.first N i :=
      sub_le_sub (mul_le_mul_of_nonneg_left h0 (nonneg hx ha)) (mul_le_mul_of_nonneg_left h1 hm)
    _ ≤ _ := by
      unfold Article169.BN05.zero Article169.BN05.first
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hl,hu⟩ := Article169.BN05.gap_bounds hn hi hp
      rw [sp] at hu
      rw [← mul_assoc,← sub_mul]
      exact mul_le_mul_of_nonneg_right
        (h _ (sub_nonneg.mp hl) ((sub_le_sub_iff_right _).mp hu))
        (Article169.BN17.ap_nonneg (Article169.BN05.tile_early hn hi hp))

private theorem tile_axis (hn : threshold ≤ N) (hk : k < 3) {x : ℝ} (hx : x ≤ 0.15175) :
    tQuad k (fun i ↦ F x (tNode i)) ≤ axis N k (F x) := by
  rw [axis,Article169.BQ11.partition hn hk,sum_biUnion (Article169.BQ11.disjoint hn k)]
  exact sum_le_sum fun _ hi ↦ tile_window hn (mem_range.mp (mem_filter.mp hi).1) hx

private theorem tiled_area (hn : threshold ≤ N) (hi : i < 3) (hj : 3 ≤ j) (hj' : j < 5) :
    (tiledQ i j:ℝ) ≤ ∑ z ∈ J12a.band N i ×ˢ J12a.band N j, cell N z := by
  refine (tiled_nodes hi hj hj').trans ?_
  calc
    _ ≤ tQuad i (fun a ↦ axis N j (F (tNode a))) := by
      refine Article169.BQ11.quad_mono fun a _ ha ↦ window hn hj' ?_
      have ht : ∀ n ∈ range 10, Article169.BN05.edge n ≤ 0.15175 := by decide +kernel
      unfold Article169.BQ11.node
      rw [show (0.15175:ℝ) = ((0.15175:ℚ):ℝ) by norm_num]
      exact (Rat.cast_le (K := ℝ)).mpr (ht a (mem_range.mpr (by omega)))
    _ = axis N j (fun y ↦ tQuad i (fun a ↦ F (tNode a) y)) := by
      unfold axis Article169.BQ11.quad
      simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
      rw [sum_comm]
    _ ≤ axis N j (fun y ↦ axis N i (F y)) := by
      refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (ap hq)
      have h := tile_axis hn hi (size_le hn hj' hq)
      have hsym (x y : ℝ) : F x y = F y x := by rw [F,F,arg,arg,add_comm x y]
      simpa only [hsym (V04.size N q) (tNode _)] using h
    _ = _ := by rw [sum_product,sum_comm]; simp only [axis,sum_mul,cell]

/-- The spurious same-prime terms in the full square have tiny total mass. -/
private theorem repeats (hn : threshold ≤ N) (hi : 3 ≤ i) (hi' : i < 5) :
    (∑ p ∈ J12a.band N i, cell N (p,p)) ≤ 1/10^20 := by
  have hw : ∀ k ∈ range 5, BL09.width k ≤ 1 := by decide +kernel
  have hm : (∑ p ∈ J12a.band N i, Z13.a p) ≤ 1 :=
    (BL09.band_numeric hn (by omega : i < 16)).trans
      (by exact_mod_cast hw i (mem_range.mpr hi'))
  refine le_trans (b := (∑ p ∈ J12a.band N i, Z13.a p) * (1/10^20)) ?_
    (by linarith only [hm])
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  have hpr := prime hp
  have hb := Article169.BD11.big hn (BL09.endpoints (by omega : i < 16)).1
    (BL09.band_subset hn (by omega : i < 16) hp)
  have hv : Z13.a p ≤ 1/10^20 := one_div_le_one_div_of_le (by norm_num) (by linarith [hb.1])
  have hu := size_le hn hi' hp
  have hl := (Article169.BM06.facts hn (mem_filter.mp hp).1).2.1
  have ha : arg (V04.size N p) (V04.size N p) ≤ 4 := by
    unfold arg
    unfold ordinary at hl
    linarith only [hl]
  have hf : F (V04.size N p) (V04.size N p) ≤ 1 := by
    have h := buchstabf_monotoneOn cBuchstab_pos
      (Set.mem_Ioi.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2.25662451) (arg_lo hu hu)))
      (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 4)) ha
    rw [buchstabf_eq_on_2_4 _ (by norm_num) le_rfl,show (4:ℝ)-1 = 3 by norm_num] at h
    unfold F
    linarith only [h,mul_le_mul BD07.constant_upper log_three_lt_d9.le
      (log_nonneg (by norm_num)) (by norm_num)]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hf (ap hp)).trans_eq (one_mul _))
    hv (ap hp) (ap hp)

private theorem square (hn : threshold ≤ N) (hi : 3 ≤ i) (hi' : i < 5) :
    (integralQ i i:ℝ) ≤
      2 * (∑ t ∈ (J12a.band N i).powersetCard 2, scaled N t) + 1/10^20 := by
  let S := J12a.band N i ×ˢ J12a.band N i
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have diag : S.filter (fun z ↦ ¬ z.1 ≠ z.2) = (J12a.band N i).image (fun p ↦ (p,p)) := by
    ext ⟨a,b⟩
    simp only [S,mem_filter,mem_product,mem_image,Prod.mk.injEq,not_not]
    grind
  have hm : ∀ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), g z ∈ (J12a.band N i).powersetCard 2 := by
    rintro ⟨p,q⟩ h
    obtain ⟨hz,hne⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mem_powersetCard.mpr ⟨by
      intro r hr
      rcases mem_insert.mp hr with h | h
      · rw [h]; exact hp
      · rw [mem_singleton.mp h]; exact hq,card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
  refine (area hn hi' hi hi').trans ?_
  rw [← sum_filter_add_sum_filter_not S (fun z ↦ z.1 ≠ z.2),diag,
    sum_image (show Set.InjOn (fun p : ℕ ↦ (p,p)) ↑(J12a.band N i) from
      fun a _ b _ h ↦ (Prod.mk.inj h).1),← sum_fiberwise_of_maps_to hm,mul_sum]
  refine add_le_add (sum_le_sum ?_) (repeats hn hi hi')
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
  refine add_le_add (cell_le hn hi' hi' hp hq hpq) ?_
  rw [pair_comm p q]
  exact cell_le hn hi' hi' hq hp hpq.symm

private def box (N : ℕ) (z : ℕ × ℕ) : Finset (Finset ℕ) :=
  if z.1 = z.2 then (J12a.band N z.1).powersetCard 2 else Article169.BQ16.keys N z.1 z.2

private def lower (z : ℕ × ℕ) : ℚ :=
  if z.1 = z.2 then (integralQ z.1 z.2 - 1/10^20)/2
  else if z.1 < 3 then tiledQ z.1 z.2 else integralQ z.1 z.2

private def good (z : ℕ × ℕ) : Prop := z.1 ≤ z.2 ∧ 3 ≤ z.2 ∧ z.2 < 5

private theorem rectangle (hn : threshold ≤ N) {z : ℕ × ℕ} (hz : good z) :
    (lower z:ℝ) ≤ ∑ t ∈ box N z, scaled N t := by
  obtain ⟨i,j⟩ := z
  obtain ⟨hij,hj,hj'⟩ := hz
  change i ≤ j at hij
  change 3 ≤ j at hj
  change j < 5 at hj'
  by_cases h : i = j
  · subst i
    simp only [lower,box,ite_true]
    push_cast
    linarith only [square hn hj hj']
  simp only [lower,box,ite_eq_right h,Article169.BQ16.keys]
  rw [sum_image (Article169.BQ16.inject h N)]
  have hd : ((if i < 3 then tiledQ i j else integralQ i j : ℚ):ℝ) ≤
      ∑ z ∈ J12a.band N i ×ˢ J12a.band N j, cell N z := by
    split
    · exact tiled_area hn (by assumption) hj hj'
    · exact area hn (by omega) hj hj'
  refine hd.trans (sum_le_sum ?_)
  rintro ⟨p,q⟩ hw
  obtain ⟨hp,hq⟩ := mem_product.mp hw
  exact cell_le hn (by omega : i < 5) hj' hp hq (Article169.BQ16.apart h hp hq)

private theorem repr_pair {t : Finset ℕ} (ht : t ∈ box N (i,j)) :
    ∃ p ∈ J12a.band N i, ∃ q ∈ J12a.band N j, p ≠ q ∧ t = {p,q} := by
  by_cases h : i = j
  · subst i
    simp only [box,ite_true] at ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    exact ⟨p,hs (mem_insert_self _ _),q,hs (mem_insert_of_mem (mem_singleton_self _)),hpq,rfl⟩
  simp only [box,ite_eq_right h,Article169.BQ16.keys] at ht
  obtain ⟨⟨p,q⟩,hw,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hw
  exact ⟨p,hp,q,hq,Article169.BQ16.apart h hp hq,rfl⟩

private theorem sort_pair {f : ℕ → ℕ} (hpq : p ≠ q)
    (hp : f p = i) (hq : f q = j) (hij : i ≤ j) :
    Core53.labels f {p,q} = [i,j] := by
  have hl : ({p,q} : Finset ℕ).toList.Perm [p,q] := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [hpq])).mpr ?_
    intro x
    simp
  refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (by simp [hij]) ?_
  exact (List.perm_insertionSort (· ≤ ·) _).trans (by
    simpa only [List.map_cons,List.map_nil,hp,hq] using hl.map f)

private def mark (l : List ℕ) (i : ℕ) := if 100 ≤ l.headD 0 then coarse i else i
private def fits (l : List ℕ) (z : ℕ × ℕ) : Prop :=
  good z ∧ mark l z.1 ≤ mark l z.2 ∧ [mark l z.1,mark l z.2] = l

private theorem eligible {t : Finset ℕ} {l : List ℕ} {z : ℕ × ℕ}
    (hn : threshold ≤ N) (hz : fits l z) (ht : t ∈ box N z) :
    t ∈ Scheme53.eligible N l ∧ Core53.labels (level N) t = [z.1,z.2] ∧
    (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨i,j⟩ := z
  obtain ⟨⟨hij,_,hj⟩,hm,hl⟩ := hz
  change i ≤ j at hij
  change j < 5 at hj
  obtain ⟨p,hp,q,hq,hpq,rfl⟩ := repr_pair ht
  have hx : level N p = i := (mem_filter.mp hp).2
  have hy : level N q = j := (mem_filter.mp hq).2
  have hall (r : ℕ) (hr : r ∈ ({p,q} : Finset ℕ)) : r ∈ G19.late N ∧ level N r < 16 := by
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨(mem_filter.mp hp).1,by omega⟩
    · exact ⟨(mem_filter.mp hq).1,by omega⟩
  have hf (r : ℕ) (hr : r ∈ ({p,q} : Finset ℕ)) :=
    Article169.BM06.facts hn (hall r hr).1
  refine ⟨?_,sort_pair hpq hx hy hij,?_⟩
  · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩,?_⟩
    · exact fun r hr ↦ mem_filter.mpr ⟨(hf r hr).1,(hall r hr).2⟩
    · exact (sort_pair (f := Core53.tag N l) hpq (congrArg (mark l) hx)
        (congrArg (mark l) hy) hm).trans hl
    · exact fun r hr ↦ (hf r hr).2.1
    · exact Nat.coprime_prod_right_iff.mpr fun r hr ↦ (hf r hr).2.2
  · have hp' : (0:ℝ) < p := by exact_mod_cast (prime hp).pos
    have hq' : (0:ℝ) < q := by exact_mod_cast (prime hq).pos
    have hd : 0 < modulus {p,q} := by
      rw [modulus,prod_pair hpq]
      exact Nat.mul_pos (prime hp).pos (prime hq).pos
    apply BL18.fits_radius hn hd
    rw [V04.size,modulus,prod_pair hpq,Nat.cast_mul,log_mul hp'.ne' hq'.ne',add_div]
    have a := size_le hn (by omega : i < 5) hp
    have b := size_le hn hj hq
    unfold V04.size at a b
    unfold ordinary
    linarith only [a,b]

private def group (N : ℕ) (s : Finset (ℕ × ℕ)) := s.biUnion (box N)

private instance (l : List ℕ) (z : ℕ × ℕ) : Decidable (fits l z) := by
  unfold fits good
  infer_instance

private theorem plain {z : ℕ × ℕ} (h : good z) : fits [z.1,z.2] z := by
  have hz : z.1 < 100 := lt_trans (lt_of_le_of_lt h.1 h.2.2) (by decide)
  exact ⟨h,by simpa [mark,hz.not_ge] using h.1,by simp [mark,hz.not_ge]⟩

private theorem separate (hn : threshold ≤ N) {s : Finset (ℕ × ℕ)}
    (hs : ∀ z ∈ s, good z) : (↑s : Set (ℕ × ℕ)).PairwiseDisjoint (box N) := by
  apply Finset.pairwiseDisjoint_iff.mpr
  rintro i hi j hj ⟨t,ht⟩
  obtain ⟨ha,hb⟩ := mem_inter.mp ht
  have h := (eligible hn (plain (hs i hi)) ha).2.1.symm.trans (eligible hn (plain (hs j hj)) hb).2.1
  simp only [List.cons.injEq,and_true] at h
  exact Prod.ext h.1 h.2

private def loss (N : ℕ) (z : ℕ × ℕ) := ∑ t ∈ box N z, BG08.loss N (BE07.radius N) t

/-- One shared distribution error. The lower test has a very small central coefficient. -/
def progression (N : ℕ) := (1 + 2/10^10000) * totalErr N

private theorem progression_le (N : ℕ) : progression N ≤ 3 * totalErr N := by
  apply mul_le_mul_of_nonneg_right _ (Band55.total_nonneg N)
  have h := div_le_self (by norm_num : (0:ℝ) ≤ 2)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10) (n := 10000))
  exact (add_le_add le_rfl h).trans_eq (by norm_num)

private theorem shared (hn : threshold ≤ N) (he : Even N)
    {s : Finset (ℕ × ℕ)} (hs : ∀ z ∈ s, good z) :
    (∑ z ∈ s, loss N z) ≤ progression N := by
  have hmem (t : Finset ℕ) (ht : t ∈ group N s) :
      (∃ l, t ∈ Scheme53.eligible N l) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    obtain ⟨z,hz,ht⟩ := mem_biUnion.mp ht
    have h := eligible hn (plain (hs z hz)) ht
    exact ⟨⟨_,h.1⟩,h.2.2⟩
  unfold loss
  rw [← sum_biUnion (separate hn hs),progression]
  exact BM17.mixed_abs_sum (D := BE07.radius N) hn (fun t ht ↦ (hmem t ht).1)
    (fun t ht ↦ (hmem t ht).2) false (by positivity) (fun _ _ ↦ Ux04.beta_small hn he le_rfl _)

private theorem with_error (hn : threshold ≤ N) (he : Even N)
    {s : Finset (ℕ × ℕ)} {l : List ℕ} (hs : ∀ z ∈ s, fits l z)
    {B : ℚ} (hb : 0 ≤ B ∧ B ≤ 12.9023388 * ∑ z ∈ s, lower z) :
    (B:ℝ) * H N - ∑ z ∈ s, loss N z ≤ Core53.obsSum N l := by
  have hg : ∀ z ∈ s, good z := fun z hz ↦ (hs z hz).1
  have hmem (t : Finset ℕ) (ht : t ∈ group N s) : t ∈ Scheme53.eligible N l := by
    obtain ⟨z,hz,ht⟩ := mem_biUnion.mp ht
    exact (eligible hn (hs z hz) ht).1
  have herr : (∑ t ∈ group N s, BG08.loss N (BE07.radius N) t) ≤ ∑ z ∈ s, loss N z := by
    rw [group,sum_biUnion (separate hn hg)]
    exact le_rfl
  have hc := (Rat.cast_le (K := ℝ)).mpr hb.2
  rw [Rat.cast_mul,show ((12.9023388:ℚ):ℝ) = 12.9023388 by norm_num] at hc
  have h0 := (Rat.cast_nonneg (K := ℝ)).mpr hb.1
  have hm : ((∑ z ∈ s, lower z : ℚ):ℝ) ≤ ∑ t ∈ group N s, scaled N t := by
    rw [Rat.cast_sum,group,sum_biUnion (separate hn hg)]
    exact sum_le_sum fun z hz ↦ rectangle hn (hs z hz).1
  have hmain : (B:ℝ) * H N ≤ ∑ t ∈ group N s, price N t := by
    refine (mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le).trans ?_
    rw [mul_right_comm]
    refine (mul_le_mul (BG08.base_lower hn he) hm (by linarith only [h0,hc])
      (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun t _ ↦ by unfold price Ideal53.price scaled; ring
  rw [Scheme53.restrict]
  refine (sub_le_sub hmain herr).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg hmem
      (fun _ _ _ ↦ (V04.restricted_bounds _ (fun _ _ ↦ zero_le_one) _ _).1)))
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem aggregate (hn : threshold ≤ N) (he : Even N)
    {s : Finset (ℕ × ℕ)} {l : List ℕ} (hs : ∀ z ∈ s, fits l z)
    {B : ℚ} (hb : 0 ≤ B ∧ B ≤ 12.9023388 * ∑ z ∈ s, lower z) :
    (B:ℝ) * H N - progression N ≤ Core53.obsSum N l :=
  (sub_le_sub le_rfl (shared hn he (s := s) (fun z hz ↦ (hs z hz).1))).trans
    (with_error hn he hs hb)

open R64A15

/-- Zero-based row indices of the actual Article169 ledger. -/
def entry (i : ℕ) : Row := rows.getD i ⟨[],0,0,0,0⟩

private theorem active (h : i < rows.length ∧ Budget.active false (entry i)) :
    entry i ∈ marked := by
  refine List.mem_filter.mpr ⟨?_,decide_eq_true h.2⟩
  rw [entry,List.getD_eq_getElem _ _ h.1]
  exact List.getElem_mem _

private theorem observe (hn : threshold ≤ N) (he : Even N) {s : Finset (ℕ × ℕ)}
    (hr : i < rows.length ∧ Budget.active false (entry i) ∧ (entry i).sign = 1)
    (hs : ∀ z ∈ s, fits (entry i).key z)
    {B : ℚ} (hb : 0 ≤ B ∧ B ≤ 12.9023388 * ∑ z ∈ s, lower z) :
    (B:ℝ) * H N - progression N ≤ obs N (entry i) := by
  rw [Marked53.exact_obs (active ⟨hr.1,hr.2.1⟩),hr.2.2,Int.cast_one,one_mul]
  exact aggregate hn he hs hb

private def mixed : Finset (ℕ × ℕ) := {(0,3),(1,3),(2,3),(0,4),(1,4),(2,4)}
private def diagonal : Finset (ℕ × ℕ) := {(3,3),(3,4),(4,4)}

/-- Row 23, fine key [0,3]. -/
theorem pair03 (hn : threshold ≤ N) (he : Even N) :
    0.12069669475938 * H N - progression N ≤ obs N (entry 23) := by
  rw [show (0.12069669475938:ℝ) = ((0.12069669475938:ℚ):ℝ) by norm_num]
  exact observe hn he (s := {(0,3)}) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Row 24, fine key [1,3]. -/
theorem pair13 (hn : threshold ≤ N) (he : Even N) :
    0.07677528609195 * H N - progression N ≤ obs N (entry 24) := by
  rw [show (0.07677528609195:ℝ) = ((0.07677528609195:ℚ):ℝ) by norm_num]
  exact observe hn he (s := {(1,3)}) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Row 182, key [100,101], including [2,4], with one common progression error. -/
theorem coarse_mixed (hn : threshold ≤ N) (he : Even N) :
    0.51375589591863 * H N - progression N ≤ obs N (entry 182) := by
  rw [show (0.51375589591863:ℝ) = ((0.51375589591863:ℚ):ℝ) by norm_num]
  exact observe hn he (s := mixed) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Row 183, key [101,101], counting distinct positions with equal labels once. -/
theorem coarse_diagonal (hn : threshold ≤ N) (he : Even N) :
    0.05077857717117 * H N - progression N ≤ obs N (entry 183) := by
  rw [show (0.05077857717117:ℝ) = ((0.05077857717117:ℚ):ℝ) by norm_num]
  exact observe hn he (s := diagonal) (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms coarse_mixed
#print axioms coarse_diagonal

/-! The deficit contains *both* each retained fine term and the same
margin carried into the merged row. Work with signed margins throughout. -/

private def idx (z : ℕ × ℕ) : ℕ :=
  if z.2 = 3 then 23 + z.1 else [27,28,186,29,187].getD z.1 0

private def parent (z : ℕ × ℕ) := if z.1 < 3 then 182 else 183

private def amplitude (z : ℕ × ℕ) : ℚ :=
  ((entry (idx z)).amp + (entry (parent z)).amp : ℕ) / (10^7 : ℚ)

private def shortfallQ (z : ℕ × ℕ) : ℚ :=
  amplitude z * ((basic (entry (idx z)) : ℚ)/70000000000000000 - 12.9023388 * lower z)

private def fee (N : ℕ) (z : ℕ × ℕ) :=
  (amplitude z : ℝ) * (-marginAt N (entry (idx z)))

private def nine := mixed ∪ diagonal

private theorem check_rows : ∀ z ∈ nine, fits (entry (idx z)).key z ∧
    idx z < rows.length ∧ Budget.active false (entry (idx z)) ∧ (entry (idx z)).sign = 1 ∧
    0 ≤ amplitude z ∧ amplitude z ≤ 9 ∧ 0 ≤ 12.9023388 * lower z := by
  decide +kernel

private theorem fee_bound (hn : threshold ≤ N) (he : Even N) {z : ℕ × ℕ} (hz : z ∈ nine) :
    fee N z ≤ (shortfallQ z:ℝ) * H N + 9 * loss N z := by
  obtain ⟨hf,hi,ha,hs,h0,h9,hp⟩ := check_rows z hz
  have hb : 0 ≤ 12.9023388 * lower z ∧
      12.9023388 * lower z ≤ 12.9023388 * ∑ t ∈ ({z} : Finset (ℕ × ℕ)), lower t :=
    ⟨hp,by rw [sum_singleton]⟩
  have ht := with_error hn he (s := {z}) (l := (entry (idx z)).key) (by simpa using hf) hb
  rw [sum_singleton,← one_mul (Core53.obsSum _ _),← Int.cast_one (R := ℝ),
    ← hs,← Marked53.exact_obs (active ⟨hi,ha⟩)] at ht
  have h9' : (amplitude z:ℝ) ≤ 9 := by exact_mod_cast h9
  have hpos : 0 ≤ loss N z := sum_nonneg fun _ _ ↦ abs_nonneg _
  unfold fee marginAt shortfallQ Budget.den
  rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left ht ((Rat.cast_nonneg (K := ℝ)).mpr h0),
    mul_le_mul_of_nonneg_right h9' hpos]

private theorem sum_fee (hn : threshold ≤ N) (he : Even N)
    {s : Finset (ℕ × ℕ)} (hs : s ⊆ nine) {B : ℚ} (hb : ∑ z ∈ s, shortfallQ z ≤ B) :
    (∑ z ∈ s, fee N z) ≤ (B:ℝ) * H N + 9 * progression N := by
  have h := shared hn he (s := s) (fun z hz ↦ (check_rows z (hs hz)).1.1)
  have hc := (Rat.cast_le (K := ℝ)).mpr hb
  rw [Rat.cast_sum] at hc
  refine (sum_le_sum (s := s) fun z hz ↦ fee_bound hn he (hs hz)).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le) (by linarith only [h])

/-- Actual signed contribution to Rows64.deficit of a coarse row and all its fine rows. -/
def blockDeficit (N : ℕ) (r : Row) : ℝ :=
  -(Book52.total (marginAt N) (fine r) + (r.amp:ℝ) * carry N r) / 10^7

private theorem fine182 :
    fine (entry 182) = [entry 23,entry 24,entry 25,entry 27,entry 28,entry 186] := by rfl

private theorem fine183 : fine (entry 183) = [entry 26,entry 29,entry 187] := by rfl

private def jointTerm (N : ℕ) (r t : Row) :=
  (((t.amp+r.amp:ℕ):ℝ) / 10^7) * (-marginAt N t)

private theorem fee_mixed (N : ℕ) :
    (∑ z ∈ mixed, fee N z) = blockDeficit N (entry 182) := by
  rw [mixed,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h (z : ℕ × ℕ) : fee N z = jointTerm N (entry (parent z)) (entry (idx z)) := by
    simp only [fee,jointTerm,amplitude,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast]
  simp only [h]
  change jointTerm N (entry 182) (entry 23) + (jointTerm N (entry 182) (entry 24) +
    (jointTerm N (entry 182) (entry 25) + (jointTerm N (entry 182) (entry 27) +
    (jointTerm N (entry 182) (entry 28) + jointTerm N (entry 182) (entry 186))))) = _
  rw [blockDeficit,carry,ite_eq_left (by decide +kernel : merged (entry 182) = true),fine182]
  simp only [jointTerm,Book52.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.cast_add]
  ring

private theorem fee_diagonal (N : ℕ) :
    (∑ z ∈ diagonal, fee N z) = blockDeficit N (entry 183) := by
  rw [diagonal,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h (z : ℕ × ℕ) : fee N z = jointTerm N (entry (parent z)) (entry (idx z)) := by
    simp only [fee,jointTerm,amplitude,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast]
  simp only [h]
  change jointTerm N (entry 183) (entry 26) + (jointTerm N (entry 183) (entry 29) +
    jointTerm N (entry 183) (entry 187)) = _
  rw [blockDeficit,carry,ite_eq_left (by decide +kernel : merged (entry 183) = true),fine183]
  simp only [jointTerm,Book52.total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.cast_add]
  ring

theorem mixed_deficit (hn : threshold ≤ N) (he : Even N) :
    blockDeficit N (entry 182) ≤ 1.183172012319 * H N + 9 * progression N := by
  rw [← fee_mixed,show (1.183172012319:ℝ) = ((1.183172012319:ℚ):ℝ) by norm_num]
  exact sum_fee hn he subset_union_left (by decide +kernel)

theorem both_deficit (hn : threshold ≤ N) (he : Even N) :
    blockDeficit N (entry 182) + blockDeficit N (entry 183) ≤
      1.409245523116 * H N + 9 * progression N := by
  rw [← fee_mixed,← fee_diagonal,← sum_union (by decide +kernel : Disjoint mixed diagonal),
    show (1.409245523116:ℝ) = ((1.409245523116:ℚ):ℝ) by norm_num]
  exact sum_fee hn he (s := nine) (Subset.refl _) (by decide +kernel)

#print axioms mixed_deficit
#print axioms both_deficit

private def hit (j : ℕ) (r : Row) := r.key.map coarse == (entry j).key
private def tagHit (j : ℕ) (r : Row) := r.key == (entry j).key

private def rest (xs : List Row) (p q : Row → Bool) :=
  (xs.filter fun r ↦ !p r).filter fun r ↦ !q r

private theorem split_once (f : Row → ℝ) (p : Row → Bool) (xs : List Row) :
    Book52.total f xs = Book52.total f (xs.filter p) +
      Book52.total f (xs.filter fun r ↦ !p r) := by
  induction xs with
  | nil => simp [Book52.total]
  | cons r xs ih =>
    unfold Book52.total at ih ⊢
    cases h : p r <;> simp [h,ih] <;> ring

private theorem split_twice (f : Row → ℝ) (p q : Row → Bool) (xs : List Row) :
    Book52.total f xs = Book52.total f (xs.filter p) +
      (Book52.total f ((xs.filter fun r ↦ !p r).filter q) +
      Book52.total f (rest xs p q)) := by
  rw [split_once f p xs,split_once f q (xs.filter fun r ↦ !p r)]
  rfl

/-- Both cutoffs and all remaining signed terms. The [101,102] carry stays here. -/
def remaining (N : ℕ) (six : Bool) :=
  12.6792453 * ((Budget.mainPrice - Budget.toll)*H N - sift N ordinary) +
  5.3207547 * ((Budget.nextPrice - Budget.toll)*H N - sift N shifted) -
  (Book52.total (marginAt N) (rest (marked.filter (keep six)) (hit 182) (hit 183)) +
    Book52.total (carry N) (rest (dropped six) (tagHit 182) (tagHit 183))) / 10^7

theorem split_deficit (N : ℕ) (six : Bool) :
    Rows64.deficit N six = remaining N six +
      (blockDeficit N (entry 182) + blockDeficit N (entry 183)) := by
  have hm : (marked.filter (keep six)).filter (hit 182) = fine (entry 182) := by
    cases six <;> rfl
  have hd : ((marked.filter (keep six)).filter fun r ↦ !hit 182 r).filter (hit 183) =
      fine (entry 183) := by cases six <;> rfl
  have ha : (dropped six).filter (tagHit 182) = [entry 182] := by cases six <;> rfl
  have hb : ((dropped six).filter fun r ↦ !tagHit 182 r).filter (tagHit 183) =
      [entry 183] := by cases six <;> rfl
  have one (r : Row) : Book52.total (carry N) [r] = (r.amp:ℝ) * carry N r := by
    simp [Book52.total]
  rw [Rows64.deficit,split_twice (marginAt N) (hit 182) (hit 183),
    split_twice (carry N) (tagHit 182) (tagHit 183),hm,hd,ha,hb,one,one]
  unfold blockDeficit remaining
  ring

theorem signed (hn : threshold ≤ N) (he : Even N) (six : Bool) :
    Rows64.deficit N six ≤ remaining N six + 1.409245523116 * H N + 9 * progression N := by
  rw [split_deficit,add_assoc (remaining N six) _ (9 * progression N)]
  exact add_le_add le_rfl (both_deficit hn he)

/-- No explicit threshold is claimed for absorption of totalErr. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    0.12069669475937 * H N < obs N (entry 23) ∧
    0.07677528609194 * H N < obs N (entry 24) ∧
    0.51375589591862 * H N < obs N (entry 182) ∧
    0.05077857717116 * H N < obs N (entry 183) ∧
    blockDeficit N (entry 182) < 1.183172012320 * H N ∧
    ∀ six : Bool, Rows64.deficit N six < remaining N six + 1.409245523117 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  have h := (progression_le N).trans (mul_le_mul_of_nonneg_left (Band55.small_error hn hb)
    (by norm_num : (0:ℝ) ≤ 3))
  have hp := P13.hpos (above hn)
  refine ⟨?_,?_,?_,?_,?_,fun six ↦ ?_⟩
  · linarith only [pair03 hn he,h,hp]
  · linarith only [pair13 hn he,h,hp]
  · linarith only [coarse_mixed hn he,h,hp]
  · linarith only [coarse_diagonal hn he,h,hp]
  · linarith only [mixed_deficit hn he,h,hp]
  · linarith only [signed hn he six,h,hp]

#print axioms pair03
#print axioms pair13
#print axioms split_deficit
#print axioms signed
#print axioms main
end Article169.R66A07
