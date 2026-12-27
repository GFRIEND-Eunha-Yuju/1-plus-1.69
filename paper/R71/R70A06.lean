import Coupled69

/-! A subdivided lower sieve for the actual [2,4] row.
The mass and the upper first moment are certified separately in each cell.
Both grids use step 0.00025. Across the 60 × 36 cells, only 97 diagonal sums are needed
for the logarithmic certificates. The discrepancy is charged on the whole
original rectangle, once, without any cost per cell.

The chord argument extends Route60.Q11 to a bound on x+y. The grid and
moment proofs adapt R66A04 to bands 2 and 4. The last section propagates
just this row change through the Tail66 and Coupled69 coefficients. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 11000
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000
open scoped Classical
namespace Article169.R70A06
open Finset Real Filter Sift Charge55 GoldbachBelowTwo.Sieve
open Book52 (obs)
open R66A05 (box row cost)
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11
open private Article169.BQ16.keys Article169.BQ16.inject from Route60.Q16
open private Article169.BP08.c_lower Article169.BP08.eps_le from Route59.P08
open private Article169.BD11.poly from Route55.D11
open private Article169.R66A05.size2 Article169.R66A05.size4
  Article169.R66A05.apart24 Article169.R66A05.good Article169.R66A05.corners from R66A05
attribute [local irreducible] Mertens52.eps

variable {N p q i j : ℕ}

private theorem prime (hp : p ∈ J12a.band N i) : p.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

private theorem rate (hp : p ∈ J12a.band N i) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (prime hp).one_le))

private def arg (x y : ℝ) := (0.499899 - (x+y))*11.49
private def F (x y : ℝ) := buchstabf cBuchstab (arg x y) - 1/10^10

private def axis (N k : ℕ) (f : ℝ → ℝ) :=
  ∑ p ∈ J12a.band N k, f (V04.size N p) * Z13.a p

private theorem nonneg {x y : ℝ} (hs : x+y ≤ 0.28625) : 0 ≤ F x y := by
  have lo : 2.45482701 ≤ arg x y := by unfold arg; linarith only [hs]
  have h := Article169.R66A05.corners.2.2.2
  unfold Article169.R66A05.good at h
  rw [F,sub_nonneg]
  refine le_trans ?_ (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 2.45482701))
    (Set.mem_Ioi.mpr (by linarith only [lo])) lo)
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num),le_div_iff₀ (by norm_num)]
  have ht := mul_le_mul_of_nonneg_right Article169.BP08.c_lower
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2.45482701 - 1))
  linarith only [ht,h]

/-- The chord only needs a lower bound on the argument, so it applies
also to the high end of band 4. -/
private theorem chord {x a b : ℝ} (hab : a < b) (hs : x+b ≤ 0.28625) :
    ∃ m : ℝ, 0 ≤ m ∧ F x b = F x a - m * (b-a) ∧
      ∀ z, a ≤ z → z ≤ b → F x a - m * (z-a) ≤ F x z := by
  have hB : 2 ≤ arg x b := by unfold arg; linarith only [hs]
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

/-- The lower secant bound uses a lower estimate for mass and an upper
estimate for the first moment measured from the *left* endpoint. -/
private theorem window {s : Finset ℕ} {x a b w u : ℝ} (hab : a < b)
    (hs : x + b ≤ 0.28625)
    (h0 : w ≤ ∑ p ∈ s, Z13.a p)
    (h1 : (∑ p ∈ s, (V04.size N p - a) * Z13.a p) ≤ u)
    (hb : ∀ p ∈ s, a ≤ V04.size N p ∧ V04.size N p ≤ b ∧ 0 ≤ Z13.a p) :
    (w - u/(b-a)) * F x a + u/(b-a) * F x b ≤
      ∑ p ∈ s, F x (V04.size N p) * Z13.a p := by
  obtain ⟨m,hm,he,h⟩ := chord hab hs
  have ha : 0 ≤ F x a := by
    exact nonneg (by linarith only [hs,hab])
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

private def steps (i : ℕ) := if i = 2 then 60 else 36
private def mesh : ℚ := 0.003 / 12
private def g (i k : ℕ) : ℚ := (if i = 2 then 0.1195 else 0.14275) + k * mesh
private def node (i k : ℕ) : ℝ := g i k
/-- Proposed lower bounds for log(g[k+1]/g[k]) − 2/10^12 in units
of 10⁻¹⁴. The inequalities are certified in data and tile_lower. -/
private def mass (i k : ℕ) : ℚ :=
  (((if i = 2 then [
      208986491745, 208550648902, 208116620182, 207684394283, 207253959997,
      206825306205, 206398421885, 205973296101, 205549918009, 205128276855,
      204708361972, 204290162780, 203873668784, 203458869578, 203045754838,
      202634314323, 202224537876, 201816415423, 201409936970, 201005092602,
      200601872486, 200200266867, 199800266067, 199401860486, 199005040601,
      198609796962, 198216120199, 197824001010, 197433430171, 197044398529,
      196656897004, 196270916584, 195886448333, 195503483380, 195122012926,
      194742028239, 194363520657, 193986481582, 193610902486, 193236774905,
      192864090440, 192492840758, 192123017589, 191754612727, 191387618028,
      191022025411, 190657826858, 190295014408, 189933580165, 189573516289,
      189214815003, 188857468586, 188501469377, 188146809770, 187793482220,
      187441479235, 187090793381, 186741417279, 186393343606, 186046565091]
    else [
      174978172178, 174672533294, 174367960282, 174064447578, 173761989654,
      173460581020, 173160216227, 172860889861, 172562596546, 172265330944,
      171969087752, 171673861705, 171379647573, 171086440162, 170794234315,
      170503024908, 170212806853, 169923575095, 169635324617, 169348050433,
      169061747590, 168776411171, 168492036291, 168208618098, 167926151771,
      167644632525, 167364055602, 167084416281, 166805709869, 166527931706,
      166251077161, 165975141636, 165700120562, 165426009402, 165152803647,
      164880498818] : List ℕ).getD k 0:ℚ) / 10^14)
private def spanQ (i k : ℕ) := g i (k+1) - g i k
private def limQ (i k : ℕ) := spanQ i k + 1/10^12 - g i k * mass i k
private def rW (i k : ℕ) := limQ i k / spanQ i k
private def lW (i k : ℕ) := mass i k - rW i k
private def top (i : ℕ) : ℚ := if i = 2 then 0.1345 else 0.15175

private theorem data : ∀ i ∈ ({2,4} : Finset ℕ), ∀ k ∈ range (steps i),
    0.01 ≤ g i k ∧ g i k < g i (k+1) ∧ g i (k+1) ≤ top i ∧ top i ≤ 1 ∧
    0 ≤ lW i k ∧ 0 ≤ rW i k ∧ 0 ≤ mass i k + 2/10^12 ∧ mass i k + 2/10^12 ≤ 1 ∧
    Article169.BD11.poly (mass i k + 2/10^12) ≤ g i (k+1) / g i k := by
  decide +kernel

variable {k : ℕ}
private theorem endpoints (hi : i ∈ ({2,4} : Finset ℕ)) (hk : k < steps i) :
    0.01 ≤ node i k ∧ node i k < node i (k+1) ∧ node i (k+1) ≤ (top i:ℝ) ∧
      (top i:ℝ) ≤ 1 := by
  obtain ⟨ha,hb,hc,hd,_⟩ := data i hi k (mem_range.mpr hk)
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  push_cast at ha'
  exact ⟨ha',Rat.cast_lt.mpr hb,Rat.cast_le.mpr hc,by exact_mod_cast hd⟩

private def tile (N i k : ℕ) :=
  (primes (Cut.z N (node i (k+1))) \ primes (Cut.z N (node i k))).filter
    (fun p ↦ ¬ p ∣ N)

private theorem tile_lower (hn : threshold ≤ N) (hi : i ∈ ({2,4} : Finset ℕ))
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
private theorem moment (hn : threshold ≤ N) (hi : i ∈ ({2,4} : Finset ℕ))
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

private theorem partition (hn : threshold ≤ N) (hi : i ∈ ({2,4} : Finset ℕ))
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
    rcases hi with rfl | rfl <;> norm_num [node,g,mesh,steps,Range52.edge,Tables.edges,List.getD]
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

private theorem quad_mono (hi : i ∈ ({2,4} : Finset ℕ)) {f h : ℕ → ℝ}
    (hof : ∀ k, k ≤ steps i → f k ≤ h k) : quad i f ≤ quad i h := by
  refine sum_le_sum fun k hk ↦ ?_
  obtain ⟨_,_,_,_,hl,hr,_⟩ := data i hi k hk
  exact add_le_add (mul_le_mul_of_nonneg_left (hof k (mem_range.mp hk).le)
    (Rat.cast_nonneg.mpr hl)) (mul_le_mul_of_nonneg_left
    (hof (k+1) (mem_range.mp hk)) (Rat.cast_nonneg.mpr hr))

private theorem quadrature (hn : threshold ≤ N) (hi : i ∈ ({2,4} : Finset ℕ)) {x : ℝ}
    (hx : x + (top i:ℝ) ≤ 0.28625) :
    quad i (fun k ↦ F x (node i k)) ≤ axis N i (F x) := by
  rw [axis, partition hn hi]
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

/-- Lower samples in units of 10⁻¹⁴. Each diagonal has one argument. -/
private def diag (k : ℕ) : ℚ :=
  (([
      71548581405840, 71406987598953, 71264733892922, 71121816992676, 70978233583178,
      70833980329272, 70689053875538, 70543450846146, 70397167844703, 70250201454102,
      70102548236370, 69954204732516, 69805167462373, 69655432924441, 69504997595734,
      69353857931612, 69202010365631, 69049451309370, 68896177152277, 68742184261497,
      68587468981708, 68432027634954, 68275856520473, 68118951914531, 67961310070242,
      67802927217401, 67643799562303, 67483923287569, 67323294551969, 67161909490235,
      66999764212886, 66836854806041, 66673177331232, 66508727825224, 66343502299816,
      66177496741660, 66010707112065, 65843129346802, 65674759355911, 65505593023500,
      65335626207553, 65164854739720, 64993274425120, 64820881042136, 64647670342204,
      64473638049612, 64298779861283, 64123091446564, 63946568447016, 63769206476192,
      63591001119423, 63411947933595, 63232042446927, 63051280158750, 62869656539275,
      62687167029368, 62503807040320, 62319571953610, 62134457120675, 61948457862667,
      61761569470221, 61573787203205, 61385106290482, 61195521929660, 61005029286844,
      60813623496389, 60621299660640, 60428052849680, 60233878101071, 60038770419593,
      59842724776982, 59645736111663, 59447799328479, 59248909298427, 59049060858377,
      58848248810800, 58646467923490, 58443712929278, 58239978525753, 58035259374972,
      57829550103169, 57622845300466, 57415139520575, 57206427280499, 56996703060234,
      56785961302462, 56574196412244, 56361402756710, 56147574664746, 55932706426679,
      55716792293954, 55499826478814, 55281803153974, 55062716452291, 54842560466431,
      54621329248534, 54399016809877] : List ℕ).getD k 0 : ℚ) / 10^14
private def param (k : ℕ) : ℚ := (0.499899 - (0.26225 + k * mesh))*11.49
private def sample (i j : ℕ) := diag (i+j)
private def integralQ : ℚ := quadQ 2 fun i ↦ quadQ 4 (sample i)

private theorem vertices : ∀ k ∈ range 97,
    2 ≤ param k ∧ param k ≤ 4 ∧ diag k + 1/10^10 ≤
      3.562144747 * Article169.BQ11.poly (param k) / param k := by
  decide +kernel

set_option maxHeartbeats 54000000 in
private theorem numeric : 0.0596166679431 ≤ 12.9023389317 * integralQ := by
  decide +kernel

private theorem c_lower : 3.562144747 ≤ cBuchstab := by
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.57721564) 13).trans
    (exp_le_exp.mpr BD10.gamma_lower)
  unfold cBuchstab
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem sample_le (hi : i ≤ steps 2) (hj : j ≤ steps 4) :
    (sample i j:ℝ) ≤ F (node 2 i) (node 4 j) := by
  change i ≤ 60 at hi
  change j ≤ 36 at hj
  obtain ⟨hl,hu,h⟩ := vertices (i+j) (mem_range.mpr (by omega))
  have hl' : 2 ≤ (param (i+j):ℝ) := by exact_mod_cast hl
  have hu' : (param (i+j):ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  rw [sample,F, show arg (node 2 i) (node 4 j) = (param (i+j):ℝ) by
    norm_num [node,arg,param,g]
    ring, buchstabf_eq_on_2_4 _ hl' hu', le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl') (by norm_num :
    (0:ℝ) ≤ 3.562144747)).trans (mul_le_mul_of_nonneg_right c_lower
      (log_nonneg (by linarith only [hl'])))

private theorem integrated (hn : threshold ≤ N) :
    (integralQ:ℝ) ≤ axis N 4 (fun y ↦ axis N 2 (F y)) := by
  have h2 : 2 ∈ ({2,4} : Finset ℕ) := by decide
  have h4 : 4 ∈ ({2,4} : Finset ℕ) := by decide
  have eq : (integralQ:ℝ) =
      quad 2 (fun i ↦ quad 4 (fun j ↦ (sample i j:ℝ))) := by
    simp only [integralQ,quadQ,quad,Rat.cast_sum,Rat.cast_add,Rat.cast_mul]
  rw [eq]
  calc
    _ ≤ quad 2 (fun i ↦ quad 4 (fun j ↦ F (node 2 i) (node 4 j))) :=
      quad_mono h2 fun _ hi ↦ quad_mono h4 fun _ hj ↦ sample_le hi hj
    _ ≤ quad 2 (fun i ↦ axis N 4 (F (node 2 i))) := by
      refine quad_mono h2 fun i hi ↦ quadrature hn h4 ?_
      have cert : ∀ k ∈ range 61, g 2 k + top 4 ≤ 0.28625 := by decide +kernel
      change i ≤ 60 at hi
      have h := (Rat.cast_le (K := ℝ)).mpr (cert i (mem_range.mpr (by omega)))
      push_cast at h
      exact h
    _ = axis N 4 (fun y ↦ quad 2 (fun i ↦ F (node 2 i) y)) := by
      unfold axis quad
      simp only [sum_mul,add_mul,mul_sum,← sum_add_distrib,mul_assoc]
      rw [sum_comm]
    _ ≤ _ := by
      refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (rate hq)
      have h := quadrature hn h2 (x := V04.size N q) (by
        norm_num [top]
        linarith only [(Article169.R66A05.size4 hn hq).2])
      have symm (x y : ℝ) : F x y = F y x := by
        rw [F, F, arg, arg, add_comm x y]
      simpa only [symm (V04.size N q) (node 2 _)] using h

/-- Pointwise comparison at the true level N^0.499899/(pq). -/
private theorem parameter (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 2) (hq : q ∈ J12a.band N 4) :
    log (Kernel53.level N ordinary (BE07.radius N {p,q})) / log (Core53.z N ordinary) =
      arg (V04.size N q) (V04.size N p) := by
  have hne := Article169.R66A05.apart24 hp hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp' : (0:ℝ) < p := by exact_mod_cast (prime hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (prime hq).pos
  have hL := log_pos hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  let a := arg (V04.size N q) (V04.size N p)
  have h0 : 1 ≤ a := by
    unfold a arg
    linarith only [(Article169.R66A05.size2 hn hp).2, (Article169.R66A05.size4 hn hq).2]
  have hpos : 0 < BE07.radius N {p,q} := by
    rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
    positivity
  have h : log (BE07.radius N {p,q}) = a * log (Core53.z N ordinary) := by
    rw [Core53.z,BE07.radius,modulus,prod_pair hne,Nat.cast_mul,
      log_div (by positivity) (by positivity),log_mul hp'.ne' hq'.ne',
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    unfold a arg V04.size ordinary
    field_simp
    ring
  have hz' := log_pos hz
  have hd : Core53.z N ordinary ≤ BE07.radius N {p,q} := by
    rw [← log_le_log_iff (zero_lt_one.trans hz) hpos, h]
    exact le_mul_of_one_le_left hz'.le h0
  rw [Kernel53.level,max_eq_right hd,h,mul_div_cancel_right₀ _ hz'.ne']

private theorem factor (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 2) (hq : q ∈ J12a.band N 4) :
    F (V04.size N q) (V04.size N p) ≤
      Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
  simp only [Kernel53.factor, Bool.false_eq_true, ite_false, parameter hn hp hq]
  exact sub_le_sub le_rfl Article169.BP08.eps_le

private theorem weighted (hn : threshold ≤ N) :
    (integralQ:ℝ) ≤ ∑ t ∈ box N, Kernel53.factor false N ordinary (BE07.radius N t) *
      (1 / ((modulus t).totient:ℝ)) := by
  rw [R66A05.box,Article169.BQ16.keys,sum_image (Article169.BQ16.inject (by decide : 2 ≠ 4) N),
    sum_product,sum_comm]
  have hint := integrated hn
  unfold axis at hint
  refine hint.trans (sum_le_sum fun q hq ↦ ?_)
  rw [sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  have pr := (Prime55.facts hn (mem_filter.mp hp).1).1
  have qr := (Prime55.facts hn (mem_filter.mp hq).1).1
  have ha : Z13.a p * Z13.a q = 1 / ((modulus {p,q}).totient : ℝ) := by
    have hne := Article169.R66A05.apart24 hp hq
    rw [modulus,prod_pair hne,
      Nat.totient_mul ((Nat.coprime_primes pr qr).mpr hne),Nat.totient_prime pr,
      Nat.totient_prime qr,Nat.cast_mul,Nat.cast_sub pr.one_le,Nat.cast_sub qr.one_le,Nat.cast_one]
    rw [Z13.a,Z13.a,div_mul_div_comm,one_mul]
  rw [mul_assoc,ha]
  exact mul_le_mul_of_nonneg_right (factor hn hp hq) (by positivity)

/-- Lower bound on the complete ideal price before the discrepancy. -/
theorem main_lower (hn : threshold ≤ N) (he : Even N) :
    0.0596166679431 * (H N + 0.99999999999 * (H N / log N)) ≤ ∑ t ∈ box N,
      Ideal53.price false N (modulus t) ordinary (BE07.radius N t) (T09.X N) := by
  have hc := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at hc
  have hH := P13.hpos (above hn)
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hpos : 0 ≤ H N + 0.99999999999 * (H N / log N) := by positivity
  refine (mul_le_mul_of_nonneg_right hc hpos).trans ?_
  rw [mul_right_comm]
  have hx := mul_le_mul (R66A01.base_lower hn he) (weighted hn) (by linarith only [hc])
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  refine hx.trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun t _ ↦ by unfold Ideal53.price; ring

/-- Exact same local error charge as the former four-corner bound. -/
theorem local_lower (hn : threshold ≤ N) (he : Even N) :
    0.0596166679431 * (H N + 0.99999999999 * (H N / log N)) -
      (1 + 2/10^10000) * cost N ≤ obs N row := by
  have hmain := main_lower hn he
  refine le_trans (sub_le_sub hmain (R66A05.loss_bound hn he)) (le_trans ?_ (R66A05.box_le_obs hn))
  rw [← sum_sub_distrib]
  refine sum_le_sum fun t _ ↦ le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

/-- Global charge at the very same multiplicative loss as the local estimate. -/
theorem exact_error (hn : threshold ≤ N) (he : Even N) :
    0.0596166679431 * (H N + 0.99999999999 * (H N / log N)) -
      (1 + 2/10^10000) * totalErr N ≤ obs N row :=
  (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (R66A05.cost_le N)
    (by positivity : (0:ℝ) ≤ 1 + 2/10^10000))).trans (local_lower hn he)

/-- Global error form, retaining the positive next-order term. -/
theorem with_log (hn : threshold ≤ N) (he : Even N) :
    0.0596166679431 * (H N + 0.99999999999 * (H N / log N)) -
      1.000001 * totalErr N ≤ obs N row := by
  have hc : 0 ≤ cost N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₁ : (2:ℝ)/10^10000 ≤ 2/10^7 := div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide))
  exact (sub_le_sub le_rfl (mul_le_mul (by linarith only [h₁] :
    (1:ℝ) + 2/10^10000 ≤ 1.000001) (R66A05.cost_le N) hc (by norm_num))).trans
      (local_lower hn he)

/-- Direct replacement in a linear row ledger. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.0596166679431 * H N - 1.000001 * totalErr N ≤ obs N row := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  linarith only [with_log hn he, div_pos (P13.hpos (above hn)) hL]

/-! Consequences for the same row in the existing ledgers. -/

/-- The direct and regrouped occurrences of the row have total weight 7.0188679.
This is a separate accounting identity from the reserve estimate below. -/
theorem row_deficit (hn : threshold ≤ N) (he : Even N) (six : Bool) :
    Rows64.deficit N six ≤ R66A05.rest N six + 0.21193070431956 * H N +
      7.0188749188679 * totalErr N := by
  have ht : (R64A15.basic row : ℝ) * (H N / Budget.den) = 0.08981109635221 * H N := by
    norm_num [R64A15.basic,R66A05.row,Budget.den]
    ring
  rw [R66A05.accounting,R64A15.marginAt,ht]
  linarith only [explicit_lower hn he,P13.hpos (above hn)]

/-- Only the [2,4] term of the reserve changes. Keep the log correction
and use the sum of the three error coefficients before rounding. -/
theorem reserved (hn : threshold ≤ N) (he : Even N) :
    0.24113743543103 * H N + 0.07498951732482 * (H N / log N) -
      8.7673019201258 * totalErr N ≤ Tail66.reserve N := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hp := P13.hpos (above hn)
  unfold Tail66.reserve
  linarith only [R66A04.explicit_lower hn he,with_log hn he,
    R66A06.explicit_lower hn he,hp,div_pos hp hL]

open Base59 Finish67

theorem net (hn : threshold ≤ N) (he : Even N) :
    8.13461583341543 * H N + 0.07498951732482 * (H N / Real.log N) -
      11.1181745 * Base58.triples N - 299.8780718201258 * totalErr N ≤
      BP16.refund N - Base58.weighted N := by
  rw [R64A01.price hn]
  linarith only [Tail66.moments hn, reserved hn he, R66A08.anchor hn he,
    R66A08.pair01 hn he, R66A08.pair02 hn he,
    Rect64.pair11 hn he, Rect64.pair12 hn he, Rect64.pair22 hn he,
    R66A10.explicit_all hn he,
    BQ14.side_explicit hn he, Fine66.tri01 hn he, Fine66.tri10 hn he,
    Fine66.cube1 hn he, Fine66.tri12 hn he, Fine66.tri20 hn he,
    Fine66.tri21 hn he, P13.hpos (above hn)]

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    63.89133247382543 * H N + 232.26573920932482 * (H N / Real.log N) +
      5.3207547 * Third58.refund N - 398.3686379201258 * totalErr N -
      16.4389292 * Base58.triples N <
        sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← BP16.ledger hn]
  linarith only [R66A01.root_with_error hn he, R66A03.singles_upper_H hn he,
    net hn he, P13.hpos (above hn)]

/-- Combine the two lower estimates before applying either bound on triples. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.6 * (63.89133247382543 * H N + 232.26573920932482 * (H N / Real.log N) +
      5.3207547 * Third58.refund N) + 16.4389292 * (0.604024235911909 * H N - charge N) -
      3444.61237675207548 * totalErr N <
    0.6 * Budget64.S N + 16.4389292 * ((Band59.short N).card:ℝ) := by
  unfold Budget64.S
  linarith only [Coupled69.short_raw hn he,sieve hn he]

/-- The remaining Coupled69 cost is still present. The two positive
corrections reflect the log term and the unrounded reserve error charge. -/
theorem balance (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (48.26421745181925 * H N + 0.044993710394892 * (H N / Real.log N) +
        0.13961884792452 * totalErr N - Coupled69.cost N) / 27.2389292 <
      (D b170 N:ℝ) := by
  have h := Ledger65.balance hn false
  rw [Ledger65.invariant] at h
  have hl : ((Band59.short N).card:ℝ) ≤ (D b170 N:ℝ) :=
    Nat.cast_le.mpr (Band59.lower_count hn (by norm_num [Band59.index,b170]))
  unfold Coupled69.cost Peak66.pending
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by norm_num : (0:ℝ) < 27.2389292)]
  linarith only [h,hl,joint hn he,mul_lt_mul_of_pos_right margin.2 (P13.hpos (above hn)),
    P13.hpos (above hn)]

#print axioms main_lower
#print axioms local_lower
#print axioms exact_error
#print axioms with_log
#print axioms explicit_lower
#print axioms row_deficit
#print axioms reserved
#print axioms net
#print axioms sieve
#print axioms joint
#print axioms balance
end Article169.R70A06
