import Close85
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.A86N11
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (box d left right actual paid selected missed)
open private Article169.A81N07.facts Article169.A81N07.region Article169.A81N07.main
 Article169.A81N07.X Article169.A81N07.base_lower Article169.A81N07.rad
 Article169.A81N07.free_sub Article169.A81N07.moment from A81N07
open private Article169.A85N11.Shift.transfer Article169.A85N11.corrected_pairs from A85N11
open private Article169.Next75A19.strip from Next75A19
open private Article169.R66A01.constant_lower from R66A01
open private Article169.A77N01.log_down from A77N01
open private Article169.BQ16.side_eq Article169.BQ16.acts from Route60.Q16
open private Article169.BN05.tile Article169.BN05.tile_early Article169.BN05.edge from Route58.N05
open private Article169.A78N13.one Article169.A78N13.sieve Article169.A78N13.point
  Article169.A78N13.budget Article169.A78N13.twice Article169.A78N13.pair_debits
  Article169.A78N13.main_bounds Article169.A78N13.debit Article169.A78N13.same
  Article169.A78N13.mixed Article169.A78N13.nn from A78N13
variable {N p q : ℕ}
local notation "strip" => Article169.Next75A19.strip
attribute [local irreducible] Mertens52.eps
open private Article169.A78N13.joint from A78N13
open private Article169.Fine66.divisors from Fine66Bounds
local notation "X₀" => Article169.A81N07.X
local notation "M₀" => Article169.A81N07.main
local notation "rad₀" => Article169.A81N07.rad
local notation "facts" => Article169.A81N07.facts
local notation "tile" => Article169.BN05.tile
local notation "bd" => Article169.A78N13.budget

/-- A lower rational kernel valid on *both* sides of the sieve cutoff. -/
private theorem quadratic {v : ℝ} (hv : v ≤ 2.48) :
    7.12428 * (v-2) ≤ buchstabf cBuchstab v * v^2 := by
  by_cases h : 2 ≤ v
  · have hv0 : 0 < v := by linarith only [h]
    have ha : 0 ≤ (v-2)/v := div_nonneg (sub_nonneg.mpr h) hv0.le
    have hb : (v-2)/v < 1 := (div_lt_one hv0).mpr (by linarith)
    have hl := sum_range_le_log_div ha hb 1
    rw [show (1+(v-2)/v)/(1-(v-2)/v) = v-1 by
      rw [div_eq_iff (by linarith only [hb] : 1-(v-2)/v ≠ 0)]
      field_simp; ring] at hl
    norm_num [sum_range_succ] at hl
    have hx : 0 ≤ log (v-1) := log_nonneg (by linarith only [h])
    rw [buchstabf_eq_on_2_4 _ h (by linarith only [hv]),sq,← mul_assoc,
      div_mul_cancel₀ _ hv0.ne']
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower hx) hv0.le
    have hm : 2 * (v-2) ≤ log (v-1) * v :=
      (div_le_iff₀ hv0).mp (by rw [mul_div_assoc]; linarith only [hl])
    linarith only [h,hu,hm]
  rw [buchstabf_le_two _ (le_of_not_ge h),zero_mul]
  linarith only [le_of_not_ge h]

private def diff (k m v : ℝ) := 7.12428*(v-2) - (k-m*(0.499899-0.105*v)+0.000001)*v^2

private theorem secant {k m l r v : ℝ} (hl : 1.88 ≤ l) (hr : r ≤ 2.48)
    (hlt : l < r) (hv : l ≤ v) (hu : v ≤ r) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h1 : 0 ≤ diff k m l) (h2 : 0 ≤ diff k m r) :
    k - m * (0.499899-0.105*v) + 0.000001 ≤ buchstabf cBuchstab v := by
  have h : 0 ≤ (0.105*(l+r+v)-0.499899) := by linarith only [hl,hlt,hv]
  have hh : 0 ≤ diff k m v := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlt)
    have e : diff k m v * (r-l) =
        (r-v)*diff k m l + (v-l)*diff k m r +
        (r-l)*(v-l)*(r-v)*(k + 0.000001 + m*(0.105*(l+r+v)-0.499899)) := by
      unfold diff; ring
    rw [mul_comm,e]
    have := sub_nonneg.mpr hu
    have := sub_nonneg.mpr hv
    have := sub_pos.mpr hlt
    positivity
  unfold diff at hh
  apply le_of_mul_le_mul_right _ (pow_pos (by linarith only [hl,hv] : 0 < v) 2)
  linarith only [hh,quadratic (hu.trans hr)]

private def V (s : ℝ) := (0.499899-s)*(200/21)

private theorem row (hn : threshold ≤ N) (he : Even N) {x : ℕ × ℕ}
    (hx : x ∈ box N) {a b k m : ℝ} (ha : 0.2395 ≤ a) (hb : b ≤ 0.30125)
    (hab : a < b) (hs1 : a ≤ size N x.1 + size N x.2) (hs2 : size N x.1 + size N x.2 ≤ b)
    (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h1 : 0 ≤ diff k m (V b)) (h2 : 0 ≤ diff k m (V a)) :
    X₀ N * ((k-m*(size N x.1+size N x.2)) * (Z13.a x.1 * Z13.a x.2)) ≤ M₀ N x := by
  obtain ⟨_,_,_,hs,hl,hu⟩ := Article169.A81N07.region hn hx
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hv : log (Kernel53.level N 0.105 (Article169.A81N07.rad N (d x))) / log (Core53.z N 0.105) =
      (0.499899-size N (d x))/0.105 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899-size N (d x) by linarith only [hu])),
      log_rpow hp,log_rpow hp]
    field_simp [(log_pos hN).ne']
  have hf : k - m * (size N x.1 + size N x.2) ≤
      Kernel53.factor false N 0.105 (rad₀ N (d x)) := by
    simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hv,hs]
    have hc := secant (l:=V b) (r:=V a) (v:=V (size N x.1+size N x.2))
      (by unfold V; linarith only [hb]) (by unfold V; linarith only [ha])
      (by unfold V; linarith only [hab]) (by unfold V; linarith only [hs2])
      (by unfold V; linarith only [hs1]) hk hm h1 h2
    rw [show 0.499899-0.105*V (size N x.1+size N x.2) = size N x.1+size N x.2 by
      unfold V; ring] at hc
    unfold V at hc
    rw [show (0.499899-(size N x.1 + size N x.2))/0.105 = (0.499899-(size N x.1+size N x.2))*(200/21) by ring]
    linarith only [hc,Positive54.eps_small]
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  obtain ⟨pr,_,_,hr⟩ := facts hn h₁
  obtain ⟨pq,_,hq,_⟩ := facts hn h₂
  have hne : x.1 ≠ x.2 := fun h => by rw [h] at hr; exact hr.not_ge hq
  have ht : 1/((d x).totient:ℝ) = Z13.a x.1 * Z13.a x.2 := by
    rw [show d x = modulus {x.1,x.2} by rw [modulus,prod_pair hne]; rfl]
    have hh : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by simp [pr,pq]
    rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  rw [← ht]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity :
    (0:ℝ) ≤ 1/((d x).totient:ℝ))) hX).trans_eq ?_
  unfold Article169.A81N07.X Article169.A81N07.main Ideal53.price
  ring
open private Article169.BP11.cut_iff from Route59.P11
private theorem split_interval (hn : threshold ≤ N) {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) :
    strip N a c = strip N a b ∪ strip N b c ∧ Disjoint (strip N a b) (strip N b c) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) :=
    fun _ _ h => Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN h)
  have hpr : Monotone primes :=
    fun _ _ h _ hp => mem_filter.mpr ⟨mem_range.mpr
      ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  have eq : strip N a c = strip N a b ∪ strip N b c := by
    ext q
    have h1 : q ∈ primes (Cut.z N a) → q ∈ primes (Cut.z N b) := fun h => hpr (hz ha) h
    have h2 : q ∈ primes (Cut.z N b) → q ∈ primes (Cut.z N c) := fun h => hpr (hz hb) h
    simp only [Article169.Next75A19.strip,mem_filter,mem_union,mem_sdiff]
    constructor
    · rintro ⟨⟨h,h'⟩,hd⟩
      by_cases hb : q ∈ primes (Cut.z N b)
      · exact Or.inl ⟨⟨hb,h'⟩,hd⟩
      exact Or.inr ⟨⟨h,hb⟩,hd⟩
    rintro (⟨⟨h,h'⟩,hd⟩|⟨⟨h,h'⟩,hd⟩)
    · exact ⟨⟨h2 h,h'⟩,hd⟩
    exact ⟨⟨h,fun ha => h' (h1 ha)⟩,hd⟩
  refine ⟨eq,disjoint_left.mpr ?_⟩
  intro q h₁ h₂
  exact (mem_sdiff.mp (mem_filter.mp h₂).1).2 (mem_sdiff.mp (mem_filter.mp h₁).1).1

private theorem tile_cost :
    12.902339539813 * (bd 7 7 + bd 7 8 + bd 8 7 + bd 8 8) ≤ 2 * 0.0498 := by decide +kernel

private def mass (N : ℕ) (a b : ℝ) := ∑ p ∈ strip N a b, Z13.a p
private def first (N : ℕ) (a b : ℝ) := ∑ p ∈ strip N a b, size N p * Z13.a p
private def width (a b : ℝ) := b - a + 1/10^12

private structure Bounds (N : ℕ) (a b l : ℝ) : Prop where
  lower : l ≤ mass N a b
  avg : first N a b ≤ width a b
  nz : 0 ≤ l
  lt : a < b

private theorem bounds (hn : threshold ≤ N) {a b l : ℝ}
    (ha : 0.01 ≤ a) (hab : a < b) (hb : b ≤ 1) (hl : 0 ≤ l)
    (hx : l + 2/10^12 ≤ log (b/a)) : Bounds N a b l := by
  refine ⟨?_,?_,hl,hab⟩
  · exact le_trans (by linarith only [hx]) (BD11.interval_lower hn ha hab.le hb)
  simpa only [first,width,size,Z13.a,mul_one_div] using Article169.A81N07.moment hn ha hab.le

private theorem plane {a b c d k m l r : ℝ}
    (h1 : Bounds N a b l) (h2 : Bounds N c d r)
    (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hx : m * width c d ≤ k*r) (hy : m * width a b ≤ k*l) :
    k*(l*r) - m * (width a b * r + l * width c d) ≤
    k*(mass N a b * mass N c d) -
      m * (first N a b * mass N c d + mass N a b * first N c d) := by
  have hx0 := sub_nonneg.mpr h1.lower
  have hy0 := sub_nonneg.mpr h2.lower
  have hq := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right h1.avg (h2.nz.trans h2.lower))
    (mul_le_mul_of_nonneg_left h2.avg (h1.nz.trans h1.lower))) hm
  linarith only [hq,mul_nonneg (mul_nonneg hk hx0) hy0,
    mul_le_mul_of_nonneg_right hx hx0,mul_le_mul_of_nonneg_right hy hy0]

private def rect (N : ℕ) (a b c d : ℝ) :=
  ∑ p ∈ strip N a b, ∑ q ∈ strip N c d, M₀ N (p,q)

private theorem cell (hn : threshold ≤ N) (he : Even N) {a b c d l r k m z : ℝ}
    (h1 : Bounds N a b l) (h2 : Bounds N c d r)
    (ha : 0.105 ≤ a) (hb : b ≤ 0.1345) (hc : 0.1345 ≤ c) (hd : d ≤ 0.16675)
    (hk : 0 ≤ k) (hm : 0 ≤ m)
    (hx : m * width c d ≤ k*r) (hy : m * width a b ≤ k*l)
    (hl : 0 ≤ diff k m (V (b+d))) (hr : 0 ≤ diff k m (V (a+c)))
    (hz : z ≤ k*(l*r) - m * (width a b * r + l * width c d)) :
    X₀ N * z ≤ rect N a b c d := by
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  refine le_trans (mul_le_mul_of_nonneg_left (hz.trans (plane h1 h2 hk hm hx hy)) hX) ?_
  have sub {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d) (hbc : b < c) :
      strip N b c ⊆ strip N a d := by
    rw [(split_interval hn h (hbc.le.trans h')).1,(split_interval hn hbc.le h').1]
    exact (subset_union_left.trans subset_union_right)
  have sep (f g : ℕ → ℝ) :
      (∑ p ∈ strip N a b, f p) * (∑ q ∈ strip N c d, g q) =
        ∑ p ∈ strip N a b, ∑ q ∈ strip N c d, f p * g q := by simp only [← mul_sum,← sum_mul]
  simp only [mass,first,rect,sep]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
  have hb' : (p,q) ∈ box N := mem_product.mpr ⟨sub ha hb h1.lt hp,sub hc hd h2.lt hq⟩
  obtain ⟨_,_,hp1,hp2⟩ := facts hn hp
  obtain ⟨_,_,hq1,hq2⟩ := facts hn hq
  refine le_trans (le_of_eq ?_) (row hn he hb' (a:=a+c) (b:=b+d) (by linarith only [ha,hc])
    (by linarith only [hb,hd]) (add_lt_add h1.lt h2.lt) (add_le_add hp1 hq1)
    (add_le_add hp2.le hq2.le) hk hm hl hr)
  ring

private theorem splitL (hn : threshold ≤ N) {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) (x y : ℝ) :
    rect N a c x y = rect N a b x y + rect N b c x y := by
  unfold rect
  rw [(split_interval hn ha hb).1,sum_union (split_interval hn ha hb).2]

private theorem splitR (hn : threshold ≤ N) {x y z : ℝ} (ha : x ≤ y) (hb : y ≤ z) (a b : ℝ) :
    rect N a b x z = rect N a b x y + rect N a b y z := by
  unfold rect
  simp only [(split_interval hn ha hb).1,sum_union (split_interval hn ha hb).2,sum_add_distrib]
#print axioms cell

/- Integrate sixteen certified affine minorants. Each numerical check
uses rational arithmetic in Lean on both endpoints and on both moments. -/
private theorem x0 (hn : threshold ≤ N) : Bounds N 0.105 0.112375 0.0678811425 := by
  apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]

private theorem x1 (hn : threshold ≤ N) : Bounds N 0.112375 0.11975 0.0635647433 := by
  apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]

private theorem x2 (hn : threshold ≤ N) : Bounds N 0.11975 0.127125 0.0597646179 := by
  apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]

private theorem x3 (hn : threshold ≤ N) : Bounds N 0.127125 0.1345 0.0563933445 := by
  apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]

private theorem y0 (hn : threshold ≤ N) : Bounds N 0.1345 0.1425625 0.0582163009 := by
  apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]

private theorem y1 (hn : threshold ≤ N) : Bounds N 0.1425625 0.150625 0.0550128041 := by
  apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]

private theorem y2 (hn : threshold ≤ N) : Bounds N 0.150625 0.1586875 0.0521435551 := by
  apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]

private theorem y3 (hn : threshold ≤ N) : Bounds N 0.1586875 0.16675 0.0495588252 := by
  apply bounds hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]

private theorem c00 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00196224553 ≤ rect N 0.105 0.112375 0.1345 0.1425625 := by
  refine cell hn he (x0 hn) (y0 hn) (k:=2.42019352) (m:=7.78369975) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c01 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00160077985 ≤ rect N 0.105 0.112375 0.1425625 0.150625 := by
  refine cell hn he (x0 hn) (y1 hn) (k:=2.72378373) (m:=8.99331865) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c02 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00123946565 ≤ rect N 0.105 0.112375 0.150625 0.1586875 := by
  refine cell hn he (x0 hn) (y2 hn) (k:=3.0889434) (m:=10.40300801) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c03 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00087226938 ≤ rect N 0.105 0.112375 0.1586875 0.16675 := by
  refine cell hn he (x0 hn) (y3 hn) (k:=3.529535) (m:=12.05260464) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c10 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.001609123 ≤ rect N 0.112375 0.11975 0.1345 0.1425625 := by
  refine cell hn he (x1 hn) (y0 hn) (k:=2.69566811) (m:=8.88287192) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c11 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00124948466 ≤ rect N 0.112375 0.11975 0.1425625 0.150625 := by
  refine cell hn he (x1 hn) (y1 hn) (k:=3.05508116) (m:=10.27406561) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c12 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00088682074 ≤ rect N 0.112375 0.11975 0.150625 0.1586875 := by
  refine cell hn he (x1 hn) (y2 hn) (k:=3.48861686) (m:=11.90142943) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c13 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00051491464 ≤ rect N 0.112375 0.11975 0.1586875 0.16675 := by
  refine cell hn he (x1 hn) (y3 hn) (k:=4.0133896) (m:=13.81346206) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c20 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00126774924 ≤ rect N 0.11975 0.127125 0.1345 0.1425625 := by
  refine cell hn he (x2 hn) (y0 hn) (k:=3.02175579) (m:=10.14683487) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c21 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00090655883 ≤ rect N 0.11975 0.127125 0.1425625 0.150625 := by
  refine cell hn he (x2 hn) (y1 hn) (k:=3.4483594) (m:=11.75231692) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c22 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00053894522 ≤ rect N 0.11975 0.127125 0.150625 0.1586875 := by
  refine cell hn he (x2 hn) (y2 hn) (k:=3.9645793) (m:=13.63790522) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c23 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00015840303 ≤ rect N 0.11975 0.127125 0.1586875 0.16675 := by
  refine cell hn he (x2 hn) (y3 hn) (k:=4.59166655) (m:=15.86299958) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c30 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.0009317507 ≤ rect N 0.127125 0.1345 0.1345 0.1425625 := by
  refine cell hn he (x3 hn) (y0 hn) (k:=3.4087509) (m:=11.60523409) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c31 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00056560315 ≤ rect N 0.127125 0.1345 0.1425625 0.150625 := by
  refine cell hn he (x3 hn) (y1 hn) (k:=3.91657164) (m:=13.46480788) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c32 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.00018931905 ≤ rect N 0.127125 0.1345 0.150625 0.1586875 := by
  refine cell hn he (x3 hn) (y2 hn) (k:=4.53324143) (m:=15.65828282) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

private theorem c33 (hn : threshold ≤ N) (he : Even N) :
    X₀ N * (-0.00020401808) ≤ rect N 0.127125 0.1345 0.1586875 0.16675 := by
  refine cell hn he (x3 hn) (y3 hn) (k:=5.28531128) (m:=18.25887869) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [diff,V,width]

set_option maxHeartbeats 7000000 in
theorem main_lower (hn : threshold ≤ N) (he : Even N) :
    0.15281 * H N ≤ ∑ x ∈ box N, M₀ N x := by
  rw [A81N07.box,sum_product,A81N07.left,A81N07.right]
  change _ ≤ rect N 0.105 0.1345 0.1345 0.16675
  have hL0 := splitL hn (by norm_num : (0.105:ℝ) ≤ 0.112375) (by norm_num : (0.112375:ℝ) ≤ 0.1345)
  have hL1 := splitL hn (by norm_num : (0.112375:ℝ) ≤ 0.11975) (by norm_num : (0.11975:ℝ) ≤ 0.1345)
  have hL2 := splitL hn (by norm_num : (0.11975:ℝ) ≤ 0.127125) (by norm_num : (0.127125:ℝ) ≤ 0.1345)
  have hR0 := splitR hn (by norm_num : (0.1345:ℝ) ≤ 0.1425625) (by norm_num : (0.1425625:ℝ) ≤ 0.16675)
  have hR1 := splitR hn (by norm_num : (0.1425625:ℝ) ≤ 0.150625) (by norm_num : (0.150625:ℝ) ≤ 0.16675)
  have hR2 := splitR hn (by norm_num : (0.150625:ℝ) ≤ 0.1586875) (by norm_num : (0.1586875:ℝ) ≤ 0.16675)
  simp only [hL0, hL1, hL2, hR0, hR1, hR2]
  linarith only [Article169.A81N07.base_lower hn he,P13.hpos (above hn),
    c00 hn he,c01 hn he,c02 hn he,c03 hn he,
    c10 hn he,c11 hn he,c12 hn he,c13 hn he,
    c20 hn he,c21 hn he,c22 hn he,c23 hn he,
    c30 hn he,c31 hn he,c32 hn he,c33 hn he]
#print axioms main_lower

open A81N07 (u stage)
open A85N11 (live adjusted returned)
local notation "debit" => Article169.A78N13.debit
private theorem errors (hn : threshold ≤ N) (he : Even N) :
    debit N (duo N) ≤ 0.000187690000000002 * H N ∧
    0.152623892814 * H N ≤ actual N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hb := a.cost
  have hp := P13.hpos (above hn)
  rcases a.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    exact ⟨by linarith only [Article169.A78N13.joint hn he,
      Article169.A78N13.nn N ((early N).powersetCard 3),R70A12.marked_le N,ht,hp],
      by linarith only [main_lower hn he,A81N07.transfer hn he,
        A81N07.localErr_le N 0.1345 0.185,ht,hp]⟩
  exact ⟨by linarith only [Article169.A85N11.corrected_pairs hn he hm,hb,hp],
    by linarith only [main_lower hn he,Article169.A85N11.Shift.transfer hn he hm,hb]⟩

private theorem paid_lower (hn : threshold ≤ N) (he : Even N) :
    0.1526238928139 * H N ≤ paid N := by
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : actual N - paid N ≤ 121 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    rw [actual,paid,← sum_sdiff_eq_sub hs]
    refine (sum_le_sum_of_subset_of_nonneg hex (fun _ _ _ => by unfold A81N07.hits; positivity)).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have hs := (mem_sdiff.mp hp).1
    have h := Clip76.cap hs
    rw [A81N07.hits,Article169.BQ16.side_eq hs,u]
    exact_mod_cast (show (countAt N p 1 + countAt N p 2) *
      (countAt N p 3 + countAt N p 4 + countAt N p 5) ≤ 121 from
      Nat.mul_le_mul (show countAt N p 1 + countAt N p 2 ≤ 11 by omega)
        (show countAt N p 3 + countAt N p 4 + countAt N p 5 ≤ 11 by omega))
  linarith only [BN09.exceptional_card hn,hb,(errors hn he).2,P13.hpos (above hn)]

/-- Actual side by medium incidences, after removing both exceptional
rows and semiprime rows. The debit is independent of the Page alternative. -/
theorem incidence (hn : threshold ≤ N) (he : Even N) :
    0.152623892813 * H N ≤ ∑ p ∈ Unified77.free N, A81N07.hits N p := by
  let S := (missed N).filter fun p => 0 < A81N07.hits N p
  have hc : S.card ≤ (Icc 1 (Side75A09.cutoff N)).card := by
    have psmall (p : ℕ) (hp : p ∈ S) : 1 < N-p :=
      (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_sdiff.mp
        (mem_filter.mp hp).1).1).1).1).2.1
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      exact mem_Icc.mpr ⟨(psmall p hp).le,A85N11.tiny hn (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := psmall p hp
    have := psmall q hq
    dsimp only at eq
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : (S.card:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr hc).trans ((Nat.floor_le (show 0 ≤ Sector.tiny N by
      unfold Sector.tiny; positivity)).trans (Sector.tiny_bound hn))
  have hsum : (∑ p ∈ missed N, A81N07.hits N p) ≤ S.card := by
    rw [show (S.card:ℝ) = ∑ _p ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split
    · have h := (A81N07.two_only hp).2
      rw [A81N07.hits,← Nat.cast_mul]
      exact_mod_cast (show Base60.b N p * u N p ≤ 1 by
        have : Base60.b N p ≤ 2 := by omega
        interval_cases (Base60.b N p) <;> omega)
    linarith
  have h := paid_lower hn he
  rw [paid,← sum_sdiff (Article169.A81N07.free_sub hn)] at h
  unfold missed at hsum
  linarith only [h,hsum,ht,P13.hpos (above hn)]

theorem budget (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N + returned N ≤
      A85N11.rest N + 0.034418391458 * H N := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  have h := A85N11.account hn
  simp only [A85N11.pair,sum_add_distrib,← mul_sum] at h
  simp only [BQ16.diag,cross] at h1 h2 h3
  linarith only [h,h1,h2,h3,incidence hn he,P13.hpos (above hn),(errors hn he).1,
    Article169.A78N13.pair_debits N,Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N)]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    0.006643860851 * H N + 6.189014563191332844 * (H N / log N) <
      Close85.compact N + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := A85N12.rank_margin hn he
  unfold B81N14.remaining A79N08.higher at h
  unfold Close85.compact
  linarith only [h,budget hn he,P13.hpos (above hn)]

#print axioms incidence
#print axioms budget
#print axioms improved

/-- Unordered pair subfamilies are tested in the same ordinary
sieve, allowing both the regular and exceptional progression models. -/
private theorem twice (N : ℕ) (T : Finset ℕ) :
    (∑ q ∈ T, ∑ p ∈ T, Article169.A78N13.point N p q) =
      2 * ∑ t ∈ T.powersetCard 2, BG17.main N t := by
  let S := T ×ˢ T
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hm : ∀ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), g z ∈ (T).powersetCard 2 := by
    rintro ⟨p,q⟩ h
    obtain ⟨hz,hne⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    exact mem_powersetCard.mpr ⟨by
      intro b hb
      rcases mem_insert.mp hb with h | h
      · rw [h]; exact hp
      · rw [mem_singleton.mp h]; exact hq,card_eq_two.mpr ⟨p,q,hne,rfl⟩⟩
  have ho : (∑ q ∈ T, ∑ p ∈ T, Article169.A78N13.point N p q) =
      ∑ z ∈ S.filter (fun z ↦ z.1 ≠ z.2), BG17.main N (g z) := by
    rw [sum_comm,sum_filter,sum_product]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
    simp [Article169.A78N13.point,g,ite_not]
  rw [ho,← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_congr rfl ?_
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
  simp only [g,pair_comm q p]


def support (N : ℕ) : Finset ℕ :=
  (primes (Cut.z N 0.1345) \ primes (Cut.z N 0.1245)).filter fun q => ¬q ∣ N

def occupied (N p : ℕ) := ((support N).filter fun q => q ∣ N-p).card
def far (N : ℕ) := (live N).filter fun p => 2 ≤ occupied N p
def owing (N : ℕ) := (live N).filter fun p => occupied N p < 2
def farBill (N : ℕ) := ∑ p ∈ far N, adjusted N p
def balance (N : ℕ) := ∑ p ∈ owing N, adjusted N p

private theorem sub (hn : threshold ≤ N) :
    support N = tile N 7 ∪ tile N 8 ∧ Disjoint (tile N 7) (tile N 8) := by
  have h7 : tile N 7 = strip N 0.1245 0.1295 := by
    norm_num [Article169.BN05.tile,Article169.BN05.edge,List.getD,Article169.Next75A19.strip]
  have h8 : tile N 8 = strip N 0.1295 0.1345 := by
    norm_num [Article169.BN05.tile,Article169.BN05.edge,List.getD,Article169.Next75A19.strip]
  rw [h7,h8]
  exact split_interval hn (by norm_num) (by norm_num)

private theorem early_sub (hn : threshold ≤ N) : support N ⊆ early N := by
  rw [(sub hn).1]
  exact union_subset (Article169.BN05.tile_early hn (by decide : 7 < 9))
    (Article169.BN05.tile_early hn (by decide : 8 < 9))

open private Article169.A81N07.cnt Article169.A81N07.side_cnt from A81N07

theorem far_row (hn : threshold ≤ N) (hp : p ∈ far N) :
    Base60.b N p = 2 ∧ u N p = 0 ∧ adjusted N p ≤ 0.0221 ∧
      ((N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4) := by
  obtain ⟨hl,ho⟩ := mem_filter.mp hp
  obtain ⟨hf,ha⟩ := mem_filter.mp hl
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hb : 2 ≤ Base60.b N p := by
    rw [← Article169.A81N07.side_cnt hn hs]
    have hu : support N ⊆ strip N 0.105 0.1345 := by
      rw [(split_interval hn (by norm_num : (0.105:ℝ) ≤ 0.1245)
        (by norm_num : (0.1245:ℝ) ≤ 0.1345)).1]
      exact subset_union_right
    exact ho.trans (card_le_card (filter_subset_filter _ hu))
  rcases (A85N11.active hn hf ha).2 with h|h|⟨h₁,h₂,h₃⟩
  · omega
  · omega
  exact ⟨h₁,h₂,h₃,A85N11.ranks hn hl⟩

private theorem test_sum (hn : threshold ≤ N) :
    (∑ t ∈ (support N).powersetCard 2, Article169.BQ16.acts N t) =
      ∑ p ∈ V20.survivors N, ((occupied N p).choose 2 : ℝ) := by
  simp only [Article169.BQ16.acts,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole,Article169.Fine66.divisors (early_sub hn),card_powersetCard]
  rfl

private theorem pair_main (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (support N).powersetCard 2, BG17.main N t) ≤ 0.0498 * H N := by
  have h := twice N (support N)
  have h' := h
  rw [(sub hn).1,sum_union (sub hn).2] at h'
  simp only [sum_union (sub hn).2,sum_add_distrib] at h'
  have a := Article169.A78N13.one hn he (by decide : 7 < 9) (by decide : 7 < 9)
  have b := Article169.A78N13.one hn he (by decide : 7 < 9) (by decide : 8 < 9)
  have c := Article169.A78N13.one hn he (by decide : 8 < 9) (by decide : 7 < 9)
  have d := Article169.A78N13.one hn he (by decide : 8 < 9) (by decide : 8 < 9)
  have hn0 : 0 ≤ (bd 7 7 + bd 7 8 + bd 8 7 + bd 8 8 : ℚ) := by decide +kernel
  have e := mul_le_mul_of_nonneg_left (show BE11.base N ≤ 12.902339539813 * H N from R66A10.scale hn he) (Rat.cast_nonneg.mpr hn0)
  have f := mul_le_mul_of_nonneg_right (Rat.cast_le (K:=ℝ) |>.mpr tile_cost) (P13.hpos (above hn)).le
  push_cast at e f
  rw [← (sub hn).1] at h'
  linarith only [a,b,c,d,e,f,h']

theorem last_pairs (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, ((occupied N p).choose 2 : ℝ)) ≤ 0.049987690000000002 * H N := by
  rw [← test_sum hn]
  have hd : debit N ((support N).powersetCard 2) ≤ debit N (duo N) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans (early_sub hn),hc⟩
  linarith only [hd,(errors hn he).1,pair_main hn he,
    Article169.A78N13.sieve hn he ((support N).powersetCard 2)]

theorem far_bound (hn : threshold ≤ N) (he : Even N) :
    farBill N ≤ 0.001104727949000001 * H N := by
  have hs : far N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp hp).1).1)).1
  have hc : ((far N).card:ℝ) ≤ 0.049987690000000002 * H N := by
    refine le_trans ?_ (last_pairs hn he)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _))
    rw [show ((far N).card:ℝ) = ∑ _p ∈ far N, (1:ℝ) by simp]
    exact sum_le_sum fun _ hp => by
      exact_mod_cast Nat.choose_pos (mem_filter.mp hp).2
  have hr := sum_le_sum (s:=far N) fun _ hp => (far_row hn hp).2.2.1
  rw [sum_const,nsmul_eq_mul] at hr
  unfold farBill
  linarith only [hr,hc,P13.hpos (above hn)]

#print axioms last_pairs
#print axioms far_bound

theorem split (N : ℕ) : A85N11.rest N = balance N + farBill N := by
  rw [A85N11.rest,balance,farBill,owing,far,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases lt_or_ge (occupied N p) 2 with h|h
  · rw [ite_eq_left h,ite_eq_right h.not_ge,add_zero]
  rw [ite_eq_right h.not_gt,ite_eq_left h,zero_add]

/-- Plug a positive-row sum into the compact inequality, with all
previously earned returns left on their original side. -/
def bill (N : ℕ) (v : ℝ) :=
  A81N14.residual N + (500/89)*(v - returned N) - 2*A78N17.plus00 N -
    A80N19.offGain80 N - A85N12.saved N

theorem cleared (hn : threshold ≤ N) (he : Even N) :
    0.00043752405886 * H N + 6.189014563191332844 * (H N / log N) <
      bill N (balance N) + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := improved hn he
  rw [Close85.compact,split] at h
  unfold bill
  linarith only [h,far_bound hn he,P13.hpos (above hn)]

/-- The two alternatives below use the same budget. One removes a
whole two-prime interval. The other lowers every positive double. -/
def doubles (N : ℕ) := (live N).filter (fun p => Base60.b N p = 2)
def countPairs (N : ℕ) := BQ16.diag N 1 + BQ16.cross N 1 2 + BQ16.diag N 2

theorem pair_cap (hn : threshold ≤ N) (he : Even N) :
    countPairs N ≤ 0.470958233607585292 * H N := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  unfold countPairs
  linarith only [h1,h2,h3,Article169.A78N13.pair_debits N,(errors hn he).1]

open private Article169.A85N11.choose_table from A85N11
theorem pair_count (N : ℕ) : countPairs N =
    ∑ p ∈ V20.survivors N, ((Base60.b N p).choose 2:ℝ) := by
  simp only [countPairs,BQ16.diag,BQ16.cross,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := Clip76.cap hp
  rw [Article169.BQ16.side_eq hp,Article169.A85N11.choose_table _ (mem_range.mpr (by omega)) _
    (mem_range.mpr (by omega))]
  push_cast
  rfl

/-- The new deduction is capped by the actual positive weight on each
double. All unmatched pairs retain the additional rate as a refund. -/
def cut (N p : ℕ) (t : ℝ) : ℝ :=
  if Base60.b N p = 2 then max (adjusted N p - t) 0 else adjusted N p
def leftAt (N : ℕ) (t : ℝ) := (live N).filter fun p => 0 < cut N p t
def due (N : ℕ) (t : ℝ) := ∑ p ∈ leftAt N t, cut N p t
def unused (N : ℕ) (t : ℝ) :=
  t * (countPairs N - ((doubles N).card:ℝ)) +
  ∑ p ∈ doubles N, max (t - adjusted N p) 0

theorem unused_nn (hn : threshold ≤ N) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ unused N t := by
  have hs : doubles N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp hp).1).1)).1
  refine add_nonneg (mul_nonneg ht (sub_nonneg.mpr ?_))
    (sum_nonneg fun _ _ => le_max_right _ _)
  rw [pair_count]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _))
  rw [show ((doubles N).card:ℝ) = ∑ _p ∈ doubles N, (1:ℝ) by simp]
  exact sum_le_sum fun _ hp => by rw [(mem_filter.mp hp).2,Nat.choose_self,Nat.cast_one]

theorem account (N : ℕ) (t : ℝ) :
    A85N11.rest N + unused N t = due N t + t * countPairs N := by
  have h : A85N11.rest N + (∑ p ∈ doubles N, max (t - adjusted N p) 0) =
      due N t + t * ((doubles N).card:ℝ) := by
    rw [show t * ((doubles N).card:ℝ) = ∑ _p ∈ doubles N, t by
      rw [sum_const,nsmul_eq_mul,mul_comm]]
    rw [A85N11.rest,due,leftAt,doubles,sum_filter,sum_filter,sum_filter,← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    by_cases hb : Base60.b N p = 2
    · simp only [cut,hb,ite_true]
      rcases lt_or_ge t (adjusted N p) with h|h
      · rw [max_eq_left (sub_nonneg.mpr h.le),ite_eq_left (sub_pos.mpr h),
          max_eq_right (sub_nonpos.mpr h.le)]
        ring
      rw [max_eq_right (sub_nonpos.mpr h),ite_eq_right (lt_irrefl (0:ℝ)),
        max_eq_left (sub_nonneg.mpr h)]
      ring
    simp only [cut,ite_eq_right hb,ite_eq_left (mem_filter.mp hp).2]
  unfold unused
  linarith only [h]

theorem family (hn : threshold ≤ N) (he : Even N) {t : ℝ} (ht : 0 ≤ t) :
    (0.006643860851 - (500/89) * t * 0.470958233607585292) * H N +
      6.189014563191332844 * (H N / log N) <
      bill N (due N t - unused N t) + ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := improved hn he
  unfold Close85.compact at h
  unfold bill
  linarith only [h,account N t,mul_le_mul_of_nonneg_left (pair_cap hn he) ht]

theorem uniform (hn : threshold ≤ N) (he : Even N) :
    0.0016696952376 * H N + 6.189014563191332844 * (H N / log N) <
      bill N (due N 0.00188 - unused N 0.00188) +
        ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  linarith only [family hn he (by norm_num : (0:ℝ) ≤ 0.00188),P13.hpos (above hn)]

open private Article169.A79N07.off_pay from A79N07
open private Article169.BQ01.other_eq from Route60.Q01

private theorem off_sub (hn : threshold ≤ N) (hp : p ∈ live N) :
    Base60.off N p ⊆ (N-p).primeFactors := by
  have hv := (mem_inter.mp (Support77.clean hn (mem_filter.mp hp).1)).1
  intro r hr
  obtain ⟨h,hd⟩ := mem_filter.mp hr
  rw [Article169.BQ01.other_eq] at h
  have hh (i : ℕ) (hi : r ∈ J12a.band N i) : r ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(Prime55.facts hn (mem_filter.mp hi).1).1,hd,
      (zero_lt_one.trans (mem_filter.mp hv).2.1).ne'⟩
  exact (mem_union.mp h).elim (hh 1) (hh 2)

/-- Exact support shrinkage after the uniform deduction. -/
theorem narrowed (hn : threshold ≤ N) (hp : p ∈ leftAt N 0.00188)
    (hb : Base60.b N p = 2) :
    cut N p 0.00188 + (∑ q ∈ A79N07.others N p, pay N q) = 0.02022 ∧
      (∀ q ∈ A79N07.others N p, 0.27428 < size N q) ∧
      ((N-p).primeFactorsList.length = 3 ∨ (N-p).primeFactorsList.length = 4) := by
  obtain ⟨hl,ha⟩ := mem_filter.mp hp
  obtain ⟨hf,hw⟩ := mem_filter.mp hl
  have hu : u N p = 0 := by
    rcases (A85N11.active hn hf hw).2 with h|h|h <;> omega
  have hs := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  have hy : (countAt N p 2).choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hw' := A85N11.adjusted_eq hf hn
  have hRaw : Exact78.raw N p + (∑ q ∈ A79N07.others N p, pay N q) = 0.178 := by
    rw [Exact78.raw,score,cost,Article169.A79N07.off_pay,A79N07.others,
      sum_sdiff_eq_sub (off_sub hn hl)]
    ring
  simp only [A81N07.hits,hu,hb,hy,Nat.choose_self,Nat.cast_zero,Nat.cast_one] at hw'
  have hn' : cut N p 0.00188 = adjusted N p - 0.00188 := by
    rw [cut,ite_eq_left hb] at ha ⊢
    exact max_eq_left ((lt_of_not_ge fun h => by
      rw [max_eq_right h] at ha; exact (lt_irrefl _) ha).le)
  have e : cut N p 0.00188 + (∑ q ∈ A79N07.others N p, pay N q) = 0.02022 := by
    linarith only [hw',hRaw,hn']
  refine ⟨e,?_,A85N11.ranks hn hl⟩
  intro q hq
  have hq' := single_le_sum (f:=pay N) (fun _ _ => BG01.pay_nonneg _ _) hq
  have ht : 0.2945 - size N q ≤ pay N q := by unfold pay Base57.y; exact le_max_right _ _
  linarith only [ha,e,hq',ht]

#print axioms cleared
#print axioms uniform
#print axioms narrowed

theorem support_iff (hn : threshold ≤ N) :
    q ∈ support N ↔ q.Prime ∧ q.Coprime N ∧ 0.1245 ≤ size N q ∧ size N q < 0.1345 := by
  constructor
  · exact fun h => facts hn (show q ∈ strip N 0.1245 0.1345 from h)
  rintro ⟨hp,hc,hl,hu⟩
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Article169.BP11.cut_iff hn hp).mpr hu),hp⟩,?_⟩,
    hp.coprime_iff_not_dvd.mp hc⟩
  intro h
  exact hl.not_gt ((Article169.BP11.cut_iff hn hp).mp (mem_range.mp (mem_filter.mp h).1))

/-- Alternative sufficient tests in unscaled weight units. Neither
test removes the cost of the residual on one-anchor representations. -/
def signed (N : ℕ) (v : ℝ) := v - returned N - 0.356 * A78N17.plus00 N +
  0.178 * (A81N14.residual N - A80N19.offGain80 N - A85N12.saved N)

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : signed N (A85N11.rest N) ≤ 0.001182607231478 * H N + 1.101644592248057246 * (H N / log N) ∨
        signed N (balance N) ≤ 0.00007787928247708 * H N + 1.101644592248057246 * (H N / log N) ∨
        signed N (due N 0.00188 - unused N 0.00188) ≤
          0.0002972057522928 * H N + 1.101644592248057246 * (H N / log N)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  have hh := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  unfold signed at h
  rcases h with h|h|h
  · have ht := improved hn he
    unfold Close85.compact at ht
    linarith only [h,ht,hh]
  · have ht := cleared hn he
    unfold bill at ht
    linarith only [h,ht,hh]
  have ht := uniform hn he
  unfold bill at ht
  linarith only [h,ht,hh]

#print axioms support_iff
#print axioms sufficient
end Article169.A86N11
