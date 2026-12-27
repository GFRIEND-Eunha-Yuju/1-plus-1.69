import Close88
import A88N08
import A88N11
import A88N13

/-! Size constraints on the two mark counts. Charge a guaranteed part of the
medium-mark rebate jointly with cross incidence, and keep the exact balance
on rows with no side prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.B89N08
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (stage u left right)
open A85N11 (adjusted)
open A88N11 (fee cap keep signedSaving)
open C86N01 (blank)
open Cut87 (bill)
open private Article169.A88N11.cap_nn from A88N11
open private Article169.A81N07.free_sub Article169.A81N07.facts Article169.A81N07.mid_cnt
 Article169.A81N07.side_cnt Article169.A81N07.cnt from A81N07
open private Article169.BQ16.side_eq from Route60.Q16
variable {N p q : ℕ}

open private Article169.Next75A19.strip from Next75A19
local notation "strip" => Article169.Next75A19.strip
def lo (N : ℕ) := strip N 0.105 0.117
def hi (N : ℕ) := strip N 0.16675 0.17875
def cells (N : ℕ) := lo N ×ˢ hi N
def smallMarks (N p : ℕ) := (lo N).filter fun q => q ∣ N-p
def lateMarks (N p : ℕ) := (hi N).filter fun q => q ∣ N-p
def cross (N p : ℕ) := ((smallMarks N p).card : ℝ) * (lateMarks N p).card
def volume (N : ℕ) := ∑ p ∈ stage N, cross N p

theorem feasible (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    1050 * Base60.b N p + 1345 * u N p + 1667 * (lateMarks N p).card ≤ 10000 := by
  obtain ⟨ha,hc⟩ := mem_inter.mp (Article169.A81N07.free_sub hn hf)
  have hs := (mem_filter.mp ha).1
  let P := (left N).filter fun q => q ∣ N-p
  let Q := (right N).filter fun q => q ∣ N-p
  have hp : P.card = Base60.b N p := Article169.A81N07.side_cnt hn hs
  have hq : Q.card = u N p := Article169.A81N07.mid_cnt hn p
  have hd : Disjoint P Q := by
    refine disjoint_left.mpr fun q h k => ?_
    exact ((Article169.A81N07.facts hn (mem_filter.mp h).1).2.2.2).not_ge
      (Article169.A81N07.facts hn (mem_filter.mp k).1).2.2.1
  have hm := (mem_filter.mp hs).2.1
  have hl : Disjoint (P ∪ Q) (lateMarks N p) := by
    refine disjoint_left.mpr fun q h k => ?_
    have hq' := (Article169.A81N07.facts hn (mem_filter.mp k).1).2.2.1
    rcases mem_union.mp h with h|h <;>
      linarith only [hq',(Article169.A81N07.facts hn (mem_filter.mp h).1).2.2.2]
  have hsub : P ∪ Q ∪ lateMarks N p ⊆ (N-p).primeFactors := by
    intro q h
    simp only [mem_union] at h
    rcases h with (h|h)|h <;>
      exact Nat.mem_primeFactors.mpr ⟨(Article169.A81N07.facts hn (mem_filter.mp h).1).1,
        (mem_filter.mp h).2,(zero_lt_one.trans hm).ne'⟩
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h1 : size N (N-p) ≤ 1 := by
    rw [size,div_le_iff₀ (log_pos hN),one_mul]
    exact log_le_log (by exact_mod_cast zero_lt_one.trans hm) (by exact_mod_cast Nat.sub_le N p)
  have h2 : (∑ q ∈ P ∪ Q ∪ lateMarks N p, size N q) ≤ 1 := by
    rw [← (BG19.clean_sizes hc).2] at h1
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) h1
    exact fun q _ _ => div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg N)
  rw [sum_union hl,sum_union hd] at h2
  have h5 : (∑ _q ∈ lateMarks N p, (0.16675:ℝ)) ≤ ∑ q ∈ lateMarks N p, size N q :=
    sum_le_sum fun q h => (Article169.A81N07.facts hn (mem_filter.mp h).1).2.2.1
  rw [sum_const,nsmul_eq_mul] at h5
  have h3 : (∑ _q ∈ P, (0.105:ℝ)) ≤ ∑ q ∈ P, size N q :=
    sum_le_sum fun q h => (Article169.A81N07.facts hn (mem_filter.mp h).1).2.2.1
  have h4 : (∑ _q ∈ Q, (0.1345:ℝ)) ≤ ∑ q ∈ Q, size N q :=
    sum_le_sum fun q h => (Article169.A81N07.facts hn (mem_filter.mp h).1).2.2.1
  rw [sum_const,nsmul_eq_mul,hp] at h3
  rw [sum_const,nsmul_eq_mul,hq] at h4
  have hh : (1050:ℝ) * Base60.b N p + 1345 * u N p + 1667 * (lateMarks N p).card ≤ 10000 := by
    linarith only [h2,h3,h4,h5,Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card]
  exact_mod_cast hh

def zeroPart (N p : ℕ) : ℝ := if Base60.b N p = 0 then A88N13.rebate N p else 0
def zeroGain (N : ℕ) := ∑ p ∈ Unified77.free N, zeroPart N p

private theorem table : ∀ b ∈ range 10, ∀ t ∈ range 8, 1050*b+1345*t ≤ 10000 → 1 ≤ b →
    178000 + 54000*(b*t) + 8544*(t-1) + 178000*b.choose 2 ≤
    178000*b + 178000*b.choose 3 + 178000*t := by
  decide +kernel

private theorem rebate_eq (N p : ℕ) :
    A88N13.rebate N p = 0.178 * ((u N p - 1:ℕ):ℝ) := by
  unfold A88N13.rebate
  by_cases hu : u N p = 0
  · simp [hu]
  have ht : 1 ≤ u N p := by omega
  rw [Nat.cast_sub ht,Nat.cast_one,max_eq_left (sub_nonneg.mpr (by exact_mod_cast ht))]

theorem signed_row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    C86N02.row N p + A88N11.fee N p + keep N p + 0.054 * A81N07.hits N p +
      0.048 * A88N13.rebate N p + 0.952 * zeroPart N p ≤
      (if p ∈ blank N then adjusted N p else 0) + cap N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hv := Article169.BQ16.side_eq hs
  have hb : Base60.b N p + u N p ≤ 11 := by
    unfold u
    have := Clip76.cap hs
    omega
  have hblank : p ∈ blank N ↔ 0 < adjusted N p ∧ Base60.b N p = 0 ∧ u N p = 0 := by
    simp only [blank,B86N11.thin,A85N11.live,mem_filter,hf,true_and]
    constructor
    · rintro ⟨⟨h,_⟩,h'⟩
      exact ⟨h,h'⟩
    rintro ⟨h,h'⟩
    exact ⟨⟨h,by omega⟩,h'⟩
  simp only [hblank]
  by_cases hz : Base60.b N p = 0
  · by_cases hu : u N p = 0
    · have hm : (C86N02.marks N p).card = 0 := (Article169.A81N07.mid_cnt hn p).trans hu
      have hd : C86N02.debit N p = 0 := by
        rw [C86N02.debit,card_eq_zero.mp hm,sum_empty]
      have hy : countAt N p 2 = 0 := by omega
      have hx := A85N11.adjusted_eq hf hn
      rw [C86N02.raw_split hn hf] at hx
      simp [hd,A81N07.hits,hz,hu,hy] at hx
      simp [C86N02.row,A88N11.fee,keep,cap,A81N07.hits,hz,hu,hy,zeroPart,A88N13.rebate]
      split
      · rename_i h
        rw [max_eq_right (by linarith only [h])]
        linarith only [hx]
      · rename_i h
        rw [max_eq_left (by linarith only [h])]
        linarith only [hx]
    have ht : (1:ℝ) ≤ u N p := by exact_mod_cast (show 1 ≤ u N p by omega)
    simp [C86N02.row,A88N11.fee,keep,cap,A81N07.hits,hz,hu,zeroPart,A88N13.rebate,max_eq_left (sub_nonneg.mpr ht)]
    linarith only [ht]
  have hfz := feasible hn hf
  have ht := Nat.cast_le (α:=ℝ) |>.mpr
    (table (Base60.b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
      (by omega) (by omega))
  push_cast at ht
  simp [C86N02.row,A88N11.fee,keep,cap,A81N07.hits,hz,zeroPart,rebate_eq]
  linarith only [ht]

private theorem paid (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + 0.178 * A86N11.countPairs N +
      0.054 * (∑ p ∈ Unified77.free N, A81N07.hits N p) +
      0.048 * A88N13.earned N + 0.952 * zeroGain N ≤
      Cut87.bill N (blank N) + ∑ p ∈ stage N, cap N p := by
  have hs : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have ht : Unified77.free N ⊆ V20.survivors N :=
    fun _ hf => (mem_inter.mp (Support77.clean hn hf)).1
  have hc := sum_le_sum_of_subset_of_nonneg hs (f:=cap N)
    (fun p hp _ => Article169.A88N11.cap_nn (mem_filter.mp hp).1)
  have hb : (Unified77.free N).filter (fun p => p ∈ blank N) = blank N := by
    ext p
    rw [mem_filter,and_iff_right_of_imp]
    intro h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have h := sum_le_sum fun p (hp : p ∈ Unified77.free N) => signed_row hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hb] at h
  have hp : (∑ p ∈ V20.survivors N \ Unified77.free N, (Balance78.fee N p + A85N11.pair N p +
      0.0221 * (Base60.b N p).choose 2)) =
        ∑ p ∈ V20.survivors N \ Unified77.free N, A88N11.fee N p := by
    refine sum_congr rfl fun p h => ?_
    unfold A88N11.fee
    linarith only [A85N11.paid_pair (mem_sdiff.mp h).1]
  have hx := C86N02.net_identity hn
  rw [C86N02.outside,hp,sum_sdiff_eq_sub ht] at hx
  have heq : (∑ p ∈ V20.survivors N, A88N11.fee N p) =
      0.178 * A86N11.countPairs N + 0.0115 * Fine66.cube N 2 := by
    rw [A86N11.pair_count,Fine66.cube]
    simp only [A88N11.fee,sum_add_distrib,← mul_sum]
  unfold Close87.left Panel87.credit signedSaving Cut87.bill A88N13.earned zeroGain
  linarith only [h,hc,hx,heq]

theorem side (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + signedSaving N + 0.952 * zeroGain N ≤ Cut87.bill N (blank N) + 0.409384893251 * H N := by
  have h3 := (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
    (f:=fun p => ((Base60.b N p).choose 3:ℝ)) (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (C86N03.cube_upper hn he)
  have h := paid hn
  simp only [cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  have hu := C86N08.singles_upper hn he
  have hl := C86N08.stage_lower hn he
  unfold C86N08.singles at hu
  unfold C86N08.stagePairs at hl
  linarith only [h,hu,hl,h3,A88N13.earned_lower hn he,C86N08.pairs_lower hn he,A86N11.incidence hn he,P13.hpos (above hn)]

theorem marked (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (Cut87.plain N \ blank N) - Panel87.credit N + signedSaving N + 0.952 * zeroGain N ≤
      0.409384893251 * H N := by
  have hs : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    have := (mem_filter.mp h).2.2
    omega
  unfold Cut87.bill
  rw [sum_sdiff_eq_sub hs]
  have h := side hn he
  change Cut87.bill N (Cut87.plain N) - Panel87.credit N + signedSaving N + 0.952 * zeroGain N ≤
    Cut87.bill N (blank N) + 0.409384893251 * H N at h
  unfold Cut87.bill at h
  linarith only [h]

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N + 0.952 * zeroGain N ≤ 0.806886093251 * H N := by
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold Bill88.saved
  linarith only [A88N10.zero_bill hn he,marked hn he,A88N11.panel_split N,ht]


#print axioms absolute

theorem zero_eq (N : ℕ) : zeroGain N = 0.178 * A88N08.excess N := by
  simp only [zeroGain,zeroPart,← sum_filter,rebate_eq,A88N08.excess,A88N08.zeros,mul_sum]

theorem reserve_eq (N : ℕ) : A88N08.reserve N =
    zeroGain N + ∑ p ∈ A88N08.zeros N, keep N p := by
  simp only [zeroGain,zeroPart,← sum_filter,A88N08.reserve,A88N08.zeros,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hz := (mem_filter.mp hp).2
  by_cases hu : u N p = 0
  · simp [A88N08.reserveAt,keep,hz,hu,A88N13.rebate]
  have ht : (1:ℝ) ≤ u N p := by exact_mod_cast (show 1 ≤ u N p by omega)
  simp [A88N08.reserveAt,keep,hu,A88N13.rebate,max_eq_left (sub_nonneg.mpr ht)]

#print axioms reserve_eq

/- A second, disjoint set of moduli. The late prime is strictly above
the medium band, and its partner certifies a nonblank row. -/
open A81N07 (selected missed d)
open private Article169.A81N07.moment Article169.A81N07.X Article169.A81N07.rad
  Article169.A81N07.stage_eq Article169.A81N07.base_lower Article169.A81N07.bin from A81N07
open private Article169.A88N13.main Article169.A88N13.obs Article169.A88N13.err
  Article169.A88N13.log_level Article169.A88N13.discrepancy from A88N13
open private Article169.A86N11.mass Article169.A86N11.first Article169.A86N11.width
  Article169.A86N11.bounds Article169.A86N11.plane Article169.A86N11.split_interval from A86N11
open private Article169.A77N01.log_down from A77N01
open private Article169.C86N03.secant Article169.C86N03.V Article169.C86N03.diff from C86N03
local notation "V₀" => Article169.C86N03.V
local notation "facts" => Article169.A81N07.facts
local notation "rad" => Article169.A81N07.rad
local notation "X₀" => Article169.A81N07.X
local notation "main₀" => Article169.A88N13.main
local notation "err₀" => Article169.A88N13.err
attribute [local irreducible] Mertens52.eps
variable {x : ℕ × ℕ}
private theorem inj (hn : threshold ≤ N) : Set.InjOn d ↑(cells N) := by
  intro x hx y hy eq
  obtain ⟨hr,hs⟩ := mem_product.mp (show x ∈ cells N from hx)
  obtain ⟨hr',hs'⟩ := mem_product.mp (show y ∈ cells N from hy)
  obtain ⟨pr,_,_,ur⟩ := facts hn hr
  obtain ⟨pr',_,_,_⟩ := facts hn hr'
  obtain ⟨ps',_,ls',_⟩ := facts hn hs'
  change x.1*x.2 = y.1*y.2 at eq
  have hne : x.1 ≠ y.2 := fun h => by rw [h] at ur; linarith only [ur,ls']
  have hd : x.1 ∣ y.1 := ((Nat.coprime_primes pr ps').mpr hne).dvd_of_dvd_mul_right
    (show x.1 ∣ y.1*y.2 by rw [← eq]; exact dvd_mul_right _ _)
  have he := ((Nat.dvd_prime pr').mp hd).resolve_left pr.ne_one
  rw [← he] at eq
  exact Prod.ext he (Nat.mul_left_cancel pr.pos eq)

private theorem region (hn : threshold ≤ N) (hx : x ∈ cells N) :
    0 < d x ∧ (d x).Coprime N ∧ Ideal53.separated N (d x) 0.105 ∧
    size N (d x) = size N x.1 + size N x.2 ∧
    0.269 ≤ size N (d x) ∧ size N (d x) ≤ 0.297 := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨pr,cr,lr,ur⟩ := facts hn hr
  obtain ⟨ps,cs,ls,us⟩ := facts hn hs
  have he : size N (d x) = size N x.1 + size N x.2 := by
    rw [size,d,Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast ps.ne_zero),add_div]
    rfl
  exact ⟨Nat.mul_pos pr.pos ps.pos,cr.mul_left cs,fun t ht =>
    (V04.coprime_small pr lr t ht).mul_left
      (V04.coprime_small ps (show 0.105 ≤ size N x.2 by linarith only [ls]) t ht),
    he,by linarith only [he,lr,ls],by linarith only [he,ur,us]⟩

private theorem one_strip (hn : threshold ≤ N) {a b : ℝ} (ha : 0.105 ≤ a) (hb : b ≤ 0.17875)
    (hab : a ≤ b) : (∑ q ∈ strip N a b, Z13.a q) ≤ 1 := by
  have hl := Article169.A81N07.moment hn (by linarith : 0.01 ≤ a) hab
  have h : 0.105 * (∑ q ∈ strip N a b, Z13.a q) ≤ b-a + 1/10^12 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum fun q hq => ?_) hl
    obtain ⟨pr,_,hr,_⟩ := facts hn hq
    rw [Z13.a,mul_one_div]
    exact div_le_div_of_nonneg_right (ha.trans hr) (sub_nonneg.mpr
      (by exact_mod_cast pr.one_lt.le))
  linarith only [ha,hb,h]

private theorem rectangle_cost (hn : threshold ≤ N) :
    (∑ m ∈ (cells N).image d, (1:ℝ)/m.totient) ≤ 1 := by
  rw [sum_image (inj hn)]
  have h : (∑ x ∈ cells N, (1:ℝ)/(d x).totient) =
      (∑ r ∈ lo N, Z13.a r) * (∑ q ∈ hi N, Z13.a q) := by
    rw [show (∑ r ∈ lo N, Z13.a r) * (∑ q ∈ hi N, Z13.a q) =
         ∑ x ∈ cells N, Z13.a x.1 * Z13.a x.2 by simp only [cells,sum_product,← mul_sum,← sum_mul]]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    obtain ⟨pr,_,_,hr⟩ := facts hn h₁
    obtain ⟨pq,_,hq,_⟩ := facts hn h₂
    have hne : x.1 ≠ x.2 := fun h => by rw [h] at hr; linarith only [hr,hq]
    have ht : 1/((d x).totient:ℝ) = Z13.a x.1 * Z13.a x.2 := by
      rw [show d x = modulus {x.1,x.2} by rw [modulus,prod_pair hne]; rfl]
      have hh : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by simp [pr,pq]
      rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]
    exact ht
  rw [h]
  have hn0 : 0 ≤ ∑ q ∈ hi N, Z13.a q := by
    refine sum_nonneg fun q hq => ?_
    have hp := (facts hn hq).1
    exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le))
  exact (mul_le_of_le_one_left hn0
    (one_strip hn (le_refl (0.105:ℝ)) (by norm_num : (0.117:ℝ) ≤ 0.17875) (by norm_num))).trans
    (one_strip hn (by norm_num : (0.105:ℝ) ≤ 0.16675) (le_refl (0.17875:ℝ)) (by norm_num))

private theorem pair_kernel (hn : threshold ≤ N) {m : ℕ} (hl : 0.269 ≤ size N m) (hu : size N m ≤ 0.297) :
    4.064382 - 14.02 * size N m ≤ Kernel53.factor false N 0.105 (rad N m) := by
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,Article169.A88N13.log_level hn hu]
  by_cases h : size N m ≤ 0.289899
  · have hc := Article169.C86N03.secant (l:=2) (r:=V₀ 0.269) (v:=V₀ (size N m))
      (k:=4.064382) (m:=14.02) (by norm_num) (by norm_num [Article169.C86N03.V])
      (by norm_num [Article169.C86N03.V])
      (by unfold Article169.C86N03.V; linarith only [h])
      (by unfold Article169.C86N03.V; linarith only [hl])
      (by norm_num) (by norm_num) (by norm_num [Article169.C86N03.diff])
      (by norm_num [Article169.C86N03.V,Article169.C86N03.diff])
    rw [show 0.499899-0.105*V₀ (size N m) = size N m by unfold Article169.C86N03.V; ring] at hc
    rw [show (0.499899-size N m)/0.105 = V₀ (size N m) by unfold Article169.C86N03.V; ring]
    linarith only [hc,Positive54.eps_small]
  rw [buchstabf_le_two _ (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.105)]; linarith only [h] : (0.499899-size N m)/0.105 ≤ 2)]
  linarith only [h,Positive54.eps_small]

theorem transpose (hn : threshold ≤ N) :
    volume N = ∑ x ∈ cells N, V04.restricted N 0.105 (fun _ => 1) (d x) := by
  have h (m : ℕ) : V04.restricted N 0.105 (fun _ => 1) m =
      ∑ p ∈ stage N, if m ∣ N-p then (1:ℝ) else 0 := by
    rw [← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  simp only [h]
  rw [sum_comm,volume]
  refine sum_congr rfl fun p hp => ?_
  have eq : ((cells N).filter fun x => d x ∣ N-p) =
      ((lo N).filter fun q => q ∣ N-p) ×ˢ ((hi N).filter fun q => q ∣ N-p) := by
    refine Finset.ext fun x => ?_
    constructor
    · intro hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      obtain ⟨hr,hq⟩ := mem_product.mp hx
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hr,dvd_trans (dvd_mul_right _ _) hm⟩,
        mem_filter.mpr ⟨hq,dvd_trans (dvd_mul_left _ _) hm⟩⟩
    intro hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    obtain ⟨hr,hd⟩ := mem_filter.mp ha
    obtain ⟨hq,he⟩ := mem_filter.mp hb
    have hne : x.1 ≠ x.2 := by
      intro h
      have hr' := (facts hn hr).2.2.2
      rw [h] at hr'
      linarith only [hr',(facts hn hq).2.2.1]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,
      ((Nat.coprime_primes (facts hn hr).1 (facts hn hq).1).mpr hne).mul_dvd_of_dvd_of_dvd hd he⟩
  rw [sum_boole,eq,card_product,Nat.cast_mul]
  rfl

private theorem integral (hn : threshold ≤ N) (he : Even N) :
    X₀ N * 0.000667 ≤ ∑ x ∈ cells N, main₀ false N (d x) := by
  have h1 := Article169.A86N11.bounds hn (a:=0.105) (b:=0.117) (l:=0.10821358)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have h2 := Article169.A86N11.bounds hn (a:=0.16675) (b:=0.17875) (l:=0.06949249)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have hc := Article169.A86N11.plane (k:=4.064382) (m:=14.02) h1 h2
    (by norm_num) (by norm_num) (by norm_num [Article169.A86N11.width])
    (by norm_num [Article169.A86N11.width])
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hc) hX) ?_
  · norm_num [Article169.A86N11.width]
  have sep (f g : ℕ → ℝ) :
      (∑ p ∈ lo N, f p) * (∑ q ∈ hi N, g q) =
        ∑ p ∈ lo N, ∑ q ∈ hi N, f p * g q := by simp only [← mul_sum,← sum_mul]
  unfold lo hi at sep
  simp only [Article169.A86N11.mass,Article169.A86N11.first,cells,lo,hi,sum_product,sep]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
  have hx : (p,q) ∈ cells N := mem_product.mpr ⟨hp,hq⟩
  obtain ⟨_,_,_,hsize,hl,hu⟩ := region hn hx
  have hf := pair_kernel hn hl hu
  rw [hsize] at hf
  obtain ⟨pr,_,_,hr⟩ := facts hn hp
  obtain ⟨pq,_,hr',_⟩ := facts hn hq
  have hne : p ≠ q := fun h => by rw [h] at hr; linarith only [hr,hr']
  have ht : 1/((d (p,q)).totient:ℝ) = Z13.a p * Z13.a q := by
    rw [show d (p,q) = modulus {p,q} by rw [modulus,prod_pair hne]; rfl]
    have hh : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by simp [pr,pq]
    rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity :
    (0:ℝ) ≤ 1/((d (p,q)).totient:ℝ))) hX
  rw [ht] at h
  rw [Article169.A88N13.main,Ideal53.price,div_eq_mul_one_div (T09.X N),ht]
  unfold Article169.A81N07.X at *
  dsimp only at h
  linarith only [h]

theorem volume_lower (hn : threshold ≤ N) (he : Even N) : 0.006946 * H N ≤ volume N := by
  have herr : (∑ x ∈ cells N, err₀ false N (d x)) ≤ 0.000187 * H N := by
    rw [← sum_image (inj hn)]
    refine Article169.A88N13.discrepancy hn he false _ ?_ ?_ (rectangle_cost hn)
    · intro m hm
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      obtain ⟨h1,h2,h3,_⟩ := region hn hx
      exact ⟨h1,h2,h3⟩
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact (region hn hx).2.2.2.2.2
  have h : (∑ x ∈ cells N, main₀ false N (d x)) ≤ volume N + ∑ x ∈ cells N, err₀ false N (d x) := by
    rw [transpose hn,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hh := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (d x) (rad N (d x))).1
    rw [Article169.A88N13.err,abs_sub_comm]
    exact (sub_le_iff_le_add'.mp (le_abs_self _)).trans (add_le_add hh le_rfl)
  linarith only [h,integral hn he,herr,P13.hpos (above hn),Article169.A81N07.base_lower hn he]

#print axioms volume_lower

private theorem first_le (hn : threshold ≤ N) (hs : p ∈ V20.survivors N) :
    (smallMarks N p).card ≤ Base60.b N p := by
  rw [← Article169.A81N07.side_cnt hn hs]
  have hs' : lo N ⊆ left N := by
    unfold A81N07.left
    rw [(Article169.A86N11.split_interval hn (by norm_num : (0.105:ℝ) ≤ 0.117)
      (by norm_num : (0.117:ℝ) ≤ 0.1345)).1]
    exact subset_union_left
  exact card_le_card (filter_subset_filter _ hs')

private theorem last_le (hn : threshold ≤ N) (p : ℕ) :
    (lateMarks N p).card ≤ countAt N p 6 := by
  rw [← Article169.A81N07.bin hn p (a:=0.16675) (b:=0.18375)
    (by decide : 6 < 16) (by norm_num [Range52.edge,Tables.edges,List.getD])
    (by norm_num [Range52.edge,Tables.edges,List.getD])]
  have hs' : hi N ⊆ strip N 0.16675 0.18375 := by
    rw [(Article169.A86N11.split_interval hn (by norm_num : (0.16675:ℝ) ≤ 0.17875)
      (by norm_num : (0.17875:ℝ) ≤ 0.18375)).1]
    exact subset_union_left
  exact card_le_card (filter_subset_filter _ hs')

private theorem cross_bound (hn : threshold ≤ N) (hs : p ∈ V20.survivors N) :
    cross N p ≤ 121 := by
  have := Clip76.cap hs
  have h := Article169.BQ16.side_eq hs
  have h1 := first_le hn hs
  have h2 := last_le hn p
  have h3 := Nat.mul_le_mul (show (smallMarks N p).card ≤ 11 by omega)
    (show (lateMarks N p).card ≤ 11 by omega)
  unfold cross
  exact_mod_cast h3

private theorem tiny (hn : threshold ≤ N) (hp : p ∈ missed N) (hh : 0 < cross N p) :
    N-p ≤ Side75A09.cutoff N := by
  obtain ⟨ha,hc⟩ := mem_inter.mp (mem_sdiff.mp hp).1
  have hv := (mem_filter.mp ha).1
  have hm := (mem_filter.mp hv).2.1
  have hm0 := zero_lt_one.trans hm
  unfold cross smallMarks lateMarks at hh
  rw [← Nat.cast_mul,Nat.cast_pos] at hh
  have both {a b : ℕ} (h : 0 < a*b) : 0 < a ∧ 0 < b := by
    constructor <;> by_contra! hz <;> rw [Nat.eq_zero_of_le_zero hz] at h <;> simp at h
  obtain ⟨hr,hs⟩ := both hh
  obtain ⟨r,hr⟩ := card_pos.mp hr
  obtain ⟨s,hs⟩ := card_pos.mp hs
  obtain ⟨hr,dr⟩ := mem_filter.mp hr
  obtain ⟨hs,ds⟩ := mem_filter.mp hs
  obtain ⟨pr,_,_,ur⟩ := Article169.A81N07.facts hn hr
  obtain ⟨ps,_,ls,us⟩ := Article169.A81N07.facts hn hs
  have hnq : r ≠ s := by rintro rfl; linarith only [ur,ls]
  have hsub : ({r,s} : Finset ℕ) ⊆ (N-p).primeFactors := by
    exact insert_subset (Nat.mem_primeFactors.mpr ⟨pr,dr,hm0.ne'⟩)
      (singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨ps,ds,hm0.ne'⟩))
  obtain ⟨hk,hsize⟩ := BG19.clean_sizes hc
  have hlen : (N-p).primeFactorsList.length ≤ 2 := by
    rcases (A81N07.two_only hp).1 with h|⟨a,b,pa,pb,_,e⟩
    · simp [Nat.primeFactorsList_prime h]
    rw [e,(Nat.perm_primeFactorsList_mul pa.ne_zero pb.ne_zero).length_eq]
    simp [Nat.primeFactorsList_prime pa,Nat.primeFactorsList_prime pb]
  have eq := eq_of_subset_of_card_le hsub (by rw [hk,card_pair hnq]; exact hlen)
  rw [← eq,sum_pair hnq] at hsize
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hu : log (N-p : ℕ) < 0.30125 * log N :=
    (div_lt_iff₀ hL).mp (show V04.size N (N-p) < 0.30125 by linarith only [ur,us,hsize])
  by_contra! hn'
  have h := log_le_log (by positivity : (0:ℝ) < Side75A09.cutoff N + 1)
    (show (Side75A09.cutoff N:ℝ) + 1 ≤ (N-p:ℕ) by exact_mod_cast Nat.succ_le_of_lt hn')
  have he := Side75A09.improved_edge hn
  unfold Side75A09.edge b170 at he
  linarith only [hL,hu,h,he]

theorem collected_lower (hn : threshold ≤ N) (he : Even N) :
    0.00694599 * H N ≤ ∑ p ∈ Unified77.free N, cross N p := by
  let S := (missed N).filter fun p => 0 < cross N p
  have hc : S.card ≤ (Icc 1 (Side75A09.cutoff N)).card := by
    have psmall (p : ℕ) (hp : p ∈ S) : 1 < N-p :=
      (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_sdiff.mp
        (mem_filter.mp hp).1).1).1).1).2.1
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      exact mem_Icc.mpr ⟨(psmall p hp).le,tiny hn (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩
    intro p hp q hq eq
    have := psmall p hp
    have := psmall q hq
    dsimp only at eq
    omega
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  have ht : (S.card:ℝ) ≤ H N / 10^150 :=
    (Nat.cast_le.mpr hc).trans ((Nat.floor_le (show 0 ≤ Sector.tiny N by
      unfold Sector.tiny; positivity)).trans (Sector.tiny_bound hn))
  let f := cross N
  have hs : selected N ⊆ stage N := inter_subset_left
  have hex : stage N \ selected N ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨(mem_filter.mp h).1,fun hc => h' (mem_inter.mpr ⟨h,hc⟩)⟩
  have hb : (∑ p ∈ stage N \ selected N, f p) ≤ 121 * ((V20.survivors N \ Base57.clean N).card : ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hex (fun _ _ _ => by unfold f cross; positivity)).trans ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hp => cross_bound hn (mem_sdiff.mp hp).1
  have hm : (∑ p ∈ missed N, f p) ≤ 121 * S.card := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    unfold S
    rw [sum_filter]
    refine sum_le_sum fun p hp => ?_
    split
    · exact cross_bound hn (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hp).1).1).1
    next h => exact le_of_not_gt h
  have h1 := sum_sdiff (f:=f) hs
  have h2 := sum_sdiff (f:=f) (Article169.A81N07.free_sub hn)
  change (∑ p ∈ missed N, f p) + (∑ p ∈ Unified77.free N, cross N p) = _ at h2
  change _ + _ = volume N at h1
  linarith only [h1,h2,hb,hm,volume_lower hn he,BN09.exceptional_card hn,ht,P13.hpos (above hn)]

#print axioms collected_lower

open C86N02 (latePay)
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.Next75A18.limits from Next75A18
open private Article169.A88N08.poly Article169.A88N08.poly_nn Article169.A88N08.side_pos
  Article169.A88N08.split_hits Article169.A88N08.fs from A88N08

theorem late_floor (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0.11575 * (lateMarks N p).card ≤ latePay N p := by
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hsub : lateMarks N p ⊆ A79N07.others N p \ C86N02.marks N p := by
    intro r hr
    obtain ⟨h,hd⟩ := mem_filter.mp hr
    obtain ⟨pr,_,hl,_⟩ := facts hn h
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,hd,(zero_lt_one.trans (mem_filter.mp hv).2.1).ne'⟩,fun he => ?_⟩,fun hm => ?_⟩
    · have h' := (mem_filter.mp he).1
      rw [Article169.BQ01.other_eq] at h'
      rcases mem_union.mp h' with h1|h2
      · have ht := Article169.Next75A18.limits hn (by decide : 1 < 16) h1
        norm_num [Range52.edge,Tables.edges,List.getD] at ht
        linarith only [ht,hl]
      have ht := Article169.Next75A18.limits hn (by decide : 2 < 16) h2
      norm_num [Range52.edge,Tables.edges,List.getD] at ht
      linarith only [ht,hl]
    exact (facts hn (mem_filter.mp hm).1).2.2.2.not_ge hl
  unfold latePay
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => BG01.pay_nonneg _ _))
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq => ?_
  apply le_max_of_le_right
  unfold Base57.y
  linarith only [(facts hn (mem_filter.mp hq).1).2.2.2]

private theorem cubic : ∀ b ∈ range 10, ∀ t ∈ range 8, ∀ k ∈ range 6,
    1050*b+1345*t+1667*k ≤ 10000 → 1 ≤ b →
    178000 + 55625*(b*t) + 38580*(b*k) + 178000*b.choose 2 ≤
    178000*b + 178000*b.choose 3 + 178000*t + 115750*k := by
  decide +kernel

def unspent (N p : ℕ) := max 0 (latePay N p - 0.03858 * cross N p)

theorem mixed_row (hn : threshold ≤ N) (hp : p ∈ A88N08.side N) :
    A88N08.value N p + 0.055625 * A81N07.hits N p + 0.03858 * cross N p + unspent N p ≤
      Article169.A88N08.poly (Base60.b N p) := by
  have hf := (mem_sdiff.mp hp).1
  have hz := Article169.A88N08.side_pos hp
  have hs := feasible hn hf
  have h := cubic (Base60.b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega))
  have h0 := Nat.cast_le (α:=ℝ) |>.mpr (h 0 (by decide) (by omega) hz)
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr (h (lateMarks N p).card (mem_range.mpr (by omega)) hs hz)
  push_cast at h0 h1
  have h2 : cross N p ≤ (Base60.b N p:ℝ) * (lateMarks N p).card :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (first_le hn
      (mem_inter.mp (Support77.clean hn hf)).1)) (Nat.cast_nonneg _)
  unfold unspent A88N08.value A81N07.hits Article169.A88N08.poly
  rcases max_choice 0 (latePay N p - 0.03858 * cross N p) with he|he <;> rw [he]
  · linarith only [h1,h2,late_floor hn hf]
  · linarith only [h0]

#print axioms mixed_row

open A88N08 (zeros kept outside idle clear reserve)
open private Article169.A88N08.poly_cost from A88N08

theorem side_lower (hn : threshold ≤ N) (he : Even N) :
    0.00694599 * H N ≤ ∑ p ∈ A88N08.side N, cross N p := by
  have hz : (∑ p ∈ zeros N, cross N p) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨hf,hb⟩ := mem_filter.mp hp
    have h := first_le hn (mem_inter.mp (Support77.clean hn hf)).1
    simp [cross,show (smallMarks N p).card = 0 by omega]
  rw [A88N08.side,sum_sdiff_eq_sub (show zeros N ⊆ Unified77.free N from filter_subset _ _),hz,sub_zero]
  exact collected_lower hn he

/-- The entire late payment in this sum comes from rows with a side prime. -/
theorem late_lower (hn : threshold ≤ N) (he : Even N) :
    0.00011485 * H N ≤ ∑ p ∈ A88N08.side N, latePay N p := by
  have h : (∑ p ∈ A88N08.side N, 0.11575 * cross N p) ≤
      ∑ p ∈ A88N08.side N, 7 * latePay N p := by
    refine sum_le_sum fun p hp => ?_
    have hf := (mem_sdiff.mp hp).1
    have hfz := feasible hn hf
    have hle := first_le hn (mem_inter.mp (Support77.clean hn hf)).1
    by_cases h0 : (lateMarks N p).card = 0
    · simp only [cross,h0,Nat.cast_zero,mul_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)
    have hk : ((smallMarks N p).card:ℝ) ≤ 7 := by
      exact_mod_cast (show (smallMarks N p).card ≤ 7 by omega)
    unfold cross
    linarith only [late_floor hn hf,mul_le_mul_of_nonneg_right hk
      (Nat.cast_nonneg (α:=ℝ) (lateMarks N p).card)]
  simp only [← mul_sum] at h
  linarith only [h,side_lower hn he,P13.hpos (above hn)]

def balance (N : ℕ) := kept N + outside N + reserve N + idle N +
    ∑ p ∈ A88N08.side N, unspent N p

theorem balance_floor (hn : threshold ≤ N) (he : Even N) :
    reserve N ≤ balance N := by
  have hi : 0 ≤ idle N := sum_nonneg fun _ hp => Article169.A88N08.poly_nn (mem_sdiff.mp hp).1
  have hu : 0 ≤ ∑ p ∈ A88N08.side N, unspent N p :=
    sum_nonneg fun _ _ => le_max_left _ _
  unfold balance
  linarith only [hi,hu,A88N08.kept_nn hn he,A88N08.outside_nn hn]

theorem mixed_left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + balance N ≤ bill N (blank N) + 0.408881239 * H N := by
  have hs : A88N08.side N ⊆ stage N := fun _ hp =>
    Article169.A88N08.fs hn (mem_sdiff.mp hp).1
  have h := sum_le_sum fun p (hp : p ∈ A88N08.side N) => mixed_row hn hp
  simp only [sum_add_distrib,← mul_sum,Article169.A88N08.split_hits] at h
  have hz := A88N08.exact_left hn
  rw [← sum_sdiff (show zeros N ⊆ Unified77.free N from filter_subset _ _)] at hz
  have hi : 0.152623892813 * H N ≤ A88N08.hits N := A86N11.incidence hn he
  have hl := side_lower hn he
  have hc : (∑ p ∈ zeros N, A88N08.value N p) + reserve N = bill N (blank N) :=
    A88N08.zero_cancel hn
  unfold balance
  rw [idle,sum_sdiff_eq_sub hs]
  unfold A88N08.side at h hl ⊢
  linarith only [h,hz,hi,hl,hc,Article169.A88N08.poly_cost hn he,P13.hpos (above hn)]

theorem mixed_marked (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (Cut87.plain N \ blank N) - Panel87.credit N + balance N ≤
      0.408881239 * H N := by
  have hs : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    have := (mem_filter.mp h).2.2
    omega
  unfold Cut87.bill
  rw [sum_sdiff_eq_sub hs]
  have h := mixed_left hn he
  change Cut87.bill N (Cut87.plain N) - Panel87.credit N + balance N ≤
    Cut87.bill N (blank N) + 0.408881239 * H N at h
  unfold Cut87.bill at h
  linarith only [h]

theorem mixed_net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + bill N (A88N11.removed N) + balance N ≤ 0.806382439 * H N := by
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  linarith only [A88N10.zero_bill hn he,mixed_marked hn he,A88N11.panel_split N,ht]


theorem net_reserve (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + A88N08.reserve N ≤ 0.806382439 * H N := by
  linarith only [mixed_net hn he,balance_floor hn he,A88N11.removed_nn N]

#print axioms late_lower
#print axioms mixed_left
#print axioms mixed_net
#print axioms net_reserve

/- Seven low medium marks are the only obstruction to the coefficient
0.178/3. On precisely those rows there is no side prime. -/
open private Article169.A88N13.nle from A88N13

def sevenRows (N : ℕ) :=
  (Unified77.free N).filter fun p => (A88N13.hits N p).card = 7

theorem seven_shape (hn : threshold ≤ N) (hp : p ∈ sevenRows N) :
    p ∈ zeros N ∧ u N p = 7 ∧ (lateMarks N p).card = 0 := by
  obtain ⟨hf,hh⟩ := mem_filter.mp hp
  have := feasible hn hf
  have := Article169.A88N13.nle hn p
  exact ⟨mem_filter.mpr ⟨hf,by omega⟩,by omega,by omega⟩

theorem seven_credit (hn : threshold ≤ N) (he : Even N) :
    0.000299811274 * H N ≤ A88N13.earned N + 0.178 * (sevenRows N).card := by
  have h : (0.178/3) * A88N13.collected N ≤ A88N13.earned N + 0.178 * (sevenRows N).card := by
    rw [show 0.178 * ((sevenRows N).card:ℝ) = ∑ _p ∈ sevenRows N, (0.178:ℝ) by
      rw [sum_const,nsmul_eq_mul,mul_comm]]
    rw [A88N13.collected,A88N13.earned,sevenRows,sum_filter,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hnle := Article169.A88N13.nle hn p
    have hsize := feasible hn hp
    have hx : (A88N13.hits N p).card ≤ 7 := by omega
    have hu := (Nat.cast_le (α:=ℝ)).mpr hnle
    unfold A88N13.rebate
    have h₁ := le_max_left ((u N p:ℝ)-1) 0
    have h₂ := le_max_right ((u N p:ℝ)-1) 0
    interval_cases (A88N13.hits N p).card <;>
      push_cast at hu <;> norm_num [Nat.choose] <;> linarith only [hu,h₁,h₂]
  linarith only [h,A88N13.collected_lower hn he]

theorem floor_seven (hn : threshold ≤ N) (he : Even N) :
    0.000350331274 * H N + 0.356 * A78N17.plus00 N + Balance87.credit N +
      A88N14.unusedError N ≤ Bill88.reserve N + 0.178 * (sevenRows N).card := by
  unfold Bill88.reserve Panel87.credit
  linarith only [C86N02.net_identity hn,A88N13.rest_cover hn,seven_credit hn he,
    A88N13.outside_lower hn he]

open private Article169.A88N08.exact_zero from A88N08

/-- Use the total logarithmic size in place of the upper endpoint on
each medium factor. This improves the signed price at six and seven. -/
theorem zero_log (hn : threshold ≤ N) (hp : p ∈ zeros N) :
    adjusted N p + 0.2945 * u N p - 1.178 + latePay N p ≤ 0 := by
  have hf := (mem_filter.mp hp).1
  obtain ⟨ha,hc⟩ := mem_inter.mp (Article169.A81N07.free_sub hn hf)
  have hm := (mem_filter.mp (mem_filter.mp ha).1).2.1
  have hsub : C86N02.marks N p ⊆ (N-p).primeFactors := by
    intro q h
    exact Nat.mem_primeFactors.mpr ⟨(facts hn (mem_filter.mp h).1).1,
      (mem_filter.mp h).2,(zero_lt_one.trans hm).ne'⟩
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h1 : size N (N-p) ≤ 1 := by
    rw [size,div_le_iff₀ (log_pos hN),one_mul]
    exact log_le_log (by exact_mod_cast zero_lt_one.trans hm) (by exact_mod_cast Nat.sub_le N p)
  have h2 : (∑ q ∈ C86N02.marks N p, size N q) ≤ 1 := by
    rw [← (BG19.clean_sizes hc).2] at h1
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) h1
    exact fun q _ _ => div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg N)
  have hcard : (C86N02.marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  rw [Article169.A88N08.exact_zero hn hp,C86N02.raw_split hn hf]
  simp only [C86N02.debit,C86N02.rate,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard]
  linarith only [h2]

theorem signed_seven (hn : threshold ≤ N) :
    0.8835 * (sevenRows N).card + (∑ p ∈ sevenRows N, latePay N p) ≤ A88N08.loss N := by
  have hs : sevenRows N ⊆ zeros N := fun _ hp => (seven_shape hn hp).1
  unfold A88N08.loss
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · rw [show 0.8835 * ((sevenRows N).card:ℝ) = ∑ _p ∈ sevenRows N, (0.8835:ℝ) by
      rw [sum_const,nsmul_eq_mul,mul_comm],← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hz,hu,_⟩ := seven_shape hn hp
    have hh := zero_log hn hz
    rw [hu] at hh
    push_cast at hh
    have hl : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    rw [A88N08.lossAt,ite_eq_right (by linarith only [hh,hl])]
    linarith only [hh]
  intro p hp _
  unfold A88N08.lossAt
  split
  · exact A80N07.gain_nn hn (mem_filter.mp hp).1
  next h => exact neg_nonneg.mpr (le_of_not_gt h)

theorem alternative (hn : threshold ≤ N) (he : Even N) :
    0.000330 * H N + 0.356 * A78N17.plus00 N + Balance87.credit N + A88N14.unusedError N ≤
      Bill88.reserve N ∨
    0.00010091 * H N + (∑ p ∈ sevenRows N, latePay N p) ≤ A88N08.loss N := by
  by_cases h : 0.178 * (sevenRows N).card ≤ 0.000020331274 * H N
  · exact Or.inl (by linarith only [h,floor_seven hn he])
  exact Or.inr (by linarith only [h,signed_seven hn,P13.hpos (above hn)])

#print axioms floor_seven
#print axioms zero_log
#print axioms signed_seven
#print axioms alternative
end Article169.B89N08
