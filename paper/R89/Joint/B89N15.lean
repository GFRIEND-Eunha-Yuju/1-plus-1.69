import Close88
import Volume88
import A88N19
import A88N08
import C86N03
import C86N08

/-! The first half of the maximal price is settled on the side mark.
The other half uses the prime switch only on the ordered product band. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.B89N15
open Finset Real Sift Charge55 BQ16
open Base60 (b)
open A81N07 (u stage hits)
open Unified77 (free)
open A85N11 (adjusted)
open Volume88 (sideRows)
open Cut87 (bill)
open V04 (size)
open private Article169.A81N07.rank_price Article169.A81N07.mid_cnt
  Article169.A81N07.facts Article169.A81N07.free_sub from A81N07
open private Article169.BQ16.side_eq from Route60.Q16
variable {N m p r s t : ℕ}

def singles (N : ℕ) := (free N).filter (fun p => b N p = 1 ∧ u N p = 0)
def idle (N : ℕ) := 0.089 * ((singles N \ sideRows N).card:ℝ) +
  0.089 * (∑ p ∈ stage N \ free N, (b N p:ℝ))

theorem side_sub (hn : threshold ≤ N) : sideRows N ⊆ singles N := by
  intro p hp
  obtain ⟨hs,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hu,_,hm⟩ := Reduce88.shape hn hs
  exact mem_filter.mpr ⟨(mem_filter.mp hl).1,(hm.resolve_left fun h => hb h.1).1,hu⟩

private theorem table : ∀ k ∈ range 12, ∀ v ∈ range 12, k+v ≤ 11 →
    0 < k → 2 ≤ k+v →
    let charge := 8900*k + 1410*k.choose 3
    17800 + 5915*(k*v) ≤ charge + 17800*v ∨
    117800 + 5915*(k*v) ≤ charge + 10500*k + 31250*v := by decide +kernel

private theorem debit_floor (hn : threshold ≤ N) (p : ℕ) :
    0.018 * u N p ≤ C86N02.debit N p := by
  have hm : (C86N02.marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
  rw [C86N02.debit,← hm,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun q hq => ?_
  unfold C86N02.rate
  linarith only [(Article169.A81N07.facts hn (mem_filter.mp hq).1).2.2.1]

private theorem heavy (hn : threshold ≤ N) (hf : p ∈ free N)
    (hb : 0 < b N p) (ht : 2 ≤ b N p + u N p) :
    A88N08.value N p + 0.05915 * hits N p ≤
      0.089 * b N p + 0.0141 * (b N p).choose 3 := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have he := Article169.BQ16.side_eq hs
  have h : b N p + u N p ≤ 11 := by unfold u; have := Clip76.cap hs; omega
  have hv := table (b N p) (mem_range.mpr (by omega)) (u N p) (mem_range.mpr (by omega)) h hb ht
  unfold A88N08.value hits
  rcases hv with h1 | h1
  · have hm := (Nat.cast_le (α:=ℝ)).mpr h1
    push_cast at hm
    have hl : 0 ≤ C86N02.latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    linarith only [hm,hl]
  have hm := (Nat.cast_le (α:=ℝ)).mpr h1
  have he' := congrArg (Nat.cast (R:=ℝ)) he
  push_cast at hm he'
  linarith only [hm,he',C86N02.raw_split hn hf,Article169.A81N07.rank_price hn hf,
    debit_floor hn p,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

def unmarked (N : ℕ) :=
  ∑ p ∈ free N with b N p = 0, max (-C86N02.row N p) 0

theorem signed_row (hn : threshold ≤ N) (hf : p ∈ free N) :
    (if b N p = 1 ∧ u N p = 0 then (0.089:ℝ) else 0) +
      0.178 * ((b N p).choose 2:ℝ) + 0.05915 * hits N p +
      (if b N p = 0 then max (-C86N02.row N p) 0 else 0) ≤
    0.089 * b N p + 0.0141 * (b N p).choose 3 + max (-C86N02.row N p) 0 := by
  by_cases hb : b N p = 0
  · simp [hb,hits]
  rw [ite_eq_right hb]
  by_cases hu : b N p = 1 ∧ u N p = 0
  · rw [ite_eq_left hu]
    norm_num [hu.1,hu.2,hits,Nat.choose]
  rw [ite_eq_right hu]
  have ht := heavy hn hf (by omega) (by omega)
  have hm := le_max_left (-C86N02.row N p) 0
  unfold C86N02.row at hm ⊢
  unfold A88N08.value at ht
  linarith only [ht,hm,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]

theorem projection (hn : threshold ≤ N) :
    0.089 * ((sideRows N).card:ℝ) + idle N + 0.178 * A86N11.countPairs N +
      0.05915 * (∑ p ∈ free N, hits N p) + unmarked N + A88N19.exterior N ≤
    0.089 * C86N08.singles N + 0.0141 * B76N18.cube N + C86N02.credit N := by
  have hs : free N ⊆ stage N := fun _ hp => (mem_inter.mp (Article169.A81N07.free_sub hn hp)).1
  have hf : free N ⊆ V20.survivors N := hs.trans (filter_subset _ _)
  have hx : 0.178 * (∑ p ∈ V20.survivors N \ free N, ((b N p).choose 2:ℝ)) +
      A88N19.exterior N ≤ C86N02.outside N := by
    have h : 0.178 * (∑ p ∈ V20.survivors N \ free N, ((b N p).choose 2:ℝ)) ≤
        ∑ p ∈ V20.survivors N \ free N, (Balance78.fee N p + A85N11.pair N p +
          0.0221 * (b N p).choose 2) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      linarith only [A85N11.paid_pair (mem_sdiff.mp hp).1,
        Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
    unfold A88N19.exterior C86N02.outside
    linarith only [h]
  have hc : (∑ p ∈ free N, ((b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg hf fun _ _ _ => Nat.cast_nonneg _
  have h := sum_le_sum (s:=free N) fun _ hp => signed_row hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at h
  have he := Nat.cast_add (R:=ℝ) (singles N \ sideRows N).card (sideRows N).card
  rw [card_sdiff_add_card_eq_card (side_sub hn)] at he
  rw [sum_sdiff_eq_sub hf] at hx
  rw [idle,sum_sdiff_eq_sub hs,A88N19.panel_credit hn,A86N11.pair_count]
  unfold singles at he ⊢
  unfold C86N08.singles unmarked A88N19.dropped
  linarith only [h,he,hx,hc]

theorem half_price (hn : threshold ≤ N) (he : Even N) :
    0.089 * ((sideRows N).card:ℝ) + idle N + unmarked N + A88N19.exterior N ≤
      0.18197278641611105 * H N + C86N02.credit N := by
  linarith only [projection hn,C86N08.singles_upper hn he,C86N08.pairs_lower hn he,
    A86N11.incidence hn he,C86N03.cube_upper hn he]

#print axioms signed_row
#print axioms projection
#print axioms half_price

open A88N15 (products mem_products firstTwo portion triples factors key unit
  unit_nonneg unit_eq exceptional product_mass area partner_count accumulate)
open C86N05 (region partners rem)
open Switch88 (rate loadAt)
open private Article169.A88N15.identify Article169.A88N15.cover
  Article169.A88N15.sum_acc from A88N15

def band (N : ℕ) := products N 0.105 0.1345 0.35 0.56725
def ordered (N : ℕ) := (band N).filter fun m => 2 * size N m < 1 + size N m.minFac

private theorem min_eq (pr : r.Prime) (ps : s.Prime) (hrs : r < s) :
    (r*s).minFac = r := by
  have ht := Nat.mul_div_cancel' (Nat.minFac_dvd (r*s))
  rw [A88N15.second pr ps hrs] at ht
  exact Nat.eq_of_mul_eq_mul_right ps.pos ht

theorem ordered_cover (hn : threshold ≤ N) :
    sideRows N ⊆ portion N (ordered N) := by
  intro p hp
  have ht := (mem_filter.mp (Volume88.side_cover hn hp)).1
  have hh := (Reduce88.shape hn (mem_filter.mp hp).1).2.2.2
  have hl := (hh.resolve_left fun h => (mem_filter.mp hp).2 h.1).2
  obtain ⟨_,_,r,s,t,hr,hs,htt,hrs,hst,he,h1,h2,h3,h4,_⟩ := factors hn ht
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp htt).2
  have hm : firstTwo (N-p) = r*s := congrArg Prod.fst
    (Article169.A88N15.identify pr ps pt hrs hst he)
  refine mem_filter.mpr ⟨ht,?_⟩
  rw [hm] at hl ⊢
  have hrs' : size N (r*s) = size N r + size N s := by
    rw [size,Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne'
      (Nat.cast_pos.mpr ps.pos).ne',add_div]
    rfl
  rw [hrs'] at hl
  have hN := he.trans_le (Nat.sub_le N p)
  refine mem_filter.mpr ⟨mem_products.mpr ⟨r,s,hr,hs,h1,h2.le,h3,hl,h4.le,
    (Nat.le_mul_of_pos_right _ pt.pos).trans hN,rfl⟩,?_⟩
  rw [min_eq pr ps hrs,hrs']
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hlt : r*s*s < N := (Nat.mul_lt_mul_of_pos_left hst (Nat.mul_pos pr.pos ps.pos)).trans_le hN
  have hg := log_lt_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) ps.pos))
    (Nat.cast_lt.mpr hlt)
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (mul_pos (Nat.cast_pos.mpr pr.pos)
    (Nat.cast_pos.mpr ps.pos)).ne' (Nat.cast_pos.mpr ps.pos).ne',
    log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne'] at hg
  have hy : size N r + size N s + size N s < 1 := by
    rw [size,size,← add_div,← add_div,div_lt_one hL]
    exact hg
  linarith only [hy]

theorem admissible (hn : threshold ≤ N) : Switch88.Admissible (ordered N) N := by
  apply Band88.admissible (b:=0.56725) hn
  intro m hm
  obtain ⟨r,s,hr,hs,h1,h2,h3,hl,hu,hN,e⟩ := mem_products.mp (mem_filter.mp hm).1
  exact mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,by linarith only [hl],hu,hN,e⟩

def shifted (N a m : ℕ) := max 0 (unit N m - (a:ℝ)/1000000)
def volume (N a : ℕ) :=
  ∑ m ∈ ordered N, shifted N a m * ((partners N m).card:ℝ)

theorem shifted_switch (hn : threshold ≤ N) (he : Even N) (a : ℕ)
    {S R : Finset ℕ} (had : Switch88.Admissible S N) (hs : R ⊆ portion N S) :
    bill N R ≤ (a:ℝ)/1000000 * R.card +
      rate N * (∑ m ∈ S, shifted N a m * ((partners N m).card:ℝ)) + H N / 10^99 := by
  let T := R \ exceptional N
  let E := R ∩ exceptional N
  have hh (m : ℕ) : 0 ≤ shifted N a m ∧ shifted N a m ≤ 1 := by
    refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
    have hl : unit N m ≤ 0.178 := min_le_left _ _
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) a]
  have hW := Switch88.weighted hn he had (shifted N a) (fun m _ => hh m)
  have hv : (∑ v ∈ region S N, shifted N a v.1) = (∑ m ∈ S, shifted N a m * ((partners N m).card:ℝ)) := by
    rw [Switch88.fibers]
    refine sum_congr rfl fun m _ => ?_
    change ∑ _ ∈ partners N m, shifted N a m = _
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [hv] at hW
  have ht := fun p (hp : p ∈ T) => A88N15.key_facts hn
    (hs (mem_sdiff.mp hp).1) (mem_sdiff.mp hp).2
  have hi : Set.InjOn (key N) (↑T) := by
    intro p hp q hq e
    exact (ht p hp).2.1.symm.trans ((congrArg (rem N) e).trans (ht q hq).2.1)
  have hsub : T.image (key N) ⊆ region S N := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (ht p hp).1
  have hg : ∑ p ∈ T, (adjusted N p - (a:ℝ)/1000000) ≤ rate N * (∑ m ∈ S, shifted N a m * ((partners N m).card:ℝ)) + H N / 10^125 := by
    refine le_trans ?_ hW
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
      mul_nonneg (hh v.1).1 (Product86.nonnegative hn _)))
    rw [sum_image hi]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,e,pr,hz,hu⟩ := ht p hp
    rw [loadAt,e,C86N05.pay_prime hn pr hz,mul_one,hu]
    exact le_max_right _ _
  have hb : ∑ p ∈ E, (adjusted N p - (a:ℝ)/1000000) ≤ H N / 10^100 := by
    have h := sum_le_sum (s:=E) (g:=fun _ => (0.178:ℝ))
        (f:=fun p => adjusted N p - (a:ℝ)/1000000) fun p hp => by
      obtain ⟨_,_,r,s,t,_,_,_,_,_,_,_,_,_,_,hc⟩ :=
        factors hn (mem_filter.mp (hs (mem_inter.mp hp).1)).1
      linarith only [hc,BG01.pay_nonneg N s,BG01.pay_nonneg N t,Nat.cast_nonneg (α:=ℝ) a]
    rw [sum_const,nsmul_eq_mul] at h
    have hh' : (E.card:ℝ) ≤ (exceptional N).card := Nat.cast_le.mpr (card_le_card inter_subset_right)
    linarith only [h,hh',A88N15.exceptional_card hn,P13.hpos (above hn)]
  have heq := sum_sdiff (f:=fun p => adjusted N p - (a:ℝ)/1000000)
    (show E ⊆ R from inter_subset_left)
  rw [show R \ E = T by ext p; simp [E,T]] at heq
  have h := add_le_add hg hb
  rw [heq,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  unfold bill
  linarith only [h,P13.hpos (above hn)]

theorem switch (hn : threshold ≤ N) (he : Even N) (a : ℕ) :
    bill N (sideRows N) ≤ (a:ℝ)/1000000 * (sideRows N).card +
      rate N * volume N a + H N / 10^99 := by
  exact shifted_switch hn he a (admissible hn) (ordered_cover hn)

#print axioms ordered_cover
#print axioms switch

def X (i : ℕ) := 105000 + 125*i
def Z (j : ℕ) := 350000 + 125*j
def x (i : ℕ) : ℝ := (X i:ℝ) / 1000000
def z (j : ℕ) : ℝ := (Z j:ℝ) / 1000000
def cell (N i j : ℕ) := products N (x i) (x (i+1)) (z j) (z (j+1))

def price (w : ℕ → ℕ → ℕ) (i j : ℕ) :=
  if 2*Z j < 1000000+X (i+1) then
    (125000001 * 125000001 * w i j) /
      (X i * (Z j - X i) * (1000000 - Z (j+1))) + 1
  else 0

def grid (w : ℕ → ℕ → ℕ) :=
  accumulate (fun i => accumulate (price w i) 1738) 236

def quote (a i j : ℕ) := (min (Z (j+1) - X i - 116500) 178000 - a) * 1000020 / 1000000 + 1

theorem grid_cover {S : Finset ℕ} (hs : S ⊆ band N) {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ∑ m ∈ S, f m ≤ ∑ i ∈ range 236, ∑ j ∈ range 1738, ∑ m ∈ cell N i j, f m := by
  have sub : S ⊆ products N (x 0) (x 236) (z 0) (z 1738) := by
    intro m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp (hs hm)
    refine mem_products.mpr ⟨r,s,hr,hs,?_,?_,h3,?_,?_,hn,he⟩ <;>
      norm_num [x,X,z,Z] <;> linarith only [h1,h2,h3,ha,hb]
  refine (sum_le_sum_of_subset_of_nonneg sub fun m _ _ => hf m).trans ?_
  refine (Article169.A88N15.cover hf x (fun l u => products N l u (z 0) (z 1738)) ?_ 236 (by decide)).trans ?_
  · intro l u v m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp hm
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h,h3,ha,hb,hn,he⟩)
    exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h,h2,h3,ha,hb,hn,he⟩)
  refine sum_le_sum fun i _ => Article169.A88N15.cover hf z (products N (x i) (x (i+1))) ?_ 1738 (by decide)
  intro l u v m hm
  obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp hm
  rcases le_total (size N r + size N s) u with h|h
  · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,ha,h,hn,he⟩)
  exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,h,hb,hn,he⟩)

variable {i j : ℕ} {w : ℕ → ℕ → ℕ} {D : ℝ} {f : ℕ → ℝ}

private theorem x_bounds (hi : i < 236) :
    0.105 ≤ x i ∧ x i ≤ x (i+1) ∧ x (i+1) ≤ 0.1345 := by
  have h : (i:ℝ) ≤ 235 := by exact_mod_cast (show i ≤ 235 by omega)
  unfold x X
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) i]
  constructor <;> linarith only [h]

private theorem z_bounds (hj : j < 1738) :
    0.27 ≤ z j ∧ z j ≤ z (j+1) ∧ z (j+1) ≤ 0.56725 := by
  have h : (j:ℝ) ≤ 1737 := by exact_mod_cast (show j ≤ 1737 by omega)
  unfold z Z
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) j]
  constructor <;> linarith only [h]

private theorem rounded (hi : i < 236) (hj : j < 1738)
    (h : 2*Z j < 1000000+X (i+1)) :
    (w i j:ℝ) / 1000000 * area (x i) (x (i+1)) (z j) (z (j+1)) ≤
      ((price w i j:ℝ)/10^12) * (x i * (z j-x i) * (1-z (j+1))) := by
  have hd : X i < Z j := by unfold X Z; omega
  have he : Z (j+1) < 1000000 := by unfold Z; omega
  have hp : 0 < X i * (Z j - X i) * (1000000 - Z (j+1)) :=
    Nat.mul_pos (Nat.mul_pos (by unfold X; omega) (by omega)) (by omega)
  have hq : 125000001 * 125000001 * w i j ≤
      X i * (Z j-X i) * (1000000-Z (j+1)) * price w i j := by
    rw [price,ite_eq_left h]
    exact (Nat.lt_mul_div_succ _ hp).le
  have hu := (Nat.cast_le (α:=ℝ)).mpr hq
  rw [Nat.cast_mul (X i * _ * _),Nat.cast_mul (X i * _),Nat.cast_mul (X i),
    Nat.cast_sub hd.le,Nat.cast_sub he.le] at hu
  push_cast at hu
  have ha : area (x i) (x (i+1)) (z j) (z (j+1)) ≤
      (125000001:ℝ)*125000001 / 10^24 := by
    have hx : x (i+1) - x i = 0.000125 := by unfold x X;push_cast;ring
    have hz : z (j+1) - z j = 0.000125 := by unfold z Z;push_cast;ring
    rw [area,hx,hz]
    norm_num
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (w i j:ℝ)/1000000)).trans ?_
  unfold x z
  linarith only [hu]

private theorem partner_scaled (hn : threshold ≤ N) (hj : j < 1738)
    (hm : m ∈ cell N i j) :
    (1-z (j+1)) * ((partners N m).card:ℝ) ≤
      1.00002 * ((N:ℝ)/log N) * (m:ℝ)⁻¹ := by
  have hb := (z_bounds hj).2.2
  have h := partner_count hn (show z (j+1) ≤ 0.5882 by linarith only [hb]) hm
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by linarith only [hb] : 0 < 1-z (j+1))] at h
  rwa [mul_comm]

private theorem cell_bound {a : ℕ} (ha : a ≤ 89000) (hi : i < 236) (hj : j < 1738)
    (hm : m ∈ cell N i j) (ho : m ∈ ordered N) :
    2*Z j < 1000000 + X (i+1) ∧
    shifted N a m * 1.00002 ≤ (quote a i j:ℝ)/1000000 := by
  obtain ⟨r,s,hr,hs,h1,h2,h3,h4,hu,_,rfl⟩ := mem_products.mp hm
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hrs : r < s := by
    by_contra! hh
    have hx := div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ps.pos)
      (Nat.cast_le.mpr hh)) (log_natCast_nonneg N)
    change size N s ≤ size N r at hx
    linarith only [hx,h2,h3,(x_bounds hi).2.2]
  constructor
  · have ho' := (mem_filter.mp ho).2
    rw [min_eq pr ps hrs,show size N (r*s) = size N r + size N s by
      unfold size
      rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne'
        (Nat.cast_pos.mpr ps.pos).ne',add_div]] at ho'
    unfold z at h4
    unfold x at h2
    exact_mod_cast (show 2*(Z j:ℝ) < 1000000 + X (i+1) by linarith only [ho',h2,h4])
  let w := min (Z (j+1) - X i - 116500) 178000
  have hz : X i + 215500 ≤ Z (j+1) := by unfold X Z; omega
  have hw : a ≤ w := by unfold w; omega
  have hcost : unit N (r*s) ≤ (w:ℝ)/1000000 := by
    unfold w
    rw [unit_eq pr ps hrs,Nat.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000)]
    apply le_min
    · refine min_le_of_right_le (max_le (by positivity) ?_)
      rw [Nat.cast_sub (by omega : 116500 ≤ Z (j+1)-X i),Nat.cast_sub (by omega : X i ≤ Z (j+1))]
      unfold x at h1
      unfold z at hu
      push_cast
      linarith only [h1,hu]
    exact min_le_of_left_le (by norm_num)
  have hsh : shifted N a (r*s) ≤ ((w-a:ℕ):ℝ)/1000000 := by
    apply max_le (by positivity)
    rw [Nat.cast_sub hw]
    linarith only [hcost]
  have hc : (w-a) * 1000020 ≤ 1000000 * quote a i j :=
    (Nat.lt_mul_div_succ _ (by decide : 0 < 1000000)).le
  have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
  push_cast at hc'
  linarith only [hc',hsh]

def part (N a m : ℕ) :=
  if m ∈ ordered N then shifted N a m * ((partners N m).card:ℝ) else 0

private theorem cell_price (hn : threshold ≤ N) {a : ℕ} (ha : a ≤ 89000) (hi : i < 236) (hj : j < 1738) :
    ∑ m ∈ cell N i j, part N a m ≤ (price (quote a) i j:ℝ) / 10^12 * ((N:ℝ)/log N) := by
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  by_cases h : 2*Z j < 1000000+X (i+1)
  · have hf : ∀ m ∈ cell N i j, (1-z (j+1)) * part N a m ≤
        (quote a i j:ℝ)/1000000 * ((N:ℝ)/log N) * (m:ℝ)⁻¹ := by
      intro m hm
      unfold part
      split
      next ho =>
        have h1 := mul_le_mul_of_nonneg_left (partner_scaled hn hj hm)
          (show 0 ≤ shifted N a m from le_max_left _ _)
        have h2 := mul_le_mul_of_nonneg_right (cell_bound ha hi hj hm ho).2
          (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)))
        linarith only [h1,h2]
      rw [mul_zero]
      positivity
    obtain ⟨hl,hlu,hu⟩ := x_bounds hi
    obtain ⟨hal,hab,hb⟩ := z_bounds hj
    have hM := product_mass hn hl hlu hu hal hab (Subset.refl (cell N i j))
    have hq := sum_le_sum hf
    rw [← mul_sum,← mul_sum] at hq
    have hr := rounded (w:=quote a) hi hj h
    have hx : 0 < x i * (z j - x i) := mul_pos (by linarith only [hl]) (by linarith only [hal,hlu,hu])
    have hz : 0 < 1-z (j+1) := by linarith only [hb]
    apply le_of_mul_le_mul_left _ (mul_pos hx hz)
    linarith only [mul_le_mul_of_nonneg_left hq hx.le,mul_le_mul_of_nonneg_right hr hd,
      mul_le_mul_of_nonneg_left hM (show 0 ≤ (quote a i j:ℝ)/1000000 * ((N:ℝ)/log N) by positivity)]
  rw [sum_eq_zero (f:=part N a) (fun m hm => ite_eq_right (fun ho => h (cell_bound ha hi hj hm ho).1) :
    ∀ m ∈ cell N i j, part N a m = 0)]
  positivity

theorem volume_bound (hn : threshold ≤ N) {a : ℕ} (ha : a ≤ 89000) :
    volume N a ≤ (grid (quote a):ℝ)/10^12 * ((N:ℝ)/log N) := by
  have h : volume N a = ∑ m ∈ ordered N, part N a m :=
    sum_congr rfl fun m hm => (ite_eq_left hm).symm
  rw [h]
  refine (grid_cover (show ordered N ⊆ band N from filter_subset _ _) (fun m => ?_)).trans ?_
  · unfold part shifted
    split
    · exact mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
    exact le_rfl
  have h' := sum_le_sum (s:=range 236) fun i hi => sum_le_sum (s:=range 1738) fun j hj =>
    cell_price hn ha (mem_range.mp hi) (mem_range.mp hj)
  simp only [← sum_mul,← sum_div,Article169.A88N15.sum_acc] at h'
  exact h'

theorem bill_grid (hn : threshold ≤ N) (he : Even N) {a : ℕ} (ha : a ≤ 89000) :
    bill N (sideRows N) ≤ (a:ℝ)/1000000 * (sideRows N).card +
      (8.001617522 * ((grid (quote a):ℝ)/10^12) + 1/10^99) * H N := by
  have h := mul_le_mul_of_nonneg_left (volume_bound hn ha) (Band88.rate_nn N)
  rw [Band88.to_H] at h
  linarith only [switch hn he a,h]

#print axioms volume_bound
#print axioms bill_grid

set_option maxHeartbeats 420000000 in
theorem shifted_num : grid (quote 89000) ≤ 22705376544 := by decide +kernel

theorem shifted_bill (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) ≤ 0.089 * (sideRows N).card +
      0.181679738798078204 * H N := by
  have h := bill_grid hn he (a:=89000) le_rfl
  have hn' : (grid (quote 89000):ℝ) ≤ 22705376544 := by exact_mod_cast shifted_num
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_right hn' (P13.hpos (above hn)).le,P13.hpos (above hn)]

theorem signed_side (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) - C86N02.credit N + idle N + unmarked N + A88N19.exterior N ≤
      0.363652525214189254 * H N := by
  linarith only [half_price hn he,shifted_bill hn he]

theorem survivor (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (Reduce88.survivor N) + idle N + unmarked N + A88N19.exterior N +
      Balance87.credit N + A88N14.unusedError N ≤
    bill N (A88N10.target N) + 0.363652525214189254 * H N := by
  rw [Bill88.net,Volume88.split hn,Bill88.reserve,Panel87.credit]
  linarith only [signed_side hn he]

set_option maxHeartbeats 420000000 in
theorem gross_num : grid (quote 0) ≤ 48655298043 := by decide +kernel

theorem gross (hn : threshold ≤ N) (he : Even N) :
    bill N (sideRows N) ≤ 0.389321085359001110 * H N := by
  have h := bill_grid hn he (a:=0) (by decide)
  have hn' : (grid (quote 0):ℝ) ≤ 48655298043 := by exact_mod_cast gross_num
  rw [Nat.cast_zero,zero_div,zero_mul,zero_add] at h
  linarith only [h,mul_le_mul_of_nonneg_right hn' (P13.hpos (above hn)).le,P13.hpos (above hn)]

#print axioms shifted_num
#print axioms gross_num
#print axioms gross
#print axioms shifted_bill
#print axioms signed_side
#print axioms survivor

/- The earlier low-product charge and the signed incidence share
the same first mark. Debit only the excess over that mark. -/
open private Article169.A88N15.unit_scaled Article169.A88N15.partner_scaled from A88N15

def lowQuote (i j : ℕ) :=
  if A88N15.Z j < 350000 then A88N15.billW i j - 89001 else 0

def low (N : ℕ) := A88N04.three N \ Reduce88.survivor N

theorem low_sub (N : ℕ) : low N ⊆ Prefix88.cut N 350000 := by
  intro p hp
  obtain ⟨hp,h⟩ := mem_sdiff.mp hp
  exact of_not_not fun hm => h (mem_sdiff.mpr ⟨hp,hm⟩)

theorem low_volume (hn : threshold ≤ N) :
    (∑ m ∈ Prefix88.active N 350000, shifted N 89000 m * ((partners N m).card:ℝ)) ≤
      (A88N15.grid lowQuote:ℝ) / 10^12 * ((N:ℝ)/log N) := by
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  rw [Prefix88.active,sum_filter]
  refine A88N15.grid_bound (w:=lowQuote) hn (Subset.refl _) (fun m => ?_) hd ?_
  · split
    · exact mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
    exact le_rfl
  intro i hi j hj m hm
  split
  next hm' =>
    have hk : A88N15.Z j < 350000 := by
      have hj' : A88N15.z j ≤ size N m := (A88N15.support hm).2.2.1
      unfold A88N15.z at hj'
      push_cast at hm'
      exact_mod_cast (show (A88N15.Z j:ℝ) < 350000 by linarith only [hj',hm'])
    have hu : shifted N 89000 m * 1.00002 ≤ (lowQuote i j:ℝ) / 1000000 := by
      have hj' : (A88N15.billW i j:ℝ) ≤ ((A88N15.billW i j - 89001:ℕ):ℝ) + 89001 := by
        exact_mod_cast (show A88N15.billW i j ≤ A88N15.billW i j - 89001 + 89001 by omega)
      rw [lowQuote,ite_eq_left hk,shifted,max_def]
      split
      · push_cast
        linarith only [hj',Article169.A88N15.unit_scaled hi hm]
      rw [zero_mul]
      positivity
    have h := mul_le_mul_of_nonneg_left (Article169.A88N15.partner_scaled hn hj hm)
      (show 0 ≤ shifted N 89000 m from le_max_left _ _)
    have h' := mul_le_mul_of_nonneg_right hu
      (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)))
    linarith only [h,h']
  rw [mul_zero]
  positivity

theorem low_grid (hn : threshold ≤ N) (he : Even N) :
    bill N (low N) ≤ 0.089 * (low N).card +
      (8.001617522 * ((A88N15.grid lowQuote:ℝ)/10^12) + 1/10^99) * H N := by
  have hs : Prefix88.active N 350000 ⊆ A88N15.full N := filter_subset _ _
  have hp := shifted_switch hn he 89000 (Band88.admissible hn hs) (low_sub N)
  have h := mul_le_mul_of_nonneg_left (low_volume hn) (Band88.rate_nn N)
  rw [Band88.to_H] at h
  push_cast at hp
  linarith only [hp,h]

def other (N : ℕ) := (singles N \ sideRows N) \ low N

theorem idle_split (hn : threshold ≤ N) :
    idle N = 0.089 * (low N).card + 0.089 * (other N).card +
      0.089 * (∑ p ∈ stage N \ free N, (b N p:ℝ)) := by
  have h : low N ⊆ singles N \ sideRows N := by
    intro p hp
    have ht := (mem_filter.mp (low_sub N hp)).1
    obtain ⟨hl,hb,_⟩ := mem_filter.mp ht
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hl).1).1,hb,
      (factors hn ht).2.1⟩,fun hx => (mem_sdiff.mp hp).2 (mem_filter.mp hx).1⟩
  have hc := Nat.cast_add (R:=ℝ) (other N).card (low N).card
  unfold other at hc ⊢
  rw [card_sdiff_add_card_eq_card h] at hc
  unfold idle
  linarith only [hc]

theorem complementary (N : ℕ) :
    bill N (low N) + bill N (Reduce88.survivor N) = bill N (A88N04.three N) :=
  sum_sdiff (show Reduce88.survivor N ⊆ A88N04.three N from sdiff_subset)

theorem quartic_sub (_hn : threshold ≤ N) : C86N04.four N ⊆ other N := by
  intro p hp
  obtain ⟨ht,hb,h4⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_filter.mp ht
  have hn3 : p ∉ A88N04.three N := by intro h; have := (mem_filter.mp h).2; omega
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hl).1,hb,by omega⟩,
    fun h => hn3 (mem_sdiff.mp (mem_filter.mp h).1).1⟩,fun h => hn3 (mem_sdiff.mp h).1⟩

theorem four_rebate (hn : threshold ≤ N) (he : Even N) :
    bill N (C86N04.four N) ≤ 0.089 * (other N).card + 0.0370957475 * H N := by
  have h : bill N (C86N04.four N) ≤ 0.178 * (C86N04.four N).card := by
    rw [bill,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨ht,hb,_⟩ := mem_filter.mp hp
    have hf := (mem_filter.mp (mem_filter.mp ht).1).1
    have heq := A85N11.adjusted_eq hf hn
    have hu := (mem_filter.mp ht).2
    rw [hits,hb,show u N p = 0 by omega] at heq
    norm_num [Nat.choose] at heq
    rw [C86N02.raw_split hn hf] at heq
    have hd : C86N02.debit N p = 0 := by
      have hh : (C86N02.marks N p).card = 0 := (Article169.A81N07.mid_cnt hn p).trans (by omega)
      rw [C86N02.debit,card_eq_zero.mp hh,sum_empty]
    have hl : 0 ≤ C86N02.latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    linarith only [heq,hd,hl,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3),
      Nat.cast_nonneg (α:=ℝ) (u N p)]
  linarith only [h,A88N04.quartic hn he,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (quartic_sub hn))]

set_option maxHeartbeats 120000000 in
theorem low_num : A88N15.grid lowQuote ≤ 606854743 := by decide +kernel

theorem low_bill (hn : threshold ≤ N) (he : Even N) :
    bill N (low N) ≤ 0.089 * (low N).card + 0.004855819544897607 * H N := by
  have h : (A88N15.grid lowQuote:ℝ) ≤ 606854743 := by exact_mod_cast low_num
  linarith only [low_grid hn he,mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le,
    P13.hpos (above hn)]

def retained (N : ℕ) := unmarked N + A88N19.exterior N + Balance87.credit N +
  0.089 * (∑ p ∈ stage N \ free N, (b N p:ℝ))

theorem retained_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ retained N := by
  have hu : 0 ≤ unmarked N := sum_nonneg fun _ _ => le_max_right _ _
  have hx : 0 ≤ A88N19.exterior N := add_nonneg
    (A88N08.outside_nn hn)
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))
  exact add_nonneg (add_nonneg (add_nonneg hu hx) (Balance87.credit_nn hn he))
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _))

theorem all_three (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N04.three N) - Panel87.credit N + retained N + 0.089 * (other N).card ≤
    bill N (A88N10.target N) + 0.368508344759086861 * H N := by
  have h := survivor hn he
  rw [Bill88.net,Bill88.reserve] at h
  unfold retained
  linarith only [h,idle_split hn,complementary N,low_bill hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N04.three N) - Panel87.credit N + bill N (C86N04.four N) + retained N ≤
    bill N (A88N10.target N) + 0.405604092259086861 * H N := by
  linarith only [all_three hn he,four_rebate hn he]

theorem net (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + retained N ≤ 0.803105292259086861 * H N := by
  have hx : Panel87.remaining N \ C86N04.four N ⊆ A88N04.three N := by
    intro p hp
    obtain ⟨hr,hf⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hu,h⟩ := Panel87.shape hn hr
    refine mem_filter.mpr ⟨hr,?_⟩
    rcases h with h|⟨hb,h|h⟩
    · exact h.2.1
    · exact h
    exact (hf (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,h.1⟩)).elim
  have hv : bill N (Panel87.remaining N \ C86N04.four N) ≤ bill N (A88N04.three N) :=
    sum_le_sum_of_subset_of_nonneg hx fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold Close87.net
  linarith only [joint hn he,hv,Cut87.cut N (Panel87.remaining N) (C86N04.four N)
    (filter_subset _ _),A88N10.zero_bill hn he]

theorem left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + retained N ≤ 0.869857988145486861 * H N := by
  linarith only [joint hn he,Reduce88.separate hn he,A88N10.central hn he,A88N10.zero_bill hn he]

#print axioms low_num
#print axioms low_bill
#print axioms retained_nn
#print axioms all_three
#print axioms joint
#print axioms net
#print axioms left
end Article169.B89N15
