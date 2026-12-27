import Middle76

/-! Additional ordered-positive strips to the right of 0.216.
The grid certifies a separate price for each increment. We keep the
nonprime quotient refund and sum the two-prime errors only once. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A77N14
open Finset Filter Sift Anchor57 Charge55 R70A01 Panel74 GoldbachBelowTwo.Sieve
open private Article169.Side75A04.mean from Side75A04
open private Article169.Side75A18.pair from Side75A18
open private Article169.BN15.param Article169.BN15.local_pos from Route58.N15
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BM15.discrepancy from Route57.M15
open private Article169.R64A03.price_pair from R64A03
open private Article169.A76N11.anchorMean from A76N11
open private Article169.B76N08.bend Article169.B76N08.curve Article169.B76N08.bendR
  Article169.B76N08.range_r Article169.B76N08.U from B76N08
attribute [local irreducible] Mertens52.eps
variable {N r q i : ℕ} {z : ℕ × ℕ} {a b : ℝ}

private def poly (t : ℚ) := t+t^2/2+t^3/3+t^4/4+t^5/5+t^6/6
private def lo (a b : ℚ) := poly (1-a/b) - (1-a/b)^7/(1-(1-a/b))
private def hi (a b : ℚ) := poly (1-a/b) + (1-a/b)^7/(1-(1-a/b))
private def width (a b : ℚ) := hi a b + 1/10^12
private def mean (a b : ℚ) := b-a+1/10^12 - a*(lo a b-2/10^12)

private theorem logs {s t : ℚ} (hs : 0 < (s:ℝ)) (hst : (s:ℝ) ≤ t) :
    (lo s t : ℝ) ≤ Real.log ((t:ℝ)/s) ∧ Real.log ((t:ℝ)/s) ≤ (hi s t : ℝ) := by
  have ht := hs.trans_le hst
  have ha := sub_nonneg.mpr ((div_le_one ht).mpr hst)
  have h := Real.abs_log_sub_add_sum_range_le
    (show |1-(s:ℝ)/t| < 1 by rw [abs_of_nonneg ha]; linarith only [div_pos hs ht]) 6
  rw [abs_of_nonneg ha,sub_sub_cancel,Real.log_div hs.ne' ht.ne',abs_le] at h
  rw [Real.log_div ht.ne' hs.ne']
  unfold lo hi poly
  push_cast
  rw [sub_sub_cancel]
  norm_num [sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

def edge (i : ℕ) : ℚ :=
  ([0.216, 0.21975, 0.22475, 0.22975, 0.2355, 0.238, 0.24125, 0.2485, 0.25575, 0.26275, 0.2706875, 0.278625, 0.2865625, 0.2945] : List ℚ).getD i 0
def price (i : ℕ) : ℚ :=
  ([0, 0.025112821617, 0.060219045082, 0.097234335244, 0.142257181619, 0.162675225609, 0.190012436466, 0.254375100357, 0.323651062119, 0.395561112154, 0.483614509663, 0.579272372194, 0.683407540092, 0.797090406015] : List ℚ).getD i 0
private def ca (i : ℕ) : ℚ :=
  ([0.52511721509, 0.55803145666, 0.60395839217, 0.65239339277, 0.71146956849, 0.73836666138, 0.77450441975, 0.86026922112, 0.95394907700, 1.05298459996, 1.17708206009, 1.31585486161, 1.47206978296] : List ℚ).getD i 0
private def cb (i : ℕ) : ℚ :=
  ([7.01759646340, 7.26725859516, 7.62925712406, 8.02836184421, 8.53946470191, 8.78109138056, 9.11458592879, 9.94706917804, 10.92318307952, 12.03223761198, 13.53604724446, 15.37138687771, 17.63666597281] : List ℚ).getD i 0
private def cc (i : ℕ) : ℚ :=
  ([8.77713108565, 9.18538710185, 9.68700011985, 10.27411751648, 10.75883715776, 11.11931026740, 11.82962777522, 12.92135943214, 14.14793185171, 15.63432568510, 17.48318759308, 19.68062001267, 22.32012124782] : List ℚ).getD i 0
private def cd (i : ℕ) : ℚ :=
  ([66.57656846909, 72.39970577994, 79.82094403029, 88.88745351251, 96.65067146007, 102.61370714879, 114.82527575841, 134.63640020357, 158.43636178078, 189.45633165065, 231.22389080345, 285.38949229597, 356.80513812260] : List ℚ).getD i 0
private def cl (i : ℕ) : ℚ :=
  ([21.649, 23.665, 26.633, 29.965, 34.324, 36.419, 39.348, 46.836, 55.930, 66.653, 81.822, 101.254, 126.532] : List ℚ).getD i 0
private def cm (i : ℕ) : ℚ :=
  ([44.584, 47.563, 51.494, 56.106, 60.658, 63.587, 68.930, 78.612, 90.047, 104.147, 122.965, 146.605, 176.716] : List ℚ).getD i 0

private def coeff (i : ℕ) : ℚ :=
  let a := edge i
  let b := edge (i+1)
  ca i * (0.187682164 * width a b) +
    (cb i - 3*0.004492*cl i) * (0.001633444077 * width a b) +
    (cc i - (b-a)/2*cm i) * (0.187682164 * mean a b) +
    cd i * (0.001633444077 * mean a b) +
    2*0.004492*cl i * (0.001397631 * width a b) +
    (b-a)*cm i * (0.187682164 * mean ((a+b)/2) b)

private def gap (i : ℕ) (x y : ℚ) :=
  (ca i + cb i*x + cc i*y + cd i*x*y) * (0.265032+x) * (0.412867-edge i-x-y) -
    0.310059879 * (0.087032+x+(edge i+y)-161/750)

private theorem cert : ∀ i ∈ range 13,
    0.216 ≤ edge i ∧ edge i < edge (i+1) ∧ edge (i+1) ≤ 0.2945 ∧
    0 ≤ ca i ∧ 3*0.004492*cl i ≤ cb i ∧ (edge (i+1)-edge i)/2*cm i ≤ cc i ∧
    0 ≤ cd i ∧ 0 ≤ cl i ∧ 0 ≤ cm i ∧
    cl i*0.265032*(0.412867-edge i) ≤ ca i + cb i*(edge i-0.129867) ∧
    cm i*(0.412867-edge i) ≤ cc i ∧
    0 ≤ gap i 0 0 ∧ 0 ≤ gap i 0.017968 0 ∧
    0 ≤ gap i 0 (edge (i+1)-edge i) ∧ 0 ≤ gap i 0.017968 (edge (i+1)-edge i) ∧
    0 ≤ coeff i ∧ 12.902339539813 * coeff i ≤ price (i+1)-price i := by decide +kernel

private theorem bounds (hi : i < 13) :
    0.216 ≤ (edge i:ℝ) ∧ (edge i:ℝ) < edge (i+1) ∧ (edge (i+1):ℝ) ≤ 0.2945 := by
  obtain ⟨h,j,k,_⟩ := cert i (mem_range.mpr hi)
  have u := (Rat.cast_le (K:=ℝ)).mpr h
  have v := (Rat.cast_le (K:=ℝ)).mpr k
  push_cast at u v
  exact ⟨u,Rat.cast_lt.mpr j,v⟩

private def diff (i : ℕ) (x y : ℝ) :=
  ((ca i:ℝ) + cb i*x + cc i*y + (cd i:ℝ)*x*y) * (0.265032+x) * (0.412867-edge i-x-y) -
    0.310059879 * (0.087032+x+((edge i:ℝ)+y)-161/750)

private def Q (i : ℕ) (x y u v : ℝ) :=
  (ca i:ℝ) + ((cb i:ℝ)-3*0.004492*cl i)*x +
    ((cc i:ℝ)-((edge (i+1):ℝ)-edge i)/2*cm i)*y + (cd i:ℝ)*x*y +
    2*0.004492*(cl i:ℝ)*Article169.B76N08.bend 0.087032 0.004492 u +
    ((edge (i+1):ℝ)-edge i)*(cm i:ℝ)*max 0 (v-((edge i:ℝ)+edge (i+1))/2)

private theorem lift_gap {x y : ℚ} (h : 0 ≤ gap i x y) : 0 ≤ diff i x y := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  unfold gap at hh
  push_cast at hh
  exact hh

private theorem along {x y : ℝ} (hi : i < 13) (hx : 0 ≤ x) (hu : x ≤ 0.017968) (hy : 0 ≤ y)
    (hl : 0 ≤ diff i 0 y) (hr : 0 ≤ diff i 0.017968 y) :
    (cl i:ℝ) * (x*(0.017968-x)) * (0.265032+x) * (0.412867-edge i-x-y) ≤ diff i x y := by
  obtain ⟨_,_,_,_,hB,hC,hD,hL,hM,hp,_⟩ := cert i (mem_range.mpr hi)
  have cast {u v : ℚ} (h : u ≤ v) := (Rat.cast_le (K:=ℝ)).mpr h
  replace hB := cast hB
  replace hC := cast hC
  replace hD := cast hD
  replace hL := cast hL
  replace hM := cast hM
  replace hp := cast hp
  push_cast at hB hC hD hL hM hp
  obtain ⟨ha,hab,_⟩ := bounds hi
  have hB' : 0 ≤ (cb i:ℝ) := le_trans (by positivity) hB
  have hC' : 0 ≤ (cc i:ℝ) := le_trans (by have := sub_pos.mpr hab; positivity) hC
  have h1 : (0.265032+x)*(0.412867-(edge i:ℝ)-x-y) ≤ 0.265032*(0.412867-(edge i:ℝ)) := by
    nlinarith only [hx,hy,mul_nonneg hx hy,sq_nonneg x,
      mul_le_mul_of_nonneg_right ha hx]
  have p : (cl i:ℝ)*(0.265032+x)*(0.412867-edge i-x-y) ≤ (ca i:ℝ) + cc i*y +
      ((cb i:ℝ)+(cd i:ℝ)*y)*((edge i:ℝ)-0.129867+y+x) := by
    have h := mul_le_mul_of_nonneg_left h1 hL
    linarith only [h,hp,mul_nonneg hC' hy,mul_nonneg hB' hy,mul_nonneg hB' hx,
      mul_nonneg (mul_nonneg hD hy) (by linarith only [ha,hy,hx] :
        0 ≤ (edge i:ℝ)-0.129867+y+x)]
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hl) (mul_nonneg hx hr)
  have hh := mul_le_mul_of_nonneg_left p (mul_nonneg hx (sub_nonneg.mpr hu))
  unfold diff at h ⊢
  linarith only [h,hh]

private theorem half {v : ℝ} (ha : a ≤ v) (hb : v ≤ b) :
    (b-a)/2*(v-a) - (b-a)*max 0 (v-(a+b)/2) ≤ (v-a)*(b-v) := by
  rcases le_total v ((a+b)/2) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  rw [max_eq_right (sub_nonneg.mpr h)]
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]

private theorem major {u v : ℝ} (hi : i < 13) (hl : 0.087032 ≤ u) (hu : u ≤ 0.105)
    (ha : (edge i:ℝ) ≤ v) (hv : v ≤ edge (i+1)) :
    (u+v-161/750)/(0.178+u) * (0.310059879/(0.499899-(u+v))) ≤
      Q i (u-0.087032) (v-edge i) u v := by
  obtain ⟨hlo,hab,hhi⟩ := bounds hi
  obtain ⟨_,_,_,_,_,_,hd,hL,hM,_,hm,h1,h2,h3,h4,_⟩ := cert i (mem_range.mpr hi)
  replace h1 := lift_gap h1
  replace h2 := lift_gap h2
  replace h3 := lift_gap h3
  replace h4 := lift_gap h4
  replace hL := (Rat.cast_le (K:=ℝ)).mpr hL
  replace hM := (Rat.cast_le (K:=ℝ)).mpr hM
  replace hd := (Rat.cast_le (K:=ℝ)).mpr hd
  replace hm := (Rat.cast_le (K:=ℝ)).mpr hm
  push_cast at h1 h2 h3 h4 hL hM hd hm
  have hx := sub_nonneg.mpr hl
  have hu' : u-0.087032 ≤ 0.017968 := by linarith only [hu]
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (along hi hx hu' le_rfl h1 h2) (sub_nonneg.mpr hv))
    (mul_le_mul_of_nonneg_left (along hi hx hu' (sub_nonneg.mpr hab.le) h3 h4) (sub_nonneg.mpr ha))
  have hp : 0 ≤ (0.178+u)*(0.499899-(u+v)) :=
    mul_nonneg (by linarith only [hl]) (by linarith only [hu,hv,hhi])
  have cx := mul_le_mul_of_nonneg_right (Article169.B76N08.curve (by norm_num : (0:ℝ) ≤ 0.004492)
    hl (by linarith only [hu])) (mul_nonneg hL hp)
  have cy := mul_le_mul_of_nonneg_right (half ha hv) (mul_nonneg hM hp)
  have hh : (cm i:ℝ)*(0.499899-(u+v)) ≤ (cc i:ℝ) + cd i*(u-0.087032) := by
    linarith only [hm,mul_nonneg hd hx,mul_le_mul_of_nonneg_left
      (show 0.499899-(u+v) ≤ 0.412867-(edge i:ℝ) by linarith only [hl,ha]) hM]
  have he := mul_le_mul_of_nonneg_left hh (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hv)) (by linarith only [hl] : 0 ≤ 0.178+u))
  have hk : ((cl i:ℝ)*((u-0.087032)*(0.105-u)) + (cm i:ℝ)*((v-edge i)*((edge (i+1):ℝ)-v))) *
      ((0.178+u)*(0.499899-(u+v))) ≤ diff i (u-0.087032) (v-edge i) := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp
    unfold diff at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab.le)]
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos (by linarith only [hl]) (by linarith only [hu,hv,hhi]))]
  unfold Q
  unfold diff at hk
  linarith only [hk,cx,cy]

def strip (N : ℕ) (a b : ℝ) := (panel N).filter fun z =>
  a ≤ V04.size N z.2 ∧ V04.size N z.2 < b

def ordered (N : ℕ) (a b : ℝ) :=
  ∑ z ∈ strip N a b, residue N z * BP03.orderedActual N z

def missed (N : ℕ) (a b : ℝ) :=
  ∑ z ∈ strip N a b, residue N z * (Anchor57.actual N z - BP03.orderedActual N z)

def paidError (N : ℕ) (a b : ℝ) :=
  ∑ z ∈ strip N a b, residue N z * Article169.BM15.discrepancy N {z.1,z.2}

def net (N : ℕ) (a b : ℝ) :=
  ∑ z ∈ strip N a b, (residue N z * Anchor57.actual N z -
    residue N z * Article169.BM15.discrepancy N {z.1,z.2})

theorem net_eq (N : ℕ) (a b : ℝ) :
    net N a b = ordered N a b + missed N a b - paidError N a b := by
  rw [net,ordered,missed,paidError,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun z _ ↦ by ring

theorem missed_nonneg (N : ℕ) (a b : ℝ) : 0 ≤ missed N a b :=
  sum_nonneg fun z _ ↦ mul_nonneg (le_max_left _ _) (sub_nonneg.mpr
    ((BP03.orderedActual_le_primeActual N z).trans (BP03.primeActual_le_actual N z)))

private def sides (N : ℕ) (a b : ℝ) := (G19.late N).filter fun q =>
  a ≤ V04.size N q ∧ V04.size N q < b
private def rect (N : ℕ) (a b : ℝ) := J12a.band N 0 ×ˢ sides N a b

private theorem label (hn : threshold ≤ N) (ha : 0.1953125 ≤ a) (hb : b ≤ 0.2945)
    (hz : z ∈ strip N a b) : ∃ i, i < 16 ∧ z ∈ pairs N i := by
  obtain ⟨hp,hl,hu⟩ := mem_filter.mp hz
  by_cases ha8 : V04.size N z.2 < 0.19825
  · refine ⟨8,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  by_cases ha9 : V04.size N z.2 < 0.2015
  · refine ⟨9,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  by_cases h0 : V04.size N z.2 < 0.21975
  · refine ⟨10,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  by_cases h1 : V04.size N z.2 < 0.22975
  · refine ⟨11,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  by_cases h2 : V04.size N z.2 < 0.24125
  · refine ⟨12,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  by_cases h3 : V04.size N z.2 < 0.25575
  · refine ⟨13,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  by_cases h4 : V04.size N z.2 < 0.26275
  · refine ⟨14,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
      norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith
  refine ⟨15,by decide,Article169.Side75A18.pair hn hp (by decide) ?_ ?_⟩ <;>
    norm_num [Range52.edge,Tables.edges,List.getD] <;> linarith

private theorem sub (hn : threshold ≤ N) (ha : 0.1953125 ≤ a) (hb : b ≤ 0.2945) :
    strip N a b ⊆ rect N a b := by
  intro z hz
  obtain ⟨i,hi,hm⟩ := label hn ha hb hz
  obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hm).1
  exact mem_product.mpr ⟨hr,mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hz).2⟩⟩

private theorem qpos (hn : threshold ≤ N) (h : q ∈ sides N a b) :
    0 ≤ Z13.a q := div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (Prime55.facts hn (mem_filter.mp h).1).1.one_le))

private def dx (N r : ℕ) := max 0 (V04.size N r - 0.087032)
private def dy (N : ℕ) (a : ℝ) (q : ℕ) := max 0 (V04.size N q - a)
private def term (N i : ℕ) (z : ℕ × ℕ) :=
  Q i (dx N z.1) (dy N (edge i) z.2) (V04.size N z.1) (V04.size N z.2) * Z13.a z.1 * Z13.a z.2

def supFee (b : ℝ) := (0.105+b-161/750)/0.283

private theorem payment (hlo : 0.216 ≤ a) (hhi : b ≤ 0.2945) (hz : z ∈ rect N a b) :
    residue N z = (V04.size N z.1 + V04.size N z.2 - 161/750) / (0.178 + V04.size N z.1) ∧
    0 < residue N z ∧ residue N z ≤ supFee b := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hl,hu⟩ := Article169.B76N08.range_r hr
  obtain ⟨_,ha,hv⟩ := mem_filter.mp hq
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [hl]
  have hnq : V04.size N z.2 ≤ 0.2945 := hv.le.trans hhi
  have hp : R70A04.price N z = (0.2945/3)/(0.178+V04.size N z.1) := by
    unfold R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (sub_nonpos.mpr hnq),max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),sub_zero]
  have eq : residue N z = (V04.size N z.1 + V04.size N z.2 - 161/750) / (0.178 + V04.size N z.1) := by
    change max 0 (R70A01.fee N z - R70A04.price N z) = _
    rw [R70A01.fee,hp,← sub_div]
    unfold BN11.price Base57.pay Base57.y
    rw [max_eq_right (sub_nonneg.mpr hnq),max_eq_right
      (div_nonneg (by linarith only [hl,ha,hlo]) hd.le)]
    ring
  refine ⟨eq,?_⟩
  rw [eq,supFee,div_le_div_iff₀ hd (by norm_num)]
  refine ⟨div_pos (by linarith only [hl,ha,hlo]) hd,?_⟩
  linarith only [hv,mul_nonneg (sub_nonneg.mpr hu.le)
    (by linarith only [hhi] : 0 ≤ 0.178 + 161/750 - b)]

private theorem factor (hn : threshold ≤ N) (hlo : 0.216 ≤ a) (hhi : b ≤ 0.2945) (hr : r ∈ J12a.band N 0)
    (hq : q ∈ sides N a b) :
    BN15.actual N r q ≤ 0.310059879 / (0.499899 - (V04.size N r + V04.size N q)) := by
  let u := 0.499899 - (V04.size N r + V04.size N q)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := Real.log_pos hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hq).1).1.pos
  obtain ⟨ha,hb⟩ := BM19.band_size hr
  obtain ⟨hc,hd⟩ := (mem_filter.mp hq).2
  unfold ordinary at ha
  have hu : ordinary ≤ u := by unfold u ordinary; linarith only [hb,hd,hhi]
  have hu0 : 0 < u := by unfold u; linarith only [hb,hd,hhi]
  have hu1 : u*11.49 ≤ 3 := by unfold u; linarith only [ha,hc,hlo]
  have hm : (N:ℝ)^u = (N:ℝ)^(0.499899:ℝ) / ((r:ℝ)*q) := by
    rw [show u = 0.499899 - (Real.log r/Real.log N + Real.log q/Real.log N) by rfl,
      Real.rpow_sub h0, Real.rpow_add h0, Real.rpow_def_of_pos h0 (Real.log r/Real.log N),
      Real.rpow_def_of_pos h0 (Real.log q/Real.log N),
      mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hl.ne',Real.exp_log hr0,Real.exp_log hq0]
  rw [BN15.actual,← hm,Article169.BN15.param hn hu,
    buchstabF_on_zero_three _ (by positivity) hu1]
  change _ ≤ 0.310059879 / u
  refine le_trans (add_le_add le_rfl Article169.BP08.eps_le) ?_
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity : 0 < u*11.49),sub_mul,
    ← mul_assoc,div_mul_cancel₀ _ hu0.ne']
  linarith only [BD07.constant_upper,hu1]


private theorem point (hi : i < 13) (hz : z ∈ rect N (edge i) (edge (i+1))) :
    residue N z * (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) ≤
      Q i (dx N z.1) (dy N (edge i) z.2) (V04.size N z.1) (V04.size N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hl,hu⟩ := Article169.B76N08.range_r hr
  obtain ⟨_,ha,hv⟩ := mem_filter.mp hq
  obtain ⟨hlo,_,hhi⟩ := bounds hi
  rw [(payment hlo hhi hz).1,dx,dy,max_eq_right (sub_nonneg.mpr hl),max_eq_right (sub_nonneg.mpr ha)]
  exact major hi hl hu.le ha hv.le

private theorem sieve (hn : threshold ≤ N) (he : Even N) (hi : i < 13) :
    net N (edge i) (edge (i+1)) ≤ BE11.base N *
      (∑ z ∈ rect N (edge i) (edge (i+1)), term N i z) := by
  obtain ⟨hlo,_,hhi⟩ := bounds hi
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (b := BE11.base N * (∑ z ∈ strip N (edge i) (edge (i+1)), term N i z))
    ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (sub hn ((by norm_num : (0.1953125:ℝ) ≤ 0.216).trans hlo) hhi) ?_) hb)
  · rw [net,mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [sub_le_iff_le_add]
    have hm := sub hn ((by norm_num : (0.1953125:ℝ) ≤ 0.216).trans hlo) hhi hz
    obtain ⟨hr,hq⟩ := mem_product.mp hm
    have hne := (mem_filter.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
    have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
    have pq := (Prime55.facts hn (mem_filter.mp hq).1).1
    have hlev : Kernel53.factor true N ordinary (BE07.radius N {z.1,z.2}) ≤
        BN15.actual N z.1 z.2 := by
      rw [BE07.radius,modulus,prod_pair hne,Nat.cast_mul]
      exact le_rfl
    have ha : Anchor57.actual N z ≤
        Ideal53.price true N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N) +
          Article169.BM15.discrepancy N {z.1,z.2} := by
      refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
        (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).2.trans ?_
      rw [add_comm,← sub_le_iff_le_add]
      exact le_abs_self _
    have hp := Article169.R64A03.price_pair he pr pq hne hlev
    refine (mul_le_mul_of_nonneg_left (ha.trans (add_le_add hp le_rfl))
      (payment hlo hhi hm).2.1.le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (factor hn hlo hhi hr hq) (payment hlo hhi hm).2.1.le).trans (point hi hm)) (Article169.BN15.local_pos hn hr))
      (qpos hn hq)) hb
    exact le_trans (le_of_eq (by unfold Z13.a; ring)) h
  · intro z hz _
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    refine mul_nonneg (mul_nonneg ?_ (Article169.BN15.local_pos hn hr)) (qpos hn hq)
    refine le_trans (mul_nonneg (payment hlo hhi hz).2.1.le (div_nonneg (by norm_num) ?_)) (point hi hz)
    linarith only [(Article169.B76N08.range_r hr).2,hhi,(mem_filter.mp hq).2.2]


def error (N : ℕ) (a b : ℝ) := ∑ z ∈ strip N a b, Article169.BM15.discrepancy N {z.1,z.2}

theorem shared_error (hn : threshold ≤ N) (he : Even N) (ha0 : 0.1953125 ≤ a) (hb0 : b ≤ 0.2945) :
    error N a b ≤ 3 * totalErr N := by
  let f := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hi : Set.InjOn f ↑(strip N a b) := by
    intro x hx y hy eq
    have first : ∀ x ∈ strip N a b, ∀ y ∈ strip N a b, f x = f y → x.1 = y.1 := by
      intro z hz w hw e
      have h : z.1 ∈ f w := e ▸ (show z.1 ∈ f z by simp [f])
      rcases mem_insert.mp h with h|h
      · exact h
      have ha := (Article169.B76N08.range_r (mem_product.mp (sub hn ha0 hb0 hz)).1).2
      rw [mem_singleton.mp h] at ha
      linarith only [ha,ha0,(mem_filter.mp hw).2.1]
    refine Prod.ext (first x hx y hy eq) ?_
    have h : x.2 ∈ f y := eq ▸ (show x.2 ∈ f x by simp [f])
    rcases mem_insert.mp h with h|h
    · have ha := (Article169.B76N08.range_r (mem_product.mp (sub hn ha0 hb0 hy)).1).2
      rw [← h] at ha
      linarith only [ha,ha0,(mem_filter.mp (show x ∈ strip N a b from hx)).2.1]
    exact mem_singleton.mp h
  have hb : ∀ t ∈ (strip N a b).image f, ∃ i, i < 16 ∧ t ∈ bag N i := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,h⟩ := label hn ha0 hb0 hx
    exact ⟨i,hi,mem_image.mpr ⟨x,h,rfl⟩⟩
  have hh : (∑ t ∈ (strip N a b).image f, Article169.BM15.discrepancy N t) ≤
      (1+2) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num)
      (fun _ _ ↦ BL04.beta hn he _)
    · intro t ht
      obtain ⟨i,hi,h⟩ := hb t ht
      exact ⟨[0,i],BM06.eligible hn hi h⟩
    · intro t ht
      obtain ⟨i,hi,h⟩ := hb t ht
      exact BM15.support hn hi h
  rw [sum_image hi,show (1:ℝ)+2 = 3 by norm_num] at hh
  exact hh



private def W (N : ℕ) := ∑ r ∈ J12a.band N 0, Z13.a r
private def X (N : ℕ) := ∑ r ∈ J12a.band N 0, dx N r * Z13.a r
private def V (N i : ℕ) := ∑ q ∈ sides N (edge i) (edge (i+1)), Z13.a q
private def Y (N i : ℕ) (s : ℝ) := ∑ q ∈ sides N (edge i) (edge (i+1)), dy N s q * Z13.a q

private theorem integrate (N i : ℕ) :
    (∑ z ∈ rect N (edge i) (edge (i+1)), term N i z) =
      (ca i:ℝ) * (W N * V N i) +
      ((cb i:ℝ)-3*0.004492*cl i) * (X N * V N i) +
      ((cc i:ℝ)-((edge (i+1):ℝ)-edge i)/2*cm i) * (W N * Y N i (edge i)) +
      (cd i:ℝ) * (X N * Y N i (edge i)) +
      2*0.004492*(cl i:ℝ) * (Article169.B76N08.U N * V N i) +
      ((edge (i+1):ℝ)-edge i)*(cm i:ℝ) * (W N * Y N i (((edge i:ℝ)+edge (i+1))/2)) := by
  unfold rect W X V Y Article169.B76N08.U
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun q _ ↦ ?_
  unfold term Q dy
  ring

private theorem sideWidth (hn : threshold ≤ N) (hi : i < 13) :
    V N i ≤ (width (edge i) (edge (i+1)):ℝ) := by
  obtain ⟨hl,hu,_⟩ := bounds hi
  have hs : sides N (edge i) (edge (i+1)) ⊆ G19.late N := filter_subset _ _
  have h0 : 0 < (edge i:ℝ) := by linarith only [hl]
  refine le_trans (BE08.reciprocal hn h0 hu.le hs ?_) ?_
  · intro q hq
    have hn' : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hn'
    have hr' : (0:ℝ) < q := by exact_mod_cast (Prime55.facts hn (hs hq)).1.pos
    obtain ⟨ha,hb⟩ := (mem_filter.mp hq).2
    rw [Cut.z,Cut.z,Nat.ceil_le,Nat.lt_ceil,
      ← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 _) hr',
      ← Real.log_lt_log_iff hr' (Real.rpow_pos_of_pos h0 _),Real.log_rpow h0,Real.log_rpow h0]
    exact ⟨(le_div_iff₀ (Real.log_pos hn')).mp ha,(div_lt_iff₀ (Real.log_pos hn')).mp hb⟩
  · unfold width
    push_cast
    exact add_le_add (logs h0 hu.le).2 le_rfl

private theorem sideMean (hn : threshold ≤ N) (hi : i < 13) {s : ℚ}
    (hs : 0.01 ≤ (s:ℝ)) (ht : (s:ℝ) ≤ edge (i+1)) :
    Y N i s ≤ (mean s (edge (i+1)):ℝ) := by
  have h := Article169.Side75A04.mean hn hs ht (by linarith only [(bounds hi).2.2])
    (S := sides N (edge i) (edge (i+1))) (fun _ hq ↦ ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2⟩)
  unfold mean
  push_cast
  have hh : 0 < (s:ℝ) := by linarith only [hs]
  exact h.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (logs hh ht).1 le_rfl) hh.le))

private theorem estimate (hn : threshold ≤ N) (hi : i < 13) :
    (∑ z ∈ rect N (edge i) (edge (i+1)), term N i z) ≤ (coeff i:ℝ) := by
  obtain ⟨hl,hu,_⟩ := bounds hi
  have hw : W N ≤ 0.187682164 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans_eq
      (by norm_num [BL09.width,List.getD])
  have hx : X N ≤ 0.001633444077 := Article169.A76N11.anchorMean hn true
  have hv : 0 ≤ V N i := sum_nonneg fun _ hq ↦ qpos hn hq
  have hy (s : ℝ) : 0 ≤ Y N i s :=
    sum_nonneg fun _ hq ↦ mul_nonneg (le_max_left _ _) (qpos hn hq)
  have hv' := sideWidth hn hi
  have hy' := sideMean hn hi (s := edge i) (by linarith only [hl]) hu.le
  have hz := sideMean hn hi (s := (edge i+edge (i+1))/2)
    (by push_cast; linarith only [hl,hu]) (by push_cast; linarith only [hu])
  push_cast at hz
  obtain ⟨_,_,_,hA,hB,hC,hD,hL,hM,_⟩ := cert i (mem_range.mpr hi)
  have cast {u v : ℚ} (h : u ≤ v) := (Rat.cast_le (K:=ℝ)).mpr h
  replace hA := cast hA
  replace hB := cast hB
  replace hC := cast hC
  replace hD := cast hD
  replace hL := cast hL
  replace hM := cast hM
  push_cast at hA hB hC hD hL hM
  rw [integrate]
  unfold coeff
  push_cast
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul hw hv' hv (by norm_num)) hA)
    (mul_le_mul_of_nonneg_left (mul_le_mul hx hv' hv (by norm_num)) (sub_nonneg.mpr hB)))
    (mul_le_mul_of_nonneg_left (mul_le_mul hw hy' (hy _) (by norm_num)) (sub_nonneg.mpr hC)))
    (mul_le_mul_of_nonneg_left (mul_le_mul hx hy' (hy _) (by norm_num)) hD))
    (mul_le_mul_of_nonneg_left (mul_le_mul (Article169.B76N08.bendR hn) hv' hv (by norm_num))
       (by positivity)))
    (mul_le_mul_of_nonneg_left (mul_le_mul hw hz (hy _) (by norm_num))
      (mul_nonneg (sub_nonneg.mpr hu.le) hM))

theorem cell (hn : threshold ≤ N) (he : Even N) (hi : i < 13) :
    net N (edge i) (edge (i+1)) ≤ ((price (i+1):ℝ)-price i) * H N := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h0,hc⟩ := cert i (mem_range.mpr hi)
  replace h0 := (Rat.cast_le (K:=ℝ)).mpr h0
  replace hc := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at h0 hc
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  refine (sieve hn he hi).trans ((mul_le_mul_of_nonneg_left (estimate hn hi) hb).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hs h0,mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le]

variable {j k : ℕ} {c : ℝ}

theorem split (N : ℕ) (f : ℕ × ℕ → ℝ) (h : a ≤ b) (h' : b ≤ c) :
    (∑ z ∈ strip N a c, f z) = (∑ z ∈ strip N a b, f z) + ∑ z ∈ strip N b c, f z := by
  unfold strip
  rw [← sum_filter_add_sum_filter_not _ (fun z => V04.size N z.2 < b),
    filter_filter,filter_filter]
  refine congrArg₂ (· + ·) (sum_congr ?_ (fun _ _ => rfl)) (sum_congr ?_ (fun _ _ => rfl))
  · ext z
    simp only [mem_filter]
    exact ⟨fun t => ⟨t.1,t.2.1.1,t.2.2⟩, fun t => ⟨t.1,⟨t.2.1,t.2.2.trans_le h'⟩,t.2.2⟩⟩
  · ext z
    simp only [mem_filter,not_lt]
    exact ⟨fun t => ⟨t.1,t.2.2,t.2.1.2⟩, fun t => ⟨t.1,⟨h.trans t.2.1,t.2.2⟩,t.2.1⟩⟩

theorem edge_mono (hj : j ≤ k) (hk : k ≤ 13) : (edge j:ℝ) ≤ edge k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (bounds (show k < 13 by omega)).2.1.le

theorem edge_range (hk : k ≤ 13) : 0.216 ≤ (edge k:ℝ) ∧ (edge k:ℝ) ≤ 0.2945 := by
  have h := edge_mono (Nat.zero_le k) hk
  have hh := edge_mono hk le_rfl
  rw [show (edge 0:ℝ) = 0.216 by norm_num [edge,List.getD]] at h
  rw [show (edge 13:ℝ) = 0.2945 by norm_num [edge,List.getD]] at hh
  exact ⟨h,hh⟩

/-- Exact weighted discrepancy retained until the last addition of the bounds. -/
theorem net_bound (hn : threshold ≤ N) (he : Even N) (hj : j ≤ k) (hk : k ≤ 13) :
    net N (edge j) (edge k) ≤ ((price k:ℝ)-price j)*H N := by
  induction k, hj using Nat.le_induction with
  | base =>
    have h : strip N (edge j) (edge j) = ∅ := by
      ext z
      simp only [strip,mem_filter,notMem_empty,iff_false]
      exact fun t => t.2.2.not_ge t.2.1
    simp [net,h]
  | succ k hj ih =>
    have h := bounds (show k < 13 by omega)
    have hs : net N (edge j) (edge (k+1)) =
        net N (edge j) (edge k) + net N (edge k) (edge (k+1)) :=
      split N _ (edge_mono hj (by omega)) h.2.1.le
    rw [hs]
    linarith only [ih (by omega),cell hn he (show k < 13 by omega)]

theorem paid_le (hn : threshold ≤ N) (ha : 0.216 ≤ a) (hb : b ≤ 0.2945) :
    paidError N a b ≤ supFee b * error N a b := by
  rw [error,mul_sum]
  exact sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right
    (payment ha hb (sub hn (by linarith only [ha]) hb hz)).2.2 (abs_nonneg _)

theorem interval_upper (hn : threshold ≤ N) (he : Even N) (hj : j ≤ k) (hk : k ≤ 13) :
    ordered N (edge j) (edge k) + missed N (edge j) (edge k) ≤
      ((price k:ℝ)-price j)*H N + (3*supFee (edge k))*totalErr N := by
  have h := net_bound hn he hj hk
  rw [net_eq] at h
  have ha := (edge_range (hj.trans hk)).1
  obtain ⟨hl,hb⟩ := edge_range hk
  have h0 : 0 ≤ supFee (edge k) :=
    div_nonneg (by linarith only [hl]) (by norm_num)
  linarith only [h,paid_le hn ha hb,mul_le_mul_of_nonneg_left
    (shared_error hn he (by linarith only [ha] : 0.1953125 ≤ (edge j:ℝ)) hb) h0]

theorem prefix_net (hn : threshold ≤ N) (he : Even N) (hk : k ≤ 13) :
    ordered N 0.216 (edge k) + missed N 0.216 (edge k) ≤
      (price k:ℝ)*H N + paidError N 0.216 (edge k) := by
  have h := net_bound hn he (Nat.zero_le k) hk
  rw [net_eq,show (edge 0:ℝ) = 0.216 by norm_num [edge,List.getD],
    show (price 0:ℝ) = 0 by norm_num [price,List.getD],sub_zero] at h
  exact sub_le_iff_le_add.mp h

theorem joint_errors (hn : threshold ≤ N) (he : Even N) (hl : 0.216 ≤ b) (hb : b ≤ 0.2945) :
    409/566 * B76N08.error N + paidError N 0.216 b ≤ 1227/566 * totalErr N := by
  have h := shared_error hn he le_rfl hb
  have hs : error N 0.1953125 b = B76N08.error N + error N 0.216 b :=
    split N _ (by norm_num : (0.1953125:ℝ) ≤ 0.216) hl
  rw [hs] at h
  have hh : supFee b ≤ 409/566 := by rw [supFee,div_le_iff₀ (by norm_num)]; linarith only [hb]
  have h0 : 0 ≤ error N 0.216 b := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [h,paid_le hn (le_refl 0.216) hb,mul_le_mul_of_nonneg_right hh h0]

theorem cut22975 (hn : threshold ≤ N) (he : Even N) :
    ordered N 0.216 0.22975 + missed N 0.216 0.22975 ≤
      0.097234335244 * H N + (1441/1132)*totalErr N := by
  have h := interval_upper hn he (by decide : 0 ≤ 3) (by decide)
  norm_num [price,edge,List.getD,supFee] at h ⊢
  linarith only [h]

/-- The left adjacent strip has a larger joint fee than the new ordered
fee. Retain the unspent part of its existing error allowance. -/
def spare (N : ℕ) (b : ℝ) :=
  1227/566 * totalErr N - 409/566 * B76N08.error N - paidError N 0.216 b

theorem spare_nonneg (hn : threshold ≤ N) (he : Even N) (hl : 0.216 ≤ b) (hb : b ≤ 0.2945) :
    0 ≤ spare N b := by
  unfold spare
  linarith only [joint_errors hn he hl hb]

def region (N : ℕ) (b : ℝ) := (R70A01.panel N).filter fun z ↦
  ¬ V04.size N z.2 < b ∧ R70A01.level N z < 0.55249

def charge (N : ℕ) (b : ℝ) :=
  B76N08.outside N + (∑ z ∈ region N b, Panel74.residue N z * BP03.orderedActual N z) -
    Rank75.credit N - 0.10597 * Next75A15.singlePairs N - Next75A01.missed N 0.1345 -
    A76N11.missed N true - B76N03.missed N - B76N08.missed N - missed N 0.216 b - spare N b

theorem region_split (hl : 0.216 ≤ b) (hb : b ≤ 0.2945) :
    (Middle76.region N).filter (fun z => V04.size N z.2 < b) = strip N 0.216 b ∧
    (Middle76.region N).filter (fun z => ¬ V04.size N z.2 < b) = region N b := by
  constructor
  · ext z
    simp only [Middle76.region,strip,mem_filter,not_lt]
    refine ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,?_⟩
    rintro ⟨hz,ha,hu⟩
    have hr := (Article169.B76N08.range_r
      (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1).2
    exact ⟨⟨hz,ha,by unfold R70A01.level; linarith only [hr,hu,hb]⟩,hu⟩
  · ext z
    simp only [Middle76.region,region,mem_filter,not_lt]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,hl.trans h.2.1,h.2.2⟩,h.2.1⟩⟩

theorem charge_eq (N : ℕ) (hl : 0.216 ≤ b) (hb : b ≤ 0.2945) :
    Middle76.charge N = charge N b + ordered N 0.216 b + missed N 0.216 b + spare N b := by
  obtain ⟨h1,h2⟩ := region_split (N:=N) hl hb
  unfold Middle76.charge charge ordered
  rw [← sum_filter_add_sum_filter_not (Middle76.region N) (fun z => V04.size N z.2 < b),h1,h2]
  ring

theorem terminal (hn : threshold ≤ N) (he : Even N) (hl : 0.216 ≤ b) (hb : b ≤ 0.2945) :
    Next75A18.tailFrom N 0.216 ≤ ordered N 0.216 b +
      (∑ z ∈ region N b, Panel74.residue N z * BP03.orderedActual N z) +
      0.00000017077 * H N := by
  have hx : Next75A18.tailFrom N 0.216 ≤
      (∑ x ∈ Middle76.region N, Panel74.residue N x * BP03.orderedActual N x) +
        Side75A05.highTail N 0.55249 := by
    unfold Next75A18.tailFrom Middle76.region
    rw [← sum_filter_add_sum_filter_not _ (fun x => R70A01.level N x < 0.55249),
      filter_filter]
    refine add_le_add le_rfl ?_
    unfold Side75A05.highTail
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc,by linarith only [hd]⟩,hb⟩

  obtain ⟨h1,h2⟩ := region_split (N:=N) hl hb
  rw [← sum_filter_add_sum_filter_not (Middle76.region N) (fun z => V04.size N z.2 < b),h1,h2] at hx
  exact hx.trans (add_le_add le_rfl (B76N05.corner hn he))

theorem reduce (hn : threshold ≤ N) (he : Even N) (hk : k ≤ 13) :
    Short76.cost N ≤ charge N (edge k) + (0.4634467139275368 + (price k:ℝ)) * H N +
      Middle76.error * totalErr N := by
  have h : Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
    unfold Panel74.tail
    rw [← sum_filter_add_sum_filter_not _ (fun x => V04.size N x.2 < 0.1345),
      filter_filter,filter_filter]
    refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩

  obtain ⟨hl,hb⟩ := edge_range hk
  have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  unfold Short76.cost Count75.cost Reduction74.cost charge spare Middle76.error
  linarith only [h,terminal hn he hl hb,Next75A01.joint_saved hn he,B76N03.combined hn he,
    B76N08.joint_shared hn he,B76N08.split_bill hn,B76N08.split_tail N,
    prefix_net hn he hk,hs,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) (hk : k ≤ 13) (hb : Band59.index ≤ b) :
    (0.1653167968436623 - (price k:ℝ)) * H N + 0.6362587925065194 * (H N / Real.log N) -
    (3592432402273/119878800000 + 9 + Middle76.error) * totalErr N -
    charge N (edge k) < (D b N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn hb))
  linarith only [Fusion76.short hn he,reduce hn he hk]

theorem count22975 (hn : threshold ≤ N) (he : Even N) (hb : Band59.index ≤ b) :
    0.0680824615996623 * H N + 0.6362587925065194 * (H N / Real.log N) -
    (3592432402273/119878800000 + 9 + Middle76.error) * totalErr N -
    charge N 0.22975 < (D b N:ℝ) := by
  have h := count hn he (by decide : 3 ≤ 13) hb
  rw [show (edge 3:ℝ) = 0.22975 by norm_num [edge,List.getD],
    show (price 3:ℝ) = 0.097234335244 by norm_num [price,List.getD]] at h
  linarith only [h]

theorem cut238 (hn : threshold ≤ N) (he : Even N) :
    ordered N 0.216 0.238 + missed N 0.216 0.238 ≤
      0.162675225609 * H N + (385/283)*totalErr N := by
  have h := interval_upper hn he (by decide : 0 ≤ 5) (by decide)
  norm_num [price,edge,List.getD,supFee] at h ⊢
  linarith only [h]

theorem count238 (hn : threshold ≤ N) (he : Even N) (hb : Band59.index ≤ b) :
    0.0026415712346623 * H N + 0.6362587925065194 * (H N / Real.log N) -
    (3592432402273/119878800000 + 9 + Middle76.error) * totalErr N -
    charge N 0.238 < (D b N:ℝ) := by
  have h := count hn he (by decide : 5 ≤ 13) hb
  rw [show (edge 5:ℝ) = 0.238 by norm_num [edge,List.getD],
    show (price 5:ℝ) = 0.162675225609 by norm_num [price,List.getD]] at h
  linarith only [h]

/-- Compare at the old cutoff without spending the new strip. -/
theorem old_count (hn : threshold ≤ N) (he : Even N) (hb : Band59.index ≤ b) :
    0.1653167968436623 * H N + 0.6362587925065194 * (H N / Real.log N) -
    (3592432402273/119878800000 + 9 + Middle76.error) * totalErr N -
    Middle76.charge N < (D b N:ℝ) := by
  have h := count hn he (by decide : 0 ≤ 13) hb
  rw [show (edge 0:ℝ) = 0.216 by norm_num [edge,List.getD],
    show (price 0:ℝ) = 0 by norm_num [price,List.getD]] at h
  have h0 : 0 ≤ ordered N 0.216 0.216 :=
    sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  linarith only [h,h0,missed_nonneg N 0.216 0.216,charge_eq N le_rfl (by norm_num),
    spare_nonneg hn he le_rfl (by norm_num)]

open private Article169.R70A01.unique from R70A01
open private Article169.BP03.shape Article169.BP03.recover from Route59.P03
variable {p : ℕ}

/-- Each survivor has at most one ordered row. The shape and clean
recovery tests can force its allowance to zero before sieving. -/
def allowance (N p : ℕ) : ℕ :=
  if (N-p).primeFactorsList.length = 3 ∧ (start N p).card = 1 ∧
      (p ∈ Base57.clean N → p ∈ Base59.active N 3) then 1 else 0

def rows (N p : ℕ) (a b : ℝ) :=
  (strip N a b).filter fun z => modulus {z.1,z.2} ∣ N-p

def hits (N p : ℕ) (a b : ℝ) :=
  (strip N a b).filter fun z => p ∈ BP03.orderedHits N z

def lost (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ V20.survivors N, (((rows N p a b).card - allowance N p : ℕ) : ℝ)

private theorem cap (hn : threshold ≤ N) : (hits N p a b).card ≤ allowance N p := by
  by_cases hp : (hits N p a b).Nonempty
  · obtain ⟨z,hz⟩ := hp
    obtain ⟨hm,ho⟩ := mem_filter.mp hz
    have h := (mem_filter.mp hm).1
    have hr := (mem_filter.mp h).1
    obtain ⟨hl,hs⟩ := Article169.BP03.shape hr ho
    rw [allowance,ite_eq_left ⟨by rw [hl]; rfl,by rw [hs,card_singleton],
      Article169.BP03.recover hn hr ho⟩]
    refine card_le_one.mpr fun x hx y hy =>
      Article169.R70A01.unique (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2
        (mem_filter.mp (mem_filter.mp hy).1).1 (mem_filter.mp hy).2
  rw [not_nonempty_iff_eq_empty.mp hp,card_empty]
  exact Nat.zero_le _

theorem transpose (N : ℕ) (a b : ℝ) :
    missed N a b = ∑ p ∈ V20.survivors N, ∑ z ∈ rows N p a b \ hits N p a b, residue N z := by
  have sub' (p : ℕ) : hits N p a b ⊆ rows N p a b := by
    intro z hz
    obtain ⟨hs,h⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hs,(mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2⟩
  simp_rw [sum_sdiff_eq_sub (sub' _)]
  simp only [rows,hits,sum_filter (s := strip N a b),sum_sub_distrib]
  rw [sum_comm,sum_comm (s := V20.survivors N)]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have h : (V20.survivors N).filter (fun p => p ∈ BP03.orderedHits N z) =
      BP03.orderedHits N z := by
    ext p
    rw [mem_filter]
    exact ⟨And.right,fun hp => ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1,hp⟩⟩
  rw [← sum_filter,← sum_filter,h,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Anchor57.actual,← Prime55.count_eq,S14.count,BP03.orderedActual]
  ring

theorem refund (hn : threshold ≤ N) (ha : 0.216 ≤ a) (hb : b ≤ 0.2945) :
    50766/152261 * lost N a b ≤ missed N a b := by
  rw [transpose,lost,mul_sum]
  refine sum_le_sum fun p _ => ?_
  have h : (rows N p a b).card - allowance N p ≤ (rows N p a b \ hits N p a b).card :=
    (Nat.sub_le_sub_left (cap hn) _).trans (le_card_sdiff _ _)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 50766/152261)).trans ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun z hz => ?_
  have hs := (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hm := sub hn (by linarith only [ha]) hb hs
  have hr := (BM19.band_size (mem_product.mp hm).1).1
  have hq := (mem_filter.mp hs).2.1
  unfold ordinary at hr
  rw [(payment ha hb hm).1,le_div_iff₀ (by linarith only [hr])]
  linarith only [hr,hq,ha]

theorem cut_with_loss (hn : threshold ≤ N) (he : Even N) :
    ordered N 0.216 0.22975 + 50766/152261 * lost N 0.216 0.22975 ≤
      0.097234335244 * H N + (1441/1132)*totalErr N :=
  (add_le_add le_rfl (refund hn le_rfl (by norm_num))).trans (cut22975 hn he)

/-- This version no longer evaluates any ordered quotient on the removed
strip, even in a refund. Only divisibility, factor lengths and the existing
clean/active test occur in lost. -/
def unpaid (N : ℕ) (b : ℝ) :=
  B76N08.outside N + (∑ z ∈ region N b, Panel74.residue N z * BP03.orderedActual N z) -
    Rank75.credit N - 0.10597 * Next75A15.singlePairs N - Next75A01.missed N 0.1345 -
    A76N11.missed N true - B76N03.missed N - B76N08.missed N -
    50766/152261 * lost N 0.216 b

theorem charge_le (hn : threshold ≤ N) (he : Even N) (hl : 0.216 ≤ b) (hb : b ≤ 0.2945) :
    charge N b ≤ unpaid N b := by
  unfold charge unpaid
  linarith only [refund hn (a:=0.216) le_rfl hb,spare_nonneg hn he hl hb]

theorem trim (hn : threshold ≤ N) (he : Even N) (hk : k ≤ 13) (hb : Band59.index ≤ b) :
    (0.1653167968436623 - (price k:ℝ)) * H N + 0.6362587925065194 * (H N / Real.log N) -
      (3592432402273/119878800000 + 9 + Middle76.error) * totalErr N -
      unpaid N (edge k) < (D b N:ℝ) := by
  obtain ⟨hl,hu⟩ := edge_range hk
  exact lt_of_le_of_lt (sub_le_sub le_rfl (charge_le hn he hl hu)) (count hn he hk hb)

theorem trim22975 (hn : threshold ≤ N) (he : Even N) :
    0.0680824615996623 * H N + 0.6362587925065194 * (H N / Real.log N) -
      (3592432402273/119878800000 + 9 + Middle76.error) * totalErr N -
      unpaid N 0.22975 < (D b170 N:ℝ) :=
  lt_of_le_of_lt (sub_le_sub le_rfl (charge_le hn he (by norm_num) (by norm_num)))
    (count22975 hn he (by norm_num [Band59.index,b170]))

theorem trim238 (hn : threshold ≤ N) (he : Even N) :
    0.0026415712346623 * H N + 0.6362587925065194 * (H N / Real.log N) -
      (3592432402273/119878800000 + 9 + Middle76.error) * totalErr N -
      unpaid N 0.238 < (D b170 N:ℝ) :=
  lt_of_le_of_lt (sub_le_sub le_rfl (charge_le hn he (by norm_num) (by norm_num)))
    (count238 hn he (by norm_num [Band59.index,b170]))

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → ∀ k : ℕ, k ≤ 13 →
    (0.16531679684366229 - (price k:ℝ)) * H N - unpaid N (edge k) < (D b170 N:ℝ) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he k hk
  have hp := P13.hpos (above hn)
  have h := trim hn he hk (show Band59.index ≤ b170 by norm_num [Band59.index,b170])
  unfold Middle76.error at h
  linarith only [hp,h,Band55.small_error hn hb,div_nonneg hp.le (Real.log_natCast_nonneg N)]

end Article169.A77N14
