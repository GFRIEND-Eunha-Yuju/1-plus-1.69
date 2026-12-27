import Pair77
import A77N14
import A77N05

/-! Independent positive ordered payment after the two R77 cuts.
We use the A77N14 exact-radius sieve and retain two mixed curvature terms
in the affine majorant. The joint discrepancy estimate charges no overlap
with either of the two strips already paid in A77N08. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 45000000
open scoped Classical
namespace Article169.A78N14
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

open A77N14 (strip ordered missed paidError net net_eq lost supFee)
open private Article169.A77N14.sides Article169.A77N14.rect Article169.A77N14.sub
  Article169.A77N14.label Article169.A77N14.qpos Article169.A77N14.payment
  Article169.A77N14.factor Article169.A77N14.dx Article169.A77N14.dy
  Article169.A77N14.width Article169.A77N14.mean Article169.A77N14.logs
  Article169.A77N14.half from A77N14

def edge (i : ℕ) : ℚ :=
  ([0.222, 0.225, 0.22505, 0.22808, 0.228097, 0.22829, 0.22975, 0.232, 0.2355, 0.236, 0.238, 0.24125, 0.2485, 0.25575, 0.26275, 0.2706875, 0.278625, 0.2865625, 0.2945] : List ℚ).getD i 0
def price (i : ℕ) : ℚ :=
  ([0, 0.0213413433682, 0.0217028048490, 0.0439678983345, 0.0440948207679, 0.0455373498141, 0.0565446869427, 0.0738393758284, 0.1015566064134, 0.1055980730119, 0.1219733275138, 0.1493090068903, 0.2136631047619, 0.2829307446717, 0.3548333119229, 0.4428770677438, 0.5385255673187, 0.6426516340687, 0.7563256445700] : List ℚ).getD i 0
private def ca (i : ℕ) : ℚ :=
  ([0.578400807024, 0.606318911042, 0.606791768909, 0.635924575688, 0.636090722519, 0.637979123778, 0.652393392762, 0.675062819211, 0.711469568482, 0.716788156961, 0.738366661376, 0.774504419745, 0.860269221115, 0.953949076998, 1.052984599960, 1.177082060086, 1.315854861606, 1.472069782956] : List ℚ).getD i 0
private def cb (i : ℕ) : ℚ :=
  ([7.425844757333, 7.648294058474, 7.652112610022, 7.890652382282, 7.892031331471, 7.907719073617, 8.028361844209, 8.221315436570, 8.539464701906, 8.586798962987, 8.781091380556, 9.114585928789, 9.947069178038, 10.923183079514, 12.032237611979, 13.536047244456, 15.371386877709, 17.636665972808] : List ℚ).getD i 0
private def cc (i : ℕ) : ℚ :=
  ([9.306034672443, 9.457157338394, 9.614787716084, 9.773342991134, 9.784462480713, 9.872786975329, 10.075300643818, 10.401928363190, 10.637176959326, 10.789252207362, 11.119310267395, 11.829627775214, 12.921359432136, 14.147931851701, 15.634325685093, 17.483187593072, 19.680620012661, 22.320121247811] : List ℚ).getD i 0
private def cd (i : ℕ) : ℚ :=
  ([74.149767047056, 76.371030966447, 78.725997445487, 81.114658188559, 81.283638062391, 82.632034651733, 85.757152160411, 90.899790096000, 94.668522161777, 97.146208784639, 102.613707148782, 114.825275758410, 134.636400203564, 158.436361780771, 189.456331650650, 231.223890803448, 285.389492295964, 356.805138122599] : List ℚ).getD i 0
private def cl (i : ℕ) : ℚ :=
  ([24.9588, 26.7905, 26.8222, 28.8086, 28.8202, 28.9516, 29.9656, 31.5993, 34.3243, 34.7331, 36.4198, 39.3482, 46.8365, 55.9302, 66.6535, 81.8222, 101.2543, 126.5329] : List ℚ).getD i 0
private def cm (i : ℕ) : ℚ :=
  ([48.7566, 50.3396, 51.1923, 52.8897, 52.9548, 53.4887, 55.0211, 57.5114, 59.9726, 61.0020, 63.5872, 68.9303, 78.6128, 90.0471, 104.1476, 122.9656, 146.6055, 176.7167] : List ℚ).getD i 0
private def coeff (i : ℕ) : ℚ :=
  let a := edge i
  let b := edge (i+1)
  ca i * (0.187682164 * Article169.A77N14.width a b) +
    (cb i - 3*0.004492*cl i) * (0.001633444077 * Article169.A77N14.width a b) +
    (cc i - (b-a)/2*cm i) * (0.187682164 * Article169.A77N14.mean a b) +
    (cd i-3*0.004492*500-(b-a)/2*500) * (0.001633444077 * Article169.A77N14.mean a b) +
    2*0.004492*cl i * (0.001397631 * Article169.A77N14.width a b) +
    (b-a)*cm i * (0.187682164 * Article169.A77N14.mean ((a+b)/2) b) +
    2*0.004492*500 * (0.001397631 * Article169.A77N14.mean a b) +
    (b-a)*500 * (0.001633444077 * Article169.A77N14.mean ((a+b)/2) b)

private def gap (i : ℕ) (x y : ℚ) :=
  (ca i + cb i*x + cc i*y + cd i*x*y) * (0.265032+x) * (0.412867-edge i-x-y) -
    0.310059879 * (0.087032+x+(edge i+y)-161/750)

private theorem cert : ∀ i ∈ range 18,
    0.216 ≤ edge i ∧ edge i < edge (i+1) ∧ edge (i+1) ≤ 0.2945 ∧
    0 ≤ ca i ∧ 3*0.004492*cl i ≤ cb i ∧ (edge (i+1)-edge i)/2*cm i ≤ cc i ∧
    0 ≤ cd i ∧ 0 ≤ cl i ∧ 0 ≤ cm i ∧
    cl i*0.265032*(0.412867-edge i) ≤ ca i + cb i*(edge i-0.129867) ∧
    cm i*(0.412867-edge i) ≤ cc i ∧
    0 ≤ gap i 0 0 ∧ 0 ≤ gap i 0.017968 0 ∧
    0 ≤ gap i 0 (edge (i+1)-edge i) ∧ 0 ≤ gap i 0.017968 (edge (i+1)-edge i) ∧
    0 ≤ coeff i ∧ 12.902339539813 * coeff i ≤ price (i+1)-price i ∧
    500*0.265032*(0.412867-edge i) ≤ cc i + cb i + cd i*(edge i-0.129867) + cl i*0.265032 ∧
    500*(0.412867-edge i)+500*0.017968 ≤ cd i + cm i ∧
    3*0.004492*500 + (edge (i+1)-edge i)/2*500 ≤ cd i := by decide +kernel

private theorem bounds (hi : i < 18) :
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
    ((cc i:ℝ)-((edge (i+1):ℝ)-edge i)/2*cm i)*y +
    ((cd i:ℝ)-3*0.004492*500-((edge (i+1):ℝ)-edge i)/2*500)*x*y +
    2*0.004492*(cl i:ℝ)*Article169.B76N08.bend 0.087032 0.004492 u +
    ((edge (i+1):ℝ)-edge i)*(cm i:ℝ)*max 0 (v-((edge i:ℝ)+edge (i+1))/2) +
    2*0.004492*500*Article169.B76N08.bend 0.087032 0.004492 u*y +
    ((edge (i+1):ℝ)-edge i)*500*x*max 0 (v-((edge i:ℝ)+edge (i+1))/2)

private theorem lift_gap {x y : ℚ} (h : 0 ≤ gap i x y) : 0 ≤ diff i x y := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  unfold gap at hh
  push_cast at hh
  exact hh

private theorem along {x y : ℝ} (hi : i < 18) (hx : 0 ≤ x) (hu : x ≤ 0.017968) (hy : 0 ≤ y)
    (hl : 0 ≤ diff i 0 y) (hr : 0 ≤ diff i 0.017968 y) :
    ((cl i:ℝ)+500*y) * (x*(0.017968-x)) * (0.265032+x) * (0.412867-edge i-x-y) ≤ diff i x y := by
  obtain ⟨_,_,_,_,hB,hC,hD,hL,hM,hp,_,_,_,_,_,_,_,hk,_⟩ := cert i (mem_range.mpr hi)
  have cast {u v : ℚ} (h : u ≤ v) := (Rat.cast_le (K:=ℝ)).mpr h
  replace hB := cast hB
  replace hC := cast hC
  replace hD := cast hD
  replace hL := cast hL
  replace hM := cast hM
  replace hp := cast hp
  replace hk := cast hk
  push_cast at hB hC hD hL hM hp hk
  obtain ⟨ha,hab,_⟩ := bounds hi
  have hB' : 0 ≤ (cb i:ℝ) := le_trans (by positivity) hB
  have h1 : (0.265032+x)*(0.412867-(edge i:ℝ)-x-y) ≤ 0.265032*(0.412867-(edge i:ℝ)-y) := by
    nlinarith only [hx,hy,mul_nonneg hx hy,sq_nonneg x,mul_le_mul_of_nonneg_right ha hx]
  have p : ((cl i:ℝ)+500*y)*(0.265032+x)*(0.412867-edge i-x-y) ≤ (ca i:ℝ) + cc i*y +
      ((cb i:ℝ)+(cd i:ℝ)*y)*((edge i:ℝ)-0.129867+y+x) := by
    have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (cl i:ℝ)+500*y)
    linarith only [h,hp,mul_le_mul_of_nonneg_right hk hy,mul_nonneg hB' hx,
      mul_nonneg (mul_nonneg hD hy) (add_nonneg hy hx),sq_nonneg y]
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) hl) (mul_nonneg hx hr)
  have hh := mul_le_mul_of_nonneg_left p (mul_nonneg hx (sub_nonneg.mpr hu))
  unfold diff at h ⊢
  linarith only [h,hh]

private theorem major {u v : ℝ} (hi : i < 18) (hl : 0.087032 ≤ u) (hu : u ≤ 0.105)
    (ha : (edge i:ℝ) ≤ v) (hv : v ≤ edge (i+1)) :
    (u+v-161/750)/(0.178+u) * (0.310059879/(0.499899-(u+v))) ≤
      Q i (u-0.087032) (v-edge i) u v := by
  obtain ⟨hlo,hab,hhi⟩ := bounds hi
  obtain ⟨_,_,_,_,_,_,hd,hL,hM,_,hm,h1,h2,h3,h4,_,_,_,ht,_⟩ := cert i (mem_range.mpr hi)
  replace h1 := lift_gap h1
  replace h2 := lift_gap h2
  replace h3 := lift_gap h3
  replace h4 := lift_gap h4
  replace hL := (Rat.cast_le (K:=ℝ)).mpr hL
  replace hM := (Rat.cast_le (K:=ℝ)).mpr hM
  replace hd := (Rat.cast_le (K:=ℝ)).mpr hd
  replace hm := (Rat.cast_le (K:=ℝ)).mpr hm
  replace ht := (Rat.cast_le (K:=ℝ)).mpr ht
  push_cast at h1 h2 h3 h4 hL hM hd hm ht
  have hx := sub_nonneg.mpr hl
  have hu' : u-0.087032 ≤ 0.017968 := by linarith only [hu]
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (along hi hx hu' le_rfl h1 h2) (sub_nonneg.mpr hv))
    (mul_le_mul_of_nonneg_left (along hi hx hu' (sub_nonneg.mpr hab.le) h3 h4) (sub_nonneg.mpr ha))
  have hp : 0 ≤ (0.178+u)*(0.499899-(u+v)) :=
    mul_nonneg (by linarith only [hl]) (by linarith only [hu,hv,hhi])
  have hl' := add_nonneg hL (mul_nonneg (by norm_num : (0:ℝ) ≤ 500) (sub_nonneg.mpr ha))
  have hm' := add_nonneg hM (mul_nonneg (by norm_num : (0:ℝ) ≤ 500) hx)
  have cx := mul_le_mul_of_nonneg_right (Article169.B76N08.curve (by norm_num : (0:ℝ) ≤ 0.004492)
    hl (by linarith only [hu])) (mul_nonneg hl' hp)
  have cy := mul_le_mul_of_nonneg_right (Article169.A77N14.half ha hv) (mul_nonneg hm' hp)
  have hh : ((cm i:ℝ)+500*(u-0.087032))*(0.499899-(u+v)) +
      500*(u-0.087032)*(0.105-u) ≤ (cc i:ℝ) + cd i*(u-0.087032) := by
    linarith only [hm,mul_le_mul_of_nonneg_right ht hx,sq_nonneg (u-0.087032),
      mul_nonneg hm' (sub_nonneg.mpr ha)]
  have he := mul_le_mul_of_nonneg_left hh (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hv)) (by linarith only [hl] : 0 ≤ 0.178+u))
  have hk : (((cl i:ℝ)+500*(v-edge i))*((u-0.087032)*(0.105-u)) + ((cm i:ℝ)+500*(u-0.087032))*((v-edge i)*((edge (i+1):ℝ)-v))) *
      ((0.178+u)*(0.499899-(u+v))) ≤ diff i (u-0.087032) (v-edge i) := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp
    unfold diff at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab.le)]
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos (by linarith only [hl]) (by linarith only [hu,hv,hhi]))]
  unfold Q
  unfold diff at hk
  linarith only [hk,cx,cy]

private def term (N i : ℕ) (z : ℕ × ℕ) :=
  Q i (Article169.A77N14.dx N z.1) (Article169.A77N14.dy N (edge i) z.2) (V04.size N z.1) (V04.size N z.2) * Z13.a z.1 * Z13.a z.2

private theorem point (hi : i < 18) (hz : z ∈ Article169.A77N14.rect N (edge i) (edge (i+1))) :
    residue N z * (0.310059879 / (0.499899 - (V04.size N z.1 + V04.size N z.2))) ≤
      Q i (Article169.A77N14.dx N z.1) (Article169.A77N14.dy N (edge i) z.2) (V04.size N z.1) (V04.size N z.2) := by
  obtain ⟨hr,hq⟩ := mem_product.mp hz
  obtain ⟨hl,hu⟩ := Article169.B76N08.range_r hr
  obtain ⟨_,ha,hv⟩ := mem_filter.mp hq
  obtain ⟨hlo,_,hhi⟩ := bounds hi
  rw [(Article169.A77N14.payment hlo hhi hz).1,Article169.A77N14.dx,Article169.A77N14.dy,max_eq_right (sub_nonneg.mpr hl),max_eq_right (sub_nonneg.mpr ha)]
  exact major hi hl hu.le ha hv.le

private theorem sieve (hn : threshold ≤ N) (he : Even N) (hi : i < 18) :
    net N (edge i) (edge (i+1)) ≤ BE11.base N *
      (∑ z ∈ Article169.A77N14.rect N (edge i) (edge (i+1)), term N i z) := by
  obtain ⟨hlo,_,hhi⟩ := bounds hi
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans (b := BE11.base N * (∑ z ∈ strip N (edge i) (edge (i+1)), term N i z))
    ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (Article169.A77N14.sub hn ((by norm_num : (0.1953125:ℝ) ≤ 0.216).trans hlo) hhi) ?_) hb)
  · rw [net,mul_sum]
    refine sum_le_sum fun z hz ↦ ?_
    rw [sub_le_iff_le_add]
    have hm := Article169.A77N14.sub hn ((by norm_num : (0.1953125:ℝ) ≤ 0.216).trans hlo) hhi hz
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
      (Article169.A77N14.payment hlo hhi hm).2.1.le).trans ?_
    rw [mul_add]
    refine add_le_add ?_ le_rfl
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Article169.A77N14.factor hn hlo hhi hr hq) (Article169.A77N14.payment hlo hhi hm).2.1.le).trans (point hi hm)) (Article169.BN15.local_pos hn hr))
      (Article169.A77N14.qpos hn hq)) hb
    exact le_trans (le_of_eq (by unfold Z13.a; ring)) h
  · intro z hz _
    obtain ⟨hr,hq⟩ := mem_product.mp hz
    refine mul_nonneg (mul_nonneg ?_ (Article169.BN15.local_pos hn hr)) (Article169.A77N14.qpos hn hq)
    refine le_trans (mul_nonneg (Article169.A77N14.payment hlo hhi hz).2.1.le (div_nonneg (by norm_num) ?_)) (point hi hz)
    linarith only [(Article169.B76N08.range_r hr).2,hhi,(mem_filter.mp hq).2.2]


private def W (N : ℕ) := ∑ r ∈ J12a.band N 0, Z13.a r
private def X (N : ℕ) := ∑ r ∈ J12a.band N 0, Article169.A77N14.dx N r * Z13.a r
private def V (N i : ℕ) := ∑ q ∈ Article169.A77N14.sides N (edge i) (edge (i+1)), Z13.a q
private def Y (N i : ℕ) (s : ℝ) := ∑ q ∈ Article169.A77N14.sides N (edge i) (edge (i+1)), Article169.A77N14.dy N s q * Z13.a q

private theorem integrate (N i : ℕ) :
    (∑ z ∈ Article169.A77N14.rect N (edge i) (edge (i+1)), term N i z) =
      (ca i:ℝ) * (W N * V N i) +
      ((cb i:ℝ)-3*0.004492*cl i) * (X N * V N i) +
      ((cc i:ℝ)-((edge (i+1):ℝ)-edge i)/2*cm i) * (W N * Y N i (edge i)) +
      ((cd i:ℝ)-3*0.004492*500-((edge (i+1):ℝ)-edge i)/2*500) * (X N * Y N i (edge i)) +
      2*0.004492*(cl i:ℝ) * (Article169.B76N08.U N * V N i) +
      ((edge (i+1):ℝ)-edge i)*(cm i:ℝ) * (W N * Y N i (((edge i:ℝ)+edge (i+1))/2)) +
      2*0.004492*500 * (Article169.B76N08.U N * Y N i (edge i)) +
      ((edge (i+1):ℝ)-edge i)*500 * (X N * Y N i (((edge i:ℝ)+edge (i+1))/2)) := by
  unfold Article169.A77N14.rect W X V Y Article169.B76N08.U
  simp only [sum_product,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun q _ ↦ ?_
  unfold term Q Article169.A77N14.dy
  ring

private theorem sideWidth (hn : threshold ≤ N) (hi : i < 18) :
    V N i ≤ (Article169.A77N14.width (edge i) (edge (i+1)):ℝ) := by
  obtain ⟨hl,hu,_⟩ := bounds hi
  have hs : Article169.A77N14.sides N (edge i) (edge (i+1)) ⊆ G19.late N := filter_subset _ _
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
  · unfold Article169.A77N14.width
    push_cast
    exact add_le_add (Article169.A77N14.logs h0 hu.le).2 le_rfl

private theorem sideMean (hn : threshold ≤ N) (hi : i < 18) {s : ℚ}
    (hs : 0.01 ≤ (s:ℝ)) (ht : (s:ℝ) ≤ edge (i+1)) :
    Y N i s ≤ (Article169.A77N14.mean s (edge (i+1)):ℝ) := by
  have h := Article169.Side75A04.mean hn hs ht (by linarith only [(bounds hi).2.2])
    (S := Article169.A77N14.sides N (edge i) (edge (i+1))) (fun _ hq ↦ ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.2⟩)
  unfold Article169.A77N14.mean
  push_cast
  have hh : 0 < (s:ℝ) := by linarith only [hs]
  exact h.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (Article169.A77N14.logs hh ht).1 le_rfl) hh.le))

private theorem estimate (hn : threshold ≤ N) (hi : i < 18) :
    (∑ z ∈ Article169.A77N14.rect N (edge i) (edge (i+1)), term N i z) ≤ (coeff i:ℝ) := by
  obtain ⟨hl,hu,_⟩ := bounds hi
  have hw : W N ≤ 0.187682164 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans_eq
      (by norm_num [BL09.width,List.getD])
  have hx : X N ≤ 0.001633444077 := Article169.A76N11.anchorMean hn true
  have hv : 0 ≤ V N i := sum_nonneg fun _ hq ↦ Article169.A77N14.qpos hn hq
  have hy (s : ℝ) : 0 ≤ Y N i s :=
    sum_nonneg fun _ hq ↦ mul_nonneg (le_max_left _ _) (Article169.A77N14.qpos hn hq)
  have hv' := sideWidth hn hi
  have hy' := sideMean hn hi (s := edge i) (by linarith only [hl]) hu.le
  have hz := sideMean hn hi (s := (edge i+edge (i+1))/2)
    (by push_cast; linarith only [hl,hu]) (by push_cast; linarith only [hu])
  push_cast at hz
  obtain ⟨_,_,_,hA,hB,hC,hD,hL,hM,_,_,_,_,_,_,_,_,_,_,hK⟩ := cert i (mem_range.mpr hi)
  have cast {u v : ℚ} (h : u ≤ v) := (Rat.cast_le (K:=ℝ)).mpr h
  replace hA := cast hA
  replace hB := cast hB
  replace hC := cast hC
  replace hD := cast hD
  replace hL := cast hL
  replace hM := cast hM
  replace hK := cast hK
  push_cast at hA hB hC hD hL hM hK
  have hp : 0 ≤ (cd i:ℝ)-3*0.004492*500-((edge (i+1):ℝ)-edge i)/2*500 := by linarith only [hK]
  rw [integrate]
  unfold coeff
  push_cast
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul hw hv' hv (by norm_num)) hA)
    (mul_le_mul_of_nonneg_left (mul_le_mul hx hv' hv (by norm_num)) (sub_nonneg.mpr hB)))
    (mul_le_mul_of_nonneg_left (mul_le_mul hw hy' (hy _) (by norm_num)) (sub_nonneg.mpr hC)))
    (mul_le_mul_of_nonneg_left (mul_le_mul hx hy' (hy _) (by norm_num)) hp))
    (mul_le_mul_of_nonneg_left (mul_le_mul (Article169.B76N08.bendR hn) hv' hv (by norm_num))
       (by positivity)))
    (mul_le_mul_of_nonneg_left (mul_le_mul hw hz (hy _) (by norm_num))
      (mul_nonneg (sub_nonneg.mpr hu.le) hM)))
    (mul_le_mul_of_nonneg_left (mul_le_mul (Article169.B76N08.bendR hn) hy' (hy _) (by norm_num))
       (by norm_num)))
    (mul_le_mul_of_nonneg_left (mul_le_mul hx hz (hy _) (by norm_num))
      (mul_nonneg (sub_nonneg.mpr hu.le) (by norm_num)))

theorem cell (hn : threshold ≤ N) (he : Even N) (hi : i < 18) :
    net N (edge i) (edge (i+1)) ≤ ((price (i+1):ℝ)-price i) * H N := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h0,hc,_⟩ := cert i (mem_range.mpr hi)
  replace h0 := (Rat.cast_le (K:=ℝ)).mpr h0
  replace hc := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at h0 hc
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hs : BE11.base N ≤ 12.902339539813 * H N := R66A10.scale hn he
  refine (sieve hn he hi).trans ((mul_le_mul_of_nonneg_left (estimate hn hi) hb).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hs h0,mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le]

variable {j k : ℕ} {c : ℝ}

theorem edge_mono (hj : j ≤ k) (hk : k ≤ 18) : (edge j:ℝ) ≤ edge k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (bounds (show k < 18 by omega)).2.1.le

theorem edge_range (hk : k ≤ 18) : 0.222 ≤ (edge k:ℝ) ∧ (edge k:ℝ) ≤ 0.2945 := by
  have h := edge_mono (Nat.zero_le k) hk
  have hh := edge_mono hk le_rfl
  rw [show (edge 0:ℝ) = 0.222 by norm_num [edge,List.getD]] at h
  rw [show (edge 18:ℝ) = 0.2945 by norm_num [edge,List.getD]] at hh
  exact ⟨h,hh⟩

/-- Exact weighted discrepancy retained until the last addition of the bounds. -/
theorem net_bound (hn : threshold ≤ N) (he : Even N) (hj : j ≤ k) (hk : k ≤ 18) :
    net N (edge j) (edge k) ≤ ((price k:ℝ)-price j)*H N := by
  induction k, hj using Nat.le_induction with
  | base =>
    have h : strip N (edge j) (edge j) = ∅ := by
      ext z
      simp only [strip,mem_filter,notMem_empty,iff_false]
      exact fun t => t.2.2.not_ge t.2.1
    simp [net,h]
  | succ k hj ih =>
    have h := bounds (show k < 18 by omega)
    have hs : net N (edge j) (edge (k+1)) =
        net N (edge j) (edge k) + net N (edge k) (edge (k+1)) :=
      A77N14.split N _ (edge_mono hj (by omega)) h.2.1.le
    rw [hs]
    linarith only [ih (by omega),cell hn he (show k < 18 by omega)]


open A77N14 (error)
theorem total_error (hn : threshold ≤ N) (he : Even N) (ha0 : 0.1953125 ≤ a) (hb0 : b ≤ 0.2945) :
    error N a b ≤ 1.000000000001 * totalErr N := by
  let f := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hi : Set.InjOn f ↑(strip N a b) := by
    intro x hx y hy eq
    have first : ∀ x ∈ strip N a b, ∀ y ∈ strip N a b, f x = f y → x.1 = y.1 := by
      intro z hz w hw e
      have h : z.1 ∈ f w := e ▸ (show z.1 ∈ f z by simp [f])
      rcases mem_insert.mp h with h|h
      · exact h
      have ha := (Article169.B76N08.range_r (mem_product.mp (Article169.A77N14.sub hn ha0 hb0 hz)).1).2
      rw [mem_singleton.mp h] at ha
      linarith only [ha,ha0,(mem_filter.mp hw).2.1]
    refine Prod.ext (first x hx y hy eq) ?_
    have h : x.2 ∈ f y := eq ▸ (show x.2 ∈ f x by simp [f])
    rcases mem_insert.mp h with h|h
    · have ha := (Article169.B76N08.range_r (mem_product.mp (Article169.A77N14.sub hn ha0 hb0 hy)).1).2
      rw [← h] at ha
      linarith only [ha,ha0,(mem_filter.mp (show x ∈ strip N a b from hx)).2.1]
    exact mem_singleton.mp h
  have hb : ∀ t ∈ (strip N a b).image f, ∃ i, i < 16 ∧ t ∈ bag N i := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,h⟩ := Article169.A77N14.label hn ha0 hb0 hx
    exact ⟨i,hi,mem_image.mpr ⟨x,h,rfl⟩⟩
  have small (D : ℝ) : |T04.beta true N ordinary D| ≤ 1/10^12 := by
    refine (BL04.beta_small hn he le_rfl D).trans ?_
    have hpow : (10:ℝ)^13 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)
  have hh : (∑ t ∈ (strip N a b).image f, Article169.BM15.discrepancy N t) ≤
      (1+1/10^12) * totalErr N := by
    refine BM17.mixed_abs_sum (D := BE07.radius N) hn ?_ ?_ true (by norm_num)
      (fun _ _ ↦ small _)
    · intro t ht
      obtain ⟨i,hi,h⟩ := hb t ht
      exact ⟨[0,i],BM06.eligible hn hi h⟩
    · intro t ht
      obtain ⟨i,hi,h⟩ := hb t ht
      exact BM15.support hn hi h
  rw [sum_image hi,show (1:ℝ)+1/10^12 = 1.000000000001 by norm_num] at hh
  exact hh




/-- The stand-alone ordered price does not require a second copy of the
error for any other cell in the selected range. -/
theorem interval_upper (hn : threshold ≤ N) (he : Even N) (hj : j ≤ k) (hk : k ≤ 18) :
    ordered N (edge j) (edge k) + missed N (edge j) (edge k) ≤
      ((price k:ℝ)-price j)*H N + (1.000000000001*supFee (edge k))*totalErr N := by
  have h := net_bound hn he hj hk
  rw [net_eq] at h
  have ha := (edge_range (hj.trans hk)).1
  obtain ⟨hl,hb⟩ := edge_range hk
  have h0 : 0 ≤ supFee (edge k) :=
    div_nonneg (by linarith only [hl]) (by norm_num)
  linarith only [h,A77N14.paid_le hn (by linarith only [ha] : 0.216 ≤ (edge j:ℝ)) hb,
    mul_le_mul_of_nonneg_left
      (total_error hn he (by linarith only [ha] : 0.1953125 ≤ (edge j:ℝ)) hb) h0]

theorem three_errors (hn : threshold ≤ N) (he : Even N) (ht : A77N08.Valid a)
    (ha : a ≤ b) (hb : b ≤ 0.2945) :
    B76N08.error N + A77N08.error N a + error N a b ≤ 1.000000000001 * totalErr N := by
  have h1 : error N 0.1953125 a = B76N08.error N + A77N08.error N a :=
    A77N14.split N _ (by norm_num : (0.1953125:ℝ) ≤ 0.216) ht.1
  have h2 : error N 0.1953125 b = error N 0.1953125 a + error N a b :=
    A77N14.split N _ ((by norm_num : (0.1953125:ℝ) ≤ 0.216).trans ht.1) ha
  rw [← h1,← h2]
  exact total_error hn he le_rfl hb

open A77N14 (rows hits allowance)
open private Article169.A77N14.cap from A77N14

/-- Endpoint-dependent rebate for nonordered hits. The denominator is
increasing but the whole fractional fee is increasing in the anchor. -/
def floorFee (a : ℝ) := (100/1149 + a - 161/750) / (0.178 + 100/1149)

theorem floor_le (hn : threshold ≤ N) (ha : 0.216 ≤ a) (hb : b ≤ 0.2945)
    (hz : z ∈ strip N a b) : floorFee a ≤ residue N z := by
  have hm := Article169.A77N14.sub hn (by linarith only [ha]) hb hz
  have hr := (BM19.band_size (mem_product.mp hm).1).1
  obtain ⟨hq,hu⟩ := (mem_filter.mp hz).2
  unfold ordinary at hr
  rw [(Article169.A77N14.payment ha hb hm).1,floorFee,
    div_le_div_iff₀ (by norm_num) (by linarith only [hr])]
  linarith only [hq,mul_nonneg (sub_nonneg.mpr hr)
    (by linarith only [hq,hu,hb] : 0 ≤ 0.178 + 161/750 - a)]

theorem refund (hn : threshold ≤ N) (ha : 0.216 ≤ a) (hb : b ≤ 0.2945) :
    floorFee a * lost N a b ≤ missed N a b := by
  rw [A77N14.transpose,lost,mul_sum]
  refine sum_le_sum fun p _ => ?_
  have h : (rows N p a b).card - allowance N p ≤ (rows N p a b \ hits N p a b).card :=
    (Nat.sub_le_sub_left (Article169.A77N14.cap hn) _).trans (le_card_sdiff _ _)
  have h0 : 0 ≤ floorFee a := div_nonneg (by linarith only [ha]) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) h0).trans ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hz => floor_le hn ha hb (mem_filter.mp (mem_sdiff.mp hz).1).1

def tail (N : ℕ) (b : ℝ) :=
  ∑ z ∈ A77N08.region N b, residue N z * BP03.orderedActual N z

/-- Only the lower threshold of the ordered term moves. The underlying
rank-four base is kept in exactly the same direction and on its old keys. -/
def unpaid (N : ℕ) (a b : ℝ) :=
  A77N08.outside N a + tail N b - Rank75.credit N - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - A76N11.missed N true - B76N03.missed N -
    B76N08.missed N - A77N08.missed N a - floorFee a * lost N a b

theorem tail_split (N : ℕ) (hab : a ≤ b) (hb : b ≤ 0.2945) :
    tail N a = ordered N a b + tail N b := by
  unfold tail
  rw [← sum_filter_add_sum_filter_not _ (fun z => V04.size N z.2 < b)]
  have h : (A77N08.region N a).filter (fun z => V04.size N z.2 < b) = strip N a b := by
    ext z
    simp only [strip,A77N08.region,mem_filter,not_lt]
    refine ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩, fun h => ⟨⟨h.1,h.2.1,?_⟩,h.2.2⟩⟩
    have hr := (Article169.B76N08.range_r
      (mem_product.mp (mem_filter.mp (mem_filter.mp h.1).1).1).1).2
    unfold R70A01.level
    linarith only [hr,h.2.2,hb]
  have f : (A77N08.region N a).filter (fun z => ¬ V04.size N z.2 < b) =
      A77N08.region N b := by
    ext z
    simp only [A77N08.region,mem_filter,not_lt]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩, fun h => ⟨⟨h.1,hab.trans h.2.1,h.2.2⟩,h.2.1⟩⟩
  rw [h,f]
  rfl

theorem remaining_eq (N : ℕ) (hab : a ≤ b) (hb : b ≤ 0.2945) :
    A77N08.remaining N a =
      unpaid N a b + ordered N a b + floorFee a * lost N a b := by
  unfold A77N08.remaining unpaid
  have h := tail_split N hab hb
  unfold tail at h ⊢
  rw [h]
  ring

theorem remaining_local (hn : threshold ≤ N) (he : Even N) (hj : j ≤ k) (hk : k ≤ 18) :
    A77N08.remaining N (edge j) ≤ unpaid N (edge j) (edge k) +
      ((price k:ℝ)-price j)*H N + supFee (edge k)*error N (edge j) (edge k) := by
  have ha : 0.216 ≤ (edge j:ℝ) := le_trans (by norm_num) (edge_range (hj.trans hk)).1
  have hb := (edge_range hk).2
  have h := net_bound hn he hj hk
  rw [net_eq] at h
  rw [remaining_eq N (edge_mono hj hk) hb]
  linarith only [h,refund hn ha hb,A77N14.paid_le hn ha hb]

theorem remaining_upper (hn : threshold ≤ N) (he : Even N) (hj : j ≤ k) (hk : k ≤ 18) :
    A77N08.remaining N (edge j) ≤ unpaid N (edge j) (edge k) +
      ((price k:ℝ)-price j)*H N + (1.000000000001*supFee (edge k))*totalErr N := by
  have ha : 0.216 ≤ (edge j:ℝ) := le_trans (by norm_num) (edge_range (hj.trans hk)).1
  have hb := (edge_range hk).2
  rw [remaining_eq N (edge_mono hj hk) hb]
  linarith only [interval_upper hn he hj hk,refund hn ha hb]

/-- Stronger than adding the independent bound to A77N08.shared_middle:
all three strips belong to a single injective discrepancy sum. -/
theorem shared_exact (hn : threshold ≤ N) (he : Even N) (hj : j ≤ k) (hk : k ≤ 18)
    (ht : A77N08.Valid (edge j)) :
    Middle76.charge N + A77N08.jointFee (edge j) * B76N08.error N +
      (A77N08.jointFee (edge j) - supFee (edge k)) * error N (edge j) (edge k) ≤
    unpaid N (edge j) (edge k) + (A77N08.cost (edge j) + ((price k:ℝ)-price j))*H N +
      (1.000000000001*A77N08.jointFee (edge j))*totalErr N := by
  have h0 : 0 ≤ A77N08.jointFee (edge j) :=
    div_nonneg (by linarith only [ht.1]) (by norm_num)
  have h := mul_le_mul_of_nonneg_left
    (three_errors hn he ht (edge_mono hj hk) (edge_range hk).2) h0
  have hs := A77N08.split_middle hn ht
  rw [add_assoc (A77N08.base N (edge j)),A77N08.ordered_eq] at hs
  change Middle76.charge N = A77N08.remaining N (edge j) +
    (A77N08.amount N (edge j) false + A77N08.amount N (edge j) true) at hs
  linarith only [hs,h,A77N08.joint_local hn he ht,remaining_local hn he hj hk]

theorem shared_middle (hn : threshold ≤ N) (he : Even N) (hj : j ≤ k) (hk : k ≤ 18)
    (ht : A77N08.Valid (edge j)) :
    Middle76.charge N + 409/566 * B76N08.error N ≤
    unpaid N (edge j) (edge k) + (A77N08.cost (edge j) + ((price k:ℝ)-price j))*H N +
      (1.000000000001*A77N08.jointFee (edge j))*totalErr N := by
  have ht' : 409/566 ≤ A77N08.jointFee (edge j) := by
    rw [A77N08.jointFee,le_div_iff₀ (by norm_num)]
    linarith only [ht.1]
  have hk' : supFee (edge k) ≤ 409/566 := by
    rw [supFee,div_le_iff₀ (by norm_num)]
    linarith only [(edge_range hk).2]
  have h0 : 0 ≤ error N (edge j) (edge k) := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : 0 ≤ B76N08.error N := sum_nonneg fun _ _ => abs_nonneg _
  linarith only [shared_exact hn he hj hk ht,mul_le_mul_of_nonneg_right ht' h1,
    mul_le_mul_of_nonneg_right (hk'.trans ht') h0]

theorem ordered222 (hn : threshold ≤ N) (he : Even N) :
    ordered N 0.222 0.225 + missed N 0.222 0.225 ≤
      0.0213413433682 * H N + 0.407538280331 * totalErr N := by
  have h := interval_upper hn he (by decide : 0 ≤ 1) (by decide)
  norm_num [edge,price,List.getD,supFee] at h ⊢
  linarith only [h,Band55.total_nonneg N]

theorem remaining222 (hn : threshold ≤ N) (he : Even N) :
    A77N08.remaining N 0.222 ≤ unpaid N 0.222 0.225 +
      0.0213413433682 * H N + 0.407538280331 * totalErr N := by
  rw [remaining_eq N (by norm_num : (0.222:ℝ) ≤ 0.225) (by norm_num)]
  linarith only [ordered222 hn he,refund hn (by norm_num : (0.216:ℝ) ≤ 0.222)
    (by norm_num : (0.225:ℝ) ≤ 0.2945)]

theorem shared222 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N ≤ unpaid N 0.222 0.225 +
      0.1018960531682 * H N + 0.743816254418 * totalErr N := by
  have h := shared_middle hn he (by decide : 0 ≤ 1) (by decide)
    (by norm_num [edge,List.getD,A77N08.Valid])
  rw [show (edge 0:ℝ) = 0.222 by norm_num [edge,List.getD],
      show (edge 1:ℝ) = 0.225 by norm_num [edge,List.getD],
      show (price 1:ℝ)-(price 0:ℝ) = 0.0213413433682 by norm_num [price,List.getD]] at h
  have hE : 1.000000000001 * A77N08.jointFee 0.222 ≤ 0.743816254418 := by norm_num [A77N08.jointFee]
  linarith only [h,mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.1 (P13.hpos (above hn)).le,
    mul_le_mul_of_nonneg_right hE (Band55.total_nonneg N)]

theorem ordered22808 (hn : threshold ≤ N) (he : Even N) :
    ordered N 0.22808 0.236 + missed N 0.22808 0.236 ≤
      0.0616301746774 * H N + 0.446407538281 * totalErr N := by
  have h := interval_upper hn he (by decide : 3 ≤ 9) (by decide)
  norm_num [edge,price,List.getD,supFee] at h ⊢
  linarith only [h,Band55.total_nonneg N]

theorem remaining22808 (hn : threshold ≤ N) (he : Even N) :
    A77N08.remaining N 0.22808 ≤ unpaid N 0.22808 0.236 +
      0.0616301746774 * H N + 0.446407538281 * totalErr N := by
  rw [remaining_eq N (by norm_num : (0.22808:ℝ) ≤ 0.236) (by norm_num)]
  linarith only [ordered22808 hn he,refund hn (by norm_num : (0.216:ℝ) ≤ 0.22808)
    (by norm_num : (0.236:ℝ) ≤ 0.2945)]

theorem shared22808 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N ≤ unpaid N 0.22808 0.236 +
      0.2268132721774 * H N + 0.765300353358 * totalErr N := by
  have h := shared_middle hn he (by decide : 3 ≤ 9) (by decide)
    (by norm_num [edge,List.getD,A77N08.Valid])
  rw [show (edge 3:ℝ) = 0.22808 by norm_num [edge,List.getD],
      show (edge 9:ℝ) = 0.236 by norm_num [edge,List.getD],
      show (price 9:ℝ)-(price 3:ℝ) = 0.0616301746774 by norm_num [price,List.getD]] at h
  have hE : 1.000000000001 * A77N08.jointFee 0.22808 ≤ 0.765300353358 := by norm_num [A77N08.jointFee]
  linarith only [h,mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.2.2.2 (P13.hpos (above hn)).le,
    mul_le_mul_of_nonneg_right hE (Band55.total_nonneg N)]

theorem ordered22829 (hn : threshold ≤ N) (he : Even N) :
    ordered N 0.22808 0.22829 + missed N 0.22808 0.22829 ≤
      0.0015694514796 * H N + 0.419163722027 * totalErr N := by
  have h := interval_upper hn he (by decide : 3 ≤ 5) (by decide)
  norm_num [edge,price,List.getD,supFee] at h ⊢
  linarith only [h,Band55.total_nonneg N]

theorem remaining22829 (hn : threshold ≤ N) (he : Even N) :
    A77N08.remaining N 0.22808 ≤ unpaid N 0.22808 0.22829 +
      0.0015694514796 * H N + 0.419163722027 * totalErr N := by
  rw [remaining_eq N (by norm_num : (0.22808:ℝ) ≤ 0.22829) (by norm_num)]
  linarith only [ordered22829 hn he,refund hn (by norm_num : (0.216:ℝ) ≤ 0.22808)
    (by norm_num : (0.22829:ℝ) ≤ 0.2945)]

theorem shared22829 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N ≤ unpaid N 0.22808 0.22829 +
      0.1667525489796 * H N + 0.765300353358 * totalErr N := by
  have h := shared_middle hn he (by decide : 3 ≤ 5) (by decide)
    (by norm_num [edge,List.getD,A77N08.Valid])
  rw [show (edge 3:ℝ) = 0.22808 by norm_num [edge,List.getD],
      show (edge 5:ℝ) = 0.22829 by norm_num [edge,List.getD],
      show (price 5:ℝ)-(price 3:ℝ) = 0.0015694514796 by norm_num [price,List.getD]] at h
  have hE : 1.000000000001 * A77N08.jointFee 0.22808 ≤ 0.765300353358 := by norm_num [A77N08.jointFee]
  linarith only [h,mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.2.2.2 (P13.hpos (above hn)).le,
    mul_le_mul_of_nonneg_right hE (Band55.total_nonneg N)]

def rest (N : ℕ) (a b : ℝ) := unpaid N a b -
  max 0 (A77N03.Left.base N - 0.076584186333421 * H N) - (409/566) * B76N08.error N

private theorem left (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N + max 0 (A77N03.Left.base N - 0.076584186333421 * H N) ≤
      Middle76.charge N + 0.462962041277458 * H N + A77N03.error * totalErr N := by
  rcases max_choice (0:ℝ) (A77N03.Left.base N - 0.076584186333421 * H N) with hx|hx <;>
    rw [hx] <;> linarith only [A77N03.reduce hn he,A77N03.reduce_full hn he]

theorem short222 (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ rest N 0.222 0.225 + 0.564858094445658 * H N + 1.835 * totalErr N := by
  have h := left hn he
  unfold A77N03.error at h
  unfold rest
  linarith only [h,shared222 hn he,Band55.total_nonneg N]

theorem short22808 (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ rest N 0.22808 0.236 + 0.689775313454858 * H N + 1.856 * totalErr N := by
  have h := left hn he
  unfold A77N03.error at h
  unfold rest
  linarith only [h,shared22808 hn he,Band55.total_nonneg N]

def pairCost (N : ℕ) := rest N 0.222 0.225 + (500/89) * (Pair77.charge N - Pair77.rebate N)
def stripCost (N : ℕ) := rest N 0.22808 0.236 + (500/89) * Support77.charge N

theorem pair_count (hn : threshold ≤ N) (he : Even N) :
    5.25420668223657876 * H N + 5.963748024437799 * (H N / Real.log N) -
      48.185 * totalErr N - pairCost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Surplus77.count hn he
  unfold Surplus77.cost at h
  unfold pairCost
  linarith only [h,short222 hn he,Pair77.separate hn,Pair77.upper hn he,
    Band55.total_nonneg N,P13.hpos (above hn)]

theorem strip_count (hn : threshold ≤ N) (he : Even N) :
    5.25520618398734454 * H N + 5.963748024437799 * (H N / Real.log N) -
      44.22 * totalErr N - stripCost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Reduced77.count hn he
  unfold Reduced77.cost at h
  unfold stripCost
  linarith only [h,short22808 hn he]

theorem short_count (hn : threshold ≤ N) (he : Even N) :
    0.00006523372394088 * H N + 0.63727510571630905 * (H N / Real.log N) -
      35.529 * totalErr N - rest N 0.22808 0.22829 < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170])))
  have h := left hn he
  unfold A77N03.error at h
  unfold rest
  linarith only [h,shared22829 hn he,A77N16.short hn he,Band55.total_nonneg N]

/- At q = 0.2945 the ordinary label ledger ends. Up to level 0.3995
the remaining pairs form a triangle. Switch here to the prime-quotient
row sieve and integrate its varying upper endpoint against the anchor. -/
open private Article169.R70A01.primes from R70A01
open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.BQ15.len Article169.BQ15.cell Article169.BQ15.split3
  Article169.BQ15.moments from Route60.Q15

def triangle (N : ℕ) := (A77N08.region N 0.2945).filter fun z => R70A01.level N z < 0.3995

private theorem anchor_gap (hn : threshold ≤ N) :
    (∑ r ∈ J12a.band N 0, Z13.a r * ((0.105 - V04.size N r)/0.2945 + 1/10^12)) ≤
    0.005904345 := by
  have hm : 0.105 - 100/1149 - 3/10^10 ≤ ∑ r ∈ J12a.band N 0, V04.size N r * Z13.a r := by
    rw [Article169.BQ15.split3 hn (by decide : 0 < 3)]
    have h0 := (Article169.BQ15.moments hn (by decide : 0 < 22)).2.1
    have h1 := (Article169.BQ15.moments hn (by decide : 1 < 22)).2.1
    have h2 := (Article169.BQ15.moments hn (by decide : 2 < 22)).2.1
    have ht := congrArg (fun q : ℚ => (q:ℝ)) (show Article169.BQ15.len 0 +
      Article169.BQ15.len 1 + Article169.BQ15.len 2 = 0.105 - 100/1149 by decide +kernel)
    push_cast at ht
    change _ ≤ (∑ r ∈ Article169.BQ15.cell N 0, V04.size N r * Z13.a r) +
      (∑ r ∈ Article169.BQ15.cell N 1, V04.size N r * Z13.a r) +
      ∑ r ∈ Article169.BQ15.cell N 2, V04.size N r * Z13.a r
    linarith only [ht,h0,h1,h2]
  have hw : (∑ r ∈ J12a.band N 0, Z13.a r) ≤ 0.187682164 :=
    (BL09.band_numeric hn (by decide : 0 < 16)).trans_eq
      (by norm_num [BL09.width,List.getD])
  calc
    _ = (0.105 * (∑ r ∈ J12a.band N 0, Z13.a r) -
        (∑ r ∈ J12a.band N 0, V04.size N r * Z13.a r)) / 0.2945 +
        (∑ r ∈ J12a.band N 0, Z13.a r) / 10^12 := by
          rw [mul_sum,← sum_sub_distrib,sum_div,sum_div,← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [← le_sub_iff_add_le,div_le_iff₀ (by norm_num)]
      linarith only [hw,hm]

private theorem triangle_mass (hn : threshold ≤ N) :
    (∑ z ∈ triangle N, Z13.a z.1 * Z13.a z.2) ≤ 0.005904345 := by
  let T (r : ℕ) := Next75A03.interval N 0.2945 (0.3995 - V04.size N r)
  let S := J12a.band N 0 ×ˢ primes N
  have hs : triangle N ⊆ S.filter fun z => z.2 ∈ T z.1 := by
    intro z hz
    obtain ⟨hm,hv⟩ := mem_filter.mp hz
    obtain ⟨hp,hl,_⟩ := mem_filter.mp hm
    obtain ⟨_,pq,hq,_⟩ := Article169.R70A01.primes (mem_filter.mp hp).1
    have hr := (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    unfold R70A01.level at hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,mem_filter.mpr ⟨mem_range.mpr hq,pq⟩⟩,
      Article169.Next75A03.mem_interval hn pq (not_lt.mp hl) (by linarith only [hv])⟩
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · intro z hz _
    obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mul_nonneg (Article169.BN15.local_pos hn hr) (div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp hq).2.one_le)))
  unfold S
  rw [sum_filter,sum_product]
  refine le_trans ?_ (anchor_gap hn)
  refine sum_le_sum fun r hr => ?_
  change (∑ q ∈ primes N, if q ∈ T r then Z13.a r * Z13.a q else 0) ≤ _
  rw [← sum_filter,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Article169.BN15.local_pos hn hr)
  have hr' := (Article169.B76N08.range_r hr).2
  have huv : 0.2945 ≤ 0.3995 - V04.size N r := by linarith only [hr']
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t:=T r)
      (fun _ h => (mem_filter.mp h).2) ?_) ?_
  · intro q hq _
    exact div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (mem_filter.mp (Finset.mem_sdiff.mp hq).1).2.one_le))
  refine (BL09.interval_sharp hn (by norm_num) huv).trans (add_le_add ?_ le_rfl)
  exact (Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le (by norm_num) huv)
    (by norm_num : (0:ℝ) < 0.2945))).trans_eq (by ring)

theorem triangle_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ z ∈ triangle N, residue N z * BP03.orderedActual N z) ≤ 0.190485173 * H N := by
  have hC : 0 ≤ 0.6974 * 46.2602 * H N := mul_nonneg (by norm_num) (P13.hpos (above hn)).le
  have point (z : ℕ × ℕ) (hz : z ∈ triangle N) :
      residue N z * BP03.orderedActual N z ≤ 0.6974 * 46.2602 * H N *
        (Z13.a z.1 * Z13.a z.2) := by
    obtain ⟨hm,hv⟩ := mem_filter.mp hz
    obtain ⟨hp,hl,_⟩ := mem_filter.mp hm
    obtain ⟨pr,pq,_,_⟩ := Article169.R70A01.primes (mem_filter.mp hp).1
    have hf : residue N z ≤ 0.6974 :=
      (A77N05.residue_bound hp (by norm_num) hv).trans
        (by norm_num [A77N05.rowCap,ordinary,min_def])
    have h := mul_le_mul hf (A77N05.ordered_row hn he hp (not_lt.mp hl) (by norm_num)
      (by linarith only [hv]) (by norm_num : (0.0001:ℝ) < 46.2602) (by norm_num))
      (by exact Nat.cast_nonneg _) (by norm_num)
    have inc (p : ℕ) (hp : p.Prime) : 1/(p:ℝ) ≤ Z13.a p :=
      one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast hp.one_lt)) (sub_le_self _ zero_le_one)
    rw [← mul_assoc,← mul_assoc (0.6974:ℝ) 46.2602 (H N)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul (inc _ pr) (inc _ pq)
      (by positivity) (le_trans (by positivity) (inc _ pr))) hC)
  refine (sum_le_sum point).trans ?_
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (triangle_mass hn) hC,P13.hpos (above hn)]

theorem terminal (hn : threshold ≤ N) (he : Even N) :
    tail N 0.2945 ≤ 4.21016001863 * H N := by
  unfold tail
  rw [← sum_filter_add_sum_filter_not _ (fun z => R70A01.level N z < 0.3995)]
  have h : (∑ z ∈ A77N08.region N 0.2945 with ¬ R70A01.level N z < 0.3995,
      residue N z * BP03.orderedActual N z) ≤ Side75A05.highTail N 0.3995 := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      mul_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
    intro z hz
    obtain ⟨hm,hv⟩ := mem_filter.mp hz
    obtain ⟨hp,hl,_⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,by linarith only [hl]⟩,hv⟩
  exact (add_le_add (triangle_upper hn he) (h.trans (A77N05.high3995 hn he))).trans_eq (by ring)

def baseOnly (N : ℕ) (a : ℝ) :=
  A77N08.outside N a - Rank75.credit N - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - A76N11.missed N true - B76N03.missed N -
    B76N08.missed N - A77N08.missed N a - floorFee a * lost N a 0.2945

theorem no_tail (hn : threshold ≤ N) (he : Even N) (a : ℝ) :
    unpaid N a 0.2945 ≤ baseOnly N a + 4.21016001863 * H N := by
  unfold unpaid baseOnly
  linarith only [terminal hn he]

theorem full_upper (hn : threshold ≤ N) (he : Even N) (hj : j ≤ 18) :
    tail N (edge j) + missed N (edge j) 0.2945 ≤
      (4.9664856632 - (price j:ℝ)) * H N + 0.6531213192 * totalErr N := by
  have h := interval_upper hn he hj (le_refl 18)
  rw [show (edge 18:ℝ) = 0.2945 by norm_num [edge,List.getD],
    show (price 18:ℝ) = 0.75632564457 by norm_num [price,List.getD]] at h
  rw [tail_split N (edge_range hj).2 le_rfl]
  have he' : 1.000000000001 * supFee 0.2945 ≤ 0.6531213192 := by norm_num [supFee]
  linarith only [h,terminal hn he,mul_le_mul_of_nonneg_right he' (Band55.total_nonneg N)]

theorem full_shared (hn : threshold ≤ N) (he : Even N) (hj : j ≤ 18)
    (ht : A77N08.Valid (edge j)) :
    Middle76.charge N + 409/566 * B76N08.error N ≤ baseOnly N (edge j) +
      (A77N08.cost (edge j) + 4.9664856632 - (price j:ℝ))*H N +
      (1.000000000001*A77N08.jointFee (edge j))*totalErr N := by
  have h := shared_middle hn he hj (le_refl 18) ht
  rw [show (edge 18:ℝ) = 0.2945 by norm_num [edge,List.getD],
    show (price 18:ℝ) = 0.75632564457 by norm_num [price,List.getD]] at h
  linarith only [h,no_tail hn he (edge j)]

theorem full222 (hn : threshold ≤ N) (he : Even N) :
    tail N 0.222 + missed N 0.222 0.2945 ≤
      4.9664856632 * H N + 0.6531213192 * totalErr N := by
  have h := full_upper hn he (by decide : 0 ≤ 18)
  rw [show (edge 0:ℝ) = 0.222 by norm_num [edge,List.getD],
      show 4.9664856632 - (price 0:ℝ) = 4.9664856632 by norm_num [price,List.getD]] at h
  exact h

theorem base222 (hn : threshold ≤ N) (he : Even N) :
    A77N08.remaining N 0.222 ≤ baseOnly N 0.222 +
      4.9664856632 * H N + 0.6531213192 * totalErr N := by
  have h := full222 hn he
  have hr := refund hn (by norm_num : (0.216:ℝ) ≤ 0.222) (le_refl 0.2945)
  unfold A77N08.remaining baseOnly
  unfold tail at h
  linarith only [h,hr]

theorem full_shared222 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N ≤
      baseOnly N 0.222 + 5.047040373 * H N + 0.743816254418 * totalErr N := by
  have h := full_shared hn he (by decide : 0 ≤ 18)
    (by norm_num [edge,List.getD,A77N08.Valid])
  rw [show (edge 0:ℝ) = 0.222 by norm_num [edge,List.getD],
      show (price 0:ℝ) = 0 by norm_num [price,List.getD]] at h
  have hE : 1.000000000001 * A77N08.jointFee 0.222 ≤ 0.743816254418 := by norm_num [A77N08.jointFee]
  linarith only [h,mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.1 (P13.hpos (above hn)).le,
    mul_le_mul_of_nonneg_right hE (Band55.total_nonneg N)]

theorem full22808 (hn : threshold ≤ N) (he : Even N) :
    tail N 0.22808 + missed N 0.22808 0.2945 ≤
      4.9225177648655 * H N + 0.6531213192 * totalErr N := by
  have h := full_upper hn he (by decide : 3 ≤ 18)
  rw [show (edge 3:ℝ) = 0.22808 by norm_num [edge,List.getD],
      show 4.9664856632 - (price 3:ℝ) = 4.9225177648655 by norm_num [price,List.getD]] at h
  exact h

theorem base22808 (hn : threshold ≤ N) (he : Even N) :
    A77N08.remaining N 0.22808 ≤ baseOnly N 0.22808 +
      4.9225177648655 * H N + 0.6531213192 * totalErr N := by
  have h := full22808 hn he
  have hr := refund hn (by norm_num : (0.216:ℝ) ≤ 0.22808) (le_refl 0.2945)
  unfold A77N08.remaining baseOnly
  unfold tail at h
  linarith only [h,hr]

theorem full_shared22808 (hn : threshold ≤ N) (he : Even N) :
    Middle76.charge N + 409/566 * B76N08.error N ≤
      baseOnly N 0.22808 + 5.0877008623655 * H N + 0.765300353358 * totalErr N := by
  have h := full_shared hn he (by decide : 3 ≤ 18)
    (by norm_num [edge,List.getD,A77N08.Valid])
  rw [show (edge 3:ℝ) = 0.22808 by norm_num [edge,List.getD],
      show (price 3:ℝ) = 0.0439678983345 by norm_num [price,List.getD]] at h
  have hE : 1.000000000001 * A77N08.jointFee 0.22808 ≤ 0.765300353358 := by norm_num [A77N08.jointFee]
  linarith only [h,mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.2.2.2 (P13.hpos (above hn)).le,
    mul_le_mul_of_nonneg_right hE (Band55.total_nonneg N)]

def baseRest (N : ℕ) (a : ℝ) := baseOnly N a -
  max 0 (A77N03.Left.base N - 0.076584186333421 * H N) - (409/566) * B76N08.error N

theorem full_pair_count (hn : threshold ≤ N) (he : Even N) :
    0.30906236240477876 * H N + 5.963748024437799 * (H N / Real.log N) -
      48.185 * totalErr N - (baseRest N 0.222 + (500/89) * (Pair77.charge N - Pair77.rebate N)) -
      (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Surplus77.count hn he
  have hl := left hn he
  unfold A77N03.error at hl
  unfold Surplus77.cost at h
  unfold baseRest
  linarith only [h,hl,full_shared222 hn he,Pair77.separate hn,Pair77.upper hn he,
    Band55.total_nonneg N,P13.hpos (above hn)]

theorem full_strip_count (hn : threshold ≤ N) (he : Even N) :
    0.39431859379924454 * H N + 5.963748024437799 * (H N / Real.log N) -
      44.22 * totalErr N - (baseRest N 0.22808 + (500/89) * Support77.charge N) -
      (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Reduced77.count hn he
  have hl := left hn he
  unfold A77N03.error at hl
  unfold Reduced77.cost at h
  unfold baseRest
  linarith only [h,hl,full_shared22808 hn he,Band55.total_nonneg N]

#print axioms interval_upper
#print axioms shared_middle
#print axioms shared222
#print axioms shared22808
#print axioms pair_count
#print axioms strip_count
#print axioms short_count
#print axioms terminal
#print axioms full222
#print axioms full22808
#print axioms base222
#print axioms base22808
#print axioms full_shared222
#print axioms full_shared22808
#print axioms full_pair_count
#print axioms full_strip_count

end Article169.A78N14
