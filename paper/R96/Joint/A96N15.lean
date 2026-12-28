import B95N09

/-! Integrate each logarithmic moment against the exact reciprocal.
The new loss enters the existing signed inequality only through recovered. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A96N15
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open R74Quartic (band g wt)
open Interior93 (limits weight_nn)
open A95N15 (atom moment)
open private Article169.A95N15.integrate Article169.A95N15.atom_nn
  Article169.A95N15.moment_nn from A95N15
attribute [local irreducible] Mertens52.eps
variable {N : ℕ} {t : Finset ℕ}
local notation "w" => ((0.105 : ℝ) - ordinary)
local notation "z" => (0.079899 : ℝ)

def f (r : ℕ) (x : ℝ) := x^r / (ordinary+x)

def primitive : ℕ → ℝ → ℝ
  | 0, x => log (ordinary+x) - log ordinary
  | r+1, x => x^(r+1) / ((r:ℝ)+1) - ordinary * primitive r x

private theorem deriv (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (primitive r) (f r x) x := by
  have ha : 0 < ordinary+x := add_pos_of_pos_of_nonneg (by norm_num [ordinary]) hx
  induction r with
  | zero =>
    have h := (((hasDerivAt_id' x).const_add ordinary).log ha.ne').sub_const (log ordinary)
    simpa only [show primitive 0 = fun x ↦ log (ordinary+x) - log ordinary from rfl,
      f,pow_zero] using h
  | succ r ih =>
    refine ((((hasDerivAt_pow (r+1) x).div_const ((r:ℝ)+1))).sub
      (ih.const_mul ordinary)).congr_deriv ?_
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,f,pow_succ]
    field_simp
    ring

private theorem monotone (r : ℕ) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    f (r+1) u ≤ f (r+1) v := by
  have ha : 0 < ordinary := by norm_num [ordinary]
  have hv := hu.trans h
  rw [f,f,pow_succ,pow_succ,mul_div_assoc,mul_div_assoc]
  refine mul_le_mul (pow_le_pow_left₀ hu h r) ?_ (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h ha.le]

theorem exact_atom (hn : threshold ≤ N) (r : ℕ) :
    atom N (r+1) ≤ primitive (r+1) w + (1:ℝ)/10^28 * f (r+1) w := by
  have hz (j : ℕ) : primitive j 0 = 0 := by
    induction j with
    | zero => simp [primitive]
    | succ j ih => simp [primitive,ih]
  have h := Article169.A95N15.integrate hn (f (r+1)) (primitive (r+1))
    (by simp [f]) (by
      intro u v hu huv _
      refine ⟨monotone r hu huv,?_⟩
      rcases huv.eq_or_lt with rfl|hlt
      · simp
      obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (primitive (r+1)) (f (r+1)) hlt
        (fun t ht ↦ (deriv (r+1) (hu.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht ↦ deriv (r+1) (hu.trans ht.1.le))
      rw [mul_comm]
      exact (le_div_iff₀ (sub_pos.mpr hlt)).mp ((monotone r hu ht.1.le).trans_eq he))
  rw [hz,sub_zero] at h
  refine le_trans (le_of_eq (sum_congr rfl fun p hp ↦ ?_)) h
  have hh := (limits hp).1
  have hd : 0 < ordinary + g N p := add_pos_of_pos_of_nonneg (by norm_num [ordinary]) hh
  have e : A95N15.measure N p = (ordinary + g N p) * Z13.a p := by
    rw [A95N15.measure,g,add_sub_cancel,Z13.a,mul_one_div]
  rw [e,f,← mul_assoc,div_mul_cancel₀ _ hd.ne']

theorem log_band :
    0.18768216303605063239969981424506799 ≤ log (0.105:ℝ) - log ordinary ∧
    log (0.105:ℝ) - log ordinary ≤ 0.18768216303605063239969981424506800 := by
  rw [← Real.log_div (by norm_num) (by norm_num [ordinary])]
  have h := Real.sum_range_sub_log_div_le (x:=(0.105-ordinary)/(0.105+ordinary))
    (by norm_num [ordinary]) 17
  rw [show (1+(0.105-ordinary)/(0.105+ordinary))/(1-(0.105-ordinary)/(0.105+ordinary)) =
    0.105/ordinary by norm_num [ordinary]] at h
  norm_num [sum_range_succ,ordinary] at h ⊢
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

#print axioms exact_atom
#print axioms log_band

open private Article169.A93N17.moment from A93N17
open private Article169.R74Quartic.primes from R74Quartic
local notation "ε" => ((2:ℝ)/10^28)
local notation "a₀" => (0.187682163036050632399699818:ℝ)

private theorem initialMass (hn : threshold ≤ N) {S : Finset ℕ} (hs : S ⊆ band N)
    {u : ℝ} (hu : ordinary ≤ u) (h : ∀ p ∈ S, V04.size N p ≤ u) :
    ∑ p ∈ S, A95N15.measure N p ≤ u-ordinary+ε := by
  refine (Article169.A93N17.moment hn (by norm_num [ordinary] : 0.01 ≤ ordinary)
    (by linarith only [hu] : ordinary ≤ u+1/10^28) (r:=S) ?_).trans_eq (by ring)
  intro q hq
  have hq' := hs hq
  have hl := (BM19.band_size hq').1
  rw [band,BD11.band_eq hn (by decide : 0 < 16),
    show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]] at hq'
  obtain ⟨hb,hd⟩ := mem_filter.mp hq'
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hcut : Cut.z N 0.105 ≤ N :=
    Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le hN (by norm_num))
  exact V04.mem_band.mpr ⟨Nat.primesBelow_mono hcut (mem_sdiff.mp hb).1,hd,hl,by linarith only [h q hq]⟩

private theorem log_step {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
    (v-u)/v ≤ log v - log u := by
  have hv' := hu.trans_le hv
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv')
  rw [Real.log_div hu.ne' hv'.ne'] at h
  rw [sub_div,div_self hv'.ne']
  linarith only [h]

/-- The zeroth moment needs the opposite direction of partial summation. -/
theorem mass (hn : threshold ≤ N) : Z10.mass (band N) ≤ a₀ := by
  have ha : 0 < ordinary := by norm_num [ordinary]
  have key (S : Finset ℕ) (hs : S ⊆ band N) (u : ℝ) (hu : ordinary ≤ u)
      (hl : ∀ p ∈ S, V04.size N p ≤ u) :
      (∑ p ∈ S, Z13.a p) + (u-ordinary+ε-∑ p ∈ S, A95N15.measure N p)/u ≤
        log u - log ordinary + ε/ordinary := by
    induction S using Finset.strongInductionOn generalizing u with
    | _ S ih =>
      have hu' := ha.trans_le hu
      rcases S.eq_empty_or_nonempty with rfl|hne
      · rw [sum_empty,sum_empty,sub_zero,zero_add,add_div]
        linarith only [log_step ha hu,div_le_div_of_nonneg_left
          (by norm_num : 0 ≤ ε) ha hu]
      obtain ⟨p,hp,hmax⟩ := S.exists_max_image (V04.size N) hne
      have h1 := (BM19.band_size (hs hp)).1
      have h2 := ha.trans_le h1
      have hi := ih (S.erase p) (erase_ssubset hp) ((erase_subset _ _).trans hs)
        _ h1 (fun q hq ↦ hmax q (mem_of_mem_erase hq))
      have hh := div_le_div_of_nonneg_left (sub_nonneg.mpr (initialMass hn hs h1 hmax)) h2 (hl p hp)
      have hx : A95N15.measure N p / V04.size N p = Z13.a p := by
        rw [A95N15.measure,Z13.a,div_right_comm,div_self h2.ne']
      rw [← add_sum_erase S (A95N15.measure N) hp] at hh ⊢
      rw [← add_sum_erase S Z13.a hp]
      have hx' := log_step h2 (hl p hp)
      simp only [add_div,sub_div] at hh hi hx' ⊢
      linarith only [hh,hi,hx,hx']
  have hw : ordinary ≤ 0.105 := by norm_num [ordinary]
  have h (p : ℕ) (hp : p ∈ band N) := (BM19.band_size hp).2.le
  have h0 := div_nonneg (sub_nonneg.mpr (initialMass hn (Subset.refl _) hw h))
    (by norm_num : (0:ℝ) ≤ 0.105)
  change (∑ p ∈ band N, Z13.a p) ≤ _
  have h1 := key (band N) (Subset.refl _) _ hw h
  have h2 := log_band.2
  unfold ordinary at h1 h2 h0
  linarith only [h1,h2,h0]

#print axioms mass
private def cap : ℕ → ℝ
  | 0 => 0.187682163036050632399699818
  | 1 => 0.0016334061761487700261358
  | 2 => 0.000019261947885591909108536
  | 3 => 2.5717549619389969013063e-7
  | 4 => 3.6741520845357972397479e-9
  | 5 => 5.477569923615846635393e-11
  | 6 => 8.4087806886474031706803e-13
  | 7 => 1.3187136702540067855657e-14
  | 8 => 2.1019787288224589791318e-16
  | 9 => 3.3936024336826604697778e-18
  | 10 => 5.5357659758322434049643e-20
  | 11 => 9.1073078828349290770458e-22
  | 12 => 1.5090385896289267710111e-23
  | _ => 0

theorem costs (hn : threshold ≤ N) (r : ℕ) (hr : r < 12) :
    atom N (r+1) ≤ cap (r+1) := by
  have h := exact_atom hn r
  have h1 := log_band.1
  have h2 := log_band.2
  interval_cases r <;> refine h.trans ?_
  all_goals
    norm_num [primitive,ordinary,f,cap] at h1 h2 ⊢
    linarith only [h1,h2]

#print axioms costs

private def row0 : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | _ => 0

private def row1 : ℕ → ℝ
  | 0 => 0.1876821630360506323997
  | 1 => 0.0016334061761487700261358
  | 2 => 0.000019261947885591909108536
  | 3 => 2.5717549619389969013063e-7
  | 4 => 3.6741520845357972397479e-9
  | 5 => 5.477569923615846635393e-11
  | 6 => 8.4087806886474031706803e-13
  | 7 => 1.3187136702540067855657e-14
  | 8 => 2.1019787288224589791318e-16
  | 9 => 3.3936024336826604697778e-18
  | 10 => 5.5357659758322434049643e-20
  | 11 => 9.1073078828349290770458e-22
  | 12 => 1.5090385896289267710111e-23
  | _ => 0

private def row2 : ℕ → ℝ
  | 0 => 0.017612297160945345166944
  | 1 => 0.00030656120425604549391048
  | 2 => 0.0000062831397797365181743251
  | 3 => 1.4265500732848539925589e-7
  | 4 => 3.4829288949398296478457e-9
  | 5 => 8.9824345300788974453357e-11
  | 6 => 2.4176058554921600393361e-12
  | 7 => 6.7317844293977453413841e-14
  | 8 => 1.9266335440847280210061e-15
  | 9 => 5.6394630163672006546642e-17
  | 10 => 1.6818323409281047695902e-18
  | 11 => 5.0948883214149795006723e-20
  | 12 => 1.5641102708825436049196e-21
  | _ => 0

private def row3 : ℕ → ℝ
  | 0 => 0.0011018380090666386521257
  | 1 => 0.000028768034958855574703084
  | 2 => 8.3998611445911688851057e-7
  | 3 => 2.6602302463556670980153e-8
  | 4 => 8.9732045079681386413079e-10
  | 5 => 3.1845644221024416200606e-11
  | 6 => 1.1786557648685441376335e-12
  | 7 => 4.5190056789826423948162e-14
  | 8 => 1.7853755011782520546701e-15
  | 9 => 7.2378273739177625800758e-17
  | 10 => 3.0003722685692806909452e-18
  | 11 => 1.2681905613431841551134e-19
  | 12 => 5.4524771041058722625497e-21
  | _ => 0

private def row4 : ℕ → ℝ
  | 0 => 0.000051698835214240577599808
  | 1 => 0.0000017997490091249120393487
  | 2 => 6.8213432286464362087821e-8
  | 3 => 2.763661024240465044545e-9
  | 4 => 1.1823529284078252454813e-10
  | 5 => 5.2946269856072103511444e-12
  | 6 => 2.4651999901741631833252e-13
  | 7 => 1.1871863973837569641495e-14
  | 8 => 5.8883629305853940884881e-16
  | 9 => 2.9975098257348659158658e-17
  | 10 => 1.5615081802601818068043e-18
  | 11 => 8.3035727418998410335009e-20
  | 12 => 4.4977576971042636813499e-21
  | _ => 0

private def price : ℕ → ℕ → ℝ
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | _ => row4

private theorem at_zero (hn : threshold ≤ N) (k : ℕ) (hk : k ≤ 4) :
    moment N k 0 ≤ price k 0 := by
  have hu := (Z10.layer_le (band N) Article169.R74Quartic.primes k).trans
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Z10.mass_nonneg _ Article169.R74Quartic.primes) (mass hn) k)
      (Nat.cast_nonneg _))
  simp only [moment,pow_zero,one_mul]
  refine hu.trans ?_
  interval_cases k <;> norm_num [Nat.factorial,price,row0,row1,row2,row3,row4]

private theorem recurrence0 (r : ℕ) (hr : r < 12) :
    (∑ i ∈ range (r+1), (r.choose i:ℝ) * (cap (i+1) * price 0 (r-i))) ≤
      price 1 (r+1) := by
  interval_cases r <;> norm_num [sum_range_succ,Nat.choose,cap,price,row0,row1]

private theorem recurrence1 (r : ℕ) (hr : r < 12) :
    (∑ i ∈ range (r+1), (r.choose i:ℝ) * (cap (i+1) * price 1 (r-i))) ≤
      price 2 (r+1) := by
  interval_cases r <;> norm_num [sum_range_succ,Nat.choose,cap,price,row1,row2]

private theorem recurrence2 (r : ℕ) (hr : r < 12) :
    (∑ i ∈ range (r+1), (r.choose i:ℝ) * (cap (i+1) * price 2 (r-i))) ≤
      price 3 (r+1) := by
  interval_cases r <;> norm_num [sum_range_succ,Nat.choose,cap,price,row2,row3]

private theorem recurrence3 (r : ℕ) (hr : r < 12) :
    (∑ i ∈ range (r+1), (r.choose i:ℝ) * (cap (i+1) * price 3 (r-i))) ≤
      price 4 (r+1) := by
  interval_cases r <;> norm_num [sum_range_succ,Nat.choose,cap,price,row3,row4]

theorem integrated (hn : threshold ≤ N) (k r : ℕ) (hk : k ≤ 4) (hr : r ≤ 12) :
    moment N k r ≤ price k r := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => exact at_zero hn 0 hk
    | succ r =>
      have h : price 0 (r+1) = 0 := by have hr' : r < 12 := hr; interval_cases r <;> rfl
      rw [h]
      refine sum_nonpos fun t ht ↦ ?_
      have e : t = ∅ := card_eq_zero.mp (mem_powersetCard.mp ht).2
      simp [e,Quartic70.excess]
  | succ k ih =>
    cases r with
    | zero => exact at_zero hn _ hk
    | succ r =>
      have h : (∑ i ∈ range (r+1), (r.choose i:ℝ) * (cap (i+1) * price k (r-i))) ≤
          price (k+1) (r+1) := by
        have hh : k < 4 := by omega
        interval_cases k
        · exact recurrence0 r hr
        · exact recurrence1 r hr
        · exact recurrence2 r hr
        · exact recurrence3 r hr
      refine (A95N15.step N k r).trans (le_trans (sum_le_sum fun i hi ↦ ?_) h)
      have hu := costs hn i (by have := mem_range.mp hi; omega)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hu (ih (r-i) (by omega) (by omega))
          (Article169.A95N15.moment_nn _ _ _) ((Article169.A95N15.atom_nn _ _).trans hu))
        (Nat.cast_nonneg _)

#print axioms integrated

/- The residual after multiplication by the denominator factors into the
distance to the right endpoint, four squares, and a positive quartic.
The quartic coefficients come from cancelling the top four terms of
the monic contact polynomial times that quartic. -/
private def c0 : ℝ :=
    729679664158164303562499231944979474180407911824647485316704417540945258628037109240444833241141000000 /
    110743558231339027736861004792153680708502242938427762786505699764964089185617015216681792008813144759
private def c1 : ℝ :=
    1379790330723836276711671770775198647755584300573351401838818794061815535541785042216739369233000000000000 /
    31783401212394300960479108375348106363340143723328767919727135832544693596272083367187674306529372545833
private def c2 : ℝ :=
    9098561132494297198384620358263096767815771398595392868973603686884156273862099921724067000000000000000000 /
    31783401212394300960479108375348106363340143723328767919727135832544693596272083367187674306529372545833
private def c3 : ℝ :=
    59332327158836387454964837808983101473877769734877711775015068323173246365243512633000000000000000000000000 /
    31783401212394300960479108375348106363340143723328767919727135832544693596272083367187674306529372545833
private def c4 : ℝ :=
    422385293420517997666018155904952094515838480052417800727599197923472097920667000000000000000000000000000000 /
    31783401212394300960479108375348106363340143723328767919727135832544693596272083367187674306529372545833
private def c5 : ℝ :=
    1794311562644435200949466194683828798291434407726831519410568907020976033000000000000000000000000000000000000 /
    31783401212394300960479108375348106363340143723328767919727135832544693596272083367187674306529372545833
private def c6 : ℝ :=
    30694355717327101151678867482057428655278493597949969881705132797267000000000000000000000000000000000000000000 /
    31783401212394300960479108375348106363340143723328767919727135832544693596272083367187674306529372545833
private def c7 : ℝ :=
    654401277873733085725190462975374566548883618729427007759433000000000000000000000000000000000000000000000000 /
    31783401212394300960479108375348106363340143723328767919727135832544693596272083367187674306529372545833
private def c8 : ℝ :=
    19110363486532275154603757551526586749450774374442660283000000000000000000000000000000000000000000000000000000 /
    648640841069271448173043028068328701292655994353648324892390527194789665230042517697707638908762705017
private def c9 : ℝ :=
    125916447701231314300475491730910765837155162038017000000000000000000000000000000000000000000000000000000000000 /
    648640841069271448173043028068328701292655994353648324892390527194789665230042517697707638908762705017
private def c10 : ℝ :=
    829652026915680905356057335797010757870093683000000000000000000000000000000000000000000000000000000000000000000 /
    648640841069271448173043028068328701292655994353648324892390527194789665230042517697707638908762705017
private def c11 : ℝ :=
    38265512475301247887076312153377907612319000000000000000000000000000000000000000000000000000000000000000000000000 /
    4540485887484900137211301196478300909048591960475538274246733690363527656610297623883953472361338935119
private def c12 : ℝ :=
    1764895881036942079353132552029507067000000000000000000000000000000000000000000000000000000000000000000000000000000 /
    31783401212394300960479108375348106363340143723328767919727135832544693596272083367187674306529372545833

def value (x : ℝ) :=
  c0 + c1*x + c2*x^2 + c3*x^3 + c4*x^4 + c5*x^5 +
  c6*x^6 + c7*x^7 + c8*x^8 + c9*x^9 +
  c10*x^10 + c11*x^11 + c12*x^12

private def q (x : ℝ) :=
  (4494124057882839527039 /
    5577378177283200000000000)*x^0 +
  (437418492278921 /
    60676437960000000)*x^1 +
  (143208987461 /
    2640402000000)*x^2 +
  (44218 /
    143625)*x^3 +
  (1)*x^4

theorem reciprocal {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 0.42-4*ordinary) :
    1 ≤ value x * (0.499899 - (4*ordinary+x)) := by
  have hq : 0 ≤ q x := by unfold q; positivity
  have h := mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg
    (mul_nonneg (sq_nonneg (x-0.0105)) (sq_nonneg (x-0.0235)))
    (mul_nonneg (mul_nonneg (sq_nonneg (x-0.036)) (sq_nonneg (x-0.048))) hq))
  unfold q ordinary at h
  unfold value ordinary c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  linarith only [h]

#print axioms reciprocal
def tariff (N : ℕ) (t : Finset ℕ) :=
  3.56214483598042 * z * value (Quartic70.excess N t) + 1 / 10^30

theorem factor (hn : threshold ≤ N) (ht : t ∈ Quartic70.window N) :
    Kernel53.factor true N z (BE07.radius N t) ≤ tariff N t := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hl,hu⟩ := Quartic70.size_sum ht
  let s := (0.499899 - (4 * ordinary + Quartic70.excess N t)) / z
  have hs : log (Kernel53.level N z (BE07.radius N t)) / log (Core53.z N z) = s := by
    rw [Quartic70.level_eq hn ht, Core53.z, log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    exact mul_div_mul_right _ _ (log_pos hN).ne'
  have hp : 0 < s := div_pos (by linarith only [hu]) (by norm_num)
  have ht' : s ≤ 3 := by
    unfold s ordinary
    rw [div_le_iff₀ (by norm_num : 0 < z)]
    linarith only [hl]
  simp only [Kernel53.factor, ite_true, hs, tariff]
  rw [buchstabF_on_zero_three _ hp ht']
  refine add_le_add ?_ QuarticEnvelope74.residual
  rw [div_le_iff₀ hp]
  refine A90N06.c_upper.trans ?_
  have h := reciprocal hl hu
  unfold s
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num : 0 < z)]
  linarith only [h]

theorem tariff_bound (hn : threshold ≤ N) :
    (∑ t ∈ Quartic70.window N, tariff N t * wt t) ≤
      0.00012682057604220429657 := by
  change (∑ t ∈ (band N).powersetCard 4, tariff N t * wt t) ≤ _
  simp only [tariff,value,add_mul,mul_add,mul_assoc,sum_add_distrib,← mul_sum]
  have h (r : ℕ) (hr : r ≤ 12) := integrated hn 4 r (by decide) hr
  simp only [moment] at h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  simp only [pow_zero,one_mul] at h0
  simp only [pow_one] at h1
  unfold c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have h12 := h 12 (by decide)
  simp only [price,row4] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Quartic70.window N,
      Ideal53.price true N (modulus t) z (BE07.radius N t) (T09.X N)) ≤
    0.001782365698761393 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z).le
  have h := mul_le_mul (tariff_bound hn) (Quartic70.scale hn he) hx (by norm_num)
  refine le_trans ?_ (h.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have hw := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor hn ht) (by unfold wt; positivity : 0 ≤ wt t)) hx
    unfold Ideal53.price
    unfold wt at hw ⊢
    convert hw using 1
    ring
  · linarith only [P13.hpos (above hn)]

theorem quartic (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.001782365698761393 * H N +
      1.00000000000001 * A85N12.fee a 4 := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  have hc : (0.079899:ℝ) ≤ ordinary := by norm_num [ordinary]
  have h := A85N12.localized a (s := Quartic70.window N) (D := BE07.radius N) (k := 4)
    hn he le_rfl hc (fun _ ht ↦ Quartic70.eligible hn ht)
    (fun _ ht => (mem_powersetCard.mp ht).2) (fun _ ht ↦ Quartic70.support hn ht) true
  refine le_trans ?_ (add_le_add (upper hn he) h)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Cut70.monotone N _ hc).trans
    ((Test53.tests hn he (by norm_num : (0:ℝ) < 0.079899) _ (BE07.radius N t)).2.trans ?_)
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _


theorem fourth (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.001782365704795393 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h := quartic a hn he
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h
  linarith only [h,ha,A85N12.split_net a,hx 1,hx 2,hx 3,hx 4,P13.hpos (above hn)]

#print axioms tariff_bound
#print axioms upper
#print axioms fourth

/-- Use exactly the multiplicities in Union92.combined after reserving
the bill-minus-crowded term. No separate savings on short tuples. -/
theorem loss (hn : threshold ≤ N) (he : Even N) :
    7 * Quartic70.fourth N + A92N08.bill N ≤ 0.012646041150196281 * H N := by
  linarith only [fourth hn he,A94N15.short_bound hn he]

/-- This is the part of the existing refund which can be converted to
a fixed coefficient without losing the cross term. -/
theorem recovered_floor (hn : threshold ≤ N) (he : Even N) :
    0.0000002879760510424 * H N ≤ B95N09.recovered N := by
  unfold B95N09.recovered
  linarith only [loss hn he,B90N08.cross_lower hn he]

/-- Keep the entire unspent balance, including all signed terms of B95N09. -/
def remainder (N : ℕ) := B95N09.extra N - 0.0000002879760510424 * H N

theorem remainder_eq (N : ℕ) :
    remainder N = A95N17.extra N + A95N20.gain N +
      (B90N08.cross N - 0.00000279766423 * H N) / 36 +
      (0.012646041150196281 * H N - (7 * Quartic70.fourth N + A92N08.bill N)) / 6 +
      0.000007696815 * (H N / log N) := by
  unfold remainder B95N09.extra B95N09.recovered
  ring

theorem remainder_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ remainder N := by
  unfold remainder B95N09.extra
  linarith only [recovered_floor hn he,A95N17.extra_nn hn he,A95N20.gain_nn hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.7665802844407608424 * H N + Best93.credit N + A95N16.earned N + remainder N <
      (D12 N:ℝ) := by
  unfold remainder
  linarith only [B95N09.signed hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.7665816180132332604 * H N + remainder N < (D12 N:ℝ) := by
  unfold remainder
  linarith only [B95N09.chen hn he]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.7665816180132332604 * H N < (D12 N:ℝ) :=
  lt_of_le_of_lt (le_add_of_nonneg_right (remainder_nn hn he)) (chen hn he)

#print axioms loss
#print axioms recovered_floor
#print axioms remainder_nn
#print axioms signed
#print axioms chen
#print axioms d12

/-- Original exponent and threshold. The target follows when the
remaining switched count covers this deficit. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + ((A95N02.far N).card + B95N09.refund N + remainder N -
      2.08684422993013603730 * H N) < (D b170 N:ℝ) := by
  unfold remainder
  linarith only [B95N09.far_margin hn he]

#print axioms remainder_eq
#print axioms margin
end Article169.A96N15
