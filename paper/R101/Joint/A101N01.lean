import High100

/-! Two ordered projections for the half-open minimum-factor band.
The pair containing the two larger factors is never used. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A101N01
open Finset Real Tables Angle Pricing
open V04 (size)
open C86N05 (strip)
open A88N05 (region)
open A95N10 (d prod logpos term cells count u bill info)
open B95N20 (rate discrepancy)
open A99N02 (rank3 triples shift label weight Triple prod3)
open private Article169.A94N20.fall Article169.A94N20.eps from A94N20
variable {N : ℕ} {t : Triple}

def layer (N : ℕ) := (triples N).filter fun t =>
  0.28 ≤ size N t.1 ∧ size N t.1 < 0.2945

def cost (N : ℕ) := ∑ t ∈ layer N, weight (label N t)

def sector (N : ℕ) := ((strip N 0.28 0.2945) ×ˢ (strip N 0.28 0.44)).filter fun z =>
  size N z.1 < 0.2945 ∧ size N z.1 ≤ size N z.2 ∧ 2*size N z.1 + size N z.2 ≤ 1

def modSet (N : ℕ) := A95N10.S N ∩ (sector N).image prod
def box (N : ℕ) := region (modSet N) (A95N10.P N) N

theorem disjoint (N : ℕ) : Disjoint (layer N) (A100N02.actual N) := by
  refine disjoint_left.mpr ?_
  rintro ⟨a,b,c⟩ ht hu
  have h := (mem_filter.mp (mem_filter.mp hu).2).2
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
  rw [(A99N02.recover h₁).2.2] at h
  exact h₂.2.not_ge (h.2 a (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
    (by simp [(A99N02.recover h₁).2.1])))

theorem minimum {a b c : ℕ} (h : (a,b,c) ∈ triples N) : (a*b*c).minFac = a := by
  obtain ⟨ht,hab,hbc,_,_,hr⟩ := mem_filter.mp h
  change a < b at hab
  change b < c at hbc
  have pa := (mem_filter.mp (mem_product.mp ht).1).2
  have hpos : 1 < a*b*c := hr.1
  have hp := Nat.minFac_prime hpos.ne'
  have hd := Nat.minFac_dvd (a*b*c)
  have hm := (Nat.mem_primeFactorsList (zero_lt_one.trans hpos).ne').mpr ⟨hp,hd⟩
  rw [(A99N02.recover h).2.1] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have ub := Nat.minFac_le_of_dvd pa.two_le (show a ∣ a*b*c from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  omega

theorem layer_iff (N : ℕ) (t : Triple) :
    t ∈ layer N ↔ t ∈ triples N ∧ size N (prod3 t).minFac ∈ Set.Ico (0.28:ℝ) 0.2945 := by
  obtain ⟨a,b,c⟩ := t
  rw [layer,mem_filter,Set.mem_Ico]
  exact and_congr_right fun ht => by rw [prod3,minimum ht]

lemma sizes (hn : threshold ≤ N) {a b c : ℕ} (h : (a,b,c) ∈ triples N) :
    size N a ≤ size N b ∧ size N b ≤ size N c ∧
    size N a + size N b + size N c ≤ 1 := by
  obtain ⟨ht,hab,hbc,hl,_⟩ := mem_filter.mp h
  obtain ⟨ha,hbc'⟩ := mem_product.mp ht
  obtain ⟨hb,hc⟩ := mem_product.mp hbc'
  have pa : 0 < (a:ℝ) := Nat.cast_pos.mpr (mem_filter.mp ha).2.pos
  have pb : 0 < (b:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hb).2.pos
  have pc : 0 < (c:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hc).2.pos
  have hp := logpos hn
  unfold size
  refine ⟨div_le_div_of_nonneg_right (log_le_log pa (Nat.cast_le.mpr hab.le)) hp.le,
    div_le_div_of_nonneg_right (log_le_log pb (Nat.cast_le.mpr hbc.le)) hp.le,?_⟩
  rw [← add_div,← add_div,← log_mul pa.ne' pb.ne',← log_mul (by positivity) pc.ne',
    ← Nat.cast_mul,← Nat.cast_mul,div_le_iff₀ hp,one_mul]
  exact log_le_log (by push_cast; positivity) (Nat.cast_le.mpr hl.le)

lemma level_lower {q : ℕ} (h : 0.28 ≤ size N q) : 15 ≤ level N q := by
  have he : ∀ i ∈ range 15, edges.getD (i+1) 0 ≤ (0.28:ℚ) := by decide +kernel
  rw [← card_range 15]
  apply card_le_card
  intro i hi
  have hq : (↑(edges.getD (i+1) 0):ℝ) ≤ 0.28 := by
    have v := Rat.cast_le (K:=ℝ) |>.mpr (he i hi)
    norm_num at v ⊢
    exact v
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans (by decide)),hq.trans h⟩

lemma level_upper {q : ℕ} (h : size N q < 0.2945) : level N q ≤ 15 := by
  have he : ∀ i ∈ range 24, 15 ≤ i → (0.2945:ℚ) ≤ edges.getD (i+1) 0 := by decide +kernel
  rw [← card_range 15]
  apply card_le_card
  intro i hi
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  apply mem_range.mpr
  by_contra! hu
  have hq : (0.2945:ℝ) ≤ ↑(edges.getD (i+1) 0) := by
    have v := Rat.cast_le (K:=ℝ) |>.mpr (he i hi hu)
    norm_num at v ⊢
    exact v
  exact h.not_ge (hq.trans ha)

lemma tariff (hn : threshold ≤ N) (ht : t ∈ layer N) :
    weight (label N t) ≤ 14.8301887 := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨ht,hl,hu⟩ := mem_filter.mp ht
  change 0.28 ≤ size N a at hl
  change size N a < 0.2945 at hu
  obtain ⟨hab,hbc,_⟩ := sizes hn ht
  have ha := le_antisymm (level_upper hu) (level_lower hl)
  have hr : rough N (a*b*c) := (mem_filter.mp ht).2.2.2.2.2
  have h₁ : ∀ i ∈ V20.low N (a*b*c), i = 15 := by
    intro i hi
    obtain ⟨hi,hlt⟩ := List.mem_filter.mp hi
    have hu := of_decide_eq_true hlt
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ((List.mem_insertionSort (· ≤ ·)).mp hi)
    have hq := List.mem_dedup.mp hq
    rw [(A99N02.recover ht).2.1] at hq
    have hq' : 0.28 ≤ size N q := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl
      · exact hl
      · exact hl.trans hab
      · exact (hl.trans hab).trans hbc
    exact le_antisymm (Nat.le_of_lt_succ hu) (level_lower hq')
  have hmem : 15 ∈ V20.low N (a*b*c) := by
    refine List.mem_filter.mpr ⟨(List.mem_insertionSort (· ≤ ·)).mpr
      (List.mem_map.mpr ⟨a,List.mem_dedup.mpr ?_,ha⟩),by decide⟩
    simp [(A99N02.recover ht).2.1]
  have hlen : (V20.low N (a*b*c)).length ≤ 3 := by
    refine (List.length_filter_le _ _).trans ?_
    rw [marks,List.length_insertionSort,List.length_map,(A99N02.recover ht).2.1]
    obtain ⟨_,hab',hbc',_⟩ := mem_filter.mp ht
    change a < b at hab'
    change b < c at hbc'
    have nd : [a,b,c].Nodup := by simp [hab'.ne,hbc'.ne,(hab'.trans hbc').ne]
    rw [List.dedup_eq_self.mpr nd]
    exact le_rfl
  have hpos := List.length_pos_of_mem hmem
  have hw : units (V20.low N (a*b*c)) ≤ 148301887 := by
    rw [List.eq_replicate_of_mem h₁]
    generalize (V20.low N (a*b*c)).length = k at hlen hpos ⊢
    interval_cases k <;> decide +kernel
  rw [← A99N02.exact_weight ht,U20.residual,W,ite_eq_left hr,V20.units_low]
  refine max_le ((sub_le_self _ (sum_nonneg fun i _ => charge_nonneg N i _)).trans ?_) (by norm_num)
  have hr' : (units (V20.low N (a*b*c)):ℝ) ≤ 148301887 := by exact_mod_cast hw
  linarith only [hr']

def f (x : ℝ) := 1.13323 + 32 * (0.2945-x) + 97.5 * (0.2945-x)^2
def F (x : ℝ) := 1.13323*x - 16*(0.2945-x)^2 - 32.5*(0.2945-x)^3

theorem slope {x : ℝ} (ha : 0.28 ≤ x) (hb : x ≤ 0.2945) :
    log ((1-2*x)/x) + 1/10^36 ≤ x * f x := by
  let t := (1-3*x)/(1-x)
  have hp : 0 < x := by linarith
  have hu : 0 < 1-x := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hu.le
  have hq : t ≤ 2/9 := (div_le_iff₀ hu).mpr (by linarith)
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le
    (by rw [abs_of_nonneg ht]; linarith : |t| < 1) 2)).2
  rw [abs_of_nonneg ht,show (1+t)/(1-t) = (1-2*x)/x by
    rw [div_eq_div_iff (by linarith : 1-t ≠ 0) hp.ne']
    unfold t
    field_simp
    ring] at h
  norm_num [sum_range_succ] at h
  have h2 : t^2 ≤ (2/9:ℝ)^2 := pow_le_pow_left₀ ht hq 2
  have h5 : t^5/(1-t^2) ≤ 0.05216*t^3 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-t^2)]
    linarith only [mul_le_mul_of_nonneg_right h2 (pow_nonneg ht 3),pow_nonneg ht 3]
  have hlog : log ((1-2*x)/x) ≤ 2*t+0.771*t^3 := by
    linarith only [h,h5,pow_nonneg ht 3]
  refine (add_le_add hlog le_rfl).trans ?_
  let z := 0.2945-x
  have hz : 0 ≤ z := sub_nonneg.mpr hb
  have hz' : z ≤ 0.0145 := by unfold z; linarith
  have k (i : ℕ) := mul_le_mul_of_nonneg_right hz' (pow_nonneg hz i)
  apply le_of_mul_le_mul_right _ (pow_pos hu 3)
  rw [add_mul,add_mul,show 2*t*(1-x)^3 = 2*(1-3*x)*(1-x)^2 by
    unfold t; field_simp, show 0.771*t^3*(1-x)^3 = 0.771*(1-3*x)^3 by
      unfold t; field_simp]
  have h₁ := k 2
  have h₂ := k 3
  have h₃ := k 4
  have h₄ := k 5
  unfold f
  unfold z at hz h₁ h₂ h₃ h₄
  linarith only [hz,h₁,h₂,h₃,h₄,sq_nonneg (0.2945-x)]


def factor (x : ℝ) := 1 - (0.2945-x)*25/18
def disc (N s : ℕ) := min 1 (max 0 (factor (size N s.minFac)))
def scaled (N : ℕ) (x : ℕ × ℕ) := disc N x.1 * term N x

lemma disc_nn (N s : ℕ) : 0 ≤ disc N s := le_min zero_le_one (le_max_left _ _)

lemma factor_nn {x : ℝ} (ha : 0.28 ≤ x) : 0 ≤ factor x := by
  unfold factor
  linarith

lemma factor_pay {x : ℝ} (ha : 0.28 ≤ x) (hb : x ≤ 0.2945) :
    0.7055 ≤ factor x * (1-x) := by
  unfold factor
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

lemma disc_eq (hn : threshold ≤ N) {a b : ℕ} (pa : a.Prime) (pb : b.Prime)
    (ha : 0.28 ≤ size N a) (hu : size N a ≤ 0.2945) (hab : size N a ≤ size N b) :
    disc N (a*b) = factor (size N a) := by
  have le : a ≤ b := Nat.cast_le (α:=ℝ) |>.mp ((log_le_log_iff (Nat.cast_pos.mpr pa.pos)
    (Nat.cast_pos.mpr pb.pos)).mp ((div_le_div_iff_of_pos_right (logpos hn)).mp hab))
  have h1 : 1 < a*b := pa.one_lt.trans_le (Nat.le_mul_of_pos_right a pb.pos)
  have pm := Nat.minFac_prime h1.ne'
  have hm : (a*b).minFac = a := by
    have up := Nat.minFac_le_of_dvd pa.two_le (dvd_mul_right a b)
    rcases pm.dvd_mul.mp (Nat.minFac_dvd _) with h|h
    · exact (Nat.prime_dvd_prime_iff_eq pm pa).mp h
    have e := (Nat.prime_dvd_prime_iff_eq pm pb).mp h
    omega
  rw [disc,hm,max_eq_right (factor_nn ha),min_eq_right]
  unfold factor
  linarith

def g (x : ℝ) := 1.13323 + 30.43 * (0.2945-x) + 53.06 * (0.2945-x)^2
def G (x : ℝ) := 1.13323*x - 15.215*(0.2945-x)^2 - (53.06/3)*(0.2945-x)^3

lemma major {x : ℝ} (hb : x ≤ 0.2945) : factor x * f x ≤ g x := by
  have hd := sub_nonneg.mpr hb
  unfold factor f g
  linarith only [hd,sq_nonneg (0.2945-x),pow_nonneg hd 3]
theorem volume (hn : threshold ≤ N) :
    (∑ s ∈ modSet N, disc N s * ((1:ℝ)/s)) ≤ 0.019684708765 := by
  have h := Article169.A94N20.fall hn (by norm_num : (0.087:ℝ) ≤ 0.28)
    (by norm_num : (0.28:ℝ) ≤ 0.2945) g G (by norm_num [g]) (by
      intro x y _ hxy hy
      have hv : 0 ≤ 0.2945-y := by linarith
      have hd := sub_nonneg.mpr hxy
      unfold g G
      constructor
      · linarith only [hd,mul_nonneg hv hd,sq_nonneg (y-x)]
      · linarith only [sq_nonneg (y-x),mul_nonneg hv (sq_nonneg (y-x)),pow_nonneg hd 3])
  have sub : modSet N ⊆ (sector N).image prod := inter_subset_right
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => mul_nonneg (disc_nn _ _) (by positivity))) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => mul_nonneg (disc_nn _ _) (by positivity))) ?_
  refine le_trans ?_ (h.trans (by norm_num [g,G,Article169.A94N20.eps]))
  unfold sector
  rw [sum_filter,sum_product]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
  let T := (strip N 0.28 0.44).filter fun q =>
    size N p < 0.2945 ∧ size N p ≤ size N q ∧ 2*size N p + size N q ≤ 1
  have ht : T ⊆ strip N (size N p) (1-2*size N p) := by
    intro q hq
    obtain ⟨hq,_,h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,h1,by linarith⟩
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) ht
    (fun _ _ _ => by positivity)).trans ((B95N20.reciprocal hn
    ((by norm_num [d] : d ≤ 0.28).trans ha) (by linarith)).trans (slope ha hb))
  have hd := factor_nn ha
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ factor (size N p) * (1/(p:ℝ)))).trans ?_)
  · rw [mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun q hq => ?_
    simp only [prod]
    split
    next hq' =>
      rw [disc_eq hn (mem_filter.mp hp).2 (mem_filter.mp (mem_filter.mp hq).1).2 ha hb hq'.2.1]
      simp only [Nat.cast_mul,one_div,mul_inv]
      exact le_of_eq (by ring)
    · exact le_rfl
  · unfold C86N05.W
    have hx := (by norm_num : (0:ℝ) ≤ 0.28).trans ha
    have hm := mul_le_mul_of_nonneg_left (major hb) (show 0 ≤ size N p / p by positivity)
    exact le_trans (le_of_eq (by ring)) hm

theorem ap (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, scaled N x) ≤ 0.15747767013 * H N := by
  have sub : modSet N ⊆ A95N10.S N := inter_subset_left
  let T := (modSet N).filter fun s => 0 ≤ discrepancy N s
  have h : (∑ s ∈ modSet N, disc N s * u N s * discrepancy N s) ≤ ∑ s ∈ T, discrepancy N s := by
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun s hs => ?_
    have hi := info hn (sub hs)
    split
    · exact mul_le_of_le_one_left (by assumption) ((mul_le_of_le_one_left (B95N20.dp.le.trans hi.2.2.1) (min_le_left _ _)).trans hi.2.2.2)
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (disc_nn _ _) (B95N20.dp.le.trans hi.2.2.1))
        (le_of_not_ge (by assumption))
  have ht := h.trans (B95N20.transfer hn he ((filter_subset _ _).trans sub))
  unfold discrepancy at ht
  simp only [mul_sub,mul_left_comm (disc N _ * u N _) (rate N),sum_sub_distrib,← mul_sum] at ht
  have eq : (∑ x ∈ box N, scaled N x) = ∑ s ∈ modSet N, disc N s * u N s * bill N s := by
    have hf : ∑ s ∈ modSet N, ∑ x ∈ region {s} (A95N10.P N) N, scaled N x =
        ∑ x ∈ box N, scaled N x := by
      simpa [box] using Clip94.fibers N (modSet N) (A95N10.P N) (fun _ => True) (scaled N)
    rw [← hf]
    refine sum_congr rfl fun s _ => ?_
    rw [bill,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [scaled,A95N10.term,← mul_assoc,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
  have hl := logpos hn
  have hc := sum_le_sum (s:=modSet N) fun s hs => mul_le_mul_of_nonneg_left (A95N10.row hn (sub hs)) (disc_nn N s)
  simp only [← mul_assoc, mul_comm (disc N _) (1.00000000000000000000000000000000001 * (N:ℝ) / log N)] at hc
  simp only [mul_assoc (1.00000000000000000000000000000000001 * (N:ℝ) / log N), ← mul_sum] at hc
  have hv : (∑ s ∈ modSet N, disc N s * u N s * count N s) ≤ 0.019684708766 * ((N:ℝ)/log N) := by
    refine hc.trans ((mul_le_mul_of_nonneg_left (volume hn) (by positivity)).trans ?_)
    rw [mul_div_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hm : A94N20.densitySave N + rate N * ((N:ℝ)/log N) = A94N20.coeff * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold A94N20.coeff A94N20.massCap A94N20.excCap at hm
  rw [eq]
  linarith only [ht,hm,mul_le_mul_of_nonneg_left hv (B95N20.rate_nn hn he),
    A94N20.densitySave_nn hn he,P13.hpos (above hn)]



def good (N : ℕ) := (layer N).filter fun t => shift N t ∉ A97N02.tiny N

lemma switched (hn : threshold ≤ N) (ht : t ∈ good N) : prod3 t ∈ B95N20.triples N := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨h,ht⟩ := mem_filter.mp ht
  obtain ⟨h,ha,_⟩ := mem_filter.mp h
  change 0.28 ≤ size N a at ha
  obtain ⟨hab,hbc,_⟩ := sizes hn h
  obtain ⟨hr,hlist,he⟩ := A99N02.recover h
  obtain ⟨hl,h3⟩ := mem_filter.mp hr
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hl
  obtain ⟨pp,pl,_,_,hs⟩ := Exceptions.conditions hc hr
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have high : Sector.tiny N < (shift N (a,b,c):ℝ) := by
    by_contra! hx
    exact ht (mem_Icc.mpr ⟨pp.one_le,Nat.le_floor hx⟩)
  change a*b*c ∈ B95N20.triples N
  rw [← he]
  refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨hr.1,Nat.sub_lt
    (Nat.zero_lt_of_lt (above hn)) pp.pos⟩,hs,h3,?_,?_⟩
  · intro q hq
    have pr := Nat.prime_of_mem_primeFactorsList hq
    rw [he,hlist] at hq
    have hu : d ≤ size N q := by
      have hd : d ≤ size N a := (by norm_num [d] : d ≤ 0.28).trans ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl
      · exact hd
      · exact hd.trans hab
      · exact (hd.trans hab).trans hbc
    have hx := (le_div_iff₀ (logpos hn)).mp hu
    refine (log_le_log_iff (rpow_pos_of_pos (zero_lt_one.trans hN) d)
      (Nat.cast_pos.mpr pr.pos)).mp ?_
    rwa [log_rpow (zero_lt_one.trans hN)]
  · intro p hp hd
    rw [Nat.sub_sub_self pl.le] at hd
    obtain ⟨ha,hb,_⟩ := mem_filter.mp hp
    have e := (Nat.prime_dvd_prime_iff_eq (mem_filter.mp ha).2 pp).mp hd
    subst p
    have hx := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _)
      ((F05.pow_lt_tiny hn).trans high)
    rw [log_rpow (zero_lt_one.trans hN)] at hx
    exact (not_lt_of_ge ((by norm_num : (0.16666666666666666666:ℝ) ≤ 0.589).trans
      ((lt_div_iff₀ (logpos hn)).mpr hx).le)) hb

def pair (t : Triple) : Finset (ℕ × ℕ) :=
  {(t.1*t.2.1,t.2.2),(t.1*t.2.2,t.2.1)}

lemma project (hn : threshold ≤ N) (ht : t ∈ good N) :
    pair t ⊆ box N ∧ 0.7055 ≤ ∑ x ∈ pair t, scaled N x := by
  obtain ⟨a,b,c⟩ := t
  have hm := switched hn ht
  change a*b*c ∈ B95N20.triples N at hm
  obtain ⟨h,ha,hu⟩ := mem_filter.mp (mem_filter.mp ht).1
  change 0.28 ≤ size N a at ha
  change size N a < 0.2945 at hu
  obtain ⟨hab,hbc,hs⟩ := sizes hn h
  obtain ⟨hp,h₁,h₂,_⟩ := mem_filter.mp h
  change a < b at h₁
  change b < c at h₂
  obtain ⟨pa,hp⟩ := mem_product.mp hp
  obtain ⟨pb,pc⟩ := mem_product.mp hp
  have xa : a ∈ A95N10.P N := mem_filter.mpr ⟨pa,by unfold d; linarith,
    by unfold A95N10.top d; linarith⟩
  have xb : b ∈ A95N10.P N := mem_filter.mpr ⟨pb,by unfold d; linarith,
    by unfold A95N10.top d; linarith⟩
  have xc : c ∈ A95N10.P N := mem_filter.mpr ⟨pc,by unfold d; linarith,
    by unfold A95N10.top d; linarith⟩
  obtain ⟨h₃,k₁⟩ := B95N20.split_one hn hm xa xb xc h₁.ne rfl hs
  obtain ⟨h₄,k₂⟩ := B95N20.split_one hn hm xa xc xb (h₁.trans h₂).ne
    (by ring) (by linarith only [hs])
  have aux {r q : ℕ} (hr : r ∈ primes N) (le : size N a ≤ size N r)
      (hh : 2*size N a + size N r ≤ 1) (hx : (a*r,q) ∈ cells N (a*b*c)) :
      (a*r,q) ∈ box N := by
    obtain ⟨hreg,hmax⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hs,hq⟩ := mem_product.mp hreg
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨hs,mem_image.mpr
      ⟨(a,r),mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨pa,ha,hu.le⟩,
        mem_filter.mpr ⟨hr,ha.trans le,by linarith⟩⟩,hu,le,hh⟩,rfl⟩⟩,hq⟩,hmax⟩
  change {(a*b,c),(a*c,b)} ⊆ box N ∧
    0.7055 ≤ ∑ x ∈ ({(a*b,c),(a*c,b)} : Finset (ℕ × ℕ)), scaled N x
  refine ⟨insert_subset (aux pb hab (by linarith) h₃)
    (singleton_subset_iff.mpr (aux pc (hab.trans hbc) (by linarith) h₄)),?_⟩
  rw [sum_insert (by simp [Ne.symm h₂.ne]),sum_singleton]
  change 0.7055 ≤ disc N (a*b) * term N (a*b,c) + disc N (a*c) * term N (a*c,b)
  rw [disc_eq hn (mem_filter.mp pa).2 (mem_filter.mp pb).2 ha hu.le hab,
    disc_eq hn (mem_filter.mp pa).2 (mem_filter.mp pc).2 ha hu.le (hab.trans hbc),← mul_add]
  exact (factor_pay ha hu.le).trans (mul_le_mul_of_nonneg_left
    (by linarith only [k₁,k₂,hs]) (factor_nn ha))

lemma pair_disjoint (N : ℕ) : (↑(good N) : Set Triple).PairwiseDisjoint pair := by
  have fac {t : Triple} {x : ℕ × ℕ} (hx : x ∈ pair t) : prod x = prod3 t := by
    rcases mem_insert.mp hx with h|h
    · rw [h]; rfl
    rw [mem_singleton.mp h,prod,prod3]
    simp only
    ring
  intro t ht v hv h
  refine disjoint_left.mpr fun x hx hy => h ?_
  apply A99N02.unique (N:=N) (mem_filter.mp (mem_filter.mp ht).1).1
    (mem_filter.mp (mem_filter.mp hv).1).1
  rw [shift,shift,← fac hx,fac hy]

theorem good_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ _t ∈ good N, (0.7055:ℝ)) ≤ 0.15747767013 * H N := by
  have h := sum_le_sum (s:=good N) fun _ ht => (project hn ht).2
  rw [← sum_biUnion (pair_disjoint N)] at h
  have hs : (good N).biUnion pair ⊆ box N := by
    intro x hx
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp hx
    exact (project hn ht).1 h
  refine h.trans ((sum_le_sum_of_subset_of_nonneg hs ?_).trans (ap hn he))
  intro x hx _
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  obtain ⟨hs,hc⟩ := mem_product.mp h
  exact mul_nonneg (disc_nn _ _) (A95N10.nn hn (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hs).1,hc⟩,hx⟩))

lemma discarded (hn : threshold ≤ N) :
    (((layer N \ good N).card):ℝ) ≤ H N / 10^150 := by
  have hc : (layer N \ good N).card ≤ (A97N02.tiny N).card := by
    apply card_le_card_of_injOn (shift N)
    · intro t ht
      obtain ⟨hl,hg⟩ := mem_sdiff.mp ht
      exact of_not_not (fun h => hg (mem_filter.mpr ⟨hl,h⟩))
    exact A99N02.unique.mono (fun _ ht => (mem_filter.mp (mem_sdiff.mp ht).1).1)
  exact (Nat.cast_le.mpr hc).trans (A97N02.tiny_le hn)

theorem layer_count (hn : threshold ≤ N) (he : Even N) :
    ((layer N).card:ℝ) ≤ 0.22321427376 * H N := by
  have hs := good_bound hn he
  rw [sum_const,nsmul_eq_mul] at hs
  have heq : ((layer N).card:ℝ) = ((layer N \ good N).card:ℝ) + (good N).card := by
    exact_mod_cast (card_sdiff_add_card_eq_card (show good N ⊆ layer N from filter_subset _ _)).symm
  linarith only [hs,heq,discarded hn,P13.hpos (above hn)]

theorem actual_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ layer N, weight (label N t)) ≤ 3.310309801 * H N := by
  have h := sum_le_sum (s:=layer N) fun _ ht => tariff hn ht
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h,layer_count hn he,P13.hpos (above hn)]

def rest (N : ℕ) :=
  ∑ t ∈ (triples N \ A100N02.actual N) \ layer N, weight (label N t)

theorem split (N : ℕ) : A100N02.remainder N = rest N + cost N := by
  have hs : layer N ⊆ triples N \ A100N02.actual N := fun _ ht =>
    mem_sdiff.mpr ⟨(mem_filter.mp ht).1,disjoint_left.mp (disjoint N) ht⟩
  unfold A100N02.remainder rest cost
  exact (sum_sdiff hs).symm

theorem remainder_bound (hn : threshold ≤ N) (he : Even N) :
    A100N02.remainder N ≤ rest N + 3.310309801 * H N := by
  rw [split]
  exact add_le_add le_rfl (actual_bound hn he)

theorem rank_bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 ≤ rest N + 7.853419981 * H N := by
  linarith only [High100.reduced_bound hn he,remainder_bound hn he]


/-- Boundary identification in the original R100 coordinates. -/
theorem high_iff (hn : threshold ≤ N) (ht : t ∈ triples N) :
    t ∈ A100N02.actual N ↔ 0.2945 ≤ size N t.1 := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨hp,hl,he⟩ := A99N02.recover ht
  obtain ⟨hab,hbc,_⟩ := sizes hn ht
  change (a,b,c) ∈ A100N02.actual N ↔ 0.2945 ≤ size N a
  constructor
  · intro h
    have hcut := (mem_filter.mp (mem_filter.mp h).2).2
    rw [he] at hcut
    exact hcut.2 a (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by simp [hl]))
  intro ha
  refine mem_filter.mpr ⟨ht,mem_filter.mpr ⟨hp,?_⟩⟩
  rw [he]
  refine ⟨(mem_filter.mp ht).2.2.2.2.2.1,?_⟩
  intro q hq
  rw [Nat.mem_primeFactors_iff_mem_primeFactorsList,hl] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact ha
  · exact ha.trans hab
  · exact (ha.trans hab).trans hbc

theorem rest_eq (hn : threshold ≤ N) :
    rest N = ∑ t ∈ (triples N).filter (fun t => size N t.1 < 0.28), weight (label N t) := by
  unfold rest
  refine sum_congr ?_ (fun _ _ => rfl)
  ext t
  by_cases h : t ∈ triples N
  · rw [mem_sdiff,mem_sdiff,high_iff hn h,layer,mem_filter,mem_filter]
    simp only [h,true_and,not_le]
    exact ⟨fun ⟨hu,hl⟩ => lt_of_not_ge (fun hge => hl ⟨hge,hu⟩),
      fun hl => ⟨hl.trans (by norm_num),fun ha => hl.not_ge ha.1⟩⟩
  · simp only [mem_sdiff,mem_filter,h,false_and]

theorem minFac_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ (triples N).filter (fun t =>
      size N (prod3 t).minFac ∈ Set.Ico (0.28:ℝ) 0.2945), weight (label N t)) <
      3.310309801 * H N := by
  have eq : (triples N).filter (fun t =>
      size N (prod3 t).minFac ∈ Set.Ico (0.28:ℝ) 0.2945) = layer N := by
    ext t
    rw [mem_filter,layer_iff]
  rw [eq]
  have h := sum_le_sum (s:=layer N) fun _ ht => tariff hn ht
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h,layer_count hn he,P13.hpos (above hn)]

theorem assemble (hn : threshold ≤ N) (he : Even N) :
    A100N02.remainder N ≤
      (∑ t ∈ (triples N).filter (fun t => size N t.1 < 0.28), weight (label N t)) +
        3.310309801 * H N := by
  rw [← rest_eq hn]
  exact remainder_bound hn he

#print axioms high_iff
#print axioms rest_eq
#print axioms minFac_bound
#print axioms assemble

#print axioms layer_iff
#print axioms disjoint
#print axioms tariff
#print axioms volume
#print axioms ap
#print axioms project
#print axioms good_bound
#print axioms layer_count
#print axioms actual_bound
#print axioms split
#print axioms remainder_bound
#print axioms rank_bound
end Article169.A101N01

