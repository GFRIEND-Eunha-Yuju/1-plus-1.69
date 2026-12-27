import Bridge65
import Finish64

/-! A direct lower sieve for the positive pair [4,6], with a separate level
for every product and two integrations against reciprocal prime mass. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.R66A06
open Finset Real Tables Sift Book52 Charge55 GoldbachBelowTwo.Sieve
open MeasureTheory intervalIntegral
open private Article169.BM06.facts from Route57.M06
open private Article169.BG08.constant_lower from Route57.G08
open private Article169.BP15.location Article169.BP15.edge from Route59.P15
attribute [local irreducible] Mertens52.eps

variable {N p q i : ℕ}

/-- The actual positive row of the ordinary ledger. -/
def row : Row := ⟨[4,6], 1, 11801081, 4672184054549900, 4672184054549900⟩

theorem marked_row : row ∈ marked := by
  apply List.mem_filter.mpr
  exact ⟨by exact List.mem_of_getElem (l := rows) (i := 188) (h := by decide) rfl, by decide⟩

private def pack (z : ℕ × ℕ) : Finset ℕ := {z.1,z.2}

private theorem ne (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6) : p ≠ q := by
  rintro rfl
  exact (by decide : 4 ≠ 6) ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)

private theorem fit (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6) :
    ({p,q} : Finset ℕ) ∈ Scheme53.eligible N [4,6] := by
  have hpq := ne hp hq
  obtain ⟨hp', hp4⟩ := mem_filter.mp hp
  obtain ⟨hq', hq6⟩ := mem_filter.mp hq
  change level N p = 4 at hp4
  change level N q = 6 at hq6
  have hall (a : ℕ) (ha : a ∈ ({p,q} : Finset ℕ)) : a ∈ G19.late N ∧ level N a < 16 := by
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨hp', hp4.trans_lt (by decide)⟩
    · exact ⟨hq', hq6.trans_lt (by decide)⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩, ?_⟩, ?_⟩
  · exact fun a ha ↦ mem_filter.mpr ⟨(Article169.BM06.facts hn (hall a ha).1).1, (hall a ha).2⟩
  · have hl : ({p,q} : Finset ℕ).toList.Perm [p,q] := by
      refine (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [hpq])).mpr ?_
      intro x
      simp
    have he : Core53.tag N [4,6] = level N := by funext a; simp [Core53.tag]
    rw [he]
    refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (by simp) ?_
    exact (List.perm_insertionSort (· ≤ ·) _).trans (by
      simpa only [List.map_cons, List.map_nil, hp4, hq6] using hl.map (level N))
  · exact fun a ha ↦ (Article169.BM06.facts hn (hall a ha).1).2.1
  · exact Nat.coprime_prod_right_iff.mpr fun a ha ↦ (Article169.BM06.facts hn (hall a ha).1).2.2

private def invPhi (p : ℕ) : ℝ := 1 / ((p:ℝ) - 1)

private theorem prime (hp : p ∈ J12a.band N i) : p.Prime :=
  (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

private theorem pos (hp : p ∈ J12a.band N i) : 0 ≤ invPhi p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (prime hp).one_le))

private theorem left (hn : threshold ≤ N) (hp : p ∈ J12a.band N 4) :
    0.14275 ≤ V04.size N p ∧ V04.size N p ≤ 0.15175 := by
  have h := Article169.BP15.location hn (by decide : 4 < 16) hp
  norm_num [edges,List.getD,Article169.BP15.edge] at h
  constructor <;> linarith only [h.1,h.2]

private theorem right (hn : threshold ≤ N) (hq : q ∈ J12a.band N 6) :
    0.16675 ≤ V04.size N q ∧ V04.size N q ≤ 0.18375 := by
  have h := Article169.BP15.location hn (by decide : 6 < 16) hq
  norm_num [edges,List.getD,Article169.BP15.edge] at h
  constructor <;> linarith only [h.1,h.2]

private def tailMass (a d t : ℝ) := (d-t)/a - (d-t)^2/(2*a^2) - 2/10^12

private theorem log_lb {x : ℝ} (hx : 0 ≤ x) : 2*x/(2+x) ≤ log (1+x) := by
  have h := sum_range_le_log_div (div_nonneg hx (by positivity : 0 ≤ 2+x))
    ((div_lt_one (by positivity)).mpr (by linarith : x < 2+x)) 1
  rw [show (1+x/(2+x))/(1-x/(2+x)) = 1+x by
    have : 0 < 2+x := by positivity
    field_simp
    ring] at h
  simp only [sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at h
  rw [mul_div_assoc]
  linarith only [h]

private theorem layer (hn : threshold ≤ N) (hi : i < 16) {a d t : ℝ}
    (ha : Range52.edge i = a) (ha0 : 0.01 ≤ a) (ht : t ≤ d)
    (hu : a + (d-t) ≤ Range52.edge (i+1)) (hu' : a + (d-t) ≤ 1)
    (z : ℕ → ℝ) (hz : ∀ p ∈ J12a.band N i, d - (V04.size N p - a) ≤ z p) :
    tailMass a d t ≤ ∑ p ∈ J12a.band N i, if t ≤ z p then invPhi p else 0 := by
  have h0 : 0 < a := by linarith
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hx : 0 ≤ (d-t)/a := div_nonneg (sub_nonneg.mpr ht) h0.le
  have hl := log_lb hx
  rw [show 1 + (d-t)/a = (a+(d-t))/a by field_simp] at hl
  have hl' : (d-t)/a - (d-t)^2/(2*a^2) ≤ log ((a+(d-t))/a) := by
    refine le_trans ?_ hl
    rw [show (d-t)^2/(2*a^2) = ((d-t)/a)^2/2 by ring]
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_nonneg hx 3]
  refine le_trans (sub_le_sub hl' (le_refl (2/10^12))) ?_
  refine le_trans (BD11.interval_lower hn ha0 (by linarith : a ≤ a + (d-t)) hu') ?_
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hm,hnd⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hm
    obtain ⟨hr,hpr⟩ := mem_filter.mp h1
    have hm' : p ∈ J12a.band N i := by
      rw [BD11.band_eq hn hi,ha]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        ((mem_range.mp hr).trans_le (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hu))),
        hpr⟩,h2⟩,hnd⟩
    refine mem_filter.mpr ⟨hm',le_trans ?_ (hz p hm')⟩
    have he : V04.size N p ≤ a + (d-t) := by
      rw [V04.size,div_le_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
      exact log_le_log (by exact_mod_cast hpr.pos) (Nat.lt_ceil.mp (mem_range.mp hr)).le
    linarith only [he]
  · exact fun _ hp _ ↦ pos (mem_filter.mp hp).1

/-- Integration of a decreasing prime tail. P is increasing in the distance
to the upper cutoff. A is an antiderivative for its weighted integral. -/
private theorem compare_layers (w : ℕ → ℝ) (M L : ℝ → ℝ)
    (hc : Continuous M) (hM : ∀ t, HasDerivAt M (-(L t)) t)
    (s : Finset ℕ) (z : ℕ → ℝ) {l d : ℝ}
    (hld : l ≤ d) (hz : ∀ p ∈ s, l ≤ z p ∧ z p ≤ d)
    (hm : ∀ t ∈ Set.Icc l d, M t ≤ ∑ p ∈ s, if t ≤ z p then w p else 0)
    (P g A : ℝ → ℝ) (hg : Continuous g) (hP : ∀ t, HasDerivAt P (g t) t)
    (hA : ∀ t, HasDerivAt A (P t * L t) t)
    (hp : 0 ≤ P l) (hg0 : ∀ t ∈ Set.Icc l d, 0 ≤ g t) :
    A d - A l + M d * P d ≤ ∑ p ∈ s, w p * P (z p) := by
  let f (p : ℕ) (t : ℝ) := g t * (if t ≤ z p then w p else 0)
  have hf (p : ℕ) : f p = (Set.Iic (z p)).indicator (fun t ↦ g t * w p) := by
    funext t
    simp [f,Set.indicator,mul_ite]
  have hi (p : ℕ) (_ : p ∈ s) : IntervalIntegrable (f p) volume l d := by
    rw [hf,intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp ((hg.mul continuous_const).intervalIntegrable l d)).indicator
      measurableSet_Iic
  have he (p : ℕ) (hp' : p ∈ s) :
      (∫ t in l..d, f p t) = (P (z p) - P l) * w p := by
    obtain ⟨hl,hu⟩ := hz p hp'
    have hu' : Set.Icc l d ∩ Set.Iic (z p) = Set.Icc l (z p) := by
      ext t
      simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,h.2.trans hu⟩,h.2⟩⟩
    rw [hf,integral_of_le hld,← integral_Icc_eq_integral_Ioc,setIntegral_indicator measurableSet_Iic,
      hu',integral_Icc_eq_integral_Ioc,← integral_of_le hl,intervalIntegral.integral_mul_const,
      integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP t) (hg.intervalIntegrable _ _)]
  have hj := (hg.mul hc).intervalIntegrable (μ := volume) l d
  have hd (t : ℝ) (_ : t ∈ Set.uIcc l d) :
      HasDerivAt (fun x ↦ P x * M x + A x) (g t * M t) t := by
    convert ((hP t).mul (hM t)).add (hA t) using 1
    ring
  have h : (∫ t in l..d, g t * M t) ≤ ∫ t in l..d, ∑ p ∈ s, f p t := by
    refine intervalIntegral.integral_mono_on hld hj ?_ fun t ht ↦ ?_
    · convert IntervalIntegrable.sum s hi using 1
      funext t
      rw [Finset.sum_apply]
    · simp only [f,← mul_sum]
      exact mul_le_mul_of_nonneg_left (hm t ht) (hg0 t ht)
  rw [integral_eq_sub_of_hasDerivAt hd hj, intervalIntegral.integral_finsetSum hi] at h
  have h0 := mul_le_mul_of_nonneg_left (hm l ⟨le_rfl,hld⟩) hp
  rw [sum_congr rfl (fun p h ↦ ite_eq_left (hz p h).1),mul_sum] at h0
  rw [sum_congr rfl he] at h
  have h1 := add_le_add h h0
  rw [← sum_add_distrib] at h1
  refine le_trans ?_ (h1.trans_eq (sum_congr rfl fun p _ ↦ by ring))
  exact le_of_eq (by ring)

private theorem integrate (s : Finset ℕ) (z : ℕ → ℝ) {a l d : ℝ}
    (hld : l ≤ d) (hz : ∀ p ∈ s, l ≤ z p ∧ z p ≤ d)
    (hm : ∀ t ∈ Set.Icc l d, tailMass a d t ≤ ∑ p ∈ s, if t ≤ z p then invPhi p else 0)
    (P g A : ℝ → ℝ) (hg : Continuous g) (hP : ∀ t, HasDerivAt P (g t) t)
    (hA : ∀ t, HasDerivAt A (P t * (1/a - (d-t)/a^2)) t)
    (hp : 0 ≤ P l) (hg0 : ∀ t ∈ Set.Icc l d, 0 ≤ g t) :
    A d - A l - 2/10^12 * P d ≤ ∑ p ∈ s, invPhi p * P (z p) := by
  let M := tailMass a d
  have hM (t : ℝ) : HasDerivAt M (-(1/a - (d-t)/a^2)) t := by
    have h := (hasDerivAt_id' t).const_sub d
    convert (((h.div_const a).sub ((h.pow 2).div_const (2*a^2))).sub_const (2/10^12)) using 1
    · rfl
    · simp; ring
  refine le_trans ?_ (compare_layers invPhi M (fun t ↦ 1/a - (d-t)/a^2)
    (by unfold M tailMass; fun_prop) hM s z hld hz hm P g A hg hP hA hp hg0)
  unfold M tailMass
  exact le_of_eq (by ring)

private def J (n : ℕ) (a d t : ℝ) :=
  (1/a - d/a^2) * t^(n+1)/((n:ℝ)+1) + t^(n+2)/(((n:ℝ)+2)*a^2)

private theorem dJ (n : ℕ) (a d t : ℝ) :
    HasDerivAt (J n a d) (t^n * (1/a - (d-t)/a^2)) t := by
  have h := hasDerivAt_id' t
  convert ((((h.pow (n+1)).const_mul (1/a - d/a^2)).div_const ((n:ℝ)+1)).add
    ((h.pow (n+2)).div_const (((n:ℝ)+2)*a^2))) using 1
  · rfl
  · simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.add_sub_cancel,
      show n+2-1 = n+1 by omega,pow_succ]
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    have h2 : (n:ℝ)+2 ≠ 0 := by positivity
    rw [div_mul_eq_div_div]
    field_simp [h1,h2]
    ring

private def P (t : ℝ) := 20.464*t - 235.2*t^2 + 1770*t^3
private def D (t : ℝ) := 20.464 - 470.4*t + 5310*t^2
private def A (d t : ℝ) :=
  20.464 * J 1 0.16675 d t - 235.2 * J 2 0.16675 d t + 1770 * J 3 0.16675 d t

private theorem dP (t : ℝ) : HasDerivAt P (D t) t := by
  have h := hasDerivAt_id' t
  convert (((h.const_mul 20.464).sub ((h.pow 2).const_mul 235.2)).add
    ((h.pow 3).const_mul 1770)) using 1
  · rfl
  · norm_num [D]
    ring

private theorem dA (d t : ℝ) :
    HasDerivAt (A d) (P t * (1/0.16675 - (d-t)/0.16675^2)) t := by
  have h (n : ℕ) := dJ n 0.16675 d t
  convert (((h 1).const_mul 20.464).sub ((h 2).const_mul 235.2)).add
    ((h 3).const_mul 1770) using 1
  · rfl
  · unfold P; ring

private def Q (t : ℝ) := 61.36*t^2 - 593*t^3 + 3305*t^4 - 1/10^11
private def E' (t : ℝ) := 122.72*t - 1779*t^2 + 13220*t^3
private def span : ℝ := 0.01633449
private def B (t : ℝ) :=
  61.36 * J 2 0.14275 span t - 593 * J 3 0.14275 span t +
    3305 * J 4 0.14275 span t - J 0 0.14275 span t / 10^11

private theorem dQ (t : ℝ) : HasDerivAt Q (E' t) t := by
  have h := hasDerivAt_id' t
  convert ((((h.pow 2).const_mul 61.36).sub ((h.pow 3).const_mul 593)).add
    ((h.pow 4).const_mul 3305)).sub_const (1/10^11) using 1
  · rfl
  · norm_num [E']
    ring

private theorem dB (t : ℝ) : HasDerivAt B (Q t * (1/0.14275 - (span-t)/0.14275^2)) t := by
  have h (n : ℕ) := dJ n 0.14275 span t
  convert ((((h 2).const_mul 61.36).sub ((h 3).const_mul 593)).add
    ((h 4).const_mul 3305)).sub ((h 0).div_const (10^11)) using 1
  · rfl
  · unfold Q; ring

private def height (N p : ℕ) : ℝ := span - (V04.size N p - 0.14275)
private def slack (N p q : ℕ) : ℝ := max 0 (height N p - (V04.size N q - 0.16675))

private theorem heights (hn : threshold ≤ N) (hp : p ∈ J12a.band N 4) :
    span - 0.009 ≤ height N p ∧ height N p ≤ span := by
  obtain ⟨hl,hu⟩ := left hn hp
  unfold height
  constructor <;> linarith

private theorem inner_num {d : ℝ} (hl : 0 ≤ d) (hu : d ≤ span) :
    Q d ≤ A d d - A d 0 - 2/10^12 * P d := by
  unfold span at hu
  unfold Q A P J
  norm_num
  ring_nf
  linarith only [hu,hl,sq_nonneg d,pow_nonneg hl 3,pow_nonneg hl 4,
    mul_le_mul_of_nonneg_right hu (pow_nonneg hl 4)]

private theorem inner_bound (hn : threshold ≤ N) (hp : p ∈ J12a.band N 4) :
    Q (height N p) ≤ ∑ q ∈ J12a.band N 6, invPhi q * P (slack N p q) := by
  obtain ⟨hl,hu⟩ := heights hn hp
  have h0 := le_trans (by norm_num [span] : (0:ℝ) ≤ span - 0.009) hl
  refine le_trans (inner_num h0 hu)
    (integrate _ _ (a := 0.16675) h0 ?_ ?_ P D (A (height N p))
      (by unfold D; fun_prop) dP (dA _) (by norm_num [P]) ?_)
  · intro q hq
    exact ⟨le_max_left _ _,max_le h0 (sub_le_self _ (sub_nonneg.mpr (right hn hq).1))⟩
  · intro t ht
    refine layer hn (by decide : 6 < 16) (by norm_num [Range52.edge,edges,List.getD])
      (by norm_num) ht.2 ?_ ?_ _ (fun _ _ ↦ le_max_right _ _)
    · norm_num [Range52.edge,edges,List.getD]
      unfold span at hu
      linarith only [ht.1,hu]
    · unfold span at hu
      linarith only [ht.1,hu]
  · intro t ht
    unfold D
    unfold span at hu
    linarith only [ht.2,hu,sq_nonneg t]

private def value (N p q : ℕ) : ℝ := invPhi p * (invPhi q * P (slack N p q))

private theorem weighted (hn : threshold ≤ N) :
    0.00049008848 ≤ ∑ p ∈ J12a.band N 4, ∑ q ∈ J12a.band N 6, value N p q := by
  refine le_trans (b := B span - B (span - 0.009) - 2/10^12 * Q span)
    (by norm_num [B,J,Q,span]) ?_
  refine le_trans (integrate (J12a.band N 4) (height N) (a := 0.14275)
    (by norm_num [span]) (fun _ hp ↦ heights hn hp) ?_ Q E' B
    (by unfold E'; fun_prop) dQ dB (by norm_num [Q,span]) ?_) ?_
  · intro t ht
    refine layer hn (by decide : 4 < 16) (by norm_num [Range52.edge,edges,List.getD])
      (by norm_num) ht.2 ?_ ?_ _ (fun _ _ ↦ le_rfl)
    · norm_num [Range52.edge,edges,List.getD]
      linarith only [ht.1]
    · linarith only [ht.1]
  · intro t ht
    have h0 : 0 ≤ t := (by norm_num [span] : (0:ℝ) ≤ span - 0.009).trans ht.1
    have hh := mul_le_mul_of_nonneg_right ht.2 h0
    unfold E'
    unfold span at hh
    linarith only [h0,hh,pow_nonneg h0 3]
  · refine sum_le_sum fun p hp ↦ ?_
    simp only [value,← mul_sum]
    exact mul_le_mul_of_nonneg_left (inner_bound hn hp) (pos hp)

private theorem poly_lb {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ span) :
    P t + 1/10^6 ≤ buchstabf cBuchstab (2 + 11.49*(t+0.0000001)) := by
  let w := t + 0.0000001
  have hw : 0 ≤ w := by unfold w; positivity
  have htop : w ≤ 0.016335 := by unfold w; unfold span at hu; linarith
  have hc := mul_le_mul Article169.BG08.constant_lower (log_lb (show 0 ≤ 11.49*w by positivity))
    (by positivity) cBuchstab_pos.le
  change _ ≤ buchstabf cBuchstab (2+11.49*w)
  rw [buchstabf_eq_on_2_4 _ (by linarith) (by linarith),
    show 2+11.49*w-1 = 1+11.49*w by ring,le_div_iff₀ (by positivity)]
  refine le_trans ?_ hc
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right htop (pow_nonneg hw 3)
  have h4 := mul_le_mul_of_nonneg_right htop (pow_nonneg hw 4)
  have h5 := mul_le_mul_of_nonneg_right htop (pow_nonneg hw 2)
  have h6 := mul_le_mul_of_nonneg_right htop hw
  rw [show P t = P (w - 0.0000001) by unfold w; ring_nf]
  unfold P
  linarith only [h3,h4,h5,h6,hw,sq_nonneg w,pow_nonneg hw 3,pow_nonneg hw 4]

private theorem radius_eq (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6) :
    BE07.radius N {p,q} = (N:ℝ)^(0.499899 - (V04.size N p + V04.size N q)) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hl := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (prime hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (prime hq).pos
  rw [BE07.radius,modulus,prod_pair (ne hp hq),Nat.cast_mul,V04.size,V04.size,
    rpow_sub h0,rpow_add h0,rpow_def_of_pos h0 (log p/log N),rpow_def_of_pos h0 (log q/log N),
    mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hl.ne',exp_log hp',exp_log hq']

private theorem full_level (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6) :
    Kernel53.level N ordinary (BE07.radius N {p,q}) = BE07.radius N {p,q} := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [Kernel53.level,max_eq_right]
  rw [radius_eq hn hp hq,Core53.z]
  apply rpow_le_rpow_of_exponent_le hN.le
  unfold ordinary
  linarith only [(left hn hp).2,(right hn hq).2]

private theorem support (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6) :
    (modulus {p,q}:ℝ) * Kernel53.level N ordinary (BE07.radius N {p,q}) ≤
       (N:ℝ)^(0.499899:ℝ) := by
  have h : (0:ℝ) < modulus {p,q} := by
    rw [modulus,prod_pair (ne hp hq)]
    exact_mod_cast Nat.mul_pos (prime hp).pos (prime hq).pos
  rw [full_level hn hp hq,BE07.radius,mul_div_cancel₀ _ h.ne']

private theorem lower_factor (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6)
    (hs : 0 < slack N p q) :
    P (slack N p q) ≤ Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have h := log_pos hN
  have he : slack N p q = height N p - (V04.size N q - 0.16675) :=
    max_eq_right (le_of_not_ge fun hv ↦ hs.not_ge (max_le le_rfl hv))
  have hu : slack N p q ≤ span := by
    rw [he]
    exact (sub_le_self _ (sub_nonneg.mpr (right hn hq).1)).trans (heights hn hp).2
  have hr : log (Kernel53.level N ordinary (BE07.radius N {p,q})) / log (Core53.z N ordinary) =
      (0.499899 - (V04.size N p + V04.size N q))*11.49 := by
    rw [full_level hn hp hq,radius_eq hn hp hq,Core53.z,log_rpow h0,log_rpow h0,
      div_eq_iff (mul_pos (by norm_num [ordinary]) h).ne']
    unfold ordinary
    ring
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hr]
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl Positive54.eps_small) ((poly_lb hs.le hu).trans ?_)
  have hd : 2+11.49*(slack N p q + 0.0000001) ≤
      (0.499899 - (V04.size N p + V04.size N q))*11.49 := by
    rw [he,height,span]
    linarith
  have ht : 0 ≤ 2+11.49*(slack N p q + 0.0000001) := by positivity
  exact buchstabf_monotoneOn_zero cBuchstab_pos (Set.mem_Ici.mpr ht)
    (Set.mem_Ici.mpr (ht.trans hd)) hd

private def box (N : ℕ) := J12a.band N 4 ×ˢ J12a.band N 6
private def bag (N : ℕ) := (box N).image pack

private theorem inj (N : ℕ) : Set.InjOn pack ↑(box N) := by
  rintro ⟨p,q⟩ hx ⟨r,s⟩ hy h
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  obtain ⟨hr,hs⟩ := mem_product.mp hy
  change ({p,q} : Finset ℕ) = {r,s} at h
  have hp' : p ∈ ({r,s} : Finset ℕ) := h ▸ mem_insert_self p _
  have hq' : q ∈ ({r,s} : Finset ℕ) := h ▸ mem_insert_of_mem (mem_singleton_self q)
  simp only [mem_insert,mem_singleton] at hp' hq'
  exact Prod.ext (hp'.resolve_right (ne hp hs)) (hq'.resolve_left (ne hr hq).symm)

private theorem sub (hn : threshold ≤ N) : bag N ⊆ Scheme53.eligible N [4,6] := by
  intro t ht
  obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp ht
  exact fit hn (mem_product.mp h).1 (mem_product.mp h).2

private def actual (N : ℕ) (t : Finset ℕ) :=
  V04.restricted N ordinary (fun _ ↦ 1) (modulus t)

private theorem actual_pos (N : ℕ) (t : Finset ℕ) : 0 ≤ actual N t := by
  rw [actual,← Prime55.count_eq,S14.count]
  positivity

private theorem cover (hn : threshold ≤ N) :
    Scheme53.eligible N [4,6] ⊆ bag N := by
  intro t ht
  obtain ⟨ht',hc⟩ := mem_filter.mp ht
  obtain ⟨hc',hs⟩ := mem_filter.mp ht'
  obtain ⟨ht0,hlab⟩ := mem_filter.mp hc'
  have he : Core53.tag N [4,6] = level N := by funext a; simp [Core53.tag]
  rw [he] at hlab
  have card : t.card = 2 := by simpa [Core53.labels] using congrArg List.length hlab
  have locate {i : ℕ} (hi : i ∈ [4,6]) : ∃ p ∈ t, p ∈ J12a.band N i := by
    have hi0 : i < 16 := by simp at hi; omega
    rw [← hlab] at hi
    simp only [Core53.labels,List.mem_insertionSort,List.mem_map,mem_toList] at hi
    obtain ⟨p,hp,rfl⟩ := hi
    have hpr := (mem_filter.mp (mem_filter.mp (mem_powerset.mp ht0 hp)).1).2
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have hlow : Cut.z N ordinary ≤ p := by
      rw [Cut.z,Nat.ceil_le,← log_le_log_iff (by positivity) (by exact_mod_cast hpr.pos),
        log_rpow (zero_lt_one.trans hN),← le_div_iff₀ (log_pos hN)]
      exact hs p hp
    have hhi : p < Thin.highStart N := by
      have hf := lt_of_not_ge (mt (L10.edge_iff hn hpr (by decide : 1 ≤ 16)
        (by decide)).mpr hi0.not_ge)
      norm_num [edges,List.getD] at hf
      simpa [Thin.highStart,show (589:ℝ)/2000 = 0.2945 by norm_num] using hf
    have hcop := Nat.coprime_prod_right_iff.mp hc p hp
    exact ⟨p,hp,mem_filter.mpr ⟨mem_filter.mpr ⟨F18.mem_late.mpr ⟨hpr,hlow,hhi⟩,
      hpr.coprime_iff_not_dvd.mp hcop.symm⟩,rfl⟩⟩
  obtain ⟨p,hp,hp'⟩ := locate (show 4 ∈ [4,6] by simp)
  obtain ⟨q,hq,hq'⟩ := locate (show 6 ∈ [4,6] by simp)
  refine mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp',hq'⟩,?_⟩
  apply eq_of_subset_of_card_le
  · exact insert_subset hp (singleton_subset_iff.mpr hq)
  · simp [pack,card,ne hp' hq']

/-- This is exactly the ordinary row, with no unpriced prime pairs elsewhere. -/
theorem exact_row (hn : threshold ≤ N) :
    obs N row = ∑ p ∈ J12a.band N 4, ∑ q ∈ J12a.band N 6,
      V04.restricted N ordinary (fun _ ↦ 1) (p*q) := by
  rw [Marked53.exact_obs marked_row, Scheme53.restrict]
  simp only [row,Int.cast_one,one_mul]
  rw [Subset.antisymm (cover hn) (sub hn),bag,sum_image (inj N),box,sum_product]
  exact sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ by
    rw [pack,modulus,prod_pair (ne hp hq)]

/-- Favorable direct prices, permitting the replacement of each negative term
by zero. This functional does not incorporate switched or joint information. -/
def directCredit (N : ℕ) (R : Finset ℕ → ℝ) : ℝ :=
  ∑ t ∈ Scheme53.eligible N row.key,
    max 0 (Ideal53.price false N (modulus t) ordinary (R t) (T09.X N))

/-- A transfer statement for arbitrary admissible levels. Clipping at zero
is valid since each restricted count is nonnegative. -/
theorem direct_transfer (hn : threshold ≤ N) (he : Even N) (R : Finset ℕ → ℝ)
    (hr : ∀ t ∈ Scheme53.eligible N [4,6],
      (modulus t:ℝ) * Kernel53.level N ordinary (R t) ≤ (N:ℝ)^(0.499899:ℝ)) :
    directCredit N R - 1.000001 * totalErr N ≤ obs N row := by
  have hobs : obs N row = ∑ t ∈ Scheme53.eligible N [4,6], actual N t := by
    rw [Marked53.exact_obs marked_row, Scheme53.restrict]
    simp only [row,Int.cast_one,one_mul,actual]
  have herr : (∑ t ∈ Scheme53.eligible N [4,6], BG08.loss N R t) ≤
      1.000001 * totalErr N := by
    rw [show (1.000001:ℝ) = 1 + 0.000001 by norm_num]
    refine BL17.marks_abs_sum (D := R) hn Subset.rfl hr false (by norm_num) (fun t _ ↦ ?_)
    exact (Ux04.beta_small hn he le_rfl (R t)).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (pow_le_pow_right₀ (by norm_num) (by decide : 7 ≤ 10000))).trans (by norm_num))
  rw [sub_le_iff_le_add,hobs,directCredit,show row.key = [4,6] from rfl]
  refine le_trans ?_ (add_le_add le_rfl herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ max_le (add_nonneg (actual_pos _ _) (abs_nonneg _)) ?_
  rw [BG08.loss,abs_sub_comm,← sub_le_iff_le_add']
  exact le_trans (sub_le_sub le_rfl
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus t) (R t)).1)
    (le_abs_self _)

theorem product_support (hn : threshold ≤ N) :
    ∀ t ∈ Scheme53.eligible N [4,6],
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
  intro t ht
  obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp (cover hn ht)
  exact support hn (mem_product.mp h).1 (mem_product.mp h).2

private def base (N : ℕ) := T09.X N * Q11.density (small N ordinary)

private theorem base_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ base N :=
  le_trans (mul_nonneg (by norm_num) (P13.hpos (above hn)).le) (BG08.base_lower hn he)

private theorem factorize (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6) (R : ℝ) :
    Ideal53.price false N (modulus {p,q}) ordinary R (T09.X N) =
      base N * (invPhi p * (invPhi q * Kernel53.factor false N ordinary R)) := by
  rw [Ideal53.price,modulus,prod_pair (ne hp hq),
    Nat.totient_mul ((Nat.coprime_primes (prime hp) (prime hq)).mpr (ne hp hq)),
    Nat.totient_prime (prime hp),Nat.totient_prime (prime hq),Nat.cast_mul,
    Nat.cast_sub (prime hp).one_le,Nat.cast_sub (prime hq).one_le,Nat.cast_one]
  unfold invPhi base
  simp only [div_eq_mul_inv,mul_inv]
  ring

private theorem point (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6) :
    base N * value N p q ≤ max 0
      (Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N)) := by
  by_cases hs : 0 < slack N p q
  · rw [factorize hp hq]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (lower_factor hn hp hq hs) (pos hq)) (pos hp))
      (base_nonneg hn he)) (le_max_right _ _)
  · have hz : slack N p q = 0 := le_antisymm (le_of_not_gt hs) (le_max_left _ _)
    simp only [value,hz,P,mul_zero,zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0),sub_zero,add_zero]
    exact le_max_left _ _

theorem product_credit (hn : threshold ≤ N) (he : Even N) :
    0.00632328761 * H N ≤ directCredit N (BE07.radius N) := by
  refine le_trans (b := base N * (∑ p ∈ J12a.band N 4, ∑ q ∈ J12a.band N 6, value N p q)) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted hn) (base_nonneg hn he))
    unfold base
    linarith only [BG08.base_lower hn he,P13.hpos (above hn)]
  · rw [directCredit,show row.key = [4,6] from rfl,Subset.antisymm (cover hn) (sub hn),
      bag,sum_image (inj N),box,sum_product]
    simp only [mul_sum,pack]
    exact sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ point hn he hp hq

/-- Finite lower bound for the row with one common discrepancy sum. -/
theorem explicit_lower (hn : threshold ≤ N) (he : Even N) :
    0.00632328761 * H N - 1.000001 * totalErr N ≤ obs N row :=
  (sub_le_sub (product_credit hn he) le_rfl).trans
    (direct_transfer hn he _ (product_support hn))

theorem uniform_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.0063232876 * H N < obs N row := by
  linarith only [explicit_lower hn he,Band55.small_error hn hb,P13.hpos (above hn)]

open Filter in
/-- Fully unconditional in the eventual range. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N → 0.0063232876 * H N < obs N row := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact uniform_lower hn he hb

open Filter in
theorem eventual_margin : ∀ᶠ N : ℕ in atTop, Even N →
    -(0.06042186889357 * H N) < R64A15.marginAt N row := by
  filter_upwards [main] with N h he
  specialize h he
  rw [R64A15.marginAt,show R64A15.basic row = 4672160954549900 by decide,Budget.den]
  push_cast
  linarith only [h]

/- A ceiling on the direct *ideal* prices. The larger level 0.4999
covers the radius used above. The ceiling allows arbitrary omissions. -/

private def ceilingMass (a d t : ℝ) :=
  (d-t)/a - 0.45*(d-t)^2/a^2 + 1/10^10

private theorem log_ub {u : ℝ} (hl : 0 ≤ u) (hu : u ≤ 0.11) :
    log (1+u) ≤ u - 0.45*u^2 := by
  have h := self_le_sinh_iff.mpr (log_nonneg (show 1 ≤ 1+u by linarith))
  rw [sinh_log (by positivity)] at h
  refine h.trans ?_
  have h1 : 0 < 1+u := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg u),sq_nonneg u]

private theorem layer_upper (hn : threshold ≤ N) (hi : i < 16) {a d t : ℝ}
    (ha : Range52.edge i = a) (ha0 : 0.14 ≤ a) (ht : t ≤ d)
    (hu : d-t ≤ 0.105*a) {s : Finset ℕ} (hs : s ⊆ J12a.band N i)
    (z : ℕ → ℝ) (hz : ∀ p ∈ s, z p ≤ d - (V04.size N p - a)) :
    (∑ p ∈ s, if t ≤ z p then invPhi p else 0) ≤ ceilingMass a d t := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 : 0 < a := by linarith
  let b := a + (d-t) + 1/10^12
  have hb : a ≤ b := by unfold b; linarith
  refine le_trans ?_ ((BL09.interval_sharp hn (by linarith : 0.01 ≤ a) hb).trans ?_)
  · rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hm,htp⟩ := mem_filter.mp hp
      have hpr := prime (hs hm)
      have h := hs hm
      rw [BD11.band_eq hn hi,ha] at h
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hpr⟩,
        (mem_sdiff.mp (mem_filter.mp h).1).2⟩
      rw [Cut.z,Nat.lt_ceil,← log_lt_log_iff (by exact_mod_cast hpr.pos)
        (rpow_pos_of_pos (zero_lt_one.trans hN) _),log_rpow (zero_lt_one.trans hN),
        ← div_lt_iff₀ (log_pos hN)]
      change V04.size N p < b
      unfold b
      linarith only [htp,hz p hm]
    · intro p hp _
      have hpr := (mem_filter.mp (mem_sdiff.mp hp).1).2
      exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hpr.one_le))
  · let u := (d-t)/a
    let v := (1/10^12)/a
    have hv : 0 ≤ v := by unfold v; positivity
    have hv' : v ≤ 1/10^11 := by unfold v; rw [div_le_iff₀ h0]; linarith
    have hu' : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht) h0.le
    have ht' : u ≤ 0.105 := (div_le_iff₀ h0).mpr hu
    have he : b/a = 1+(u+v) := by unfold b u v; field_simp; ring
    rw [he,ceilingMass,show 0.45*(d-t)^2/a^2 = 0.45*u^2 by unfold u; ring]
    change _ ≤ u - _ + _
    linarith only [log_ub (add_nonneg hu' hv) (by linarith),hv',mul_nonneg hu' hv,sq_nonneg v]

private theorem integrate_upper (s : Finset ℕ) (z : ℕ → ℝ) {a l d : ℝ}
    (hld : l ≤ d) (hz : ∀ p ∈ s, l ≤ z p ∧ z p ≤ d)
    (hm : ∀ t ∈ Set.Icc l d, (∑ p ∈ s, if t ≤ z p then invPhi p else 0) ≤ ceilingMass a d t)
    (P g A : ℝ → ℝ) (hg : Continuous g) (hP : ∀ t, HasDerivAt P (g t) t)
    (hA : ∀ t, HasDerivAt A (P t * (1/a - 0.9*(d-t)/a^2)) t)
    (hp : 0 ≤ P l) (hg0 : ∀ t ∈ Set.Icc l d, 0 ≤ g t) :
    (∑ p ∈ s, invPhi p * P (z p)) ≤ A d - A l + 1/10^10 * P d := by
  let M (t : ℝ) := -ceilingMass a d t
  let L (t : ℝ) := -(1/a - 0.9*(d-t)/a^2)
  have hM (t : ℝ) : HasDerivAt M (-(L t)) t := by
    have h := (hasDerivAt_id' t).const_sub d
    convert ((((h.div_const a).sub (((h.pow 2).const_mul 0.45).div_const (a^2))).add_const
      (1/10^10)).neg) using 1
    · rfl
    · simp [L]; ring
  have hc (t : ℝ) (ht : t ∈ Set.Icc l d) :
      M t ≤ ∑ p ∈ s, if t ≤ z p then -invPhi p else 0 := by
    rw [← sum_filter,sum_neg_distrib,sum_filter]
    exact neg_le_neg (hm t ht)
  have hA' (t : ℝ) : HasDerivAt (fun x ↦ -A x) (P t * L t) t := by
    rw [show P t * L t = -(P t * (1/a - 0.9*(d-t)/a^2)) by unfold L; ring]
    exact (hA t).neg
  have h := compare_layers (fun p ↦ -invPhi p) M L (by unfold M ceilingMass; fun_prop)
    hM s z hld hz hc P g (fun x ↦ -A x) hg hP hA' hp hg0
  simp only [M,ceilingMass,sub_self,mul_zero,zero_div,zero_pow (by decide : 2 ≠ 0),neg_mul,
    sum_neg_distrib] at h
  linarith only [h]

private def K (n : ℕ) (a d t : ℝ) :=
  0.9 * J n a d t + 0.1/a * t^(n+1)/((n:ℝ)+1)

private theorem dK (n : ℕ) (a d t : ℝ) :
    HasDerivAt (K n a d) (t^n * (1/a - 0.9*(d-t)/a^2)) t := by
  convert ((dJ n a d t).const_mul 0.9).add
    ((((hasDerivAt_id' t).pow (n+1)).const_mul (0.1/a)).div_const ((n:ℝ)+1)) using 1
  · rfl
  · simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    have h1 : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp [h1]
    ring

private def U (t : ℝ) := 20.465*t - 235.13*t^2 + 2702*t^3
private def dU (t : ℝ) := 20.465 - 470.26*t + 8106*t^2
private def AU (d t : ℝ) :=
  20.465 * K 1 0.16675 d t - 235.13 * K 2 0.16675 d t + 2702 * K 3 0.16675 d t
private def V (t : ℝ) := 61.365*t^2 - 580*t^3 + 4686*t^4 + 1/10^10
private def dV (t : ℝ) := 122.73*t - 1740*t^2 + 18744*t^3
private def width : ℝ := 0.01633561
private def AV (t : ℝ) :=
  61.365 * K 2 0.14275 width t - 580 * K 3 0.14275 width t +
    4686 * K 4 0.14275 width t + K 0 0.14275 width t / 10^10

private theorem derivU (t : ℝ) : HasDerivAt U (dU t) t := by
  have h := hasDerivAt_id' t
  convert (((h.const_mul 20.465).sub ((h.pow 2).const_mul 235.13)).add
    ((h.pow 3).const_mul 2702)) using 1
  · rfl
  · norm_num [dU]; ring

private theorem derivAU (d t : ℝ) :
    HasDerivAt (AU d) (U t * (1/0.16675 - 0.9*(d-t)/0.16675^2)) t := by
  have h (n : ℕ) := dK n 0.16675 d t
  convert (((h 1).const_mul 20.465).sub ((h 2).const_mul 235.13)).add
    ((h 3).const_mul 2702) using 1
  · rfl
  · unfold U; ring

private theorem derivV (t : ℝ) : HasDerivAt V (dV t) t := by
  have h := hasDerivAt_id' t
  convert ((((h.pow 2).const_mul 61.365).sub ((h.pow 3).const_mul 580)).add
    ((h.pow 4).const_mul 4686)).add_const (1/10^10) using 1
  · rfl
  · norm_num [dV]; ring

private theorem derivAV (t : ℝ) :
    HasDerivAt AV (V t * (1/0.14275 - 0.9*(width-t)/0.14275^2)) t := by
  have h (n : ℕ) := dK n 0.14275 width t
  convert ((((h 2).const_mul 61.365).sub ((h 3).const_mul 580)).add
    ((h 4).const_mul 4686)).add ((h 0).div_const (10^10)) using 1
  · rfl
  · unfold V; ring

private def top (N p : ℕ) := width - (V04.size N p - 0.14275)
private def coord (N p q : ℕ) := top N p - (V04.size N q - 0.16675)

private theorem tops (hn : threshold ≤ N) (hp : p ∈ J12a.band N 4) :
    width - 0.009 ≤ top N p ∧ top N p ≤ width := by
  obtain ⟨hl,hu⟩ := left hn hp
  unfold top
  constructor <;> linarith

private theorem upper_num {d : ℝ} (hl : 0 ≤ d) (hu : d ≤ width) :
    AU d d - AU d 0 + 1/10^10 * U d ≤ V d := by
  unfold width at hu
  norm_num [V,AU,U,K,J]
  ring_nf
  linarith only [hu,hl,sq_nonneg d,pow_nonneg hl 3,pow_nonneg hl 4,pow_nonneg hl 5]

private theorem inner_upper (hn : threshold ≤ N) (hp : p ∈ J12a.band N 4) :
    (∑ q ∈ J12a.band N 6, invPhi q * U (max 0 (coord N p q))) ≤ V (top N p) := by
  obtain ⟨hl,hu⟩ := tops hn hp
  have h0 := le_trans (by norm_num [width] : (0:ℝ) ≤ width - 0.009) hl
  let s := (J12a.band N 6).filter fun q ↦ 0 ≤ coord N p q
  have he : (∑ q ∈ J12a.band N 6, invPhi q * U (max 0 (coord N p q))) =
      ∑ q ∈ s, invPhi q * U (coord N p q) := by
    unfold s
    rw [sum_filter]
    refine sum_congr rfl fun q _ ↦ ?_
    split
    · rename_i h; rw [max_eq_right h]
    · rename_i h; rw [max_eq_left (le_of_not_ge h)]; simp [U]
  rw [he]
  refine le_trans (integrate_upper _ _ (a := 0.16675) h0 ?_ ?_ U dU (AU (top N p))
    (by unfold dU; fun_prop) derivU (derivAU _) (by norm_num [U]) ?_) (upper_num h0 hu)
  · intro q hq
    exact ⟨(mem_filter.mp hq).2,
      sub_le_self _ (sub_nonneg.mpr (right hn (mem_filter.mp hq).1).1)⟩
  · intro t ht
    refine layer_upper hn (by decide : 6 < 16) (by norm_num [Range52.edge,edges,List.getD])
      (by norm_num) ht.2 ?_ (filter_subset _ _) _ (fun _ _ ↦ le_rfl)
    unfold width at hu
    linarith only [ht.1,hu]
  · intro t ht
    unfold dU
    unfold width at hu
    linarith only [ht.2,hu,sq_nonneg t]

private theorem upper_weighted (hn : threshold ≤ N) :
    (∑ p ∈ J12a.band N 4, ∑ q ∈ J12a.band N 6,
      invPhi p * (invPhi q * U (max 0 (coord N p q)))) ≤ 0.0004952 := by
  refine le_trans ?_ (le_trans (integrate_upper (J12a.band N 4) (top N) (a := 0.14275)
    (by norm_num [width] : width - 0.009 ≤ width) (fun _ hp ↦ tops hn hp) ?_ V dV AV
    (by unfold dV; fun_prop) derivV derivAV (by norm_num [V,width]) ?_)
    (by norm_num [AV,K,J,V,width]))
  · refine sum_le_sum fun p hp ↦ ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (inner_upper hn hp) (pos hp)
  · intro t ht
    refine layer_upper hn (by decide : 4 < 16) (by norm_num [Range52.edge,edges,List.getD])
      (by norm_num) ht.2 ?_ Subset.rfl _ (fun _ _ ↦ le_rfl)
    linarith only [ht.1]
  · intro t ht
    have h0 : 0 ≤ t := (by norm_num [width] : (0:ℝ) ≤ width - 0.009).trans ht.1
    have hh := mul_le_mul_of_nonneg_right ht.2 h0
    unfold dV
    unfold width at hh
    linarith only [h0,hh,pow_nonneg h0 3]

private theorem sieve_ub {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ width) :
    buchstabf cBuchstab (2+11.49*t) ≤ U t := by
  unfold width at hu
  rw [buchstabf_eq_on_2_4 _ (by linarith) (by linarith),
    show 2+11.49*t-1 = 1+11.49*t by ring]
  have hx : 1 ≤ 1+11.49*t := by linarith
  have h := self_le_sinh_iff.mpr (log_nonneg hx)
  have h1 : 0 < 1+11.49*t := by positivity
  rw [sinh_log h1] at h
  have h2 : 0 < 2+11.49*t := by positivity
  rw [div_le_iff₀ h2]
  refine (mul_le_mul BP15.constant_upper h (log_nonneg hx) (by norm_num)).trans ?_
  unfold U
  field_simp
  linarith only [ht,sq_nonneg t,pow_nonneg ht 3,pow_nonneg ht 4,pow_nonneg ht 5]

private theorem upper_factor (hn : threshold ≤ N)
    (hp : p ∈ J12a.band N 4) (hq : q ∈ J12a.band N 6) {R : ℝ}
    (hr : (modulus {p,q}:ℝ) * R ≤ (N:ℝ)^(0.4999:ℝ)) :
    Kernel53.factor false N ordinary R ≤ U (max 0 (coord N p q)) ∧
      0 ≤ U (max 0 (coord N p q)) := by
  let t := max 0 (coord N p q)
  have ht : 0 ≤ t := le_max_left _ _
  have hu : t ≤ width := max_le (by norm_num [width]) ((sub_le_self _
    (sub_nonneg.mpr (right hn hq).1)).trans (tops hn hp).2)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hp' : (0:ℝ) < p := by exact_mod_cast (prime hp).pos
  have hq' : (0:ℝ) < q := by exact_mod_cast (prime hq).pos
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  have hd : Kernel53.level N ordinary R ≤
      (N:ℝ)^(0.4999 - (V04.size N p + V04.size N q)) := by
    apply max_le
    · apply rpow_le_rpow_of_exponent_le hN.le
      unfold ordinary
      linarith only [(left hn hp).2,(right hn hq).2]
    · rw [V04.size,V04.size,rpow_sub h0,rpow_add h0,rpow_def_of_pos h0 (log p/log N),
        rpow_def_of_pos h0 (log q/log N),mul_div_cancel₀ _ hL.ne',mul_div_cancel₀ _ hL.ne',
        exp_log hp',exp_log hq',le_div_iff₀ (by positivity),mul_comm]
      rwa [modulus,prod_pair (ne hp hq),Nat.cast_mul] at hr
  have hs : log (Kernel53.level N ordinary R) / log (Core53.z N ordinary) ≤ 2+11.49*t := by
    rw [div_le_iff₀ (log_pos hz)]
    refine le_trans (log_le_log ((zero_lt_one.trans hz).trans_le (le_max_left _ _)) hd) ?_
    rw [Core53.z,log_rpow h0,log_rpow h0,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hL.le
    have hh : coord N p q ≤ t := le_max_right _ _
    unfold coord top width at hh
    unfold ordinary
    linarith only [hh]
  have hs0 := div_nonneg (log_nonneg (hz.le.trans (le_max_left _ R))) (log_pos hz).le
  have hx := sieve_ub ht hu
  refine ⟨?_,(buchstabf_nonneg cBuchstab_pos.le _).trans hx⟩
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false]
  refine le_trans (sub_le_self _ (mul_nonneg (by norm_num) Mertens52.eps_nonneg)) ?_
  exact (buchstabf_monotoneOn_zero cBuchstab_pos (Set.mem_Ici.mpr hs0)
    (Set.mem_Ici.mpr (hs0.trans hs)) hs).trans hx

/-- Even letting every pair choose its own radius under level 0.4999, the
clipped direct ideal price falls short of the ledger by more than 0.06035 H. -/
theorem direct_ceiling (hn : threshold ≤ N) (he : Even N) (R : Finset ℕ → ℝ)
    (hr : ∀ t ∈ Scheme53.eligible N [4,6], (modulus t:ℝ) * R t ≤ (N:ℝ)^(0.4999:ℝ)) :
    directCredit N R ≤ 0.006389246 * H N := by
  have hb := base_nonneg hn he
  have hx : base N ≤ 12.902353 * H N := Integrated56.product hn he
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (upper_weighted hn) hb) ?_)
  · rw [directCredit,show row.key = [4,6] from rfl,Subset.antisymm (cover hn) (sub hn),
      bag,sum_image (inj N),box,sum_product]
    simp only [mul_sum,pack]
    refine sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ ?_
    obtain ⟨hl,hu⟩ := upper_factor hn hp hq (hr _ (fit hn hp hq))
    rw [factorize hp hq]
    exact max_le (mul_nonneg hb (mul_nonneg (pos hp) (mul_nonneg (pos hq) hu)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl (pos hq)) (pos hp)) hb)
  · linarith only [hx,P13.hpos (above hn)]

theorem direct_gap (hn : threshold ≤ N) (he : Even N) (R : Finset ℕ → ℝ)
    (hr : ∀ t ∈ Scheme53.eligible N [4,6], (modulus t:ℝ) * R t ≤ (N:ℝ)^(0.4999:ℝ)) :
    directCredit N R + 0.06035591 * H N < (R64A15.basic row : ℝ) * (H N / Budget.den) := by
  rw [show R64A15.basic row = 4672160954549900 by decide,Budget.den]
  push_cast
  linarith only [direct_ceiling hn he R hr,P13.hpos (above hn)]

/-- The product radius captures over 98.96 percent of any direct ideal
credit obtainable under the enlarged cap, even after arbitrary omissions. -/
theorem near_optimal (hn : threshold ≤ N) (he : Even N) (R : Finset ℕ → ℝ)
    (hr : ∀ t ∈ Scheme53.eligible N [4,6], (modulus t:ℝ) * R t ≤ (N:ℝ)^(0.4999:ℝ)) :
    0.9896 * directCredit N R < directCredit N (BE07.radius N) := by
  linarith only [product_credit hn he,direct_ceiling hn he R hr,P13.hpos (above hn)]

/-- An arbitrary subfamily cannot evade the gap by omitting unfavorable pairs.
The level condition is only needed on the selected pairs. -/
theorem selected_gap (hn : threshold ≤ N) (he : Even N)
    (S : Finset (Finset ℕ)) (hs : S ⊆ Scheme53.eligible N [4,6]) (R : Finset ℕ → ℝ)
    (hr : ∀ t ∈ S, (modulus t:ℝ) * R t ≤ (N:ℝ)^(0.4999:ℝ)) :
    (∑ t ∈ S, Ideal53.price false N (modulus t) ordinary (R t) (T09.X N)) +
      0.06035591 * H N < (R64A15.basic row : ℝ) * (H N / Budget.den) := by
  let R' (t : Finset ℕ) := if t ∈ S then R t else 0
  have hr' (t : Finset ℕ) (_ : t ∈ Scheme53.eligible N [4,6]) :
      (modulus t:ℝ) * R' t ≤ (N:ℝ)^(0.4999:ℝ) := by
    unfold R'
    split
    · exact hr t ‹_›
    · rw [mul_zero]; positivity
  refine lt_of_le_of_lt (add_le_add ?_ le_rfl) (direct_gap hn he R' hr')
  rw [directCredit,show row.key = [4,6] from rfl]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ le_max_left _ _))
  refine sum_le_sum fun t ht ↦ ?_
  rw [show R' t = R t from ite_eq_left ht]
  exact le_max_right _ _

/-- Both sides use the same clipped credit of the product radius. -/
theorem product_bounds (hn : threshold ≤ N) (he : Even N) :
    0.00632328761 * H N ≤ directCredit N (BE07.radius N) ∧
    directCredit N (BE07.radius N) ≤ 0.006389246 * H N := by
  refine ⟨product_credit hn he,direct_ceiling hn he _ (fun t ht ↦ ?_)⟩
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)).trans
    ((product_support hn t ht).trans (rpow_le_rpow_of_exponent_le hN.le (by norm_num)))

#print axioms selected_gap
#print axioms product_bounds
#print axioms main
#print axioms direct_transfer
#print axioms product_support
#print axioms product_credit
#print axioms near_optimal
#print axioms explicit_lower
#print axioms eventual_margin
#print axioms exact_row
#print axioms direct_ceiling
#print axioms direct_gap

end Article169.R66A06
