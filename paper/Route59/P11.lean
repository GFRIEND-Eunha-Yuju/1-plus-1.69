import Route59.Base59
import Route57.M04
import Route57.M10
import Route57.M13

/-! Rank three with one anchor. Separate the smaller side prime at the payment
threshold and at 0.1165. Keep the original price distinct from its truncations. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4000000
open scoped Classical

namespace Article169.BP11
open Finset Filter Sift Anchor57 Base59 BM19
open private Article169.BM04.price_pair from Route57.M04
variable {N p r s q : ℕ} {b c : ℝ}

/-- On a triple with a single anchor, the side payment detects a strict cutoff. -/
def below (N p : ℕ) (b : ℝ) : Prop :=
  ∃ r ∈ start N p, Base57.y - b < side N p r

theorem below_iff (hp : p ∈ active N 3) (h : BM11.Split N p r s q) (hb : b ≤ Base57.y) :
    below N p b ↔ V04.size N s < b := by
  have hc : (start N p).card = 1 := (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨t,ht⟩ := card_eq_one.mp hc
  have e : r = t := mem_singleton.mp (ht ▸ h.anchor)
  subst t
  simp only [below,ht,mem_singleton,exists_eq_left,h.side_eq,Base57.pay,lt_max_iff]
  constructor
  · rintro (ha | ha) <;> linarith
  · intro ha
    right
    linarith

/-- The exact low-side price before imposing the shorter strip. -/
theorem price_low (hs : V04.size N s < Base57.y) :
    BN11.price N (r,s) = V04.size N r + V04.size N s - 0.1165 := by
  change 0.178 + V04.size N r - max 0 (Base57.y - V04.size N s) = _
  rw [max_eq_right (sub_nonneg.mpr hs.le),Base57.y]
  ring

def strip (N : ℕ) := (active N 3).filter fun p ↦ below N p 0.1165
def contribution (N : ℕ) := ∑ p ∈ strip N, boosted N p
def capped (N : ℕ) (c : ℝ) := ∑ p ∈ strip N, min c (boosted N p)
def middle (N : ℕ) := ∑ p ∈ active N 3 with
  below N p Base57.y ∧ ¬ below N p 0.1165, boosted N p
def upper (N : ℕ) := ∑ p ∈ active N 3 with ¬ below N p Base57.y, boosted N p

theorem split (N : ℕ) : Single58.part N 3 = contribution N + middle N + upper N := by
  change (∑ p ∈ active N 3, boosted N p) = _
  rw [contribution,strip,middle,upper,sum_filter,sum_filter,sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases h : below N p 0.1165
  · have hy : below N p Base57.y := by
      obtain ⟨r,hr,hs⟩ := h
      refine ⟨r,hr,?_⟩
      unfold Base57.y at hs ⊢
      linarith only [hs]
    simp [h,hy]
  · by_cases hy : below N p Base57.y <;> simp [h,hy]

theorem witness (hn : threshold ≤ N) (hp : p ∈ strip N) :
    ∃ r s q, BM11.Split N p r s q ∧ 0.105 ≤ V04.size N s ∧ V04.size N s < 0.1165 ∧
      (r,s) ∈ pairs N 1 ∧ boosted N p = BN11.price N (r,s) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨ho,ht⟩ := mem_filter.mp ha
  obtain ⟨r,s,q,h,_,hl,_,hw⟩ := Single58.triple hn ho ht
  have hu := (below_iff ha h (by norm_num [Base57.y] : (0.1165:ℝ) ≤ Base57.y)).mp hb
  have hl' : 0.105 ≤ V04.size N s := by unfold shifted at hl; linarith only [hl]
  refine ⟨r,s,q,h,hl',hu,?_,hw⟩
  rcases h.low_pair hu with h0 | h1
  · exact False.elim (hl'.not_gt (band_size (mem_product.mp (mem_filter.mp h0).1).2).2)
  · exact h1

theorem price_lt (hn : threshold ≤ N) (hp : p ∈ strip N) : boosted N p < 0.105 := by
  obtain ⟨r,s,q,h,_,hu,_,hw⟩ := witness hn hp
  rw [hw,price_low (hu.trans (by norm_num [Base57.y]))]
  linarith only [hu,(start_size h.anchor).2]

private theorem transfer (hn : threshold ≤ N) {T : Finset (ℕ × ℕ)}
    (ht : T ⊆ pairs N 1) (f : ℕ → ℝ) (w : ℕ × ℕ → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x)
    (hf : ∀ p ∈ strip N, ∀ r s q, BM11.Split N p r s q → 0.105 ≤ V04.size N s →
      V04.size N s < 0.1165 → (r,s) ∈ pairs N 1 → boosted N p = BN11.price N (r,s) →
      (r,s) ∈ T ∧ f p ≤ w (r,s)) :
    (∑ p ∈ strip N, f p) ≤ ∑ x ∈ T, w x * actual N x := by
  let F (p : ℕ) (x : ℕ × ℕ) := if x.1 ∣ N-p ∧ x.2 ∣ N-p then w x else 0
  have nn (p : ℕ) (x : ℕ × ℕ) (hx : x ∈ T) : 0 ≤ F p x := by
    unfold F
    split
    · exact hw x hx
    · exact le_rfl
  have sub : strip N ⊆ V20.survivors N := by
    intro p hp
    have ho : p ∈ Single58.once N := (mem_filter.mp (mem_filter.mp hp).1).1
    exact BN09.hot_subset N (mem_filter.mp (mem_filter.mp ho).1).1
  calc
    _ ≤ ∑ p ∈ strip N, ∑ x ∈ T, F p x := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨r,s,q,h,hl,hu,hx,he⟩ := witness hn hp
      obtain ⟨hm,hv⟩ := hf p hp r s q h hl hu hx he
      have hd : r ∣ N-p ∧ s ∣ N-p :=
        ⟨(mem_filter.mp h.anchor).2,by rw [h.prod]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
      refine le_trans ?_ (single_le_sum (f := F p) (nn p) hm)
      simpa only [F,ite_eq_left hd] using hv
    _ ≤ ∑ p ∈ V20.survivors N, ∑ x ∈ T, F p x :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ ↦ sum_nonneg (nn p))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx ↦ ?_
      rw [BM13.actual_of_pair (ht hx),mul_sum]
      simp only [F,mul_ite,mul_one,mul_zero]

/-- Any constant cap can be charged against the entire ordered 01 block. -/
theorem cap_block (hn : threshold ≤ N) (hc : 0 ≤ c) :
    capped N c ≤ c * block N 1 := by
  rw [block,mul_sum]
  exact transfer hn (Subset.refl _) _ (fun _ ↦ c) (fun _ _ ↦ hc)
    (fun _ _ _ _ _ _ _ _ hx _ ↦ ⟨hx,min_le_left _ _⟩)

theorem strip_block (hn : threshold ≤ N) : contribution N ≤ 0.105 * block N 1 := by
  rw [block,mul_sum]
  exact transfer hn (Subset.refl _) _ (fun _ ↦ 0.105) (by intros; norm_num)
    (fun _ hp _ _ _ _ _ _ hx _ ↦ ⟨hx,(price_lt hn hp).le⟩)

theorem of_estimate (hn : threshold ≤ N) (h : block N 1 ≤ 0.2 * H N) :
    contribution N ≤ 0.021 * H N := by
  linarith only [strip_block hn,h]

private theorem sieve (hn : threshold ≤ N) (he : Even N) {T : Finset (ℕ × ℕ)}
    (ht : T ⊆ pairs N 1) (w : ℕ × ℕ → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x ∧ w x ≤ 1) :
    (∑ x ∈ T, w x * actual N x) ≤
      15.321936 * H N * (∑ x ∈ T, w x * Z13.a x.1 * Z13.a x.2) +
        6 * Charge55.totalErr N := by
  have hi : 1 < 16 := by decide
  have hcap : (BM10.cap 1 : ℝ) ≤ 1.18753034 := by
    have h : BM10.cap 1 ≤ (1.18753034:ℚ) := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    exact h'
  have hC : 12.902353 * H N * (BM10.cap 1 : ℝ) ≤ 15.321936 * H N := by
    linarith only [mul_le_mul_of_nonneg_left hcap (P13.hpos (above hn)).le,P13.hpos (above hn)]
  have herr := BM08.error hn he hi (BM06.eligible hn hi) (fun _ h ↦ BM07.size hn hi h)
  have hsub : (∑ x ∈ T, err N 1 {x.1,x.2}) ≤ Anchor57.loss N 1 :=
    sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ abs_nonneg _
  refine le_trans ?_ (add_le_add le_rfl (hsub.trans herr))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hm,hne⟩ := mem_filter.mp (ht hx)
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have ps := (Prime55.facts hn (mem_filter.mp hs).1).1
  have ha : actual N x ≤
      Ideal53.price true N (modulus {x.1,x.2}) ordinary (levelD N 1) (T09.X N) +
      err N 1 {x.1,x.2} := by
    refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {x.1,x.2}) (levelD N 1)).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  obtain ⟨h0,h1⟩ := hw x hx
  refine (mul_le_mul_of_nonneg_left ha h0).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (abs_nonneg _) h1)
  have hr0 : 0 ≤ Z13.a x.1 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  have hs0 : 0 ≤ Z13.a x.2 := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast ps.one_le))
  have hm' := Article169.BM04.price_pair hn he pr ps hne (BM10.factor hn hi) (BM10.cap0 hi)
  refine (mul_le_mul_of_nonneg_left hm' h0).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hr0) hs0) h0).trans_eq ?_
  ring

open Real
private def partners (N : ℕ) :=
  (primes (Cut.z N 0.1165) \ primes (Cut.z N 0.105)).filter (fun s ↦ ¬ s ∣ N)

private theorem cut_iff (hn : threshold ≤ N) (hs : s.Prime) :
    s < Cut.z N b ↔ V04.size N s < b := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [Cut.z,Nat.lt_ceil,V04.size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
    log_lt_log_iff (by exact_mod_cast hs.pos) (rpow_pos_of_pos (zero_lt_one.trans hN) _)]

private theorem partner_iff (hn : threshold ≤ N) :
    s ∈ partners N ↔ s ∈ J12a.band N 1 ∧ V04.size N s < 0.1165 := by
  rw [BD11.band_eq hn (by decide : 1 < 16),
    show Range52.edge 1 = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD],
    show Range52.edge (1+1) = 0.1195 by norm_num [Range52.edge,Tables.edges,List.getD]]
  rw [partners,Finset.mem_filter,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨ha,hb⟩,hd⟩
    obtain ⟨hm,hs⟩ := mem_filter.mp ha
    have hu := (cut_iff hn hs).mp (mem_range.mp hm)
    exact ⟨⟨⟨mem_filter.mpr ⟨mem_range.mpr ((cut_iff hn hs).mpr
      (hu.trans (by norm_num))),hs⟩,hb⟩,hd⟩,hu⟩
  · rintro ⟨⟨⟨ha,hb⟩,hd⟩,hu⟩
    have hs := (mem_filter.mp ha).2
    exact ⟨⟨mem_filter.mpr ⟨mem_range.mpr ((cut_iff hn hs).mpr hu),hs⟩,hb⟩,hd⟩

private def rect (N : ℕ) := J12a.band N 0 ×ˢ partners N

private theorem rect_sub (hn : threshold ≤ N) : rect N ⊆ pairs N 1 := by
  intro x hx
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  have hc := ((partner_iff hn).mp hb).1
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hc⟩,?_⟩
  intro h
  have h0 := (mem_filter.mp ha).2
  rw [h,(mem_filter.mp hc).2] at h0
  contradiction

private theorem rect_mem (hn : threshold ≤ N) (hx : (r,s) ∈ pairs N 1)
    (hs : V04.size N s < 0.1165) : (r,s) ∈ rect N :=
  mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hx).1).1,
    (partner_iff hn).mpr ⟨(mem_product.mp (mem_filter.mp hx).1).2,hs⟩⟩

private theorem log_window :
    0.103930922 + 2/10^12 ≤ log (0.1165/0.105) ∧
    log (0.1165/0.105) + 1/10^12 ≤ 0.103930924 := by
  constructor
  · rw [le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 8) (by decide)).trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  · rw [← le_sub_iff_add_le,log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ,Nat.factorial]

private theorem partner_mass (hn : threshold ≤ N) :
    0.103930922 ≤ ∑ s ∈ partners N, Z13.a s ∧
    (∑ s ∈ partners N, Z13.a s) ≤ 0.103930924 := by
  have ha : (0.01:ℝ) ≤ 0.105 := by norm_num
  have hab : (0.105:ℝ) ≤ 0.1165 := by norm_num
  refine ⟨(le_sub_iff_add_le.mpr log_window.1).trans
    (BD11.interval_lower hn ha hab (by norm_num)),?_⟩
  refine le_trans ?_ ((BL09.interval_sharp hn ha hab).trans log_window.2)
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s hs _ ↦ ?_
  have h : s.Prime := (mem_filter.mp (mem_sdiff.mp hs).1).2
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast h.one_le))

private theorem anchor_mass (hn : threshold ≤ N) :
    (∑ r ∈ J12a.band N 0, Z13.a r) ≤ 0.187682164 :=
  (BL09.band_numeric hn (by decide : 0 < 16)).trans (by norm_num [BL09.width,List.getD])

private theorem mass_product (hn : threshold ≤ N) {S : Finset ℕ}
    (hS : S ⊆ J12a.band N 1) {u : ℝ} (hu : (∑ s ∈ S, Z13.a s) ≤ u) :
    (∑ x ∈ J12a.band N 0 ×ˢ S, Z13.a x.1 * Z13.a x.2) ≤ 0.187682164 * u := by
  rw [sum_product, ← sum_mul_sum]
  refine mul_le_mul (anchor_mass hn) hu (sum_nonneg fun s hs ↦ ?_) (by norm_num)
  have h := (Prime55.facts hn (mem_filter.mp (hS hs)).1).1
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast h.one_le))

private theorem count_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    {T : Finset (ℕ × ℕ)} (ht : T ⊆ pairs N 1) {u : ℝ}
    (hu : (∑ x ∈ T, Z13.a x.1 * Z13.a x.2) ≤ u) :
    (∑ x ∈ T, actual N x) ≤ (15.321936 * u + 6/10^139) * H N := by
  have h := sieve hn he ht (fun _ ↦ 1) (by intros; norm_num)
  simp only [one_mul] at h
  have hh := P13.hpos (above hn)
  linarith only [h,mul_le_mul_of_nonneg_right hu hh.le,Band55.small_error hn hb]

/-- Upper bound using the full endpoint interval [0.105,0.1195). -/
theorem block_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    block N 1 ≤ 0.371983176 * H N := by
  have h1 : (∑ s ∈ J12a.band N 1, Z13.a s) ≤ 0.129356022 :=
    (BL09.band_numeric hn (by decide : 1 < 16)).trans (by norm_num [BL09.width,List.getD])
  have hw := mass_product hn (Subset.refl _) h1
  have ht : (∑ x ∈ pairs N 1, Z13.a x.1 * Z13.a x.2) ≤ 0.187682164 * 0.129356022 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) hw
    intro x hx _
    obtain ⟨hr,hs⟩ := mem_product.mp hx
    have h {i t : ℕ} (hm : t ∈ J12a.band N i) : 0 ≤ Z13.a t :=
      div_nonneg zero_le_one (sub_nonneg.mpr
        (by exact_mod_cast (Prime55.facts hn (mem_filter.mp hm).1).1.one_le))
    exact mul_nonneg (h hr) (h hs)
  exact (count_bound hn he hb (Subset.refl _) ht).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le)

/-- Remove the unused top of label one before applying the constant cap. -/
theorem card_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    ((strip N).card : ℝ) ≤ 0.298869389 * H N := by
  have h := transfer hn (rect_sub hn) (fun _ ↦ 1) (fun _ ↦ 1) (by intros; norm_num)
    (fun _ _ _ _ _ _ _ hu hx _ ↦ ⟨rect_mem hn hx hu,le_rfl⟩)
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul] at h
  have hw := mass_product hn (fun _ hs ↦ ((partner_iff hn).mp hs).1) (partner_mass hn).2
  exact h.trans ((count_bound hn he hb (rect_sub hn) hw).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le))

theorem cap_bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hc : 0 ≤ c) : capped N c ≤ c * (0.298869389 * H N) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (card_bound hn he hb) hc)
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ ↦ min_le_left _ _

theorem capped_target (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hc : 0 ≤ c) (hu : c ≤ 0.07026) : capped N c ≤ 0.021 * H N := by
  have hh := P13.hpos (above hn)
  linarith only [cap_bound hn he hb hc,mul_le_mul_of_nonneg_right hu hh.le,hh]

private theorem partner_moment (hn : threshold ≤ N) :
    (∑ q ∈ partners N, (log q / log N) / ((q:ℝ)-1)) ≤ 0.011500000001 := by
  let a : ℝ := 0.105
  let b : ℝ := 0.1165
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have ha : 0.01 ≤ a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a,b]
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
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
  have sub : partners N ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact filter_subset _ _
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ partners N, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    dsimp only [a,b] at hlow hhigh
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private theorem rect_price (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ rect N) :
    BN11.price N x = V04.size N x.1 + V04.size N x.2 - 0.1165 ∧
      0 ≤ BN11.price N x ∧ BN11.price N x ≤ 1 := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨ht,hu⟩ := (partner_iff hn).mp hs
  have hl : 0.105 ≤ V04.size N x.2 := by
    by_contra! h
    unfold V04.size at h
    have h0 := (Q01.level_zero_iff N x.2).mpr (by linarith only [h])
    rw [(mem_filter.mp ht).2] at h0
    contradiction
  have e := price_low (r := x.1) (hu.trans (by norm_num [Base57.y]))
  refine ⟨e,?_⟩
  obtain ⟨h0,h1⟩ := band_size hr
  unfold ordinary at h0
  rw [show BN11.price N x = _ from e]
  constructor <;> linarith only [hl,hu,h0,h1]

private theorem weighted_mass (hn : threshold ≤ N) :
    15.321936 * (∑ x ∈ rect N, BN11.price N x * Z13.a x.1 * Z13.a x.2) ≤ 0.026864074 := by
  let R := J12a.band N 0
  let S := partners N
  let a := Z13.a
  let m := fun t ↦ V04.size N t * a t
  have hm : (∑ r ∈ R, m r) ≤ 0.105 - 100/1149 + 1/10^12 := by
    have h := BE15.moment hn (by decide : 0 < 16)
    rw [show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD],
      show Range52.edge 0 = 100/1149 by norm_num [Range52.edge,Tables.edges,List.getD]] at h
    simpa only [R,m,a,Z13.a,V04.size,mul_one_div] using h
  have hs : (∑ s ∈ S, m s) ≤ 0.011500000001 := by
    simpa only [S,m,a,Z13.a,V04.size,mul_one_div] using partner_moment hn
  have he : (∑ x ∈ rect N, BN11.price N x * Z13.a x.1 * Z13.a x.2) =
      (∑ r ∈ R, m r) * (∑ s ∈ S, a s) + (∑ r ∈ R, a r) * (∑ s ∈ S, m s) -
      0.1165 * (∑ r ∈ R, a r) * (∑ s ∈ S, a s) := by
    rw [rect,sum_product,mul_sum (s := R),sum_mul_sum,sum_mul_sum,sum_mul_sum,
      ← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun s hs' ↦ ?_
    rw [(rect_price hn (mem_product.mpr ⟨hr,hs'⟩ : (r,s) ∈ rect N)).1]
    unfold m a
    ring
  have hr0 : 0 ≤ ∑ r ∈ R, a r := le_trans (by norm_num) (BD11.band0 hn)
  have hs0 : 0 ≤ ∑ s ∈ S, a s := le_trans (by norm_num) (partner_mass hn).1
  have h1 := mul_le_mul hm (partner_mass hn).2 hs0 (by norm_num)
  have h2 := (mul_le_mul_of_nonneg_left hs hr0).trans
    (mul_le_mul_of_nonneg_right (anchor_mass hn) (by norm_num))
  have h3 := mul_le_mul (show 0.187682162 ≤ ∑ r ∈ R, a r from BD11.band0 hn)
    (partner_mass hn).1 (by norm_num) hr0
  rw [he]
  dsimp only [R,S,a] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

/-- The full price is integrated over the half-open rectangle with no truncation. -/
theorem explicit_error (hn : threshold ≤ N) (he : Even N) :
    contribution N ≤ 0.026864074 * H N + 6 * Charge55.totalErr N := by
  have h := transfer hn (rect_sub hn) (boosted N) (BN11.price N)
    (fun _ hx ↦ (rect_price hn hx).2.1)
    (fun _ _ _ _ _ _ _ hu hx hw ↦ ⟨rect_mem hn hx hu,hw.le⟩)
  refine h.trans ((sieve hn he (rect_sub hn) _ (fun _ hx ↦ (rect_price hn hx).2)).trans
    (add_le_add ?_ le_rfl))
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (weighted_mass hn) (P13.hpos (above hn)).le

theorem bound (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    contribution N ≤ 0.026864075 * H N := by
  linarith only [explicit_error hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem residual (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.124761408853 * H N <
      0.283 * (D b170 N:ℝ) + middle N + upper N + Single58.part N 4 := by
  linarith only [Single58.residual hn he hb,split N,bound hn he hb]

/-- The remaining estimate sufficient for the original counting conclusion. -/
theorem count (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (h : middle N + upper N + Single58.part N 4 ≤ 0.12476043554 * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  apply Single58.count hn he hb
  linarith only [split N,bound hn he hb,h]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    contribution N ≤ 0.026864075 * H N ∧
    (∀ c : ℝ, 0 ≤ c → c ≤ 0.07026 → capped N c ≤ 0.021 * H N) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact ⟨bound hn he hb,fun _ ↦ capped_target hn he hb⟩

end Article169.BP11
