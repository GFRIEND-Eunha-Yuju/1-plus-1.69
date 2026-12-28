import Risk96

/-! Joint lower-sieve cuts. A first coordinate may be an arbitrary subset
provided its partner is a prime band. The selected rectangles may leave
gaps or overlap. Only repeated use of a site which can contribute to the
prime count is charged. The same joint maximum is used in both orientations. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.A97N11
open Finset Real
open Annulus94 (small tall support)
open A88N05 (region PrimeBand)
open A94N19 (back screened live row tight)
open A95N11 (net rate)
open A96N11 (Block cell offer bid adjusted)
open Clip94 (choose kept)
open C86N05 (rem)
open A90N09.Joint (payment)
open Composite94 (wide saved)
open Cover94 (primeBox primeShell)
open B95N11 (bonus)
open Square94 (simple repeated rest part)
variable {N : ℕ} {S T : Finset ℕ} {P : Finset Block} {b : Block}

def fee (N : ℕ) := H N / 10^99 + H N / 10^241

theorem offer_bound (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, net N x) + offer N S T ≤
      (∑ x ∈ region S T N, live N x) + fee N := by
  let p := fun r ↦ row N T (adjusted N) r ≤ choose N T r
  have hc := A95N11.clipped hn he ((filter_subset p S).trans hs) ht hb
  have hu := A96N11.transfer hn he ((filter_subset (fun r ↦ ¬ p r) S).trans hs) ht hb
  have eq : (∑ x ∈ region S T N, net N x) + offer N S T =
      kept N (S.filter p) T + ∑ x ∈ region (S.filter fun r ↦ ¬p r) T N, adjusted N x := by
    unfold offer kept
    rw [← A94N19.rows,← sum_add_distrib,← sum_filter_add_sum_filter_not S p,← A94N19.rows]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun r hr ↦ ?_
      rw [bid,max_eq_right (show row N T (adjusted N) r ≤ choose N T r from (mem_filter.mp hr).2)]
      ring
    refine sum_congr rfl fun r hr ↦ ?_
    rw [bid,max_eq_left (le_of_not_ge (show ¬ row N T (adjusted N) r ≤ choose N T r
      from (mem_filter.mp hr).2))]
    ring
  rw [eq,← A94N19.rows N S T (live N),← sum_filter_add_sum_filter_not S p,A94N19.rows,A94N19.rows]
  unfold fee
  linarith only [hc,hu]

theorem reversed (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (ha : PrimeBand S N) :
    (∑ x ∈ region S T N, net N x) + offer N T S ≤
      (∑ x ∈ region S T N, live N x) + fee N := by
  have h := offer_bound hn he ht hs ha
  have ns (x : ℕ × ℕ) : net N x.swap = net N x := by
    have hb : back N x.swap = back N x := by
      simp only [back,payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    have hs : screened N x.swap ↔ screened N x := by
      simp only [screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    unfold net
    rw [hb]
    by_cases hx : screened N x
    · rw [ite_eq_left (hs.mpr hx),ite_eq_left hx]
    rw [ite_eq_right (mt hs.mp hx),ite_eq_right hx]
  have ls (x : ℕ × ℕ) : live N x.swap = live N x := by
    change (if (N - x.2*x.1).Prime ∨ N - x.2*x.1 ≤ 1 then (1:ℝ) else 0) =
      (if (N - x.1*x.2).Prime ∨ N - x.1*x.2 ≤ 1 then (1:ℝ) else 0)
    rw [Nat.mul_comm x.2]
  rw [A94N19.swapped N _ _ _ ns,A94N19.swapped N _ _ _ ls] at h
  exact h

def cuts (N : ℕ) := ((small N).powerset ×ˢ (tall N).powerset).filter
  fun b ↦ PrimeBand b.1 N ∨ PrimeBand b.2 N

def award (N : ℕ) (b : Block) :=
  if PrimeBand b.1 N then
    if PrimeBand b.2 N then A96N11.score N b else offer N b.2 b.1
  else offer N b.1 b.2

def gross (N : ℕ) (b : Block) := (∑ x ∈ cell N b, net N x) + award N b - fee N

theorem cell_sub (h : b ∈ cuts N) : cell N b ⊆ Extent94.box N := by
  obtain ⟨hs,ht⟩ := mem_product.mp (mem_filter.mp h).1
  exact filter_subset_filter _ (product_subset_product (mem_powerset.mp hs) (mem_powerset.mp ht))

theorem cut_bound (hn : threshold ≤ N) (he : Even N) (h : b ∈ cuts N) :
    gross N b ≤ ∑ x ∈ cell N b, live N x := by
  obtain ⟨hp,hb⟩ := mem_filter.mp h
  obtain ⟨hs,ht⟩ := mem_product.mp hp
  have hs' : b.1 ⊆ support N := (mem_powerset.mp hs).trans (filter_subset _ _)
  have ht' : b.2 ⊆ support N := (mem_powerset.mp ht).trans
    ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
  rw [gross,sub_le_iff_le_add,award]
  split
  · rename_i ha
    split
    · rename_i hc
      rw [A96N11.score,add_max,max_le_iff]
      exact ⟨offer_bound hn he hs' ht' hc,reversed hn he hs' ht' ha⟩
    exact reversed hn he hs' ht' ha
  rename_i ha
  exact offer_bound hn he hs' ht' (hb.resolve_left ha)

/-- Unscreened sites surviving a fixed small-divisor test. The fallback
for remainders 0 and 1 agrees with the upstream definition of live. -/
def active (N : ℕ) (x : ℕ × ℕ) : Prop :=
  ¬ screened N x ∧ ∀ p : ℕ, 1 < p → p ≤ 1000 → p < rem N x → ¬p ∣ rem N x

def face (N : ℕ) (b : Block) := (cell N b).filter (active N)

theorem live_off (N : ℕ) (x : ℕ × ℕ) (h : ¬active N x) : live N x = 0 := by
  unfold live
  apply ite_eq_right
  intro hx
  apply h
  constructor
  · intro hc
    exact hx.elim hc.2.1 (not_le.mpr hc.1)
  intro p hp _ hlt hd
  rcases hx with hr|hr
  · exact (hr.eq_one_or_self_of_dvd p hd).elim (ne_of_gt hp) (ne_of_lt hlt)
  omega

theorem face_bound (hn : threshold ≤ N) (he : Even N) (h : b ∈ cuts N) :
    gross N b ≤ ∑ x ∈ face N b, live N x := by
  refine (cut_bound hn he h).trans_eq ?_
  rw [face,sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  split
  · rfl
  exact live_off _ _ (by assumption)

theorem live_unit (N : ℕ) (x : ℕ × ℕ) : 0 ≤ live N x ∧ live N x ≤ 1 := by
  unfold live
  split <;> norm_num

/-- Joint cost of a family of cuts with full credit for the first use
of each site. Extra copies cost one unit each. -/
def load (N : ℕ) (P : Finset Block) (x : ℕ × ℕ) : ℝ :=
  ∑ b ∈ P, if x ∈ face N b then (1:ℝ) else 0

def overlap (N : ℕ) (P : Finset Block) :=
  ∑ x ∈ Extent94.box N, max 0 (load N P x - 1)

def value (N : ℕ) (P : Finset Block) := (∑ b ∈ P, gross N b) - overlap N P

theorem family_bound (hn : threshold ≤ N) (he : Even N) (hp : P ⊆ cuts N) :
    value N P ≤ ∑ x ∈ Extent94.box N, live N x := by
  rw [value,sub_le_iff_le_add]
  refine (sum_le_sum (s:=P) (fun _ hb ↦ face_bound hn he (hp hb))).trans ?_
  have eq (b : Block) (hb : b ∈ P) : (∑ x ∈ face N b, live N x) =
      ∑ x ∈ Extent94.box N, (if x ∈ face N b then (1:ℝ) else 0) * live N x := by
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    have hsub : face N b ⊆ Extent94.box N := (filter_subset _ _).trans (cell_sub (hp hb))
    rw [filter_mem_eq_inter,inter_eq_right.mpr hsub]
  rw [sum_congr rfl eq,sum_comm,overlap,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sum_mul]
  change load N P x * live N x ≤ _
  obtain ⟨hl,hu⟩ := live_unit N x
  rcases le_total (load N P x) 1 with h|h
  · exact (mul_le_of_le_one_left hl h).trans (le_add_of_nonneg_right (le_max_left _ _))
  rw [max_eq_right (sub_nonneg.mpr h)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

#print axioms offer_bound
#print axioms cut_bound
#print axioms family_bound

def joint (N : ℕ) :=
  ((cuts N).powerset.image (value N)).max' (powerset_nonempty _ |>.image _)

theorem value_le (hp : P ⊆ cuts N) : value N P ≤ joint N :=
  le_max' _ _ (mem_image_of_mem _ (mem_powerset.mpr hp))

theorem attained (N : ℕ) : ∃ P ⊆ cuts N, value N P = joint N := by
  obtain ⟨P,hp,hv⟩ := mem_image.mp (show joint N ∈ (cuts N).powerset.image (value N) from
    max'_mem _ _)
  exact ⟨P,mem_powerset.mp hp,hv⟩

theorem joint_bound (hn : threshold ≤ N) (he : Even N) :
    joint N ≤ ∑ x ∈ Extent94.box N, live N x := by
  obtain ⟨P,hp,hv⟩ := attained N
  rw [← hv]
  exact family_bound hn he hp

def stable (N : ℕ) (P : Finset Block) : Prop := (↑P : Set Block).PairwiseDisjoint (face N)

theorem stable_value (h : stable N P) : value N P = ∑ b ∈ P, gross N b := by
  have h₁ (x : ℕ × ℕ) : load N P x ≤ 1 := by
    rw [load,sum_boole]
    have hcard : (P.filter fun b ↦ x ∈ face N b).card ≤ 1 := by
      refine card_le_one.mpr fun b hb c hc ↦ ?_
      obtain ⟨hb,hx⟩ := mem_filter.mp hb
      obtain ⟨hc,hy⟩ := mem_filter.mp hc
      exact by_contra fun hn ↦ disjoint_left.mp (h hb hc hn) hx hy
    exact_mod_cast hcard
  have hz : overlap N P = 0 := sum_eq_zero fun x _ ↦ max_eq_left (sub_nonpos.mpr (h₁ x))
  rw [value,hz,sub_zero]

theorem old_sub (hp : P ∈ A96N11.partitions N) : P ⊆ cuts N := by
  obtain ⟨hm,_,_,hb⟩ := mem_filter.mp hp
  exact fun b h ↦ mem_filter.mpr ⟨mem_powerset.mp hm h,Or.inl (hb b h).1⟩

theorem old_value (hp : P ∈ A96N11.partitions N) :
    value N P = (∑ x ∈ Extent94.box N, net N x) + A96N11.value N P -
      H N / 10^98 + (P.card:ℝ) * (H N / 10^98 - fee N) := by
  obtain ⟨_,hd,_,ha⟩ := mem_filter.mp hp
  have hs : stable N P := fun _ hx _ hy hne ↦ Disjoint.mono
    (filter_subset _ _) (filter_subset _ _) (hd hx hy hne)
  have heq : (∑ b ∈ P, award N b) = ∑ b ∈ P, A96N11.score N b :=
    sum_congr rfl fun b hb ↦ by rw [award,ite_eq_left (ha b hb).1,ite_eq_left (ha b hb).2]
  rw [stable_value hs]
  unfold gross A96N11.value
  rw [sum_sub_distrib,sum_add_distrib,A96N11.cell_sum hp,heq,sum_const,nsmul_eq_mul]
  ring

/-- The old maximum always has a realizing partition. The singleton
partition dominates the separate fallback from R95. -/
theorem old_attained (hn : threshold ≤ N) (he : Even N) :
    ∃ P ∈ A96N11.partitions N, A96N11.value N P = A96N11.best N := by
  have h : A96N11.best N ∈ insert (A95N11.gain N)
      ((A96N11.partitions N).image (A96N11.value N)) := max'_mem _ _
  rcases mem_insert.mp h with h|h
  · refine ⟨A96N11.full N,A96N11.full_mem hn,le_antisymm (A96N11.value_le (A96N11.full_mem hn)) ?_⟩
    rw [h,A96N11.full_value,A95N11.gain]
    exact max_le_max (A96N11.rebate_le hn he _ _) (A96N11.rebate_le hn he _ _)
  exact mem_image.mp h

/-- Express the joint maximum in exactly the normalization of R96. -/
def best (N : ℕ) :=
  joint N - (∑ x ∈ Extent94.box N, net N x) + H N / 10^98

def rebate (N : ℕ) := best N - A96N11.best N

theorem realized_gain (hp : P ∈ A96N11.partitions N)
    (hv : A96N11.value N P = A96N11.best N) :
    rebate N = joint N - value N P + (P.card:ℝ) * (H N / 10^98 - fee N) := by
  rw [old_value hp,hv,rebate,best]
  ring

theorem rebate_floor (hn : threshold ≤ N) (he : Even N) :
    8.99e-99 * H N ≤ rebate N := by
  obtain ⟨P,hp,hv⟩ := old_attained hn he
  have hne : P.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h] at hv
    simp only [A96N11.value,sum_empty,card_empty,Nat.cast_zero] at hv
    linarith only [hv,A96N11.floor hn he,P13.hpos (above hn)]
  have hc : (1:ℝ) ≤ P.card := by exact_mod_cast card_pos.mpr hne
  have hh : 8.99e-99 * H N ≤ H N / 10^98 - fee N := by
    unfold fee
    linarith only [P13.hpos (above hn)]
  rw [realized_gain hp hv]
  exact hh.trans ((le_mul_of_one_le_left (by linarith only [hh,P13.hpos (above hn)]) hc).trans
    (le_add_of_nonneg_left (sub_nonneg.mpr (value_le (old_sub hp)))))

theorem improves (hn : threshold ≤ N) (he : Even N) : A96N11.best N < best N :=
  sub_pos.mp ((mul_pos (by norm_num) (P13.hpos (above hn))).trans_le (rebate_floor hn he))

#print axioms joint_bound
#print axioms old_attained
#print axioms improves

def covered (N : ℕ) (P : Finset Block) := P.biUnion (face N)

theorem overlap_insert (hb : b ∈ cuts N) (h : b ∉ P) :
    overlap N (insert b P) = overlap N P + ((face N b ∩ covered N P).card:ℝ) := by
  have hs : face N b ∩ covered N P ⊆ Extent94.box N :=
    inter_subset_left.trans ((filter_subset _ _).trans (cell_sub hb))
  have hc : ((face N b ∩ covered N P).card:ℝ) =
      ∑ x ∈ Extent94.box N, if x ∈ face N b ∩ covered N P then (1:ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs]
  rw [hc,overlap,overlap,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  have hl : load N (insert b P) x =
      (if x ∈ face N b then (1:ℝ) else 0) + load N P x := by rw [load,sum_insert h,load]
  rw [hl]
  by_cases hx : x ∈ face N b
  · rw [ite_eq_left hx]
    by_cases hy : x ∈ covered N P
    · rw [ite_eq_left (mem_inter.mpr ⟨hx,hy⟩)]
      obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp hy
      have hh : 1 ≤ load N P x := by
        rw [load,sum_boole]
        exact_mod_cast (show 1 ≤ (P.filter fun d ↦ x ∈ face N d).card from
          card_pos.mpr ⟨c,mem_filter.mpr ⟨hc,hxc⟩⟩)
      rw [max_eq_right (by linarith only [hh] : 0 ≤ 1 + load N P x - 1),
        max_eq_right (sub_nonneg.mpr hh)]
      ring
    have hz : load N P x = 0 := sum_eq_zero fun c hc ↦
      ite_eq_right fun hxc ↦ hy (mem_biUnion.mpr ⟨c,hc,hxc⟩)
    rw [hz,ite_eq_right (fun h ↦ hy (mem_inter.mp h).2)]
    norm_num
  rw [ite_eq_right hx,zero_add,ite_eq_right (fun h ↦ hx (mem_inter.mp h).1),add_zero]

theorem marginal (hb : b ∈ cuts N) (h : b ∉ P) :
    value N (insert b P) = value N P + gross N b - (face N b ∩ covered N P).card := by
  rw [value,sum_insert h,overlap_insert hb h,value]
  ring

/-- Every omitted cut is covered to at least its net lower-sieve score. -/
theorem stable_cover (N : ℕ) : ∃ P ⊆ cuts N, value N P = joint N ∧
    ∀ b ∈ cuts N, b ∉ P → gross N b ≤ ((face N b ∩ covered N P).card:ℝ) := by
  obtain ⟨P,hp,he⟩ := attained N
  refine ⟨P,hp,he,fun b hb h ↦ ?_⟩
  have hv := value_le (insert_subset hb hp)
  rw [marginal hb h] at hv
  linarith only [hv,he]

theorem cross {c : Block} (hb : b ∈ cuts N) (hc : c ∈ cuts N) (hne : b ≠ c) :
    gross N b + gross N c - (face N b ∩ face N c).card ≤ joint N := by
  have hs : stable N {c} := by
    unfold stable
    rw [coe_singleton]
    exact Set.pairwiseDisjoint_singleton _ _
  have hv := value_le (insert_subset hb (singleton_subset_iff.mpr hc))
  rw [marginal hb (by simpa using hne : b ∉ ({c} : Finset Block)),stable_value hs,
    sum_singleton,covered,singleton_biUnion] at hv
  rwa [add_comm]

#print axioms stable_cover
#print axioms cross

open A93N11 (shell strip mid outer)
open A96N11 (score)

/-- The two triangles of the shell can select different orientations. -/
def shellOffer (N : ℕ) := A94N19.negativeSaved N +
  score N (strip N, outer N) + score N (mid N, strip N)

def shellBest (N : ℕ) := max (shellOffer N)
  (A94N19.gain N - 0.0000000000000001157149279125 * H N)

theorem shell_le (hn : threshold ≤ N) (he : Even N) : bonus N ≤ shellBest N := by
  unfold bonus B95N11.shellGain shellBest shellOffer
  exact max_le_max (add_le_add (add_le_add le_rfl
    ((A96N11.rebate_le hn he _ _).trans (le_max_left _ _)))
    ((A96N11.rebate_le hn he _ _).trans (le_max_left _ _))) le_rfl

theorem shell_live (hn : threshold ≤ N) (he : Even N) :
    rate * (CN N / log N) * (shell N).card - (tight N).card + shellOffer N ≤
      (∑ x ∈ shell N, live N x) + 2 * (H N / 10^98) := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  have h₁ := A96N11.block_bound hn he hs ho (A93N11.band_strip hn)
    (A88N05.band_above hn (by norm_num))
  have h₂ := A96N11.block_bound hn he hm hs (A88N05.band_above hn (by norm_num))
    (A93N11.band_strip hn)
  have h : (∑ x ∈ shell N, net N x) + score N (strip N,outer N) +
      score N (mid N,strip N) ≤ (∑ x ∈ shell N, live N x) + 2 * (H N / 10^98) := by
    rw [A94N19.shell_sum hn,A94N19.shell_sum hn (live N)]
    simp only [cell] at h₁ h₂
    linarith only [h₁,h₂]
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold tight shellOffer A94N19.negativeSaved
  linarith only [h]

theorem narrow_bound (hn : threshold ≤ N) (he : Even N) :
    0.00064165980855523320927432254 * H N + shellBest N <
      ((tight N).card:ℝ) + (primeShell N).card := by
  rw [shellBest,add_max,max_lt_iff]
  constructor
  · linarith only [shell_live hn he,Composite94.live_cap hn,B95N11.shell_scale hn,P13.hpos (above hn)]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (B95N11.shell_volume hn)
    (by positivity : 0 ≤ 5.545177444478562475205 * CN N / log N)
  rw [show 5.545177444478562475205 * CN N / log N *
      (0.00011571492796754957585810881 * ((N:ℝ)/log N)) =
      5.545177444478562475205 * 0.00011571492796754957585810881 * H N by unfold H; ring] at h
  have hu := h.trans (mul_le_mul_of_nonneg_right (A95N11.low_price hn he) (Nat.cast_nonneg _))
  linarith only [hu,A94N19.shell_live hn he,A94N19.best_eq N,Composite94.live_cap hn,P13.hpos (above hn)]

#print axioms narrow_bound

def gain (N : ℕ) := rebate N + (shellBest N - bonus N) / 2

theorem gain_floor (hn : threshold ≤ N) (he : Even N) :
    8.99e-99 * H N ≤ gain N :=
  (rebate_floor hn he).trans (le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (shell_le hn he)) (by norm_num)))

theorem gain_pos (hn : threshold ≤ N) (he : Even N) : 0 < gain N :=
  (mul_pos (by norm_num) (P13.hpos (above hn))).trans_le (gain_floor hn he)

theorem improved (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ Extent94.box N, net N x) + best N ≤
      (∑ x ∈ Extent94.box N, live N x) + H N / 10^98 := by
  unfold best
  linarith only [joint_bound hn he]

theorem wide_bound (hn : threshold ≤ N) (he : Even N) :
    6.94645628288836445338258366048 * H N + saved N + best N <
      ((wide N).card:ℝ) + (primeBox N).card := by
  have h := improved hn he
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold wide saved
  unfold rate at h
  linarith only [h,Composite94.wide_live hn,A96N11.scale hn,A92N20.four_small hn,P13.hpos (above hn)]

open Distinct94 (W outputs accepted orientations W_sub separate)

theorem aggregate (hn : threshold ≤ N) (he : Even N) :
    13.89355422558528413997444164349 * H N + 2 * saved N + 2 * best N + shellBest N <
      2 * ((outputs N).card:ℝ) := by
  have dw : Disjoint (wide N) (primeBox N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (orientations N)
  rw [show (Distinct94.T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs
  rw [image_union,card_union_of_disjoint (separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (W_sub N)),
    show (W N).card = _ from card_union_of_disjoint dw]
  push_cast
  linarith only [h,wide_bound hn he,narrow_bound hn he,P13.hpos (above hn)]

theorem many (hn : threshold ≤ N) (he : Even N) :
    6.946777112792642069987220821743 * H N + saved N + best N + shellBest N / 2 <
      ((accepted N).card:ℝ) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at h
  linarith only [h,aggregate hn he,Distinct94.tail hn,P13.hpos (above hn)]

theorem count_best (hn : threshold ≤ N) (he : Even N) :
    6.94677711279264206998722082174 * H N + saved N + best N + shellBest N / 2 <
      ((simple N).card:ℝ) := by
  have h : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have ht := congrArg (Nat.cast (R:=ℝ)) h
  rw [Nat.cast_add] at ht
  linarith only [ht,many hn he,Square94.tiny hn,P13.hpos (above hn)]

theorem count (hn : threshold ≤ N) (he : Even N) :
    6.94677711279264206998722082174 * H N + saved N + A95N11.gain N +
      bonus N / 2 + A96N11.supplement N + gain N < ((simple N).card:ℝ) := by
  unfold A96N11.supplement gain rebate
  linarith only [count_best hn he]

theorem count_plain (hn : threshold ≤ N) (he : Even N) :
    6.94677711279264206998847352399 * H N < ((simple N).card:ℝ) := by
  linarith only [count_best hn he,improves hn he,A96N11.floor hn he,Composite94.saved_nn N,
    shell_le hn he,B95N11.bonus_nn N,P13.hpos (above hn)]

/-- Risk96 used the R95 constant before adding the R96 partition
supplement. The following increase accounts for that normalization. -/
def increment (N : ℕ) := 2.2174e-25 * H N + gain N

theorem increment_pos (hn : threshold ≤ N) (he : Even N) : 0 < increment N :=
  add_pos (mul_pos (by norm_num) (P13.hpos (above hn))) (gain_pos hn he)

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Risk96.limit N + increment N - (B95N17.actual N).card) < (D b170 N:ℝ) := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at hs
  have hx := congrArg (Nat.cast (R:=ℝ)) (B95N17.exact_count hn)
  rw [Nat.cast_add] at hx
  unfold Risk96.limit Risk96.release Pair95.quadLimit Pair95.limit Pair95.retained increment
  linarith only [hs,hx,count hn he,B95N17.bad_tiny hn]

theorem filtered (hn : threshold ≤ N) (he : Even N) (u : Bool) :
    (3439258:ℝ)/10^12 * H N +
      (Risk96.hardPrice N u + increment N - (A96N08.hard N u).card) < (D b170 N:ℝ) := by
  have h := margin hn he
  unfold Risk96.limit Pair95.quadLimit Pair95.limit Pair95.retained at h
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (A96N08.unpaid_sub hn u))
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (A96N08.paid_sub N u))
  rw [Nat.cast_add] at hc
  unfold Risk96.hardPrice A96N08.extra
  unfold A96N08.unpaid at ha
  linarith only [h,ha,hc,A96N08.paid_le hn u]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) (u : Bool) :
    0.87221210252637088599341647483 * H N + Risk96.premium N +
      A96N11.supplement N + gain N + A96N08.unused N u + A96N08.extra N <
      ((A96N08.hard N u).card:ℝ) := by
  have h := filtered hn he u
  unfold Risk96.hardPrice increment at h
  linarith only [h,hd,Risk96.gain hn he,P13.hpos (above hn)]

#print axioms count
#print axioms count_plain
#print axioms gain_pos
#print axioms margin
#print axioms forced

/- Direct prime count. Both wide and narrow prime images are counted
before the small exceptional tail is removed. The other two sets of prime
rows are disjoint by A95N18.exact_split. -/
theorem prime_orientations (N : ℕ) : (primeShell N).card ≤ 2 * ((primeShell N).image (rem N)).card := by
  have h : (primeShell N).card ≤ (((primeShell N).image (rem N)) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun x ↦ (rem N x,decide (x.1 < x.2)))
    · exact fun x hx ↦ mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    intro x hx y hy he
    have hd : decide (x.1 < x.2) = decide (y.1 < y.2) := congrArg Prod.snd he
    have ht : x.1 < x.2 ↔ y.1 < y.2 := by simpa using hd
    rcases A94N10.unique (mem_filter.mp (mem_sdiff.mp hx).1).1 (mem_filter.mp (mem_sdiff.mp hy).1).1
      (congrArg Prod.fst he) with e|e
    · exact e
    rw [e] at ht ⊢
    change y.2 < y.1 ↔ y.1 < y.2 at ht
    exact Prod.ext (show y.2 = y.1 by omega) (show y.1 = y.2 by omega)
  rwa [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h

theorem prime_images (hn : threshold ≤ N) :
    ((primeBox N).card:ℝ) + (primeShell N).card / 2 + (A93N10.hits N).card +
      (A95N18.supplement N).card ≤ (D b170 N:ℝ) + H N / 10^150 := by
  have hs : primeBox N ⊆ W N := subset_union_right
  have ht : primeShell N ⊆ Distinct94.T N := subset_union_right
  have hd := Disjoint.mono (image_mono (f:=rem N) hs) (image_mono (f:=rem N) ht) (separate hn)
  have hsub : (primeBox N).image (rem N) ∪ (primeShell N).image (rem N) ⊆
      (simple N).filter Nat.Prime ∪ (outputs N \ accepted N) := by
    intro m hm
    have h : m ∈ outputs N ∧ m.Prime := by
      rcases mem_union.mp hm with h|h
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact ⟨mem_image_of_mem _ (mem_union_left _ (hs hx)),(mem_filter.mp hx).2⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact ⟨mem_image_of_mem _ (mem_union_right _ (ht hx)),(mem_filter.mp (mem_sdiff.mp hx).1).2⟩
    by_cases ha : m ∈ accepted N
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h.2.squarefree⟩,h.2⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨h.1,ha⟩)
  have hi := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_union_of_disjoint hd,card_image_of_injOn
    ((Composite94.residue_injective hn).mono (hs.trans (W_sub N)))] at hi
  have hr : (simple N).filter (fun m ↦ ¬m.Prime) = rest N := by
    ext m
    simp only [simple,rest,Distinct94.composites,mem_filter]
    tauto
  have hcard := card_filter_add_card_filter_not (s:=simple N) Nat.Prime
  rw [hr] at hcard
  have hh : 2*(primeBox N).card + (primeShell N).card + 2*(A93N10.hits N).card +
      2*(A95N18.supplement N).card ≤ 2*D b170 N + 2*(outputs N \ accepted N).card := by
    have h₁ := A95N18.exact_split hn
    have h₂ := prime_orientations N
    omega
  have hreal := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hreal
  linarith only [hreal,Distinct94.tail hn]

def shellCash (N : ℕ) := max 0 (max
  ((∑ x ∈ shell N, net N x) + score N (strip N,outer N) + score N (mid N,strip N) -
    2 * fee N) (A94N19.best N - 2 * (H N / 10^241)))

theorem dual_offer (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N)
    (ha : PrimeBand S N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, net N x) + score N (S,T) ≤
      (∑ x ∈ region S T N, live N x) + fee N := by
  rw [score,add_max,max_le_iff]
  exact ⟨offer_bound hn he hs ht hb,reversed hn he hs ht ha⟩

theorem shell_cash_bound (hn : threshold ≤ N) (he : Even N) :
    shellCash N ≤ ∑ x ∈ shell N, live N x := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  have h₁ := dual_offer hn he hs ho (A93N11.band_strip hn)
    (A88N05.band_above hn (by norm_num))
  have h₂ := dual_offer hn he hm hs (A88N05.band_above hn (by norm_num))
    (A93N11.band_strip hn)
  refine max_le (sum_nonneg fun x _ ↦ (live_unit N x).1) (max_le ?_ ?_)
  · rw [A94N19.shell_sum hn,A94N19.shell_sum hn (live N)]
    linarith only [h₁,h₂]
  linarith only [A94N19.shell_live hn he]

/-- Use a joint cut certificate with the original article target. -/
def primePrice (N : ℕ) := joint N + shellCash N / 2 + (A93N10.hits N).card +
  (A95N18.supplement N).card - 6 * (H N / 10^100)

theorem prime_lower (hn : threshold ≤ N) (he : Even N) :
    primePrice N < (D b170 N:ℝ) := by
  unfold primePrice
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hn16 : 16 ≤ N := by
    have h : (16:ℝ) ≤ N := by linarith only [Grid80.tall hn,log_le_sub_one_of_pos hp]
    exact_mod_cast h
  have hs : (4:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 4*4 ≤ N by omega))
  have hh : (4:ℝ) ≤ H N / 10^100 := by
    refine le_trans ?_ (X06.sqrt_mul_quarter hn)
    have hr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    exact hs.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_rpow hr (by norm_num)))
  linarith only [joint_bound hn he,shell_cash_bound hn he,prime_images hn,
    Composite94.wide_live hn,Composite94.live_cap hn,hh,
    P13.hpos (above hn)]

theorem kept_le (N : ℕ) (S T : Finset ℕ) :
    kept N S T ≤ (∑ x ∈ region S T N, net N x) + score N (S,T) := by
  refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
  rw [← A94N19.rows,offer,← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ ?_
  unfold bid
  linarith only [le_max_right (row N T (adjusted N) r) (choose N T r)]

theorem dominates_harvest (hn : threshold ≤ N) :
    Cover94.harvest N + (A95N18.supplement N).card - 3*(H N / 10^99) < primePrice N := by
  have h := value_le (old_sub (A96N11.full_mem hn))
  rw [old_value (A96N11.full_mem hn),A96N11.full_value] at h
  have hc : ((A96N11.full N).card:ℝ) = 1 := by simp [A96N11.full]
  rw [hc] at h
  have hb : kept N (small N) (tall N) ≤ joint N + fee N := by
    have hg := kept_le N (small N) (tall N)
    simp only [score] at hg
    unfold Extent94.box at h
    linarith only [h,hg]
  have hs : Clip94.total N ≤ shellCash N + 2*fee N := by
    unfold shellCash
    apply sub_le_iff_le_add.mp
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    rw [A94N19.shell_sum hn,Clip94.total]
    linarith only [kept_le N (strip N) (outer N),kept_le N (mid N) (strip N)]
  unfold primePrice Cover94.harvest
  unfold fee at hb hs
  linarith only [hb,hs,P13.hpos (above hn)]

theorem prime_point (hn : threshold ≤ N) (he : Even N)
    (h : (3439258:ℝ)/10^12 * H N ≤ primePrice N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  h.trans_lt (prime_lower hn he)

#print axioms prime_images
#print axioms prime_lower
#print axioms dominates_harvest
#print axioms prime_point

/-- A quadruple corresponds to a dead site for prime counting. It can lie
in the common part of two cuts without either cut being debited for it. -/
def common (N : ℕ) (b c : Block) := (B95N17.actual N).filter fun z ↦
  z.2 ∈ cell N b ∩ cell N c

theorem right_injective (N : ℕ) :
    Set.InjOn Prod.snd (↑(B95N17.actual N) : Set B95N17.Quad) := by
  intro z hz w hw h
  refine B95N17.unique N (mem_filter.mp hz).1 (mem_filter.mp hw).1 ?_
  rw [← A96N08.turn_left false hz,← A96N08.turn_left false hw]
  change z.2 = w.2 at h
  rw [h]

theorem dead_overlap (hn : threshold ≤ N) (b c : Block) :
    (face N b ∩ face N c).card + (common N b c).card ≤ (cell N b ∩ cell N c).card := by
  have hs : common N b c ⊆ B95N17.actual N := filter_subset _ _
  have ht : face N b ∩ face N c ∪ (common N b c).image Prod.snd ⊆ cell N b ∩ cell N c := by
    refine union_subset (inter_subset_inter (filter_subset _ _) (filter_subset _ _)) ?_
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hz).2
  have hd : Disjoint (face N b ∩ face N c) ((common N b c).image Prod.snd) := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp (mem_inter.mp hx).1).2.1 (A96N08.turn_screened hn false (hs hz))
  have hu := card_le_card ht
  rwa [card_union_of_disjoint hd,card_image_of_injOn ((right_injective N).mono hs)] at hu

theorem cross_quads (hn : threshold ≤ N) {c : Block}
    (hb : b ∈ cuts N) (hc : c ∈ cuts N) (hne : b ≠ c) :
    gross N b + gross N c - (cell N b ∩ cell N c).card + (common N b c).card ≤ joint N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (dead_overlap hn b c)
  rw [Nat.cast_add] at h
  linarith only [h,cross hb hc hne]

theorem two_cuts (hn : threshold ≤ N) (he : Even N) {c : Block}
    (hb : b ∈ cuts N) (hc : c ∈ cuts N) (hne : b ≠ c) :
    gross N b + gross N c - (cell N b ∩ cell N c).card + (common N b c).card +
      shellCash N / 2 + (A93N10.hits N).card + (A95N18.supplement N).card -
      6 * (H N / 10^100) < (D b170 N:ℝ) := by
  have h := prime_lower hn he
  unfold primePrice at h
  linarith only [h,cross_quads hn hb hc hne]

#print axioms dead_overlap
#print axioms cross_quads
#print axioms two_cuts
end Article169.A97N11
