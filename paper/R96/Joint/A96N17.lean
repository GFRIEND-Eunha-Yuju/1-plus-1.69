import Pair95

/-! An upper bound after the retained terms have been deducted, with
the unused screened composites and the clipped rows still charged. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5200000
open scoped Classical
namespace Article169.A96N17
open Finset Real
open A88N05 (region)
open Annulus94 (small tall)
open A93N11 (strip mid outer shell)
open A94N19 (row tight)
open A95N11 (net rate rebate gain)
open Clip94 (kept choose)
open Composite94 (wide saved)
open Extent94 (box)
open Distinct94 (composites)
open B95N17 (actual Quad Four left quads)
open Pair95 (retained)
variable {N : ℕ}

theorem rebate_floor (N : ℕ) (S T : Finset ℕ) :
    kept N S T ≤ (∑ x ∈ region S T N, net N x) + rebate N S T := by
  unfold kept rebate
  rw [← A94N19.rows,← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ sub_le_iff_le_add'.mp (le_max_right _ _)

theorem kept_nn (N : ℕ) (S T : Finset ℕ) : 0 ≤ kept N S T :=
  sum_nonneg fun _ _ ↦ le_max_left _ _

def clip (N : ℕ) := kept N (small N) (tall N) +
  (kept N (strip N) (outer N) + kept N (mid N) (strip N)) / 2

theorem wide_cap (N : ℕ) :
    ((wide N).card:ℝ) + kept N (small N) (tall N) ≤
      rate * (CN N / log N) * (box N).card + saved N + gain N := by
  have h : kept N (small N) (tall N) ≤ (∑ x ∈ box N, net N x) + gain N :=
    (rebate_floor N _ _).trans (add_le_add le_rfl (le_max_left _ _))
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold saved wide
  linarith only [h]

theorem shell_cap (hn : threshold ≤ N) :
    ((tight N).card:ℝ) + kept N (strip N) (outer N) + kept N (mid N) (strip N) ≤
      rate * (CN N / log N) * (shell N).card + B95N11.bonus N := by
  have h : kept N (strip N) (outer N) + kept N (mid N) (strip N) ≤
      (∑ x ∈ shell N, net N x) + rebate N (strip N) (outer N) +
        rebate N (mid N) (strip N) := by
    rw [A94N19.shell_sum hn]
    linarith only [rebate_floor N (strip N) (outer N),rebate_floor N (mid N) (strip N)]
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  have hb : B95N11.shellGain N ≤ B95N11.bonus N := le_max_left _ _
  unfold B95N11.shellGain A94N19.negativeSaved at hb
  unfold tight
  linarith only [h,hb]

theorem volume (hn : threshold ≤ N) :
    rate * (CN N / log N) * ((box N).card + ((shell N).card:ℝ)/2) <
      6.946777112792642070002139205 * H N := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hv : ((box N).card:ℝ) + ((shell N).card:ℝ)/2 ≤
      (1.252702253884378214648 + 0.00011571492796754957585811 / 2) * ((N:ℝ)/log N) := by
    linarith only [Ceiling94.volume hn,(Shell93.volume hn).2]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv
    (by unfold rate; positivity : 0 ≤ rate * (CN N / log N))) ?_
  rw [show rate * (CN N / log N) *
      ((1.252702253884378214648 + 0.00011571492796754957585811 / 2) * ((N:ℝ)/log N)) =
      rate * (1.252702253884378214648 + 0.00011571492796754957585811 / 2) * H N by
        unfold H; ring]
  exact mul_lt_mul_of_pos_right (by norm_num [rate]) (P13.hpos (above hn))

theorem composite_cap (hn : threshold ≤ N) :
    ((composites N).card:ℝ) + clip N <
      6.946777112792642070002139205 * H N + saved N + gain N + B95N11.bonus N / 2 := by
  have h := (card_le_card (Ceiling94.cover N)).trans (card_union_le _ _)
  have hw : ((wide N).image (C86N05.rem N)).card ≤ (wide N).card := card_image_le
  have hd := Ceiling94.doubled N
  have ha : 2 * (composites N).card ≤ 2 * (wide N).card + (tight N).card := by omega
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ha
  push_cast at hc
  unfold clip
  linarith only [hc,volume hn,wide_cap N,shell_cap hn]

def unused (N : ℕ) := composites N \ B95N17.good N

theorem account (hn : threshold ≤ N) :
    (unused N).card + (actual N).card = (composites N).card := by
  have hs : B95N17.good N ⊆ composites N :=
    fun _ h ↦ (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have hi : (actual N).card = (B95N17.good N).card := by
    rw [← B95N17.image hn,card_image_of_injOn ((B95N17.unique N).mono
      (show actual N ⊆ quads N from filter_subset _ _))]
  rw [hi]
  exact card_sdiff_add_card_eq_card hs

def offset (N : ℕ) := ((unused N).card:ℝ) + clip N + B95N20.credit N +
  (A93N10.hits N).card + (A95N18.supplement N).card

theorem offset_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ offset N := by
  have h₁ := kept_nn N (small N) (tall N)
  have h₂ := kept_nn N (strip N) (outer N)
  have h₃ := kept_nn N (mid N) (strip N)
  have h₄ := B95N20.credit_nn hn he
  unfold offset clip
  positivity

theorem actual_net (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - retained N + offset N <
      6.946777112792642070002139205 * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (account hn)
  rw [Nat.cast_add] at h
  unfold retained offset
  linarith only [h,composite_cap hn]

theorem actual_cap (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - retained N < 6.946777112792642070002139205 * H N :=
  lt_of_le_of_lt (le_add_of_nonneg_right (offset_nn hn he)) (actual_net hn)

#print axioms actual_net
#print axioms actual_cap


theorem fractional_cap (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) + (unused N).card + (124:ℝ)/125 * Ceiling94.refund N +
      (clip N + B95N20.credit N + (A93N10.hits N).card +
        (A95N18.supplement N).card) / 125 - retained N / 125 <
      9.997478462468155793420177114 * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (account hn)
  rw [Nat.cast_add] at h
  have hu := actual_net hn
  unfold offset at hu
  linarith only [h,hu,Ceiling94.upper hn he,P13.hpos (above hn)]

theorem under_ten (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - retained N / 125 < 9.997478462468155793420177114 * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (account hn)
  rw [Nat.cast_add] at h
  linarith only [h,actual_cap hn he,Ceiling94.upper hn he,Ceiling94.refund_nn hn,
    Nat.cast_nonneg (α:=ℝ) (unused N).card,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + offset N - 6.074965560014955346572258606 * H N <
      (D b170 N:ℝ) := by
  have h := Pair95.quadMargin hn he
  unfold Pair95.quadLimit Pair95.limit at h
  linarith only [h,actual_net hn,P13.hpos (above hn)]

#print axioms fractional_cap
#print axioms under_ten
#print axioms margin

/-! Each cross pair fixes one residue modulo its product. Small primes
add the restrictions that both summands must be nonzero modulo each. -/
variable {p s d : ℕ} {x y : Quad}

def roots (N p s : ℕ) := (actual N).filter fun x ↦ p ∣ left x ∧ s ∣ N - left x
def wheel (N d : ℕ) := (range d).filter fun t ↦
  ∀ l : ℕ, l.Prime → l ∣ d → t % l ≠ 0 ∧ t % l ≠ N % l
def smooth (N d : ℕ) : Prop := ∀ l : ℕ, l.Prime → l ∣ d → (l:ℝ) < Square94.cut N

theorem four (hx : x ∈ actual N) : Four N x.1.1 x.1.2 x.2.1 x.2.2 :=
  (mem_filter.mp (mem_filter.mp hx).1).2

theorem good (hx : x ∈ actual N) : left x ∈ B95N17.good N :=
  B95N17.of_four (four hx) (mem_filter.mp hx).2

theorem bound (hx : x ∈ actual N) : left x < N := by
  obtain ⟨_,_,hr,hq,_,_,_,he,_⟩ := four hx
  exact he ▸ Nat.lt_add_of_pos_right (Nat.mul_pos hr.pos hq.pos)

theorem rough (hn : threshold ≤ N) (hx : x ∈ actual N)
    (hp : p.Prime) (hd : p ∣ left x ∨ p ∣ N-left x) : Square94.cut N ≤ (p:ℝ) := by
  obtain ⟨pa,pb,pr,pq,hab,hrq,_,he,hcut,hl,_⟩ := four hx
  have he' : N-left x = x.2.1*x.2.2 := by
    unfold left
    omega
  have hr : Square94.cut N ≤ (x.2.1:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans (by decide : 1 ≤ 2) (above hn)))
      (by norm_num : (0.16666666666666666666:ℝ) ≤ 1/6)).trans hl.le
  rcases hd with h|h
  · rcases hp.dvd_mul.mp (show p ∣ x.1.1*x.1.2 from h) with ha|hb
    · rwa [(Nat.prime_dvd_prime_iff_eq hp pa).mp ha]
    rw [(Nat.prime_dvd_prime_iff_eq hp pb).mp hb]
    exact hcut.trans (Nat.cast_le.mpr hab.le)
  rw [he'] at h
  rcases hp.dvd_mul.mp h with ha|hb
  · rwa [(Nat.prime_dvd_prime_iff_eq hp pr).mp ha]
  rw [(Nat.prime_dvd_prime_iff_eq hp pq).mp hb]
  exact hr.trans (Nat.cast_le.mpr hrq.le)

theorem allowed (hn : threshold ≤ N) (hx : x ∈ actual N)
    (hd : 0 < d) (hs : smooth N d) : left x % d ∈ wheel N d := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),?_⟩
  intro l hl hld
  rw [Nat.mod_mod_of_dvd _ hld]
  have h := (hs _ hl hld).not_ge
  exact ⟨fun e ↦ h (rough hn hx hl (.inl (Nat.dvd_iff_mod_eq_zero.mpr e))),
    fun e ↦ h (rough hn hx hl (.inr ((Nat.modEq_iff_dvd' (bound hx).le).mp e)))⟩

theorem separation (hn : threshold ≤ N)
    (hx : x ∈ roots N p s) (hy : y ∈ roots N p s) :
    p*s ∣ left y - left x := by
  obtain ⟨hx,hp₁,hs₁⟩ := mem_filter.mp hx
  obtain ⟨hy,hp₂,hs₂⟩ := mem_filter.mp hy
  have hc := (B95N17.coprime_both hn (good hx)).1
  have hps := (hc.of_dvd_left hp₁).of_dvd_right hs₁
  apply hps.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hp₂ hp₁)
  have e : left y - left x = N - left x - (N - left y) := by
    have := bound hx
    have := bound hy
    omega
  rw [e]
  exact Nat.dvd_sub hs₁ hs₂

theorem lift_modulus (hn : threshold ≤ N) (hp : p.Prime) (ht : s.Prime)
    (hs : smooth N d) (hx : x ∈ roots N p s) (hy : y ∈ roots N p s)
    (he : left x % d = left y % d) (hle : left x ≤ left y) :
    d * (p*s) ∣ left y - left x := by
  obtain ⟨ha,hp₁,hs₁⟩ := mem_filter.mp hx
  have hc : d.Coprime (p*s) := Nat.Coprime.mul_right
    (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr
      (fun h ↦ (hs _ hp h).not_ge (rough hn ha hp (.inl hp₁)))))
    (Nat.Coprime.symm (ht.coprime_iff_not_dvd.mpr
      (fun h ↦ (hs _ ht h).not_ge (rough hn ha ht (.inr hs₁)))))
  exact hc.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' hle).mp he)
    (separation hn hx hy)

private theorem one_block {u v k : ℕ} (hk : 0 < k) (h : u / k = v / k)
    (hd : k ∣ v - u) : v ≤ u := by
  by_contra! hu
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hu) hd
  have h₂ := Nat.lt_mul_div_succ v hk
  rw [← h,mul_add,mul_one,mul_comm k (u/k)] at h₂
  have h₃ := Nat.div_mul_le_self u k
  omega

theorem root_cap (hn : threshold ≤ N) (hp : p.Prime) (ht : s.Prime)
    (hd : 0 < d) (hs : smooth N d) :
    (roots N p s).card ≤ (wheel N d).card * ((N-1)/(d*(p*s))+1) := by
  let k := d*(p*s)
  have hk : 0 < k := Nat.mul_pos hd (Nat.mul_pos hp.pos ht.pos)
  let f := fun x : Quad ↦ (left x % d, left x / k)
  have h : (roots N p s).card ≤ (wheel N d ×ˢ range ((N-1)/k+1)).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      have ha := (mem_filter.mp hx).1
      exact mem_product.mpr ⟨allowed hn ha hd hs,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_sub_one_of_lt (bound ha))))⟩
    intro x hx y hy he
    obtain ⟨hr,hq⟩ := Prod.mk.inj he
    apply B95N17.unique N (mem_filter.mp (mem_filter.mp hx).1).1
      (mem_filter.mp (mem_filter.mp hy).1).1
    rcases le_total (left x) (left y) with hl|hl
    · exact le_antisymm hl (one_block hk hq (lift_modulus hn hp ht hs hx hy hr hl))
    exact le_antisymm (one_block hk hq.symm (lift_modulus hn hp ht hs hy hx hr.symm hl)) hl
  rwa [card_product,card_range] at h

#print axioms root_cap


theorem smooth_six (hn : threshold ≤ N) : smooth N 6 := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  intro l hl hd
  have hh : (l:ℝ) ≤ 6 := by exact_mod_cast (Nat.le_of_dvd (by decide : 0 < 6) hd)
  refine hh.trans_lt ?_
  unfold Square94.cut
  rw [← log_lt_log_iff (by norm_num) (rpow_pos_of_pos hN _),log_rpow hN]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),Grid80.tall hn]

theorem wheel_six (N : ℕ) : (wheel N 6).card ≤ if 3 ∣ N then 2 else 1 := by
  have h {t : ℕ} (ht : t ∈ wheel N 6) :
      (t = 1 ∨ t = 5) ∧ t % 3 ≠ N % 3 := by
    obtain ⟨hr,h⟩ := mem_filter.mp ht
    have hu := mem_range.mp hr
    have h₂ := h 2 Nat.prime_two (by decide)
    have h₃ := h 3 Nat.prime_three (by decide)
    omega
  split
  · have hs : wheel N 6 ⊆ {1,5} := fun t ht ↦ by simpa using (h ht).1
    exact (card_le_card hs).trans (by decide)
  rename_i hn
  apply card_le_one.mpr
  intro t ht u hu
  have ht' := h ht
  have hu' := h hu
  omega

theorem six_cap (hn : threshold ≤ N) (hp : p.Prime) (ht : s.Prime) :
    (roots N p s).card ≤ (if 3 ∣ N then 2 else 1) * ((N-1)/(6*(p*s))+1) :=
  (root_cap hn hp ht (by decide : 0 < 6) (smooth_six hn)).trans
    (Nat.mul_le_mul_right _ (wheel_six N))

theorem single (hn : threshold ≤ N) (hp : p.Prime) (ht : s.Prime)
    (h3 : ¬3 ∣ N) (hl : N ≤ 6*(p*s)) : (roots N p s).card ≤ 1 := by
  have h := six_cap hn hp ht
  have := above hn
  rwa [ite_eq_right h3,Nat.div_eq_of_lt (show N-1 < 6*(p*s) by omega),one_mul] at h

def big (x : Quad) := (x.1.2,x.2.2)

theorem big_root (hx : x ∈ actual N) : x ∈ roots N (big x).1 (big x).2 := by
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := four hx
  have h : N - left x = x.2.1*x.2.2 := by unfold left; omega
  exact mem_filter.mpr ⟨hx,dvd_mul_left _ _,h.symm ▸ dvd_mul_left _ _⟩

private theorem big_le (hn : threshold ≤ N) (hx : x ∈ actual N) (hy : y ∈ actual N)
    (he : big x = big y) : left y ≤ left x := by
  by_contra! h
  have hx' := big_root hx
  have hy' := big_root hy
  rw [← he] at hy'
  have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (separation hn hx' hy')
  obtain ⟨hb,hq⟩ := Prod.mk.inj he
  obtain ⟨_,_,_,pq,_,hrq,_,hN,_⟩ := four hx
  obtain ⟨_,pb,_,_,hab,_,_,_,_⟩ := four hy
  change x.1.2 * x.2.2 ≤ left y - left x at hgap
  rcases le_total x.1.2 x.2.2 with h₁|h₁
  · have hu : left y < x.1.2 * x.2.2 := by
      rw [hb,mul_comm y.1.2]
      exact Nat.mul_lt_mul_of_pos_right (hab.trans_le (hb ▸ h₁)) pb.pos
    omega
  have hu : x.2.1 * x.2.2 < x.1.2 * x.2.2 :=
    Nat.mul_lt_mul_of_pos_right (hrq.trans_le h₁) pq.pos
  have hv := bound hy
  change left x + x.2.1*x.2.2 = N at hN
  omega

theorem big_injective (hn : threshold ≤ N) : Set.InjOn big (actual N : Set Quad) := by
  intro x hx y hy he
  apply B95N17.unique N (mem_filter.mp hx).1 (mem_filter.mp hy).1
  exact le_antisymm (big_le hn hy hx he.symm) (big_le hn hx hy he)

theorem big_count (hn : threshold ≤ N) : ((actual N).image big).card = (actual N).card :=
  card_image_of_injOn (big_injective hn)

#print axioms six_cap
#print axioms single
#print axioms big_count


/-- Four ordered choices of a prime divisor from each summand. -/
def crosses (x : Quad) : Finset (ℕ × ℕ) :=
  ({x.1.1,x.1.2} : Finset ℕ) ×ˢ ({x.2.1,x.2.2} : Finset ℕ)
def support (N : ℕ) := (actual N).biUnion crosses

theorem cross_card (hx : x ∈ actual N) : (crosses x).card = 4 := by
  obtain ⟨_,_,_,_,hab,hrq,_⟩ := four hx
  simp [crosses,hab.ne,hrq.ne]

theorem cross_prime {z : ℕ × ℕ} (hz : z ∈ support N) :
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≠ z.2 := by
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hz
  obtain ⟨pa,pb,pr,pq,_,_,hd,_⟩ := four hx
  simp only [crosses,mem_product,mem_insert,mem_singleton] at h
  simp at hd
  rcases h with ⟨h|h,k|k⟩ <;> rw [h,k] <;> exact ⟨by assumption,by assumption,by tauto⟩

theorem cross_iff {z : ℕ × ℕ} (hx : x ∈ actual N) (hz : z ∈ support N) :
    z ∈ crosses x ↔ z.1 ∣ left x ∧ z.2 ∣ N-left x := by
  obtain ⟨pa,pb,pr,pq,_,_,_,he,_⟩ := four hx
  obtain ⟨hp,ht,_⟩ := cross_prime hz
  have e : N-left x = x.2.1*x.2.2 := by unfold left; omega
  rw [e,left,hp.dvd_mul,ht.dvd_mul]
  simp only [crosses,mem_product,mem_insert,mem_singleton,
    Nat.prime_dvd_prime_iff_eq hp pa,Nat.prime_dvd_prime_iff_eq hp pb,
    Nat.prime_dvd_prime_iff_eq ht pr,Nat.prime_dvd_prime_iff_eq ht pq]

theorem four_roots (N : ℕ) :
    4 * (actual N).card = ∑ z ∈ support N, (roots N z.1 z.2).card := by
  have hc (x : Quad) (hx : x ∈ actual N) :
      (∑ z ∈ support N, if z ∈ crosses x then 1 else 0 : ℕ) = 4 := by
    have hs : crosses x ⊆ support N := fun z h ↦ mem_biUnion.mpr ⟨x,hx,h⟩
    have he : (support N).filter (· ∈ crosses x) = crosses x := by
      ext z
      exact mem_filter.trans ⟨And.right,fun h ↦ ⟨hs h,h⟩⟩
    rw [sum_boole,he,cross_card hx,Nat.cast_id]
  calc
    _ = ∑ x ∈ actual N, ∑ z ∈ support N, if z ∈ crosses x then (1:ℕ) else 0 := by
      rw [sum_congr rfl hc,sum_const,smul_eq_mul,mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun z hz ↦ ?_
      unfold roots
      rw [sum_boole,Nat.cast_id]
      exact congrArg Finset.card (filter_congr fun x hx ↦ cross_iff hx hz)

theorem four_cap (hn : threshold ≤ N) (hd : 0 < d) (hs : smooth N d) :
    4 * (actual N).card ≤ (wheel N d).card *
      ∑ z ∈ support N, ((N-1)/(d*(z.1*z.2))+1) := by
  rw [four_roots,mul_sum]
  exact sum_le_sum fun _ hz ↦ root_cap hn (cross_prime hz).1 (cross_prime hz).2.1 hd hs

theorem four_six (hn : threshold ≤ N) :
    4 * (actual N).card ≤ (if 3 ∣ N then 2 else 1) *
      ∑ z ∈ support N, ((N-1)/(6*(z.1*z.2))+1) := by
  rw [four_roots,mul_sum]
  exact sum_le_sum fun _ hz ↦ six_cap hn (cross_prime hz).1 (cross_prime hz).2.1

#print axioms four_roots
#print axioms four_cap
#print axioms four_six


/-- Linear interpolation keeps the same unpaid composites on both sides. -/
theorem interpolate (hn : threshold ≤ N) (he : Even N)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ((actual N).card:ℝ) - u * retained N + u * offset N +
      (1-u) * (((unused N).card:ℝ) + Ceiling94.refund N) <
      (10.02208089270747445248 - u * 3.075303779914832382477860795) * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (account hn)
  rw [Nat.cast_add] at h
  have hh : ((actual N).card:ℝ) + ((unused N).card + Ceiling94.refund N) <
      10.02208089270747445248 * H N := by linarith only [h,Ceiling94.upper hn he]
  rcases hu.eq_or_lt with hz|hp
  · rw [← hz]
    linarith only [hh]
  linarith only [mul_lt_mul_of_pos_left (actual_net hn) hp,
    mul_le_mul_of_nonneg_left hh.le (sub_nonneg.mpr hu')]

theorem light_cap (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - retained N / 139 < 9.999956405082187888577281578 * H N := by
  linarith only [interpolate (u:=1/139) hn he (by norm_num) (by norm_num),
    offset_nn hn he,Nat.cast_nonneg (α:=ℝ) (unused N).card,Ceiling94.refund_nn hn,
    P13.hpos (above hn)]

/-- A sufficient criterion for the original count. -/
theorem point (hn : threshold ≤ N) (he : Even N)
    (ht : 6.074965560014955346572258606 * H N ≤ offset N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [margin hn he,ht]

#print axioms interpolate
#print axioms light_cap
#print axioms point

/-- In the central range at least two different cross pairs have no
other root, provided that 3 does not divide the even target. -/
def center (N : ℕ) := (actual N).filter fun x ↦ N*N ≤ 36 * left x * (N - left x)
def isolated (N : ℕ) := (support N).filter fun z ↦ N ≤ 6*(z.1*z.2)

theorem two_large (hx : x ∈ center N) :
    2 ≤ ((crosses x).filter fun z ↦ N ≤ 6*(z.1*z.2)).card := by
  obtain ⟨ha,h⟩ := mem_filter.mp hx
  obtain ⟨_,_,_,_,hab,hrq,_,he,_⟩ := four ha
  have hr : N - left x = x.2.1 * x.2.2 := by unfold left; omega
  rw [hr,left] at h
  have hor : N ≤ 6 * (x.1.1 * x.2.2) ∨ N ≤ 6 * (x.1.2 * x.2.1) := by
    by_contra! hh
    have hu := Nat.mul_lt_mul'' hh.1 hh.2
    exact (not_lt_of_ge h) (by convert hu using 1; ring)
  let t := (crosses x).filter fun z ↦ N ≤ 6*(z.1*z.2)
  have hi : (x.1.2,x.2.2) ∈ t := by
    refine mem_filter.mpr ⟨by simp [crosses],?_⟩
    rcases hor with h₁|h₁
    · exact h₁.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hab.le))
    exact h₁.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrq.le))
  rcases hor with h₁|h₁
  · have hu : (x.1.1,x.2.2) ∈ t := mem_filter.mpr ⟨by simp [crosses],h₁⟩
    have hs : {(x.1.1,x.2.2),(x.1.2,x.2.2)} ⊆ t := insert_subset hu (singleton_subset_iff.mpr hi)
    simpa [hab.ne] using card_le_card hs
  have hu : (x.1.2,x.2.1) ∈ t := mem_filter.mpr ⟨by simp [crosses],h₁⟩
  have hs : {(x.1.2,x.2.1),(x.1.2,x.2.2)} ⊆ t := insert_subset hu (singleton_subset_iff.mpr hi)
  simpa [hrq.ne] using card_le_card hs

theorem center_cap (hn : threshold ≤ N) (h3 : ¬3 ∣ N) :
    2 * (center N).card ≤ (isolated N).card := by
  have hl (x : Quad) (hx : x ∈ center N) :
      2 ≤ ∑ z ∈ isolated N, if z ∈ crosses x then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    refine (two_large hx).trans (card_le_card ?_)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨x,(mem_filter.mp hx).1,hz⟩,he⟩,hz⟩
  have hu (z : ℕ × ℕ) (hz : z ∈ isolated N) :
      (∑ x ∈ center N, if z ∈ crosses x then (1:ℕ) else 0) ≤ 1 := by
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hp,ht,_⟩ := cross_prime hz
    rw [sum_boole,Nat.cast_id]
    refine le_trans (card_le_card ?_) (single hn hp ht h3 he)
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    have ha := (mem_filter.mp hx).1
    exact mem_filter.mpr ⟨ha,(cross_iff ha hz).mp h⟩
  have h := sum_le_sum hl
  rw [sum_comm] at h
  have hh := h.trans (sum_le_sum hu)
  simpa [mul_comm] using hh

#print axioms two_large
#print axioms center_cap


/-- Failing the unadjusted ten-H bound simultaneously forces a large
retained term and almost no room for other screened composites. -/
theorem raw_obstruction (hn : threshold ≤ N) (he : Even N)
    (h : 10 * H N ≤ ((actual N).card:ℝ)) :
    3.053222887207357929997860795 * H N + offset N < retained N ∧
    ((unused N).card:ℝ) + Ceiling94.refund N < 0.02208089270747445248 * H N := by
  have ha := congrArg (Nat.cast (R:=ℝ)) (account hn)
  rw [Nat.cast_add] at ha
  exact ⟨by linarith only [actual_net hn,h],by linarith only [ha,h,Ceiling94.upper hn he]⟩

/-- A separate small-prime modulus can be used at every cross pair. -/
def capacity (N : ℕ) (D₀ : ℕ × ℕ → ℕ) :=
  ∑ z ∈ support N, (wheel N (D₀ z)).card * ((N-1)/(D₀ z * (z.1*z.2))+1)

theorem adaptive (hn : threshold ≤ N) {D₀ : ℕ × ℕ → ℕ}
    (hd : ∀ z ∈ support N, 0 < D₀ z ∧ smooth N (D₀ z)) :
    4 * (actual N).card ≤ capacity N D₀ := by
  rw [four_roots]
  exact sum_le_sum fun z hz ↦ root_cap hn (cross_prime hz).1 (cross_prime hz).2.1
    (hd z hz).1 (hd z hz).2

theorem pair_margin (hn : threshold ≤ N) (he : Even N) {D₀ : ℕ × ℕ → ℕ}
    (hd : ∀ z ∈ support N, 0 < D₀ z ∧ smooth N (D₀ z)) :
    (3439258:ℝ)/10^12 * H N + (Pair95.quadLimit N - (capacity N D₀:ℝ)/4) <
      (D b170 N:ℝ) := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (adaptive hn hd)
  push_cast at hh
  linarith only [hh,Pair95.quadMargin hn he]

/-- Necessary simultaneous conditions at any failure of the target. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hf : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    offset N < 6.074965560014955346572258606 * H N ∧
    4 * Pair95.quadLimit N < (∑ z ∈ support N, (roots N z.1 z.2).card : ℕ) ∧
    ∀ D₀ : ℕ × ℕ → ℕ, (∀ z ∈ support N, 0 < D₀ z ∧ smooth N (D₀ z)) →
      4 * Pair95.quadLimit N < (capacity N D₀:ℝ) := by
  refine ⟨by linarith only [margin hn he,hf],?_,?_⟩
  · rw [← four_roots,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [Pair95.quadMargin hn he,hf]
  intro D₀ hd
  linarith only [pair_margin hn he hd,hf]

#print axioms raw_obstruction
#print axioms adaptive
#print axioms pair_margin
#print axioms obstruction

end Article169.A96N17
