import Pair77
import A77N01

/-! Joint progression estimates for the unlabelled triples and the
four-factor rows. A large mark admits the wider pool at the same
main-term price. The remaining two-side contributions use pair moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.A78N01
open Real Finset Filter Sift Base57 Charge55 BQ16 GoldbachBelowTwo.Sieve
open V04 (size band mem_band)
open B76N01 (ticket paid)
open A77N01 (lo roughPool)
open Pair77 (rows)
open private Article169.BG11.facts from Route57.G11
open private Article169.A77N01.e Article169.A77N01.radius Article169.A77N01.price
  Article169.A77N01.scalar Article169.A77N01.stop Article169.A77N01.split_sum
  Article169.A77N01.price_split Article169.A77N01.wholeLeft Article169.A77N01.wholeRight
  Article169.A77N01.paid_eq Article169.A77N01.covered from A77N01
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A76N18.pairCost Article169.A76N18.base_nn
  Article169.A76N18.diag_upper Article169.A76N18.cross_upper from A76N18
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {a b c k : ℝ}

def broad (N : ℕ) := (Sift.pool N).filter fun p =>
  ∀ q ∈ (N-p).primeFactors, 0.105 ≤ size N q

def start (N p : ℕ) : ℝ := if p ∈ roughPool N then lo else 0.185
def mark (N p : ℕ) := paid N p (start N p) 0.459

private theorem pool (hp : p ∈ broad N) : p ∈ Sift.pool N := (mem_filter.mp hp).1

theorem included (hn : threshold ≤ N) : rows N ⊆ broad N := by
  intro p hp
  have hs := (mem_inter.mp (Support77.clean hn (mem_filter.mp hp).1)).1
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1,(Pair77.geometry hn hp).2.2.2.2.1⟩

theorem mark_nn (N p : ℕ) : 0 ≤ mark N p := by
  unfold mark paid
  refine sum_nonneg fun q _ => ?_
  split
  · exact le_max_left _ _
  · exact le_rfl

private def hits (N q : ℕ) := ∑ p ∈ broad N,
  if start N p ≤ size N q ∧ q ∣ N-p then (1:ℝ) else 0

private theorem count_mark (hc : c ≤ 0.1165) (hcut : c ≤ 0.105 ∨ size N q < 0.185) :
    hits N q ≤ V04.restricted N c (fun _ => 1) q := by
  rw [← V04.sift_mark,expand _ _ _ (is_prime _ _)]
  have hs : broad N ⊆ Sift.pool N := fun _ hp => pool hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine sum_le_sum fun p hp => ?_
    split
    · rename_i h
      have h0 : ∀ r ∈ small N c, ¬ r ∣ N-p := by
        intro r hr hd
        have hm := (mem_filter.mp (pool hp)).2.1
        have hq := Nat.mem_primeFactors.mpr ⟨is_prime _ _ _ hr,hd,(zero_lt_one.trans hm).ne'⟩
        have hl : c ≤ size N r := by
          rcases hcut with h1|h1
          · exact h1.trans ((mem_filter.mp hp).2 r hq)
          have ht : p ∈ roughPool N := by
            by_contra hh
            have hu := h.1
            rw [start,ite_eq_right hh] at hu
            exact h1.not_ge hu
          exact hc.trans ((mem_filter.mp ht).2 r hq).le
        exact hl.not_gt (mem_filter.mp hr).2.1
      rw [indicator,ite_eq_left h0,one_mul]
      simp [V04.mark,h.2]
    · unfold indicator V04.mark
      split_ifs <;> norm_num
  · intro p _ _
    unfold indicator V04.mark
    split_ifs <;> norm_num

-- Variable-radius sieve and transposition adapted from A77N01.panel and projection.
private def charge (N : ℕ) (k a b : ℝ) :=
  ∑ q ∈ band N a b, ticket k (size N q) * hits N q
private theorem charge_split (N : ℕ) (k : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    charge N k a c = charge N k a b + charge N k b c := Article169.A77N01.split_sum N _ hab hbc
private theorem panel (hn : threshold ≤ N) (he : Even N)
    {M E : ℝ} (hc : 0.01 ≤ c) (hca : c ≤ 0.1165) (hle : c ≤ a) (hcut : c ≤ 0.105 ∨ b ≤ 0.185)
    (hl : c ≤ Article169.A77N01.e-b) (hu : Article169.A77N01.e-a ≤ 3*c)
    (hm : 0 ≤ M) (hw : ∀ x : ℝ, a ≤ x → x < b → ticket k x ≤ M)
    (he0 : 0 ≤ E) (he1 : 3 ≤ E ∨ (ordinary ≤ c ∧ 0.000001 ≤ E)) :
    charge N k a b ≤ 4.000506 * H N * Article169.A77N01.price N k a b + M * ((1+E)*totalErr N) := by
  have hc0 : 0 < c := by linarith only [hc]
  have err := A76N02.Triangle.shared_error_at hn hc0 he0 (band N a b) (Article169.A77N01.radius N)
    (fun q _ => by
      rcases he1 with h|⟨hh,h⟩
      · exact (Ux06.beta_abs hn hc0 true _).trans (by linarith only [h])
      · refine (BL04.beta_small hn he hh _).trans ?_
        have hpow : (10:ℝ)^7 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
        exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans
          (by linarith only [h]))
    (fun q hq => by
      obtain ⟨pr,cp,hq',_⟩ := Article169.BG11.facts hq
      exact ⟨pr.pos,cp,V04.coprime_small pr (hle.trans hq')⟩)
    (fun q hq => by
      obtain ⟨pr,_,_,hx⟩ := Article169.BG11.facts hq
      have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
      have h0 := zero_lt_one.trans hN
      have hd : (N:ℝ)^size N q = q := by
        rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
          exp_log (by exact_mod_cast pr.pos)]
      rw [Kernel53.level,Core53.z,Article169.A77N01.radius,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
        (show c ≤ Article169.A77N01.e-size N q by linarith only [hl,hx]))]
      calc
        _ = (N:ℝ)^size N q * (N:ℝ)^(Article169.A77N01.e-size N q) := by rw [hd]
        _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]; exact le_rfl)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left err hm))
  unfold Article169.A77N01.price charge
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,l,u⟩ := Article169.BG11.facts hq
  have h := (count_mark (N:=N) (q:=q) hca (hcut.imp_right (fun h => u.trans_le h))).trans ((Test53.tests hn he hc0 q (Article169.A77N01.radius N q)).2.trans
    (sub_le_iff_le_add'.mp (le_abs_self
      (Kernel53.test true N q c (Article169.A77N01.radius N q) (Kernel53.realAP N) -
        Ideal53.price true N q c (Article169.A77N01.radius N q) (T09.X N)))))
  have ht : 0 ≤ ticket k (size N q) := le_max_left _ _
  refine (mul_le_mul_of_nonneg_left h ht).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hw _ l u) (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left (Article169.A77N01.scalar hn he hc hca pr (by linarith only [hl,u])
    (by linarith only [hu,l])) ht).trans_eq ?_
  ring

private theorem projection (N : ℕ) (hk : 0 < k) :
    (∑ p ∈ broad N, paid N p (start N p) k) ≤ charge N k lo (Article169.A77N01.stop k) := by
  unfold charge hits
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  let T := (N-p).primeFactors.filter fun q => start N p ≤ size N q ∧ size N q < Article169.A77N01.stop k
  have sub : T ⊆ (band N lo (Article169.A77N01.stop k)).filter fun q => start N p ≤ size N q ∧ q ∣ N-p := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hv := pool hp
    have hm := mem_filter.mp hv
    have hpr := (mem_filter.mp hm.1).2
    have hlt := mem_range.mp (mem_filter.mp hm.1).1
    exact mem_filter.mpr ⟨mem_band.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt
        (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)),pr⟩,F11.not_dvd_of_hit hv pr hd,le_trans (by unfold start; split <;> norm_num [lo]) h1,h2⟩,h1,hd⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_left _ _)
  unfold T paid
  rw [sum_filter]
  refine sum_le_sum fun q _ => ?_
  by_cases ht : start N p ≤ size N q
  · rw [ite_eq_left ht]
    split
    · exact le_rfl
    · rename_i h
      have hl := (div_le_iff₀ hk).mp (show Article169.A77N01.stop k ≤ size N q from
        le_of_not_gt fun hh => h ⟨ht,hh⟩)
      exact max_le le_rfl (by linarith only [hl,le_max_left (0:ℝ) (y-size N q)])
  · simp [ht]

local notation "edge" => Article169.A77N01.e
local notation "last" => Article169.A77N01.stop
local notation "price" => Article169.A77N01.price

/-- Below 0.185 use the stricter pool. From there to 0.3948 the full
pool admits the same level with s at most three. -/
theorem sieve (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ broad N, mark N p) ≤ 0.8926876 * H N + 0.21957 * totalErr N := by
  have ha := panel (a:=lo) (b:=0.185) (k:=0.459) (c:=0.1165) (M:=0.017919) (E:=0.000001) hn he
    (by norm_num) (by norm_num) (by norm_num [lo]) (Or.inr le_rfl)
    (by norm_num [Article169.A77N01.e]) (by norm_num [lo,Article169.A77N01.e]) (by norm_num) (by
      intro x _ hx
      unfold ticket y
      exact max_le (by norm_num) (by linarith only [hx,le_max_right (0:ℝ) (0.2945-x)]))
    (by norm_num) (Or.inr ⟨by norm_num [ordinary],le_rfl⟩)
  have hb := panel (a:=0.185) (b:=0.3948) (k:=0.459) (c:=0.105) (M:=0.077158) (E:=0.000001) hn he
    (by norm_num) (by norm_num) (by norm_num) (Or.inl le_rfl)
    (by norm_num [Article169.A77N01.e]) (by norm_num [Article169.A77N01.e]) (by norm_num) (by
      intro x _ _
      unfold ticket y
      refine max_le (by norm_num) ?_
      linarith only [le_max_left (0:ℝ) (0.2945-x),le_max_right (0:ℝ) (0.2945-x)])
    (by norm_num) (Or.inr ⟨by norm_num [ordinary],le_rfl⟩)
  have hc := panel (a:=0.3948) (b:=last 0.459) (k:=0.459) (c:=0.036) (M:=0.031121) (E:=3) hn he
    (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num [Article169.A77N01.e,Article169.A77N01.stop]) (by norm_num [Article169.A77N01.e]) (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
    (by norm_num) (Or.inl le_rfl)
  have hi : price N 0.459 lo (last 0.459) ≤ 0.2231436699 := by
    rw [Article169.A77N01.price_split N _ (by norm_num [lo] : lo ≤ 0.2945) (by norm_num [Article169.A77N01.stop])]
    linarith only [Article169.A77N01.wholeLeft hn,Article169.A77N01.wholeRight hn]
  have l : lo ≤ 0.185 := by norm_num [lo]
  have r : 0.3948 ≤ last 0.459 := by norm_num [Article169.A77N01.stop]
  have m : (0.185:ℝ) ≤ 0.3948 := by norm_num
  rw [Article169.A77N01.price_split N _ (l.trans m) r,Article169.A77N01.price_split N _ l m] at hi
  refine (projection N (by norm_num : (0:ℝ) < 0.459)).trans ?_
  rw [charge_split N _ (l.trans m) r,charge_split N _ l m]
  have hp := (P13.hpos (above hn)).le
  linarith only [ha,hb,hc,hp,Band55.total_nonneg N,mul_le_mul_of_nonneg_left hi hp]

def sides (N p : ℕ) := countAt N p 1 + countAt N p 2
def plain (N : ℕ) := (rows N).filter fun p => sides N p = 0
def plainCharge (N : ℕ) := ∑ p ∈ plain N, Pair77.weight N p

theorem plain_structure (hn : threshold ≤ N) (hp : p ∈ plain N) :
    (N-p).primeFactorsList.length = 3 ∧ Pair77.weight N p = score N p ∧ p ∈ BG11.active N := by
  obtain ⟨hp,hz⟩ := mem_filter.mp hp
  have hv := (mem_filter.mp (mem_filter.mp hp).1).1
  have hs := (mem_inter.mp (Support77.clean hn (mem_filter.mp hp).1)).1
  obtain ⟨_,_,_,hk,_,_,hr,_⟩ := Pair77.geometry hn hp
  rw [Article169.BQ16.side_eq hs] at hr
  unfold sides at hz
  have heq : Pair77.weight N p = score N p := by
    simp [Pair77.weight,Unified77.side,Pair77.fee,Pair77.units,
      show countAt N p 1 = 0 by omega,show countAt N p 2 = 0 by omega]
  exact ⟨by omega,heq,mem_filter.mpr ⟨mem_filter.mpr ⟨hv,by omega⟩,
    (mem_filter.mp hp).2.trans_eq heq⟩⟩

theorem plain_paid (hn : threshold ≤ N) (hp : p ∈ plain N) :
    Pair77.weight N p ≤ mark N p := by
  obtain ⟨_,hw,ha⟩ := plain_structure hn hp
  have hr : p ∈ roughPool N := mem_filter.mpr ⟨pool (included hn (mem_filter.mp hp).1),
    fun _ hq => BG11.least ha hq⟩
  rw [hw,mark,start,ite_eq_left hr]
  exact Article169.A77N01.covered ha

theorem plain_bound (hn : threshold ≤ N) (he : Even N) :
    plainCharge N + ∑ p ∈ broad N \ plain N, mark N p ≤
      0.8926876 * H N + 0.21957 * totalErr N := by
  have h : plain N ⊆ broad N := (filter_subset _ _).trans (included hn)
  rw [add_comm, sum_sdiff_eq_sub h,plainCharge]
  linarith only [sieve hn he,sum_le_sum (s:=plain N) fun _ hp => plain_paid hn hp]

private def atLevel (N q i : ℕ) : ℝ := if Tables.level N q = i then 1 else 0
private theorem by_level (hn : threshold ≤ N) (hp : p ∈ rows N) {i : ℕ} (hi : i < 16) :
    (∑ q ∈ (N-p).primeFactors, atLevel N q i) = (countAt N p i:ℝ) := by
  have hv := (mem_inter.mp (Support77.clean hn (mem_filter.mp hp).1)).1
  obtain ⟨hpool,hr⟩ := mem_filter.mp hv
  unfold atLevel countAt
  rw [sum_boole]
  congr 2
  ext q
  rw [mem_filter,mem_filter]
  constructor
  · rintro ⟨hq,hl⟩
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(F09.level_iff_late hn hr hq).mp (hl.trans_lt hi),
      F11.not_dvd_of_hit hpool pr hd⟩,hl⟩,hd⟩
  · rintro ⟨hl,hd⟩
    have pr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hl).1).1).1
    exact ⟨Nat.mem_primeFactors.mpr ⟨pr,hd,(zero_lt_one.trans hr.1).ne'⟩,(mem_filter.mp hl).2⟩

private def middle (N p : ℕ) :=
  countAt N p 3 + countAt N p 4 + countAt N p 5 + countAt N p 6 + countAt N p 7

private theorem label_price (hn : threshold ≤ N) (hp : p ∈ rows N)
    (hq : q ∈ (N-p).primeFactors) :
    (0.178+0.459)/3 - 0.459*size N q - pay N q +
      0.01751 * atLevel N q 1 + 0.0094 * atLevel N q 2 ≤
    (if start N p ≤ size N q then ticket 0.459 (size N q) else 0) +
      0.017919 * (atLevel N q 3 + atLevel N q 4 + atLevel N q 5 +
        atLevel N q 6 + atLevel N q 7) := by
  have h1 : 1 ≤ Tables.level N q := by
    apply (V18.le_level_iff (by decide) (by decide)).mpr
    change (((21/200:ℚ):ℝ)) ≤ size N q
    norm_num
    linarith only [(Pair77.geometry hn hp).2.2.2.2.1 q hq]
  have ht : start N p ≤ 0.185 := by unfold start; split <;> norm_num [lo]
  have nn : 0 ≤ if start N p ≤ size N q then ticket 0.459 (size N q) else 0 := by
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hr : 0.2945-size N q ≤ pay N q := le_max_right _ _
  by_cases h8 : 8 ≤ Tables.level N q
  · have hx := (V18.le_level_iff (by decide : 1 ≤ 8) (by decide)).mp h8
    change (((25/128:ℚ):ℝ)) ≤ size N q at hx
    norm_num at hx
    have hle : start N p ≤ size N q := by linarith only [ht,hx]
    rw [ite_eq_left hle]
    simp only [atLevel,ite_eq_right (show Tables.level N q ≠ 1 by omega),
      ite_eq_right (show Tables.level N q ≠ 2 by omega),ite_eq_right (show Tables.level N q ≠ 3 by omega),
      ite_eq_right (show Tables.level N q ≠ 4 by omega),ite_eq_right (show Tables.level N q ≠ 5 by omega),
      ite_eq_right (show Tables.level N q ≠ 6 by omega),ite_eq_right (show Tables.level N q ≠ 7 by omega),
      add_zero,mul_zero]
    exact le_max_right _ _
  by_cases h3 : 3 ≤ Tables.level N q
  · have hv : atLevel N q 1 = 0 ∧ atLevel N q 2 = 0 ∧
        atLevel N q 3 + atLevel N q 4 + atLevel N q 5 + atLevel N q 6 + atLevel N q 7 = 1 := by
      have h7 : Tables.level N q ≤ 7 := by omega
      interval_cases hh : Tables.level N q <;> norm_num [atLevel,hh]
    rw [hv.1,hv.2.1,hv.2.2]
    split
    · have hh : (0.178+0.459)/3 - 0.459*size N q - pay N q ≤ ticket 0.459 (size N q) :=
        le_max_right _ _
      linarith only [hh]
    · rename_i h
      linarith only [hr,h,ht]
  have hu : size N q < 0.1345 := by
    have h := mt (V18.le_level_iff (N:=N) (q:=q) (by decide : 1 ≤ 3) (by decide)).mpr h3
    change ¬ (((269/2000:ℚ):ℝ)) ≤ size N q at h
    norm_num at h
    linarith only [h]
  rcases (show Tables.level N q = 1 ∨ Tables.level N q = 2 by omega) with h|h
  · have h2 := mt (V18.le_level_iff (N:=N) (q:=q) (by decide : 1 ≤ 2) (by decide)).mpr
      (show ¬ 2 ≤ Tables.level N q by omega)
    change ¬ (((239/2000:ℚ):ℝ)) ≤ size N q at h2
    norm_num at h2
    norm_num [atLevel,h]
    linarith only [nn,hr,h2]
  · norm_num [atLevel,h]
    linarith only [nn,hr,hu]

private theorem rank_credit (hn : threshold ≤ N) (hp : p ∈ rows N) :
    Pair77.weight N p + Pair77.fee N p +
        (((N-p).primeFactorsList.length:ℝ)-3) * (0.637/3) ≤
      mark N p + 0.15749 * countAt N p 1 + 0.1506 * countAt N p 2 +
        0.017919 * middle N p := by
  have h := sum_le_sum (s:=(N-p).primeFactors) fun _ hq => label_price hn hp hq
  obtain ⟨hc,hs⟩ := BG19.clean_sizes (Support77.clean hn (mem_filter.mp hp).1)
  have hm := mem_filter.mp (pool (included hn hp))
  have pr := (mem_filter.mp hm.1).2
  have hlt := mem_range.mp (mem_filter.mp hm.1).1
  have hN := (Nat.sub_lt (pr.pos.trans hlt) pr.pos)
  have hu : size N (N-p) < 1 := by
    rw [size,div_lt_one (log_pos (by exact_mod_cast hm.2.1.trans hN))]
    exact log_lt_log (by exact_mod_cast zero_lt_one.trans hm.2.1) (by exact_mod_cast hN)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,hc,hs,
    by_level hn hp (by decide : 1 < 16),by_level hn hp (by decide : 2 < 16),
    by_level hn hp (by decide : 3 < 16),by_level hn hp (by decide : 4 < 16),
    by_level hn hp (by decide : 5 < 16),by_level hn hp (by decide : 6 < 16),
    by_level hn hp (by decide : 7 < 16)] at h
  unfold Pair77.weight score Base57.cost Unified77.side middle mark paid
  push_cast
  linarith only [h,hu]

private theorem mid_cap (hn : threshold ≤ N) (hp : p ∈ rows N) (hm : middle N p ≠ 0) :
    Pair77.weight N p + Pair77.fee N p ≤ 0.0788125 := by
  have h : (1:ℝ) ≤ (middle N p:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  unfold middle at h
  push_cast at h
  have ht := Pair77.weight_cap hn hp
  unfold Clip76.tail at ht
  linarith only [h,ht,Nat.cast_nonneg (α:=ℝ) (countAt N p 3),
    Nat.cast_nonneg (α:=ℝ) (countAt N p 4),Nat.cast_nonneg (α:=ℝ) (countAt N p 5),
    Nat.cast_nonneg (α:=ℝ) (countAt N p 6)]

/-- A second pair moment pays the rank-four remainder exactly to rounding.
On a three-factor double-side row it is also deducted once. -/
def supplement (N p : ℕ) : ℝ :=
  0.047147 * ((countAt N p 1).choose 2:ℝ) +
  0.055257 * ((countAt N p 1:ℝ) * countAt N p 2) +
  0.063367 * ((countAt N p 2).choose 2:ℝ)

theorem supplement_nonneg (N p : ℕ) : 0 ≤ supplement N p := by
  unfold supplement
  positivity

private theorem pair_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, supplement N p) ≤ 0.027474702 * H N + 0.497313 * totalErr N := by
  have n : 12.902353 * (0.047147*Article169.A76N18.pairCost 1 1 / 2 +
      0.055257*Article169.A76N18.pairCost 1 2 +
      0.063367*Article169.A76N18.pairCost 2 2 / 2) ≤ (0.027474702:ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr n
  push_cast at hc
  have eq : (∑ p ∈ V20.survivors N, supplement N p) =
      0.047147 * BQ16.diag N 1 + 0.055257 * BQ16.cross N 1 2 + 0.063367 * BQ16.diag N 2 := by
    simp only [supplement,BQ16.diag,BQ16.cross,sum_add_distrib,← mul_sum]
  rw [eq]
  linarith only [Article169.A76N18.diag_upper hn he (by decide : 1 < 3),
    Article169.A76N18.cross_upper hn he (by decide : 1 < 3) (by decide : 2 < 3) (by decide),
    Article169.A76N18.diag_upper hn he (by decide : 2 < 3),
    mul_le_mul_of_nonneg_right hc (Article169.A76N18.base_nn N he),
    (show BE11.base N ≤ 12.902353 * H N from Integrated56.product hn he)]

theorem sides_le (hn : threshold ≤ N) (hp : p ∈ rows N) : sides N p ≤ 2 := by
  have h := (Pair77.labels hn hp).1
  rw [Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn (mem_filter.mp hp).1)).1] at h
  exact h

private theorem side_cases (hn : threshold ≤ N) (hp : p ∈ rows N) :
    (countAt N p 1 = 0 ∧ countAt N p 2 = 0) ∨
    (countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
    (countAt N p 1 = 0 ∧ countAt N p 2 = 1) ∨
    (countAt N p 1 = 2 ∧ countAt N p 2 = 0) ∨
    (countAt N p 1 = 1 ∧ countAt N p 2 = 1) ∨
    (countAt N p 1 = 0 ∧ countAt N p 2 = 2) := by
  have h := sides_le hn hp
  unfold sides at h
  omega

theorem four_paid (hn : threshold ≤ N) (hp : p ∈ rows N)
    (h4 : (N-p).primeFactorsList.length = 4) :
    Pair77.weight N p ≤ mark N p + supplement N p := by
  have h := rank_credit hn hp
  have hm : middle N p ≤ 1 := (Pair77.geometry hn hp).2.2.2.2.2.2.2.2
  have hm' : (middle N p:ℝ) ≤ 1 := by exact_mod_cast hm
  have hh : Pair77.weight N p + Pair77.fee N p ≤ mark N p +
      max (0.15749 * (countAt N p 1:ℝ) + 0.1506 * (countAt N p 2:ℝ) - 0.637/3) 0.0788125 := by
    by_cases ht : middle N p = 0
    · rw [ht,h4] at h
      push_cast at h
      exact le_trans (by linarith only [h] :
        Pair77.weight N p + Pair77.fee N p ≤ mark N p +
          (0.15749 * countAt N p 1 + 0.1506 * countAt N p 2 - 0.637/3))
        (add_le_add le_rfl (le_max_left _ _))
    exact (mid_cap hn hp ht).trans (le_add_of_nonneg_of_le (mark_nn N p) (le_max_right _ _))
  rw [h4] at h
  push_cast at h
  unfold Pair77.fee Pair77.units at h hh
  unfold supplement
  rcases side_cases hn hp with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
    norm_num [ha,hb,Nat.choose,max_def] at h hh ⊢ <;> linarith only [h,hm',hh]

def residual (N p : ℕ) := Pair77.weight N p - mark N p - supplement N p
def pending (N : ℕ) := (rows N).filter fun p => 0 < residual N p
def bill (N : ℕ) := ∑ p ∈ pending N, residual N p

theorem support (hn : threshold ≤ N) (hp : p ∈ pending N) :
    (N-p).primeFactorsList.length = 3 ∧ (sides N p = 1 ∨ sides N p = 2) := by
  obtain ⟨hp,hr⟩ := mem_filter.mp hp
  unfold residual at hr
  constructor
  · rcases (Pair77.geometry hn hp).2.2.2.1 with h|h
    · exact h
    · linarith only [hr,four_paid hn hp h]
  have hs := sides_le hn hp
  have hz : sides N p ≠ 0 := by
    intro h
    linarith only [hr,supplement_nonneg N p,plain_paid hn (mem_filter.mpr ⟨hp,h⟩)]
  omega

/-- A labelled triple is charged only the part missed by both payments. -/
theorem cap (hn : threshold ≤ N) (hp : p ∈ pending N) :
    residual N p ≤ (if sides N p = 2 then 0.089133 else
      if countAt N p 1 = 1 then 0.15749 else 0.1506) := by
  obtain ⟨h3,hs⟩ := support hn hp
  have hr := (mem_filter.mp hp).1
  have hcap := Pair77.weight_cap hn hr
  have ht : 0 ≤ Clip76.tail N p := by unfold Clip76.tail; positivity
  have hm := mark_nn N p
  have hu : Pair77.weight N p - mark N p + Pair77.fee N p ≤
      max (0.15749 * (countAt N p 1:ℝ) + 0.1506 * (countAt N p 2:ℝ)) 0.0788125 := by
    by_cases h : middle N p = 0
    · have h' := rank_credit hn hr
      rw [h,h3] at h'
      push_cast at h'
      exact le_trans (by linarith only [h'] :
        Pair77.weight N p - mark N p + Pair77.fee N p ≤
          0.15749 * (countAt N p 1:ℝ) + 0.1506 * (countAt N p 2:ℝ)) (le_max_left _ _)
    exact le_trans (by linarith only [mid_cap hn hr h,hm] :
      Pair77.weight N p - mark N p + Pair77.fee N p ≤ 0.0788125) (le_max_right _ _)
  unfold sides at hs
  unfold Pair77.fee Pair77.units at hu hcap
  unfold residual supplement sides
  rcases side_cases hn hr with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · omega
  all_goals
    norm_num [ha,hb,Nat.choose,max_def] at hu hcap ⊢
    linarith only [hu,hcap,hm,ht]

def rebate (N : ℕ) :=
  (∑ p ∈ broad N \ rows N, mark N p) +
  (∑ p ∈ V20.survivors N \ rows N, supplement N p) +
  ∑ p ∈ rows N, max 0 (-residual N p)

theorem rebate_nonneg (N : ℕ) : 0 ≤ rebate N :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => mark_nn _ _)
    (sum_nonneg fun _ _ => supplement_nonneg _ _)) (sum_nonneg fun _ _ => le_max_left _ _)

theorem account (hn : threshold ≤ N) :
    Pair77.charge N + rebate N = bill N + (∑ p ∈ broad N, mark N p) +
      (∑ p ∈ V20.survivors N, supplement N p) := by
  have hs : rows N ⊆ V20.survivors N :=
    fun _ hp => (mem_inter.mp (Support77.clean hn (mem_filter.mp hp).1)).1
  have h : Pair77.charge N + (∑ p ∈ rows N, max 0 (-residual N p)) =
      bill N + (∑ p ∈ rows N, mark N p) + ∑ p ∈ rows N, supplement N p := by
    rw [Pair77.charge,bill,pending,sum_filter,← sum_add_distrib,← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold residual
    split
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      ring
  rw [rebate,sum_sdiff_eq_sub (included hn),sum_sdiff_eq_sub hs]
  linarith only [h]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Pair77.charge N + rebate N ≤ bill N + 0.920162302 * H N + 0.716883 * totalErr N := by
  rw [account hn]
  linarith only [sieve hn he,pair_sum hn he]

def remaining (N : ℕ) : ℝ := Pair77.rest N + (500/89) * (bill N - Pair77.rebate N - rebate N)

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.10609689 * H N + 5.963748024437799 * (H N / log N) -
      52.212433 * totalErr N - remaining N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Pair77.count hn he
  unfold Pair77.cost at h
  unfold remaining
  linarith only [h,joint hn he,Band55.total_nonneg N,P13.hpos (above hn)]

/- An independent option with a smaller numerical debit. For x,z < b,
the score of a triple is at most (x-0.2055) + (z-0.2055). We retain
the positive parts on the entire interval [0.2055,b). -/
open private Article169.A77N01.f Article169.A77N01.price_line
  Article169.A77N01.log_up Article169.A77N01.log_down from A77N01

def twin (N : ℕ) (b : ℝ) := (plain N).filter fun p =>
  ∃ r ∈ (N-p).primeFactors, ∃ s ∈ (N-p).primeFactors,
    r ≠ s ∧ size N r < b ∧ size N s < b

private def part (N p : ℕ) (b : ℝ) (q : ℕ) :=
  if q ∈ band N 0.2055 b ∧ q ∣ N-p then size N q - 0.2055 else 0
def ramp (N p : ℕ) (b : ℝ) := ∑ q ∈ band N 0.2055 b, part N p b q

private theorem part_nn (N p : ℕ) (b : ℝ) (q : ℕ) : 0 ≤ part N p b q := by
  unfold part
  split
  · rename_i h
    exact sub_nonneg.mpr (mem_band.mp h.1).2.2.1
  · exact le_rfl

private theorem part_le (hp : p ∈ broad N) (hq : q ∈ (N-p).primeFactors)
    (hb : size N q < b) : size N q - 0.2055 ≤ part N p b q := by
  rcases le_total 0.2055 (size N q) with hl|hl
  · obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hv := pool hp
    have hm := mem_filter.mp hv
    have hpr := (mem_filter.mp hm.1).2
    have hlt := mem_range.mp (mem_filter.mp hm.1).1
    have h : q ∈ band N 0.2055 b := mem_band.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt
        (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)),pr⟩,F11.not_dvd_of_hit hv pr hd,hl,hb⟩
    exact le_of_eq (ite_eq_left (show q ∈ band N 0.2055 b ∧ q ∣ N-p from ⟨h,hd⟩)).symm
  exact (sub_nonpos.mpr hl).trans (part_nn _ _ _ _)

theorem twin_paid (hn : threshold ≤ N) (hp : p ∈ twin N b) :
    Pair77.weight N p ≤ ramp N p b := by
  obtain ⟨ht,r,hr,s,hs,hne,h1,h2⟩ := mem_filter.mp hp
  have hu := included hn (mem_filter.mp ht).1
  have hsub : ({r,s} : Finset ℕ) ⊆ (N-p).primeFactors :=
    insert_subset hr (singleton_subset_iff.mpr hs)
  have hc : pay N r + pay N s ≤ Base57.cost N p := by
    rw [← sum_pair hne]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_left _ _
  have hm : part N p b r + part N p b s ≤ ramp N p b := by
    have eq : (∑ q ∈ ({r,s} : Finset ℕ) ∩ band N 0.2055 b, part N p b q) =
        ∑ q ∈ ({r,s} : Finset ℕ), part N p b q := by
      refine sum_subset inter_subset_left fun q hq h => ?_
      exact ite_eq_right (fun he => h (mem_inter.mpr ⟨hq,he.1⟩))
    rw [← sum_pair hne,← eq]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => part_nn _ _ _ _
  rw [(plain_structure hn ht).2.1,score]
  have hr' : 0.2945 - size N r ≤ pay N r := le_max_right _ _
  have hs' : 0.2945 - size N s ≤ pay N s := le_max_right _ _
  linarith only [hc,hr',hs',hm,part_le hu hr h1,part_le hu hs h2]

private theorem line (ha : 0.2055 ≤ a) (hb : a ≤ 0.2945) :
    ticket (178/767) a = (589/767)*(a - 0.2055) := by
  rw [ticket,y,max_eq_right (sub_nonneg.mpr hb),max_eq_right (by linarith only [ha])]
  ring

private theorem transpose (N : ℕ) (hb : b ≤ 0.2945) :
    (589/767) * (∑ p ∈ broad N, ramp N p b) = charge N (178/767) 0.2055 b := by
  unfold ramp charge hits
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨_,_,hl,hu⟩ := mem_band.mp hq
  rw [line hl (hu.le.trans hb)]
  refine sum_congr rfl fun p _ => ?_
  have hx : start N p ≤ size N q := by
    refine le_trans ?_ hl
    unfold start; split <;> norm_num [lo]
  by_cases hd : q ∣ N-p <;> simp [part,hx,hd,hq]

private theorem ramp_bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.2055 ≤ b) (hb : b ≤ 0.2945) :
    (∑ p ∈ broad N, ramp N p b) ≤
      (4.000506 * H N) * ((-0.2055/edge) * log (b/0.2055) +
        (1-0.2055/edge) * log ((edge-0.2055)/(edge-b)) + 3/10^12) +
      (b-0.2055) * (1.000001*totalErr N) := by
  have h := panel (a:=0.2055) (b:=b) (k:=178/767) (c:=0.105)
    (M:=(589/767)*(b-0.2055)) (E:=0.000001) hn he (by norm_num) (by norm_num)
    (by norm_num) (Or.inl le_rfl) (by unfold Article169.A77N01.e; linarith only [hb])
    (by norm_num [Article169.A77N01.e]) (by linarith only [ha]) (by
      intro x hx hx'
      rw [line hx (hx'.le.trans hb)]
      linarith only [hx']) (by norm_num) (Or.inr ⟨by norm_num [ordinary],le_rfl⟩)
  have he' : b < edge := by unfold Article169.A77N01.e; linarith only [hb]
  have hh := Article169.A77N01.price_line (a:=0.2055) (b:=b) (k:=178/767)
    (A:=-(589/767)*0.2055) (B:=589/767) hn (by norm_num) ha he' (by
      intro x hx hx'
      rw [line hx (hx'.le.trans hb)]; ring)
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (div_nonneg (by linarith only [ha]) (sub_nonneg.mpr he'.le))
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    ((div_le_iff₀ (sub_pos.mpr he')).mpr (by unfold Article169.A77N01.e; linarith only [hb]))
  rw [← transpose N hb] at h
  have hm := mul_le_mul_of_nonneg_left hh (P13.hpos (above hn)).le
  unfold Article169.A77N01.e at hm ⊢
  linarith only [hm,h,P13.hpos (above hn)]

theorem narrow (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ broad N, ramp N p 0.2164) ≤ 0.003890485 * H N + 0.010900011 * totalErr N := by
  have h := ramp_bound hn he (by norm_num : (0.2055:ℝ) ≤ 0.2164) (by norm_num)
  have h1 : 0.0516825130 ≤ log (0.2164/0.2055) := by
    apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
  have h2 : log ((edge-0.2055)/(edge-0.2164)) ≤ 0.0377273944 := by
    apply Article169.A77N01.log_up <;> norm_num [Article169.A77N01.e,sum_range_succ,Nat.factorial]
  have hp := (P13.hpos (above hn)).le
  unfold Article169.A77N01.e at h h2
  linarith only [h,hp,Band55.total_nonneg N,mul_le_mul_of_nonneg_left h1 hp,
    mul_le_mul_of_nonneg_left h2 hp]

theorem outer (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ broad N, ramp N p 0.2945) ≤ 0.256344492 * H N + 0.089000089 * totalErr N := by
  have h := ramp_bound hn he (by norm_num : (0.2055:ℝ) ≤ 0.2945) (by norm_num)
  have h1 : 0.3598329691 ≤ log (0.2945/0.2055) := by
    apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
  have h2 : log ((edge-0.2055)/(edge-0.2945)) ≤ 0.3599815613 := by
    apply Article169.A77N01.log_up <;> norm_num [Article169.A77N01.e,sum_range_succ,Nat.factorial]
  have hp := (P13.hpos (above hn)).le
  unfold Article169.A77N01.e at h h2
  linarith only [h,hp,Band55.total_nonneg N,mul_le_mul_of_nonneg_left h1 hp,
    mul_le_mul_of_nonneg_left h2 hp]

theorem twin_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ twin N 0.2164, Pair77.weight N p) ≤
      0.003890485 * H N + 0.010900011 * totalErr N ∧
    (∑ p ∈ twin N 0.2945, Pair77.weight N p) ≤
      0.256344492 * H N + 0.089000089 * totalErr N := by
  have h (t : ℝ) : (∑ p ∈ twin N t, Pair77.weight N p) ≤
      ∑ p ∈ broad N, ramp N p t := by
    have hs : twin N t ⊆ broad N :=
      (filter_subset _ _).trans ((filter_subset _ _).trans (included hn))
    exact (sum_le_sum fun _ hp => twin_paid hn hp).trans
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sum_nonneg fun _ _ => part_nn _ _ _ _)
  exact ⟨(h _).trans (narrow hn he),(h _).trans (outer hn he)⟩

/-- Keep the signed remainder on every other row, including labelled rows.
The narrow and full intervals give alternative bounds. -/
def tailBill (N : ℕ) (b : ℝ) :=
  (∑ p ∈ rows N \ twin N b, (Pair77.weight N p - ramp N p b)) -
    ∑ p ∈ broad N \ rows N, ramp N p b

def tailCost (N : ℕ) (b : ℝ) :=
  Pair77.rest N + (500/89) * (tailBill N b - Pair77.rebate N)

theorem tail_split (hn : threshold ≤ N) (b : ℝ) :
    Pair77.charge N ≤ tailBill N b + ∑ p ∈ broad N, ramp N p b := by
  have hs : twin N b ⊆ rows N := (filter_subset _ _).trans (filter_subset _ _)
  have h := sum_le_sum (s:=twin N b) fun _ hp => twin_paid hn hp
  rw [Pair77.charge,tailBill,sum_sub_distrib,sum_sdiff_eq_sub hs,sum_sdiff_eq_sub hs,
    sum_sdiff_eq_sub (included hn)]
  linarith only [h]

theorem narrow_count (hn : threshold ≤ N) (he : Even N) :
    5.2536913683 * H N + 5.963748024437799 * (H N / log N) -
      48.246237 * totalErr N - tailCost N 0.2164 - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Pair77.count hn he
  unfold Pair77.cost at h
  unfold tailCost
  linarith only [h,tail_split hn 0.2164,narrow hn he,P13.hpos (above hn),Band55.total_nonneg N]

theorem outer_count (hn : threshold ≤ N) (he : Even N) :
    3.83541043 * H N + 5.963748024437799 * (H N / log N) -
      48.685001 * totalErr N - tailCost N 0.2945 - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Pair77.count hn he
  unfold Pair77.cost at h
  unfold tailCost
  linarith only [h,tail_split hn 0.2945,outer hn he,P13.hpos (above hn),Band55.total_nonneg N]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.0002529596 * H N + 5.963748024437799 * (H N / log N) -
      tailCost N 0.2164 + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  linarith only [narrow_count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

/-- With no extra pair budget, even the rank-four single-side
rows already have nonpositive residual. -/
def light (N : ℕ) := (rows N).filter fun p => mark N p < Pair77.weight N p

theorem light_support (hn : threshold ≤ N) (hp : p ∈ light N) :
    ((N-p).primeFactorsList.length = 3 ∧ 1 ≤ sides N p) ∨
    ((N-p).primeFactorsList.length = 4 ∧ sides N p = 2) := by
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  rcases (Pair77.geometry hn hp).2.2.2.1 with h3|h4
  · refine Or.inl ⟨h3,Nat.one_le_iff_ne_zero.mpr (fun hz => ?_)⟩
    exact h.not_ge (plain_paid hn (mem_filter.mpr ⟨hp,hz⟩))
  refine Or.inr ⟨h4,?_⟩
  by_contra hne
  have hz : supplement N p = 0 := by
    unfold sides at hne
    rcases side_cases hn hp with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
      norm_num [ha,hb] at hne <;> norm_num [ha,hb,supplement,Nat.choose]
  linarith only [h,hz,four_paid hn hp h4]

def plainCost (N : ℕ) := Pair77.rest N + (500/89) *
  ((∑ p ∈ light N, Pair77.weight N p) - (∑ p ∈ broad N \ (rows N \ light N), mark N p) -
    Pair77.rebate N)

theorem plain_count (hn : threshold ≤ N) (he : Even N) :
    0.2604491492 * H N + 5.963748024437799 * (H N / log N) -
      49.41854 * totalErr N - plainCost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hl : light N ⊆ rows N := filter_subset _ _
  have hs : rows N \ light N ⊆ broad N := sdiff_subset.trans (included hn)
  have ht : ∑ p ∈ rows N \ light N, Pair77.weight N p ≤
      ∑ p ∈ rows N \ light N, mark N p := by
    refine sum_le_sum fun p hp => le_of_not_gt fun h => ?_
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
  rw [sum_sdiff_eq_sub hl] at ht
  have h := Pair77.count hn he
  unfold Pair77.cost Pair77.charge at h
  rw [plainCost,sum_sdiff_eq_sub hs]
  linarith only [h,ht,sieve hn he,P13.hpos (above hn),Band55.total_nonneg N]

/-- The no-side class in Pair77 is precisely the exponent cut at 0.1345. -/
theorem plain_iff (hn : threshold ≤ N) (hp : p ∈ rows N) :
    p ∈ plain N ↔ ∀ q ∈ (N-p).primeFactors, 0.1345 ≤ size N q := by
  have eq (i : ℕ) (hi : i < 16) :
      ((N-p).primeFactors.filter (fun q => Tables.level N q = i)).card = countAt N p i := by
    have h := by_level hn hp hi
    unfold atLevel at h
    rw [sum_boole] at h
    exact_mod_cast h
  have lev (q : ℕ) : 3 ≤ Tables.level N q ↔ 0.1345 ≤ size N q := by
    rw [V18.le_level_iff (by decide) (by decide)]
    change (((269/2000:ℚ):ℝ)) ≤ size N q ↔ _
    norm_num
  rw [plain,mem_filter,and_iff_right hp,sides,← eq 1 (by decide),← eq 2 (by decide)]
  constructor
  · intro hz q hq
    apply (lev q).mp
    have h0 : 1 ≤ Tables.level N q := by
      rw [V18.le_level_iff (by decide) (by decide)]
      change (((21/200:ℚ):ℝ)) ≤ size N q
      norm_num
      linarith only [(Pair77.geometry hn hp).2.2.2.2.1 q hq]
    by_contra! h
    rcases (show Tables.level N q = 1 ∨ Tables.level N q = 2 by omega) with h1|h2
    · have hc := card_pos.mpr (show ((N-p).primeFactors.filter
        (fun q => Tables.level N q = 1)).Nonempty from ⟨q,mem_filter.mpr ⟨hq,h1⟩⟩)
      omega
    · have hc := card_pos.mpr (show ((N-p).primeFactors.filter
        (fun q => Tables.level N q = 2)).Nonempty from ⟨q,mem_filter.mpr ⟨hq,h2⟩⟩)
      omega
  · intro h
    have hz (i : ℕ) (hi : i < 3) :
        ((N-p).primeFactors.filter (fun q => Tables.level N q = i)).card = 0 := by
      rw [card_eq_zero]
      exact filter_false_of_mem fun q hq => ne_of_gt (hi.trans_le ((lev q).mpr (h q hq)))
    rw [hz 1 (by decide),hz 2 (by decide),zero_add]

#print axioms sieve
#print axioms plain_bound
#print axioms plain_count
#print axioms plain_iff
#print axioms light_support
#print axioms four_paid
#print axioms support
#print axioms cap
#print axioms joint
#print axioms count
#print axioms twin_bound
#print axioms narrow_count
#print axioms outer_count
#print axioms eventual
end Article169.A78N01
