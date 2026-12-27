import A81N19
import A81N10
import A81N06

/-! Price levels 8 and 9 against the signed early coupon and use
the lower sieve for their intersections with the early bands. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 210000000
open scoped Classical
namespace Article169.B81N10
open Finset Real Sift Tables Book52 Angle Pricing Charge55 BQ16
open Next75A17 (pairErr tripleErr pureErr)
open B76N17 (singleErr)
open A79N10 (rest remaining avoids shortCount deductions)
open A80N06 (cellCredit mixedError tripleCredit)
open A80N06.Early (gain bandSlack)
open A78N06 (common tripleSlack upperSaving rankSaving room oneErr)
open A79N06 (rowCredit pricedErr)
open Fine66 (tri cube)
open private Article169.A79N10.coupon Article169.A79N10.one Article169.A79N10.surv
  Article169.A79N10.positive_count Article169.A79N10.local_single
  Article169.A79N10.localErr Article169.A79N10.ticket Article169.A79N10.scale Article169.A79N10.scale_nn from A79N10
open private Article169.BQ16.hits Article169.BQ16.keys from Route60.Q16
open private Article169.A80N06.Early.spent Article169.A80N06.Early.ticket
  Article169.A80N06.Early.pairs Article169.A80N06.Early.incidence
  Article169.A80N06.Early.losses Article169.A80N06.Early.pair_price
  Article169.A80N06.limits Article169.A80N06.net Article169.A80N06.reprice from A80N06
open private Article169.A76N18.counts from A76N18
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri10_local
  Article169.Side75A17.cube1_local Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
variable {N p i j : ℕ}

open A80N06.Reserve (quoteRow pad payment)

private theorem table : ∀ z x y : Fin 12, ∀ m : Fin 6,
    100*z.val + 120*x.val + 137*y.val + 224*m.val ≤ 1148 →
    let e := z.val + x.val + y.val
    (if e = 1 then (Article169.A79N10.one z.val x.val y.val:ℤ) else 0) +
      (29056603 * (z.val:ℤ) + 19371069 * (x.val:ℤ) + 16142557 * (y.val:ℤ)) * m.val ≤
    quoteRow e z.val x.val y.val + pad e z.val x.val y.val + 87169811 * (m.val:ℤ) := by
  decide +kernel

private theorem mass (s : List ℕ) :
    100 * s.count 0 + 120 * s.count 1 + 137 * s.count 2 + 224 * (s.count 8 + s.count 9) ≤ (s.map X08.pr).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rcases i with _|(_|(_|(_|(_|(_|(_|(_|(_|(_|i)))))))))
    · have h : 100 ≤ X08.pr 0 := by decide
      simp only [List.count_cons,List.map_cons,List.sum_cons]
      simp
      omega
    · have h : 120 ≤ X08.pr 1 := by decide
      simp only [List.count_cons,List.map_cons,List.sum_cons]
      simp
      omega
    · have h : 137 ≤ X08.pr 2 := by decide
      simp only [List.count_cons,List.map_cons,List.sum_cons]
      simp
      omega
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
    · have h : 224 ≤ X08.pr 8 := by decide
      simp only [List.count_cons,List.map_cons,List.sum_cons]
      simp
      omega
    · have h : 224 ≤ X08.pr 9 := by decide
      simp only [List.count_cons,List.map_cons,List.sum_cons]
      simp
      omega
    · simp; omega


def premium (N : ℕ) : ℝ :=
  2.9056603 * (cross N 0 8 + cross N 0 9) +
  1.9371069 * (cross N 1 8 + cross N 1 9) +
  1.6142557 * (cross N 2 8 + cross N 2 9)

def outside (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N \ rest N, 8.7169811 * ((countAt N p 8:ℝ) + countAt N p 9)

private theorem row (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    Article169.A80N06.Early.ticket s +
      (2.9056603 * (s.count 0:ℝ) + 1.9371069 * (s.count 1:ℝ) + 1.6142557 * (s.count 2:ℝ)) *
        ((s.count 8:ℝ) + s.count 9) ≤
    (quoteRow (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2):ℝ) / 10^7 +
    (pad (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2):ℝ) / 10^7 +
    (if p ∈ rest N then 0 else 8.7169811 * ((s.count 8:ℝ) + s.count 9)) := by
  let s := V20.low N (N-p)
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hc := (mass s).trans (Nat.le_of_lt_succ (BD16.low_cost hm hr))
  by_cases h : p ∈ rest N
  · have hz (i : ℕ) (hi : i < 3) : s.count i = 0 :=
      List.count_eq_zero.mpr fun t ↦ hi.not_ge ((A79N10.rest_labels h).2 i t).1
    dsimp only
    simp [s] at hz
    simp [hz 0 (by decide),hz 1 (by decide),hz 2 (by decide),h,
      Article169.BQ16.hits,Article169.A80N06.Early.ticket,Article169.A79N10.coupon,
      quoteRow,pad,Article169.A79N10.one]

  have ht := table ⟨s.count 0,by omega⟩ ⟨s.count 1,by omega⟩
    ⟨s.count 2,by omega⟩ ⟨s.count 8 + s.count 9,by omega⟩ hc
  dsimp only at ht
  rw [← Article169.BQ16.hits] at ht
  have hb := Int.cast_le (R:=ℝ) |>.mpr ht
  dsimp only
  unfold Article169.A80N06.Early.ticket Article169.A79N10.coupon
  dsimp only [s] at hb
  rw [ite_eq_right h]
  push_cast at hb ⊢
  split_ifs at hb ⊢ <;> linarith only [hb]

open A79N10 (singles thirds)
private theorem outside_eq (N : ℕ) : outside N = ∑ p ∈ V20.survivors N,
    if p ∈ rest N then 0 else 8.7169811 * ((countAt N p 8:ℝ) + countAt N p 9) := by
  rw [outside,show V20.survivors N \ rest N = (V20.survivors N).filter fun p ↦ p ∉ rest N by
    ext; simp, sum_filter]
  simp only [ite_not]

/-- Return the part of each off-rest fee which was not needed
for the mixed lower bound on that particular row. -/
def spare (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N,
  max 0 ((if p ∈ rest N then 0 else 8.7169811 * ((countAt N p 8:ℝ) + countAt N p 9)) -
    (2.9056603 * (countAt N p 0:ℝ) + 1.9371069 * (countAt N p 1:ℝ) + 1.6142557 * (countAt N p 2:ℝ)) *
      ((countAt N p 8:ℝ) + countAt N p 9))

theorem spare_nonneg (N : ℕ) : 0 ≤ spare N := sum_nonneg fun _ _ ↦ le_max_left _ _

theorem retained (N : ℕ) : outside N ≤ premium N + spare N := by
  rw [outside_eq]
  unfold premium cross spare
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  rw [← sub_le_iff_le_add']
  exact le_trans (le_of_eq (by ring)) (le_max_right _ _)

open private Article169.A80N06.Early.bridge from A80N06

private theorem expand (hn : threshold ≤ N) :
    Article169.A80N06.Early.spent N + premium N + spare N ≤ singles N - Article169.A80N06.Early.pairs N + 3.899034 * thirds N +
      2.1107525 * BQ14.sideTriples N + 5.6103996 * Base58.triples N +
      6.4025939 * tri N 1 0 + 5.0579735 * cube N 1 + 7.1953057 * tri N 2 0 +
      0.4380627 * tri N 2 1 + payment N + outside N := by
  rw [outside_eq]
  unfold premium spare Article169.A80N06.Early.spent A79N10.singles Article169.A80N06.Early.pairs A79N10.thirds BQ16.diag cross
  simp only [Article169.A76N18.counts,BQ14.sideTriples,Base58.triples,tri,cube,payment,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have h := row hp
  dsimp only at h
  simp only [Base60.b,Base60.h,Base60.a,countAt,BN01.card hn hp,
    BN01.band_card hp (by decide : 0 < 16),BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16),
    BN01.band_card hp (by decide : 8 < 16),
    BN01.band_card hp (by decide : 9 < 16)]
  have hb := Article169.A80N06.Early.bridge (V20.low N (N-p))
  unfold quoteRow Article169.A79N10.one at h hb
  push_cast at h hb ⊢
  rw [← le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [h,hb]

private theorem actual (hn : threshold ≤ N) (he : Even N) :
    Sieve76.marked N - Ledger77.refund N + 18 * shortCount N + bandSlack N + premium N + spare N +
      12.6792452 * A78N17.plus00 N + 3.899034 * tripleSlack N +
      5.6103996 * (Next75A17.cap N - Base58.triples N + pureErr N) ≤
    A79N10.bill N + outside N + payment N + 16.57346727969160 * H N +
      11.8867925 * singleErr N + 7.9245284 * pairErr N +
      11.0943397 * tripleErr N - 1.5849061 * pureErr N := by
  have hp := Article169.A80N06.Early.pair_price hn he
  have hx := expand hn
  unfold Article169.A79N10.scale at hp
  unfold A79N10.thirds at hx
  unfold tripleSlack Next75A17.cap bandSlack
  linarith only [A79N10.accounting hn,Article169.A80N06.Early.incidence hn,hx,hp,Article169.A80N06.Early.losses N,
    Article169.Side75A17.side_explicit_local hn he,Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he,Article169.Side75A17.tri20_local hn he,
    Article169.Side75A17.tri21_local hn he,R66A10.scale hn he,P13.hpos (above hn)]

private theorem early (hn : threshold ≤ N) (he : Even N) :
    8.074070990459423378637 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N - 9.5094336 * tripleErr N -
      A79N10.bill N + 18 * shortCount N + A80N06.Early.gain N + bandSlack N + premium N + spare N - outside N < 18 * (Article169.D b170 N:ℝ) := by
  unfold A80N06.Early.gain
  linarith only [A80N06.marked_local hn he,actual hn he]

open GoldbachBelowTwo.Sieve
open Next75A17 (rows)
open private Article169.B76N06.hd Article169.B76N06.support Article169.B76N06.fits
  Article169.B76N06.cross_eq from B76N06
open private Article169.A77N06.grid Article169.A77N06.fibers Article169.A77N06.unique_cell
  Article169.A77N06.support_dynamic from A77N06
open private Article169.BQ16.apart Article169.BQ16.inject Article169.BQ16.acts from Route60.Q16
open private Article169.Next75A17.two from Next75A17
open private Article169.A77N10.mixed_abs_sum from A77N10
open private Article169.BE15.level_lt from Route56.E15
open private Article169.BG17.fits from Route57.G17
attribute [local irreducible] Mertens52.eps

private def grid := range 3 ×ˢ Ico 8 10
private def extra (N : ℕ) := grid.biUnion (Article169.A77N06.fibers N)
private def both (N : ℕ) := rows N ∪ extra N
def extraErr (N : ℕ) := ∑ t ∈ extra N, BG08.loss N (BE07.radius N) t

private theorem subset : grid ⊆ Article169.A77N06.grid := by decide +kernel

private theorem disj (N : ℕ) : Disjoint (rows N) (extra N) := by
  apply disjoint_left.mpr
  intro t ht ht'
  obtain ⟨⟨i,j⟩,hij,h⟩ := mem_biUnion.mp ht'
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp h
  have hq : Tables.level N q = j := (mem_filter.mp (mem_product.mp hpq).2).2
  have hj : 8 ≤ j := (mem_Ico.mp (mem_product.mp hij).2).1
  have hmem : q ∈ ({p,q} : Finset ℕ) := by simp
  rcases mem_union.mp ht with h|h
  · have hl : Tables.level N q < 3 := (mem_filter.mp ((mem_powersetCard.mp h).1 hmem)).2
    omega
  obtain ⟨k,hk,hbag⟩ := mem_biUnion.mp h
  obtain ⟨⟨a,b⟩,hab,heq⟩ := mem_image.mp hbag
  change ({a,b}: Finset ℕ) = {p,q} at heq
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hab).1
  have ha' : Tables.level N a = 0 := (mem_filter.mp ha).2
  have hb' : Tables.level N b = k := (mem_filter.mp hb).2
  have hk' := (mem_Ico.mp hk).2
  rw [← heq,mem_insert,mem_singleton] at hmem
  rcases hmem with rfl|rfl <;> omega

private theorem two {t : Finset ℕ} (ht : t ∈ both N) : t.card = 2 := by
  rcases mem_union.mp ht with h|h
  · exact Article169.Next75A17.two h
  obtain ⟨⟨i,j⟩,hij,h⟩ := mem_biUnion.mp h
  obtain ⟨hi,hj⟩ := mem_product.mp (subset hij)
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  exact card_eq_two.mpr ⟨p,q,Article169.BQ16.apart (Article169.B76N06.hd hi hj).2.2 hp hq,rfl⟩

section Joint
open Duo55 Kernel53 Scheme53 Ideal53 Ux17
open A77N10 (restErr)
theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    singleErr N + ((pairErr N + extraErr N) + tripleErr N) ≤ 1.00000000000001 * restErr N := by
  let T := (Duo55.early N).powersetCard 3
  let U := both N ∪ T
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let D := fun t : Finset ℕ ↦ if t.card = 1 then R70A12.wide N (modulus t) else BE07.radius N t
  let up := fun t : Finset ℕ ↦ decide (t.card ≠ 2)
  have hd : Disjoint (both N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := two hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · refine ⟨by rw [two h]; decide,?_⟩
      rcases mem_union.mp h with h|h
      · rcases mem_union.mp h with h|h
        · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
        obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
        have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
        exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
      obtain ⟨⟨i,j⟩,hz,ht⟩ := mem_biUnion.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp (subset hz)
      exact ⟨Article169.B76N06.fits hn (Article169.B76N06.support hn hi hj ht).1,
        Article169.A77N06.support_dynamic hn hi hj ht⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with h|h
    · rw [two h]; decide
    · rw [(mem_powersetCard.mp h).2]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have allInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
      (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_, ?_⟩
      · simpa [D,modulus] using R70A12.supported hn hq
      · rw [show modulus {q} = q by simp [modulus]]
        exact (Prime55.facts hn hq).2.2.2.le.trans (rpow_le_rpow_of_exponent_le hN (by norm_num))
    obtain ⟨hc,he',hu⟩ := info t h
    rw [show D t = BE07.radius N t by simp [D, nd t h]]
    refine ⟨hc,he',width_le hn hu,?_⟩
    have hl : 1 ≤ Kernel53.level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      (hu.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (up t) N ordinary (D t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := Article169.A77N10.mixed_abs_sum (s := A ∪ U) (D := D) hn (fun t ht ↦ (allInfo t ht).2.2.1)
    (fun t ht ↦ (allInfo t ht).1) (fun t ht ↦ (allInfo t ht).2.1)
    (fun t ht ↦ (allInfo t ht).2.2.2) up (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_image (by intro a _ b _ hab; simpa using hab)] at h
  rw [pairErr,extraErr,← sum_union (disj N)]
  change singleErr N + ((∑ t ∈ both N, BG08.loss N (BE07.radius N) t) + tripleErr N) ≤ _
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_)
      (add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_))
    · rw [show up {q} = true by simp [up],show D {q} = R70A12.wide N q by simp [D,modulus],
        show modulus {q} = q by simp [modulus]]
      exact le_rfl
    · rw [show up t = false by simp [up,two ht],
        show D t = BE07.radius N t by simp [D,two ht]]
      exact le_rfl
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2],
        show D t = BE07.radius N t by simp [D,(mem_powersetCard.mp ht).2]]
      exact le_rfl
  · unfold restErr
    ring

end Joint

open A80N10 (pending deficit expense otherToll toll tariff otherDebit returned reimburse)
open A81N10 (allowance allowance_nn residual excess jointCost reduced openRows other9)
open A81N06 (ninthRefund leftCost unresolved)
open A78N09 (credit)
open private Article169.A80N10.balance_raw Article169.A80N10.toll_nn from A80N10
open private Article169.A81N10.pooled from A81N10

private theorem tariff8 (s : List ℕ) : 87169811 * s.count 8 ≤ (s.map tariff).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    by_cases hi : i = 8
    · subst i
      simp [show tariff 8 = 87169811 by rfl]
      omega
    · simp [hi]
      omega

private theorem outside_le (N : ℕ) : outside N ≤ otherToll N + other9 N := by
  have hs : V20.survivors N \ rest N ⊆ V20.survivors N \ pending N :=
    sdiff_subset_sdiff Subset.rfl (filter_subset _ _)
  unfold outside otherToll other9
  simp only [mul_add,sum_add_distrib,mul_sum]
  refine add_le_add (sum_le_sum fun p hp ↦ ?_)
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity)
  rw [countAt,BN01.band_card (mem_sdiff.mp hp).1 (by decide : 8 < 16),toll]
  have h := Nat.cast_le (α := ℝ) |>.mpr (tariff8 (V20.low N (N-p)))
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  linarith only [h]

/-- Exact positive slack on pending nines after the switched allowance. -/
def ninthSave (N : ℕ) : ℝ := 8.7169811 * J12a.bandCount N 9 + A81N10.reduced N -
    (∑ p ∈ pending N, residual N p) - other9 N

theorem ninthRefund_le (N : ℕ) : ninthRefund N - other9 N ≤ ninthSave N := by
  unfold ninthSave ninthRefund leftCost expense A81N10.reduced openRows unresolved
  rw [sum_filter,sum_filter]
  suffices (∑ p ∈ pending N, ((if 9 ∉ V20.low N (N-p) then deficit N p else 0) + residual N p)) ≤
      ∑ p ∈ pending N, ((if 9 ∉ V20.low N (N-p) ∧ allowance N p < deficit N p then
        residual N p else 0) + deficit N p) by
    rw [sum_add_distrib,sum_add_distrib] at this
    linarith only [this]
  refine sum_le_sum fun p hp ↦ ?_
  have hp' := (mem_filter.mp hp).2
  by_cases h9 : 9 ∈ V20.low N (N-p)
  · simp only [h9,not_true_eq_false,false_and,ite_false,zero_add,A81N10.residual]
    exact max_le hp'.le (sub_le_self _ (allowance_nn N p))
  by_cases h : allowance N p < deficit N p
  · simp [h9,h,add_comm]
  simp [h9,h,A81N10.residual,max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]

theorem ninthSave_nonneg (hn : threshold ≤ N) : 0 ≤ ninthSave N := by
  apply le_trans _ (ninthRefund_le N)
  have hs : pending N ⊆ V20.survivors N :=
    (filter_subset _ _).trans (Article169.A79N10.surv hn)
  unfold ninthRefund leftCost unresolved expense other9
  rw [sum_sdiff_eq_sub hs,Article169.A76N18.counts]
  suffices expense N ≤ 8.7169811 * (∑ p ∈ pending N, (countAt N p 9:ℝ)) + leftCost N by
    unfold expense leftCost unresolved at this
    linarith only [this]
  rw [expense,leftCost,unresolved,mul_sum,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  by_cases h : 9 ∈ V20.low N (N-p)
  · rw [ite_eq_right (not_not.mpr h)]
    have hr := (mem_filter.mp hp).1
    have hx := A79N10.label_price hr h
    norm_num [A79N10.labelRate,Article169.A79N10.ticket,V20.debits,List.getD] at hx
    have hc : (1:ℝ) ≤ countAt N p 9 := by
      exact_mod_cast (show 1 ≤ countAt N p 9 from Article169.A79N10.positive_count hn hr h)
    unfold A80N10.deficit A80N10.net
    linarith only [hx,hc,Article169.A80N10.toll_nn N p,A78N10.debit_nonneg N p]
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_left (by positivity)


section Quad
/-! Two-dimensional concavity certificate. The band starting at 0.1195
is truncated at 0.1243 so every rectangle has sieve parameter above two.
The moment quadrature follows the chord argument of A77N17. -/
open private Article169.R66A14.edge Article169.R66A14.vertex Article169.R66A14.chord
  Article169.R66A14.certified Article169.R66A14.level Article169.R66A14.ps
  Article169.R66A14.range_gap Article169.R66A14.width Article169.R66A14.gap
  Article169.R66A14.x0 Article169.R66A14.ap Article169.R66A14.X from R66A14
open private Article169.BQ11.poly Article169.BQ11.poly_le Article169.BQ11.product_eq
  Article169.BQ11.early from Route60.Q11
open private Article169.R66A03.moment Article169.R66A03.block from R66A03
open private Article169.BP08.eps_le from Route59.P08
variable {q k l : ℕ} {a b x y : ℝ}

local notation "ed" => Article169.R66A14.edge
local notation "bl" => Article169.R66A03.block
local notation "X" => Article169.R66A14.X
local notation "sz" => V04.size


private def top (i : ℕ) := if i = 2 then (0.1243:ℚ) else ed (i+1)
private def slab (N i : ℕ) := bl N (ed i) (top i)
private theorem lim : ∀ i ∈ range 10, ed i ≤ top i ∧ top i ≤ ed (i+1) := by decide +kernel

private theorem slab_sub (hn : threshold ≤ N) (hi : i < 10) : slab N i ⊆ J12a.band N i := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hl := (Rat.cast_le (K:=ℝ)).mpr (lim i (mem_range.mpr hi)).2
  rw [BD11.band_eq hn (show i < 16 by omega)]
  have hs : primes (Cut.z N (top i)) ⊆ primes (Cut.z N (ed (i+1))) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hl))
  exact filter_subset_filter _ (sdiff_subset_sdiff hs Subset.rfl)
private def steps : ℕ := 6
private def pt (i k : ℕ) : ℚ := ed i + (top i - ed i) * k / steps
private def weights (i k : ℕ) : ℕ × ℕ :=
  (([[(17010169920, 16819434720), (16450484279, 16272028565), (15926458077, 15759133017), (15434788369, 15277584129), (14972567956, 14824593236), (14537227736, 14397693010)],
    [(11420649314, 11334353676), (11165605177, 11083106943), (10921703667, 10842757677), (10688230231, 10612611848), (10464530060, 10392033211), (10250002013, 10180437375)],
    [(3339832752, 3332418854), (3317671665, 3310355910), (3295802821, 3288583104), (3274220287, 3267094939), (3252918722, 3245885626), (3231892391, 3224950054)],
    [(5094192404, 5076953992), (5042813964, 5025920981), (4992461472, 4975903805), (4943104654, 4926872281), (4894714164, 4878797659), (4847261966, 4831652130)],
    [(5235632312, 5217424537), (5181376356, 5163543483), (5128233420, 5110763878), (5076169524, 5059052367), (5025152097, 5008376889), (4975150041, 4958706480)],
    [(8192365551, 8147867291), (8060297794, 8017218930), (7932420623, 7890694313), (7808537647, 7768101278), (7688464685, 7649259295), (7572028647, 7533998781)],
    [(8448037326, 8400725963), (8307668137, 8261911728), (8171887448, 8127610506), (8040473793, 7997605820), (7913219914, 7871694642), (7789931288, 7749686711)],
    [(5225526926, 5207388792), (5171479182, 5153713702), (5118538039, 5101133834), (5066669809, 5049616051), (5015842250, 4999128448), (4966024367, 4949640417)],
    [(1252282113, 1251248102), (1249153378, 1248124822), (1246040121, 1245017212), (1242942707, 1241924676), (1239860579, 1238847540), (1236793468, 1235785845)],
    [(1364872857, 1363641793), (1361157155, 1359932956), (1357461599, 1356244269), (1353786087, 1352575507), (1350130693, 1348926273), (1346494571, 1345297091)]] :
    List (List (ℕ × ℕ))).getD i []).getD k (0,0)
private def wl (i k : ℕ) : ℚ := (weights i k).1 / (10^12:ℚ)
private def wr (i k : ℕ) : ℚ := (weights i k).2 / (10^12:ℚ)
private def wt (i k : ℕ) := wl i k + if k = 0 then 0 else wr i (k-1)
private def coeff (a b : ℚ) : ℚ :=
  let s := (0.499899 - (a+b))*11.49
  (⌊3.5621448359457 * Article169.BQ11.poly s / s * 10^10⌋ - 1 : ℤ) / (10^10:ℚ)
private def quad (i : ℕ) (f : ℚ → ℚ) := ∑ k ∈ range (steps+1), wt i k * f (pt i k)
private def massRate (i j : ℕ) := quad i (fun a ↦ quad j (coeff a))
private theorem geometry : ∀ i ∈ range 10, pt i 0 = ed i ∧ pt i steps = top i ∧
    wl i steps = 0 ∧ (∀ k ∈ range (steps+1), 0.08 ≤ pt i k ∧
      pt i k ≤ top i ∧ pt i k ≤ 1 ∧ 0 ≤ wt i k) ∧
    ∀ k ∈ range steps, pt i k < pt i (k+1) ∧
      wl i k + wr i k + 2/10^12 ≤ Article169.BQ11.poly (pt i (k+1) / pt i k + 1) ∧
      (pt i (k+1) - pt i k) + 1/10^12 ≤ pt i k * wl i k + pt i (k+1) * wr i k := by
  decide +kernel


private def ker (x y : ℝ) := buchstabf cBuchstab ((0.499899 - (x+y))*11.49) - 1/10^10
private theorem positive (h : x+y ≤ 0.3258) : 0 ≤ ker x y := by
  have hv : Article169.R66A14.certified 2.0001 0 := by unfold Article169.R66A14.certified; decide +kernel
  have ht := Article169.R66A14.vertex hv
  norm_num at ht
  have hm := buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 2.0001))
    (Set.mem_Ioi.mpr (show (0:ℝ) < (0.499899-(x+y))*11.49 by linarith only [h]))
    (by linarith only [h])
  unfold ker
  linarith only [ht,hm]

private theorem affine (hab : a < b) (hx : x+b ≤ 0.3258) :
    ∃ m : ℝ, 0 ≤ m ∧ ker x a = ker x b + m*(b-a) ∧
      ∀ z, a ≤ z → z ≤ b → ker x b + m*(b-z) ≤ ker x z := by
  have hw := sub_pos.mpr hab
  have hs : 2 ≤ (0.499899-(x+b))*11.49 := by linarith only [hx]
  have hm : ker x b ≤ ker x a :=
    sub_le_sub (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr (by linarith only [hs]))
      (Set.mem_Ioi.mpr (by linarith only [hs,hab])) (by linarith only [hab])) le_rfl
  let m := (ker x a - ker x b)/(b-a)
  have he : ker x a = ker x b + m*(b-a) := by
    rw [show m*(b-a) = _ from div_mul_cancel₀ _ hw.ne']
    ring
  refine ⟨m, div_nonneg (sub_nonneg.mpr hm) hw.le,he,fun z hl hu ↦ ?_⟩
  have h := Article169.R66A14.chord hs hw (sub_nonneg.mpr hu)
    (sub_le_sub_left hl b) (fun t ↦ ker x b + m*t) (by ring) (by
      rintro t (rfl|rfl)
      · simp [ker]
      · rw [← he,show (0.499899-(x+b))*11.49 + (b-a)*11.49 = (0.499899-(x+a))*11.49 by ring]
        exact le_rfl)
  rw [show (0.499899-(x+b))*11.49 + (b-z)*11.49 = (0.499899-(x+z))*11.49 by ring] at h
  exact h

private theorem cell (hn : threshold ≤ N) (ha : 0.08 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hx : x+b ≤ 0.3258) {u v : ℝ} (hL : u + v ≤ log (b/a) - 2/10^12)
    (hU : b-a + 1/10^12 ≤ a*u + b*v) :
    u*ker x a + v*ker x b ≤ ∑ p ∈ bl N a b, ker x (sz N p) * Z13.a p := by
  obtain ⟨m,hm,he,hf⟩ := affine hab hx
  have ha' : 0.01 ≤ a := by linarith only [ha]
  have hmass : u+v ≤ ∑ p ∈ bl N a b, Z13.a p :=
    hL.trans (BD11.interval_lower hn ha' hab.le hb)
  have hmoment : (∑ p ∈ bl N a b, sz N p * Z13.a p) ≤ a*u + b*v := by
    simpa only [V04.size,Z13.a,mul_one_div] using (Article169.R66A03.moment hn ha' hab.le).trans hU
  have hh := mul_le_mul_of_nonneg_left hmass (add_nonneg (positive hx)
    (mul_nonneg hm (by linarith only [ha,hab] : 0 ≤ b)))
  have ht := mul_le_mul_of_nonneg_left hmoment hm
  refine le_trans (le_of_eq ?_) ((sub_le_sub hh ht).trans ?_)
  · rw [he]; ring
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hup,hlo⟩ := mem_sdiff.mp (mem_filter.mp hp).1
  obtain ⟨hu,hp'⟩ := mem_filter.mp hup
  have hl : Cut.z N a ≤ p := le_of_not_gt fun hl ↦ hlo (mem_filter.mpr ⟨mem_range.mpr hl,hp'⟩)
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hs : a ≤ sz N p ∧ sz N p ≤ b := by
    rw [V04.size,le_div_iff₀ (log_pos hN),div_le_iff₀ (log_pos hN),← log_rpow h0,← log_rpow h0]
    exact ⟨log_le_log (by positivity) (Nat.ceil_le.mp hl),
      log_le_log (by exact_mod_cast hp'.pos) (Nat.lt_ceil.mp (mem_range.mp hu)).le⟩
  have hp0 : 0 ≤ Z13.a p := one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp'.one_le))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (hf _ hs.1 hs.2) hp0)

private def cum (N : ℕ) (x a : ℝ) := ∑ p ∈ primes (Cut.z N a),
  if ¬ p ∣ N then ker x (sz N p)*Z13.a p else 0
private theorem diff (hn : threshold ≤ N) (hab : a ≤ b) (x : ℝ) :
    (∑ p ∈ bl N a b, ker x (sz N p) * Z13.a p) = cum N x b - cum N x a := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hs : primes (Cut.z N a) ⊆ primes (Cut.z N b) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hab))
  unfold Article169.R66A03.block cum
  rw [sum_filter, sum_sdiff_eq_sub hs]

private theorem node (hi : i < 10) (hk : k ∈ range (steps+1)) :
    0.08 ≤ (pt i k:ℝ) ∧ (pt i k:ℝ) ≤ top i ∧ (pt i k:ℝ) ≤ 1 ∧ 0 ≤ (wt i k:ℝ) := by
  obtain ⟨h1,h2,h3,h4⟩ := (geometry i (mem_range.mpr hi)).2.2.2.1 k hk
  exact ⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr h1,Rat.cast_le.mpr h2,by exact_mod_cast h3,Rat.cast_nonneg.mpr h4⟩

private theorem oneCell (hn : threshold ≤ N) (hi : i < 10) (hx : x + (top i:ℝ) ≤ 0.3258)
    (hk : k ∈ range steps) :
    (wl i k:ℝ)*ker x (pt i k) + (wr i k:ℝ)*ker x (pt i (k+1)) ≤
      cum N x (pt i (k+1)) - cum N x (pt i k) := by
  have ha := (node hi (k := k) (mem_range.mpr ((mem_range.mp hk).trans (Nat.lt_succ_self _)))).1
  have hb := node hi (k := k+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hk)))
  obtain ⟨hab,hL,hU⟩ := (geometry i (mem_range.mpr hi)).2.2.2.2 k hk
  have hab' : (pt i k:ℝ) < pt i (k+1) := Rat.cast_lt.mpr hab
  rw [← diff hn hab'.le]
  refine cell hn ha hab' hb.2.2.1 (by linarith only [hx,hb.2.1]) ?_ ?_
  · have h1 : 2 ≤ ((pt i (k+1) / pt i k + 1 : ℚ) : ℝ) := by
      push_cast
      have h : 1 ≤ (pt i (k+1):ℝ) / pt i k :=
        (one_le_div (by linarith only [ha] : 0 < (pt i k:ℝ))).mpr hab'.le
      linarith only [h]
    have h := (Rat.cast_le (K:=ℝ)).mpr hL |>.trans (Article169.BQ11.poly_le h1)
    push_cast at h
    rw [add_sub_cancel_right] at h
    exact le_sub_iff_add_le.mpr h
  · have h := (Rat.cast_le (K:=ℝ)).mpr hU
    push_cast at h
    exact h

private def dot (i : ℕ) (f : ℝ → ℝ) := ∑ k ∈ range (steps+1), (wt i k:ℝ) * f (pt i k)
private theorem axis (hn : threshold ≤ N) (hi : i < 10) (hx : x + (top i:ℝ) ≤ 0.3258) :
    dot i (ker x) ≤ ∑ p ∈ slab N i, ker x (sz N p) * Z13.a p := by
  have h := sum_le_sum (s := range steps) fun k hk ↦ oneCell hn hi hx hk
  obtain ⟨h0,h1,h2,_⟩ := geometry i (mem_range.mpr hi)
  rw [sum_range_sub (fun k ↦ cum N x (pt i k)),h0,h1,sum_add_distrib] at h
  rw [slab,diff hn ((Rat.cast_le (K:=ℝ)).mpr (lim i (mem_range.mpr hi)).1)]
  refine le_trans (le_of_eq ?_) h
  unfold dot wt
  simp only [Rat.cast_add,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ,h2,Rat.cast_zero,zero_mul,add_zero]
  · rw [sum_range_succ']
    simp



private theorem upper (hn : threshold ≤ N) (hp : p ∈ slab N i) : sz N p ≤ top i := by
  obtain ⟨hu,hp'⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [V04.size,div_le_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN)]
  exact log_le_log (by exact_mod_cast hp'.pos) (Nat.lt_ceil.mp (mem_range.mp hu)).le

open private Article169.R70A08.c_lower from R70A08
private def good (s v : ℚ) : Prop :=
  2 ≤ s ∧ s ≤ 4 ∧ v + 1/10^10 ≤ 3.5621448359457 * Article169.BQ11.poly s / s
private theorem sharp {s v : ℚ} (h : good s v) :
    (v : ℝ) ≤ buchstabf cBuchstab (s : ℝ) - 1/10^10 := by
  obtain ⟨hl,hu,hv⟩ := h
  have hl' : 2 ≤ (s:ℝ) := by exact_mod_cast hl
  have hu' : (s:ℝ) ≤ 4 := by exact_mod_cast hu
  have h' := (Rat.cast_le (K := ℝ)).mpr hv
  push_cast at h'
  rw [buchstabf_eq_on_2_4 _ hl' hu',le_sub_iff_add_le]
  refine h'.trans (div_le_div_of_nonneg_right ?_ (by linarith only [hl']))
  exact (mul_le_mul_of_nonneg_left (Article169.BQ11.poly_le hl')
    (by norm_num : (0:ℝ) ≤ 3.5621448359457)).trans
    (mul_le_mul_of_nonneg_right Article169.R70A08.c_lower (log_nonneg (by linarith only [hl'])))

private theorem vert {a b : ℚ} (ha : 0.08 ≤ (a:ℝ)) (hb : 0.08 ≤ (b:ℝ))
    (h : (a:ℝ)+b ≤ 0.3258) : (coeff a b:ℝ) ≤ ker a b := by
  let s : ℚ := (0.499899-(a+b))*11.49
  have he : (s:ℝ) = (0.499899-((a:ℝ)+b))*11.49 := by unfold s; norm_num
  have ht : good s (coeff a b) := by
    refine ⟨?_,?_,?_⟩
    · have hl : 2 ≤ (s:ℝ) := by linarith only [he,h]
      exact_mod_cast hl
    · have hu : (s:ℝ) ≤ 4 := by linarith only [he,ha,hb]
      exact_mod_cast hu
    · let v := 3.5621448359457 * Article169.BQ11.poly s / s
      change ((↑(⌊v * 10^10⌋ - 1 : ℤ) : ℚ) / 10^10 + 1/10^10) ≤ v
      push_cast
      rw [← add_div,sub_add_cancel,div_le_iff₀ (by norm_num)]
      exact Int.floor_le _
  have hv := sharp ht
  rw [he] at hv
  exact hv

private def pairMass (N i j : ℕ) :=
  ∑ p ∈ slab N i, ∑ q ∈ slab N j,
    ker (sz N p) (sz N q) * Z13.a q * Z13.a p

private theorem rectangle (hn : threshold ≤ N) (hi : i < 10) (hj : j < 10)
    (hu : top i + top j ≤ 0.3258) :
    (quad i (fun a ↦ quad j (coeff a)):ℝ) ≤ pairMass N i j := by
  have hh : (top i:ℝ) + top j ≤ 0.3258 := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hu
    norm_num at h ⊢
    exact h
  have ha : (quad i (fun a ↦ quad j (coeff a)):ℝ) ≤
      dot i (fun a ↦ ∑ q ∈ slab N j, ker a (sz N q)*Z13.a q) := by
    unfold quad dot
    push_cast
    refine sum_le_sum fun k hk ↦ ?_
    obtain ⟨h1,h2,_,h3⟩ := node hi hk
    apply mul_le_mul_of_nonneg_left _ h3
    refine le_trans ?_ (axis hn hj (add_le_add_left h2 _ |>.trans hh))
    refine sum_le_sum fun l hl ↦ ?_
    obtain ⟨h4,h5,_,h6⟩ := node hj hl
    exact mul_le_mul_of_nonneg_left (vert h1 h4 ((add_le_add h2 h5).trans hh)) h6
  refine ha.trans ?_
  unfold dot pairMass
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := slab N i)]
  refine sum_le_sum fun q hq ↦ ?_
  have hq' := upper hn hq
  have ax := mul_le_mul_of_nonneg_right
    (axis hn hi (x := sz N q) (by linarith only [hh,hq'])) (Article169.R66A14.ap (slab_sub hn hj hq))
  unfold dot at ax
  rw [sum_mul,sum_mul] at ax
  refine le_trans (le_of_eq ?_) (ax.trans_eq ?_)
  · refine sum_congr rfl fun k _ ↦ ?_
    unfold ker
    rw [add_comm (pt i k:ℝ)]; ring
  · refine sum_congr rfl fun p _ ↦ ?_
    unfold ker
    rw [add_comm (sz N q)]; ring

local notation "keys" => Article169.BQ16.keys
local notation "acts" => Article169.BQ16.acts

private theorem pair (hn : threshold ≤ N) (he : Even N)
    (hi : i < 10) (hj : j < 10) (hu : top i + top j ≤ 0.3258)
    (hne : i ≠ j) (hp : p ∈ slab N i) (hq : q ∈ slab N j) :
    X N * (ker (sz N p) (sz N q) * Z13.a q * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hl := upper hn hp
  have hr := upper hn hq
  replace hp := slab_sub hn hi hp
  replace hq := slab_sub hn hj hq
  have hne' := Article169.BQ16.apart hne hp hq
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hm : (N:ℝ)^(sz N p + sz N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,prod_pair hne',Nat.cast_mul]
  have hh := (Rat.cast_le (K:=ℝ)).mpr hu
  norm_num at hh
  have hd := (Article169.R66A14.level hn hm rfl
    (by linarith only [hh,hl,hr])).2
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne']
  have hf : ker (sz N p) (sz N q) ≤ Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
    simp only [ker,Kernel53.factor,Bool.false_eq_true,ite_false,hd]
    exact sub_le_sub le_rfl Article169.BP08.eps_le
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  refine le_trans (le_of_eq (by ring)) (hw.trans_eq ?_)
  rw [← hv]
  unfold Article169.R66A14.X Ideal53.price
  ring

private def fee (N i j : ℕ) := ∑ t ∈ keys N i j, BG08.loss N (BE07.radius N) t

private theorem lower (hn : threshold ≤ N) (he : Even N)
    (hi : i < 10) (hj : j < 10) (hu : top i + top j ≤ 0.3258)
    (hne : i ≠ j) {r : ℚ} (hr : r ≤ massRate i j) :
    (r:ℝ) * X N ≤ cross N i j + fee N i j := by
  have hu' := (Rat.cast_le (K:=ℝ)).mpr hr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (hu'.trans (rectangle hn hi hj hu))
    (Article169.R66A14.x0 he)).trans ?_
  let f (t : Finset ℕ) := acts N t + BG08.loss N (BE07.radius N) t
  let g (b : ℕ × ℕ) := f {b.1,b.2}
  have hg (b : ℕ × ℕ) : 0 ≤ g b := by
    unfold g f Article169.BQ16.acts
    rw [← Prime55.count_eq,S14.count]
    exact add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  rw [Article169.B76N06.cross_eq (by omega) (by omega) hne,fee,← sum_add_distrib,
    Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
  have hs : slab N i ×ˢ slab N j ⊆ J12a.band N i ×ˢ J12a.band N j := by
    intro z hz
    exact mem_product.mpr ⟨slab_sub hn hi (mem_product.mp hz).1,slab_sub hn hj (mem_product.mp hz).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=g) hs (fun b _ _ ↦ hg b))
  rw [sum_product,pairMass,mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ (pair hn he hi hj hu hne hp hq).trans ?_
  change _ ≤ acts N {p,q} + BG08.loss N (BE07.radius N) {p,q}
  rw [← sub_le_iff_le_add]
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private theorem extra_total (N : ℕ) : extraErr N = fee N 0 8 + fee N 0 9 +
    (fee N 1 8 + fee N 1 9) + (fee N 2 8 + fee N 2 9) := by
  have hd : Set.PairwiseDisjoint (↑grid) (Article169.A77N06.fibers N) :=
    fun _ ha _ hb hne ↦ Article169.A77N06.unique_cell N (subset ha) (subset hb) hne
  rw [extraErr,extra,sum_biUnion hd,grid,sum_product]
  change (∑ i ∈ range 3, ∑ j ∈ Ico 8 10, fee N i j) = _
  rw [show Ico 8 10 = ({8,9}:Finset ℕ) by decide]
  norm_num [sum_range_succ]

/-- Explicit lower bound on the part of the pooled eighth and ninth
charges returned on early rows. -/
theorem premium_lower (hn : threshold ≤ N) (he : Even N) :
    0.01016584603999 * (T09.X N * Q11.density (small N ordinary)) ≤
      premium N + 2.9056603 * extraErr N := by
  have h08 := lower hn he (i:=0) (j:=8) (by decide) (by decide) (by decide +kernel)
    (by decide) (r:=1349443380/10^12) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at h08
  have h09 := lower hn he (i:=0) (j:=9) (by decide) (by decide) (by decide +kernel)
    (by decide) (r:=1370986815/10^12) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at h09
  have h18 := lower hn he (i:=1) (j:=8) (by decide) (by decide) (by decide +kernel)
    (by decide) (r:=552496048/10^12) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at h18
  have h19 := lower hn he (i:=1) (j:=9) (by decide) (by decide) (by decide +kernel)
    (by decide) (r:=506494289/10^12) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at h19
  have h28 := lower hn he (i:=2) (j:=8) (by decide) (by decide) (by decide +kernel)
    (by decide) (r:=79325447/10^12) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at h28
  have h29 := lower hn he (i:=2) (j:=9) (by decide) (by decide) (by decide +kernel)
    (by decide) (r:=50655531/10^12) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] at h29
  have nn (i j : ℕ) : 0 ≤ fee N i j := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx := Article169.R66A14.x0 (N:=N) he
  rw [premium,extra_total]
  change 0.01016584603999 * X N ≤ _
  linarith only [hx,h08,h09,h18,h19,h28,h29,nn 1 8,nn 1 9,nn 2 8,nn 2 9]

end Quad

/-- Excess mixed mass and unused room in the conversion to H.
Keeping these terms preserves the original numerical and exact-refund bounds. -/
def poolSlack (N : ℕ) :=
  premium N + 2.9056603 * extraErr N -
    0.01016584603999 * (T09.X N * Q11.density (small N ordinary)) +
    0.589583451347011 * (12.902339539813 * H N - T09.X N * Q11.density (small N ordinary))

theorem poolSlack_nonneg (hn : threshold ≤ N) (he : Even N) : 0 ≤ poolSlack N := by
  unfold poolSlack
  linarith only [premium_lower hn he,R66A10.scale hn he]

/-- Only actual unused fees are retained after the early-row rebate. -/
def refund (N : ℕ) : ℝ := reimburse N + other9 N - outside N + ninthSave N + spare N

theorem refund_nonneg (hn : threshold ≤ N) : 0 ≤ refund N := by
  unfold refund reimburse
  linarith only [outside_le N,spare_nonneg N,ninthSave_nonneg hn,A79N10.deductions_nonneg N,
    A80N10.returned_nn hn,A80N10.otherDebit_nn hn]

theorem retained_budget (hn : threshold ≤ N) (he : Even N) :
    0.335901916808054812928829187 * H N + reimburse N + other9 N +
      9.5094336 * extraErr N + ninthSave N ≤
    0.467065114125469197923951057 * H N + refund N + poolSlack N +
      6.6037733 * extraErr N := by
  unfold refund poolSlack
  linarith only [retained N,R66A10.scale hn he]

private theorem base_count (hn : threshold ≤ N) (he : Even N) :
    0.467065114125469197923951057 * H N - 55.065440500000730654405 * totalErr N -
      18 * (OffDiagonal.count N:ℝ) - (∑ p ∈ pending N, allowance N p) - A81N10.reduced N +
      A81N10.excess N + 18 * shortCount N + A80N06.Early.gain N +
      12.679245 * singleErr N + 9.5094336 * pairErr N +
      6.6037733 * extraErr N + refund N + poolSlack N < 18 * (Article169.D b170 N:ℝ) := by
  have hcost : expense N + A81N10.excess N = (∑ p ∈ pending N, allowance N p) +
      ∑ p ∈ pending N, A81N10.residual N p := by
    rw [expense,A81N10.excess,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    unfold A81N10.residual
    rcases le_total (allowance N p) (deficit N p) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]; ring
    rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]; ring
  have ht := early hn he
  have hc := Article169.A81N10.pooled hn he
  unfold Article169.A79N10.scale at hc
  unfold bandSlack at ht
  unfold refund reimburse ninthSave poolSlack
  linarith only [Article169.A80N10.balance_raw hn,ht,hc,R66A10.scale hn he,
    premium_lower hn he,hcost,P13.hpos (above hn),joint_error hn he,
    A77N10.partition N,A77N10.window_nonneg N,R70A12.marked_le N]

section Hybrid
open A76N09 (main)
open A78N09 (unitCost)
open A81N10 (value testSq switchedMass)
open Next75A09 (block)
open Y15 Quadratic
open private Article169.A81N10.logs Article169.A81N10.inside Article169.A81N10.vnn
  Article169.A81N10.selberg_row Article169.A81N10.switched Article169.A81N10.facts
  Article169.A81N10.cofactor Article169.A81N10.pool_eq from A81N10
open private Article169.A81N19.split_count_le Article169.A81N19.fresh_bound
  Article169.A81N19.splits_nonempty from A81N19
open private Article169.A79N19.overhead Article169.A79N19.overhead_nn from A79N19
variable {r q a b c : ℕ}
local notation "Dₛ" => L17.D
local notation "W" => Selberg.weight
local notation "OH" => Article169.A79N19.overhead
local notation "sw" => Article169.A81N10.switched
local notation "cof" => Article169.A81N10.cofactor

/-- Same quadratic form as A81N10, here on an arbitrary subinterval. -/
def quadratic (N r a b : ℕ) : ℝ :=
  ((b/r - a/r : ℕ):ℝ) / Selberg.G N r (Dₛ N r 1) +
    Selberg.norm N (Dₛ N r 1) r ^ 2 + 1

private theorem test_interval (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) (u v : ℕ) :
    (∑ q ∈ Ioc (u/r) (v/r), value N r q) ≤ quadratic N r u v := by
  have pr := U15.row_prime hr
  have hl := (Article169.A81N10.logs hn hr).1
  have hd := L17.pos hn hr le_rfl hl
  have ht := G18.test_Ioc_error r he hd r (u/r) (v/r) (by
    intro x hx h
    exact (mem_range.mp (mem_filter.mp hx).1).ne
      ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hx).2 pr).mp h))
  have hv : (∑ q ∈ Ioc (u/r) (v/r), value N r q) ≤
      (∑ q ∈ Ioc (u/r) (v/r), testSq N r q) + 1 := by
    let a := (N-1)/r
    have hx : (∑ q ∈ Ioc (u/r) (v/r), if q = a then (1:ℝ) else 0) ≤ 1 := by
      rw [sum_ite_eq']; split <;> norm_num
    refine le_trans ?_ (add_le_add le_rfl hx)
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    have hnon : 0 ≤ testSq N r q := sq_nonneg _
    unfold A81N10.value
    split
    · rename_i h
      have heq : q = a := by
        apply le_antisymm
        · rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]; omega
        · apply Nat.le_of_lt_succ
          rw [Nat.div_lt_iff_lt_mul pr.pos,mul_comm,Nat.mul_succ]; omega
      rw [ite_eq_left heq]
      exact le_add_of_nonneg_left hnon
    exact le_add_of_nonneg_right (by split <;> norm_num)
  unfold quadratic
  exact hv.trans (add_le_add (sub_le_iff_le_add'.mp (le_of_abs_le ht)) le_rfl)

private theorem prime_value (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hq : q.Prime) (hle : r ≤ q) (hpos : 0 < N-r*q)
    (hp : (N-r*q).Prime ∨ ∀ x ∈ primes r, x ≤ Dₛ N r 1 → ¬x ∣ N-r*q) :
    value N r q = 1 := by
  unfold A81N10.value
  split
  · rfl
  rename_i h
  have hl : r < N-r*q := lt_of_not_ge (fun hh ↦ h ⟨hpos,hh⟩)
  have hd := L17.pos hn hr le_rfl (Article169.A81N10.logs hn hr).1
  have heq : W N r (Dₛ N r 1) ∅ = 1 := (Selberg.plan he hd r).unit
  unfold testSq test
  rw [sum_eq_single_of_mem ∅ (empty_mem r hd),ite_eq_left (by simp [hit]),heq,one_pow]
  intro t ht hne
  apply ite_eq_right
  intro hh
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
  have hpm := allowed ht hx
  have hx' := mem_range.mp (mem_filter.mp hpm).1
  have hpr := all_prime ht hx
  rcases hh x hx with hu|hu
  · exact (hx'.trans_le hle).ne ((Nat.prime_dvd_prime_iff_eq hpr hq).mp hu)
  have hdv := (Nat.modEq_iff_dvd' (show r*q ≤ N by omega)).mp hu
  rcases hp with hp|hp
  · exact (hx'.trans hl).ne ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hdv)
  exact hp x hpm (Article169.A81N10.inside ht hx) hdv


private def piece (N r a b : ℕ) := (sw N r).filter fun p ↦ cof N r p ∈ Ioc (a/r) (b/r)
def share (N r a b : ℕ) : ℝ := ∑ p ∈ piece N r a b, value N r (cof N r p)

private theorem share_split (N r : ℕ) (hl : a ≤ c) (hu : c ≤ b) :
    share N r a c + share N r c b = share N r a b := by
  have h : a/r ≤ c/r := Nat.div_le_div_right hl
  have h' : c/r ≤ b/r := Nat.div_le_div_right hu
  simp only [share,piece,sum_filter,← sum_add_distrib,mem_Ioc]
  refine sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> first | ring1 | omega

private theorem share_full (hn : threshold ≤ N) (hr : r ∈ U15.rows N) :
    share N r 0 N = switchedMass N r := by
  unfold share piece
  rw [filter_true_of_mem (fun p hp ↦ show cof N r p ∈ Ioc (0/r) (N/r) by
    rw [Nat.zero_div]; exact (Article169.A81N10.facts hn hr hp).2.2.2.1)]
  rfl

private theorem combined (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) (a b : ℕ) :
    A81N19.amount N r a b + share N r a b ≤ ∑ q ∈ Ioc (a/r) (b/r), value N r q := by
  let S := block N a b r ∪ A81N19.extra N a b r
  have pr := U15.row_prime hr
  have prime (q : ℕ) (hq : q ∈ S) :
      q ∈ Ioc (a/r) (b/r) ∧ q.Prime ∧ value N r q = 1 := by
    rcases mem_union.mp hq with h|h
    · obtain ⟨h,hl,hu⟩ := mem_filter.mp h
      obtain ⟨hm,hlo,_,hp,_⟩ := mem_filter.mp h
      have hq' := (mem_filter.mp hm).2
      refine ⟨?_,hq',prime_value hn he hr hq' hlo.le hp.pos (Or.inl hp)⟩
      rw [mem_Ioc,Nat.div_lt_iff_lt_mul pr.pos,Nat.le_div_iff_mul_le pr.pos,mul_comm q r]
      exact ⟨hl,hu⟩
    obtain ⟨hm,hq',hl,hu,_,_,hp⟩ := mem_filter.mp h
    exact ⟨hm,hq',prime_value hn he hr hq' hl (zero_lt_one.trans hu) (Or.inr hp)⟩
  have hdis : Disjoint (block N a b r) (A81N19.extra N a b r) := disjoint_left.mpr fun q h h' ↦
    (mem_filter.mp h').2.2.2.2.1 (mem_filter.mp (mem_filter.mp h).1).2.2.2.1
  have inj : Set.InjOn (cof N r) (piece N r a b) := by
    intro p hp p' hp' h
    obtain ⟨_,heq,hl,_⟩ := Article169.A81N10.facts hn hr (mem_filter.mp hp).1
    obtain ⟨_,heq',hl',_⟩ := Article169.A81N10.facts hn hr (mem_filter.mp hp').1
    rw [h] at heq
    omega
  have hdis' : Disjoint S ((piece N r a b).image (cof N r)) := by
    refine disjoint_left.mpr fun q h h' ↦ ?_
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h'
    exact (Article169.A81N10.facts hn hr (mem_filter.mp hp).1).2.2.2.2 (prime _ h).2.1
  have hs : S ∪ (piece N r a b).image (cof N r) ⊆ Ioc (a/r) (b/r) := by
    intro q h
    rcases mem_union.mp h with h|h
    · exact (prime _ h).1
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hp).2
  have h := sum_le_sum_of_subset_of_nonneg (f:=value N r) hs (fun _ _ _ ↦ Article169.A81N10.vnn _ _ _)
  have hu : (∑ q ∈ S, value N r q) = ((block N a b r).card:ℝ) + (A81N19.extra N a b r).card := by
    rw [sum_congr rfl (fun q hq ↦ (prime q hq).2.2),sum_const,nsmul_eq_mul,mul_one,
      card_union_of_disjoint hdis,Nat.cast_add]
  rw [sum_union hdis',hu,sum_image inj] at h
  exact h

/-- An interval can be bought with the exact quadratic price, including
composite cofactors, or separately using the new prime price. -/
def leaf (N r a b : ℕ) := min (quadratic N r a b)
    (A81N19.fresh N r a b + (OH N r + 1) - A81N19.refund N r a b + share N r a b)

def tree (N r : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, a, b => leaf N r a b
  | d+1, a, b => min (leaf N r a b)
      ((Icc a (max a b)).inf' (Article169.A81N19.splits_nonempty a b)
        (fun c => tree N r d a c + tree N r d c b))

private theorem leaf_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hab : a ≤ b) (hb : b ≤ N) :
    A81N19.amount N r a b + share N r a b ≤ leaf N r a b := by
  refine le_min ((combined hn he hr a b).trans (test_interval hn he hr a b)) ?_
  linarith only [Article169.A81N19.fresh_bound hn he hr hab hb]

theorem tree_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (d : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    A81N19.amount N r a b + share N r a b ≤ tree N r d a b := by
  induction d generalizing a b with
  | zero => exact leaf_bound hn he hr hab hb
  | succ d ih =>
    rw [tree]
    refine le_min (leaf_bound hn he hr hab hb) ?_
    apply Finset.le_inf'
    intro c hc
    obtain ⟨hl,hu⟩ := mem_Icc.mp hc
    rw [max_eq_right hab] at hu
    linarith only [Article169.A81N19.split_count_le (N:=N) (r:=r) hl hu,
      share_split N r hl hu,ih hl (hu.trans hb),ih hu hb]

/-- The full tree retains all the R81 cuts. Overhead is paid at
actual leaves only, including when the two methods are interlaced. -/
theorem tree_le (hn : threshold ≤ N) (r d : ℕ) (hab : a ≤ b) :
    tree N r d a b + A81N19.refund N r a b ≤
      A81N19.plan N r d a b + (2:ℝ)^d * (OH N r + 1) + share N r a b := by
  have stop (a b : ℕ) :
      leaf N r a b ≤ A81N19.fresh N r a b + (OH N r + 1) - A81N19.refund N r a b + share N r a b :=
    min_le_right _ _
  induction d generalizing a b with
  | zero =>
    rw [tree,A81N19.plan,pow_zero,one_mul]
    linarith only [stop a b]
  | succ d ih =>
    rw [A81N19.plan,← sub_le_iff_le_add,← sub_le_iff_le_add]
    refine le_min ?_ ?_
    · have hs : tree N r (d+1) a b ≤ leaf N r a b := by rw [tree]; exact min_le_left _ _
      have hh := mul_le_mul_of_nonneg_right
        (one_le_pow₀ (n:=d+1) (by norm_num : (1:ℝ) ≤ 2))
        (add_nonneg (Article169.A79N19.overhead_nn hn r) zero_le_one)
      linarith only [stop a b,hs,hh]
    apply Finset.le_inf'
    intro c hc
    obtain ⟨hl,hu⟩ := mem_Icc.mp hc
    rw [max_eq_right hab] at hu
    have hm : tree N r (d+1) a b ≤ tree N r d a c + tree N r d c b := by
      rw [tree]
      exact (min_le_right _ _).trans (Finset.inf'_le _ hc)
    have heq : A81N19.refund N r a c + A81N19.refund N r c b = A81N19.refund N r a b := by
      unfold A81N19.refund A77N09.proportion
      ring
    rw [pow_succ]
    linarith only [ih hl,ih hu,hm,heq,share_split N r hl hu]

def cost (N : ℕ) := 18 * (∑ r ∈ main N,
    min (A78N09.eta * unitCost N r + A78N09.loss N r) (tree N r 192 0 N)) +
      36 * (H N / 10^150)

open private Article169.A77N09.portion_nn from A77N09
open private Article169.A78N09.unit_nn from A78N09

theorem cost_le (hn : threshold ≤ N) : cost N ≤ jointCost N := by
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun r hr ↦ ?_) (by norm_num : (0:ℝ) ≤ 18)) le_rfl
  have hr' : r ∈ U15.rows N := (mem_filter.mp hr).1
  refine min_le_min le_rfl ?_
  have hf : 0 ≤ A81N19.refund N r 0 N := by
    refine mul_nonneg (by norm_num [A81N19.discount,A81N19.price81,A79N19.factor79]) ?_
    exact mul_nonneg (Article169.A77N09.portion_nn N (max_le_max_left _ (Nat.zero_le N)))
      (Article169.A78N09.unit_nn hn r)
  have ht := tree_le hn r 192 (Nat.zero_le N)
  rw [share_full hn hr'] at ht
  unfold A81N10.primeQuote
  linarith only [ht,hf,A81N19.plan_le N r 192 0 N]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    18 * ((OffDiagonal.count N:ℝ) + A81N19.survivors N) + (∑ p ∈ pending N, allowance N p) ≤
      cost N := by
  have h (r : ℕ) (hr : r ∈ main N) :
      ((Q16.Q N r).card:ℝ) + (A81N19.extra N 0 N r).card + switchedMass N r ≤
        min (A78N09.eta * unitCost N r + A78N09.loss N r) (tree N r 192 0 N) := by
    have hr' : r ∈ U15.rows N := (mem_filter.mp hr).1
    have eq : block N 0 N r = Q16.Q N r := by
      refine filter_true_of_mem fun q hq => ?_
      exact ⟨Nat.mul_pos (U15.row_prime hr').pos (mem_filter.mp (mem_filter.mp hq).1).2.pos,
        (mem_filter.mp hq).2.2.1.le⟩
    have hx := combined hn he hr' 0 N
    have hy := tree_bound hn he hr' 192 (Nat.zero_le N) le_rfl
    rw [A81N19.amount,eq,share_full hn hr',Nat.zero_div] at hx
    rw [A81N19.amount,eq,share_full hn hr'] at hy
    exact le_min (hx.trans (Article169.A81N10.selberg_row hn he hr')) hy
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib] at hs
  have hu := A76N09.covered hn
  unfold A76N09.pairs at hu
  rw [Article169.A81N10.pool_eq]
  unfold cost A81N19.survivors
  linarith only [hs,hu]

open private Article169.A79N19.overhead_sum from A79N19

/-- The adaptive cost also admits the signed price from A81N19,
before using any gain from switching methods on individual subintervals. -/
theorem signed_cost (hn : threshold ≤ N) :
    cost N + 18 * (∑ r ∈ main N, A81N19.refund N r 0 N) ≤
      94.561891356336647356425288876525556141 * H N +
        18 * A81N19.net81 N + ∑ p ∈ pending N, allowance N p := by
  have ht : (∑ r ∈ main N, unitCost N r) ≤
      0.65667980108567116219739783942031628 * H N := by
    rw [show (∑ r ∈ main N, unitCost N r) = H N * A76N09.cost N (main N) by
      rw [A76N09.cost,mul_sum]; rfl,mul_comm]
    exact mul_le_mul_of_nonneg_right (A80N19.one_interval hn) (P13.hpos (above hn)).le
  have hcard : ((main N).card:ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card (show main N ⊆ U15.rows N from filter_subset _ _))).trans
      (Quadratic.rows_card hn)
  have hp (r : ℕ) (hr : r ∈ main N) :
      min (A78N09.eta * unitCost N r + A78N09.loss N r) (tree N r 192 0 N) +
        A81N19.refund N r 0 N ≤
      A81N19.plan N r 192 0 N + (2:ℝ)^192 * (OH N r + 1) + switchedMass N r := by
    have h := tree_le hn r 192 (Nat.zero_le N)
    rw [share_full hn (show r ∈ U15.rows N from (mem_filter.mp hr).1)] at h
    exact (add_le_add (min_le_right _ _) le_rfl).trans h
  have hs := sum_le_sum hp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,
    sum_const,nsmul_eq_mul,mul_one] at hs
  rw [cost,Article169.A81N10.pool_eq,A81N19.net81,sum_sub_distrib,← mul_sum]
  unfold A79N19.factor79
  linarith only [hs,ht,hcard,Article169.A79N19.overhead_sum hn,P13.hpos (above hn)]

end Hybrid

/-- Combining the additional mixed mass with local switching.
The nonnegative returns are separate from the remaining two costs. -/
theorem marked (hn : threshold ≤ N) (he : Even N) :
    0.467065114125469197923951057 * H N - 55.065440500000730654405 * totalErr N -
      cost N - A81N10.reduced N + A81N10.excess N + 18 * A81N19.survivors N +
      18 * shortCount N + A80N06.Early.gain N +
      12.679245 * singleErr N + 9.5094336 * pairErr N +
      6.6037733 * extraErr N + refund N + poolSlack N < 18 * (Article169.D b170 N:ℝ) := by
  linarith only [base_count hn he,joint hn he]

/-- Same band split as A81N10.count, retaining the short count and the debit. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    0.467065114125469197923951057 * H N - 55.065440500000730654405 * totalErr N -
      cost N - (∑ p ∈ openRows N \ A81N10.bandRows N, A81N10.residual N p) -
      (∑ p ∈ A81N10.bandRows N, A81N10.rate N p) +
      (∑ p ∈ A81N10.bandRows N, B76N10.debit N p) +
      A81N10.excess N + 18 * A81N19.survivors N + 18 * shortCount N +
      A80N06.Early.gain N + 12.679245 * singleErr N + 9.5094336 * pairErr N +
      6.6037733 * extraErr N + refund N + poolSlack N < 18 * (Article169.D b170 N:ℝ) := by
  linarith only [marked hn he,A81N10.band_total hn he]

#print axioms retained_budget
/-- The numerical test with no unidentified positive returns needed. -/
theorem net (hn : threshold ≤ N) (he : Even N) :
    0.467065114125469197923951057 * H N - 55.065440500000730654405 * totalErr N -
      cost N - A81N10.reduced N + 18 * shortCount N < 18 * (Article169.D b170 N:ℝ) := by
  have hx : 0 ≤ A81N10.excess N := sum_nonneg fun _ _ ↦ le_max_left _ _
  have hv : 0 ≤ A81N19.survivors N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ extraErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [marked hn he,hx,hv,hs,hp,hm,refund_nonneg hn,poolSlack_nonneg hn he,
    A80N06.Early.gain_nonneg hn he]

#print axioms net
#print axioms poolSlack_nonneg
#print axioms signed_cost
#print axioms joint_error
#print axioms premium_lower
#print axioms refund_nonneg
#print axioms tree_bound
#print axioms tree_le
#print axioms cost_le
#print axioms joint
#print axioms marked
#print axioms count

end Article169.B81N10
