import A99N09
import A99N13
import A99N03

/-! Count both orientations of a mixed edge, including its non-stopping
endpoint. Keep the resulting ticket floor separate from the pooled sum. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A100N09
open Finset Real Sift Charge55 Angle Tables Pricing
open A93N08 (factors)
open A94N08 (tickets short)
open A99N09 (singles)
open B95N08 (returns)
open B90N09 (box)
open A90N09.Joint (payment weight radius)
open A90N09.Coupled (band)
variable {N : ℕ} {x : ℕ × ℕ}
attribute [local irreducible] Mertens52.start Mertens52.eps

/-- Count also the reverse orientation when only one endpoint stops. -/
private theorem orientations (S A : Finset ℕ) (W : Finset (Finset ℕ)) (sub : S ⊆ A)
    (extn : ∀ a ∈ S, ∀ b ∈ A, b ≠ a → ({a,b} : Finset ℕ) ∈ W) :
    S.card * (A.card - 1) + S.card * (A.card - S.card) ≤ 2 * W.card := by
  let F := S.sigma fun q ↦ A.erase q
  let G := (A \ S).sigma fun _ ↦ S
  have hf : F.card = S.card * (A.card - 1) := by
    unfold F
    rw [card_sigma]
    calc
      _ = ∑ _q ∈ S, (A.card - 1) := sum_congr rfl fun q hq ↦ card_erase_of_mem (sub hq)
      _ = _ := by simp
  have hg : G.card = S.card * (A.card - S.card) := by
    unfold G
    rw [card_sigma,sum_const,smul_eq_mul,card_sdiff_of_subset sub,Nat.mul_comm]
  have hd : Disjoint F G := disjoint_left.mpr fun _ ha hb ↦
    (mem_sdiff.mp (mem_sigma.mp hb).1).2 (mem_sigma.mp ha).1
  have hit (a b : ℕ) (h : (⟨a,b⟩ : Σ _ : ℕ, ℕ) ∈ F ∪ G) :
      b ≠ a ∧ ({a,b} : Finset ℕ) ∈ W := by
    rcases mem_union.mp h with h|h
    · obtain ⟨ha,hb⟩ := mem_sigma.mp h
      obtain ⟨hne,hb⟩ := mem_erase.mp hb
      exact ⟨hne,extn a ha b hb hne⟩
    · obtain ⟨ha,hb⟩ := mem_sigma.mp h
      obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
      have hne : b ≠ a := fun e ↦ hn (e ▸ (show b ∈ S from hb))
      exact ⟨hne,by rw [Finset.pair_comm]; exact extn b hb a ha hne.symm⟩
  let f : (Σ _ : ℕ, ℕ) → Finset ℕ × Bool := fun z ↦ ({z.1,z.2},decide (z.1 < z.2))
  have hi : Set.InjOn f ↑(F ∪ G) := by
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    have hp : ({a,b} : Finset ℕ) = {c,d} := congrArg Prod.fst he
    have ho : decide (a<b) = decide (c<d) := congrArg Prod.snd he
    have hor : a<b ↔ c<d := by simpa using ho
    have ha : a = c ∨ a = d := by
      simpa using (show a ∈ ({c,d} : Finset ℕ) by rw [← hp]; simp)
    have hb : b = c ∨ b = d := by
      simpa using (show b ∈ ({c,d} : Finset ℕ) by rw [← hp]; simp)
    have hne := (hit a b hx).1
    have e₁ : a = c := by omega
    have e₂ : b = d := by omega
    rw [e₁,e₂]
  have hsub : (F ∪ G).image f ⊆ W ×ˢ (univ : Finset Bool) := by
    intro z hz
    obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(hit a b he).2,mem_univ _⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn hi,card_union_of_disjoint hd,hf,hg,card_product,
    show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm _ 2] at hc
  exact hc

def cross (N : ℕ) (x : ℕ × ℕ) :=
  (singles N x).card * ((factors N x).card - 1 - (singles N x).card)

theorem incidence (N : ℕ) (x : ℕ × ℕ) :
    (singles N x).card * ((factors N x).card - 2) + cross N x ≤ 2 * (short N x).card := by
  by_cases hc : cross N x = 0
  · rw [hc,add_zero]
    exact A99N09.incidence N x
  unfold cross
  by_cases h : (factors N x).Nonempty
  · let p := (factors N x).min' h
    let A := (factors N x).erase p
    simp only [singles,returns,short,dite_eq_left h]
    by_cases hw : Mertens52.start ≤ (factors N x).min' h
    case neg => simp [hw]
    simp only [ite_eq_left hw]
    let S := (factors N x).filter fun q ↦ ({q} : Finset ℕ) ∈ B95N08.stops (radius N) (factors N x) p
    have sub (q : ℕ) (hq : q ∈ S) :
        q ∈ A ∧ radius N ≤ (q:ℝ)*p^3 := by
      obtain ⟨hs,_,_,he⟩ := mem_filter.mp (mem_filter.mp hq).2
      exact ⟨singleton_subset_iff.mp (mem_powerset.mp hs),by simpa using he⟩
    have ha : A.card = (factors N x).card - 1 := card_erase_of_mem (min'_mem _ h)
    have ha' : A.card - 1 = (factors N x).card - 2 := by rw [ha,Nat.sub_sub]
    rw [← ha',← ha]
    apply orientations S A _ (fun q hq ↦ (sub q hq).1)
    intro a ha b hb hne
    obtain ⟨ha,hr⟩ := sub a ha
    have hb1 : 1 ≤ (b:ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_erase.mp hb).2).one_lt.le
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · exact insert_subset ha (singleton_subset_iff.mpr hb)
    · simp [hne.symm]
    · rw [prod_insert (by simp [hne.symm]),prod_singleton]
      exact hr.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
        (Nat.cast_nonneg a) hb1) (by positivity))
  · simp [singles,not_nonempty_iff_eq_empty.mp h]

/-- The two slack terms are independent of the switched box. -/
def surplus (N : ℕ) :=
  5.8856815 * (A78N06.tripleSlack N -
    (0.000002584897947360355012634996682 * H N + 0.000002584902849357770109785636326987365003318 * (H N/log N))) +
  (A86N17.splitSaving N - 15.5470187 *
    (1.000490956526988869210709429622e-7 * H N + 1.000539976525988329234182440752789290570378e-7 * (H N/log N)))

open Duo55 (early)
open A92N11 (main rad err)
open private Article169.BN17.first_sub from Route58.N17

def drift (N : ℕ) (t : Finset ℕ) :=
  V04.restricted N ordinary (fun _ ↦ 1) (modulus t) - main N t

def reserve (N : ℕ) (T : Finset (Finset ℕ)) :=
  4.902e-12 * H N - ∑ t ∈ T, drift N t

/-- A subfamily keeps all the variation off its support as well as the
one-sided difference on its own support. -/
theorem reserve_lower (hn : threshold ≤ N) (he : Even N)
    {T : Finset (Finset ℕ)} (ht : T ⊆ (early N).powersetCard 3) :
    (∑ t ∈ (early N).powersetCard 3 \ T, err N t) +
      (∑ t ∈ T, (err N t - drift N t)) ≤ reserve N T := by
  unfold reserve
  rw [sum_sub_distrib,← add_sub_assoc,sum_sdiff ht]
  exact sub_le_sub (A92N11.error hn he) le_rfl

theorem reserve_nn (hn : threshold ≤ N) (he : Even N)
    {T : Finset (Finset ℕ)} (ht : T ⊆ (early N).powersetCard 3) :
    0 ≤ reserve N T := by
  refine le_trans (add_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)
    (sum_nonneg fun t _ ↦ sub_nonneg.mpr ?_)) (reserve_lower hn he ht)
  exact (sub_le_sub (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus t) (rad N t)).2 (le_refl (main N t))).trans (le_abs_self _)

def recovered (N : ℕ) :=
  5.8856815 * (reserve N ((early N).powersetCard 3) + Next75A17.tripleErr N) +
  15.5470187 * (reserve N ((J12a.band N 0).powersetCard 3) + Next75A17.pureErr N) +
  2.8441388 * (Next75A17.tripleErr N - Next75A17.pureErr N)

theorem recovered_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ recovered N := by
  have hs : (J12a.band N 0).powersetCard 3 ⊆ (early N).powersetCard 3 := by
    intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨hs.trans (Article169.BN17.first_sub N),hc⟩
  have h₁ := reserve_nn hn he (Subset.refl ((early N).powersetCard 3))
  have h₂ := reserve_nn hn he hs
  obtain ⟨hx,hy⟩ := Next75A17.pure_bounds hn he
  have hz : 0 ≤ Next75A17.pureErr N := (le_max_left _ _).trans hx
  unfold recovered
  linarith only [h₁,h₂,hz,hy]

theorem recovered_le (hn : threshold ≤ N) (he : Even N) : recovered N ≤ surplus N := by
  unfold recovered reserve drift surplus A78N06.tripleSlack A86N17.splitSaving Next75A17.cap
  rw [BG17.moments_eq hn,Base58.triples,BM17.anchor_eq]
  simp only [sum_sub_distrib]
  linarith only [A99N03.main_bound hn he,A93N03.first_bound hn he,D89N01.Density.base_tight hn he]

theorem surplus_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ surplus N :=
  (recovered_nn hn he).trans (recovered_le hn he)

theorem signed (hn : threshold ≤ N) (he : Even N) :
    66.84211693900028191488661572914159806873979314 * H N +
    66.84211693921717265849755947684780403701065154193126020686 * (H N / log N) +
    11.6595771 * A78N17.plus00 N + Rows94.retained N +
    A99N13.diagonal N + surplus N < Budget64.S N := by
  have h := A97N03.ledger hn he
  unfold A86N17.saved at h
  unfold A99N13.diagonal A94N09.scale Rows94.retained surplus
  linarith only [h]

theorem positive (hn : threshold ≤ N) (he : Even N) :
    66.84211693900028191488661572914159806873979314 * H N < Budget64.S N := by
  linarith only [signed hn he,Rows94.retained_nn hn,A78N17.plus_nonneg N,
    surplus_nn hn he,A99N13.diagonal_pos hn he,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.5280156850489073444785081 ∧ Budget64.rowFee N < 1.5280156850489073444785081 ∧
    66.84211693900028191488661572914159806873979314 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  have hp := P13.hpos (above hn)
  have hf : Budget64.rowFee N < 1.5280156850489073444785081 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hf.le,hf,positive hn he⟩

/-- Each edge is charged once, and every longer ticket remains. -/
def due (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  (((singles N x).card * ((factors N x).card - 2) + cross N x : ℕ) : ℝ) / 2 +
    (((tickets N x).card : ℝ) - (short N x).card)

def pressure (N : ℕ) : ℝ := ∑ x ∈ box N, due N x

theorem row (hn : threshold ≤ N) (hx : x ∈ box N) :
    0 ≤ due N x ∧ due N x ≤ payment N (weight N) x - B90N03.test N x := by
  have hs : ((short N x).card:ℝ) ≤ (tickets N x).card := by
    rw [A94N08.short_eq hn]
    exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  rw [A94N08.pointwise hn hx]
  unfold due
  refine ⟨add_nonneg (by positivity) (sub_nonneg.mpr hs),?_⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr (incidence N x)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h]

theorem pressure_bounds (hn : threshold ≤ N) :
    0 ≤ pressure N ∧ pressure N ≤ B90N03.unused N := by
  refine ⟨sum_nonneg fun _ hx ↦ (row hn hx).1,?_⟩
  have h := sum_le_sum (s:=box N) fun x hx ↦ (row hn hx).2
  rw [sum_sub_distrib] at h
  change pressure N ≤ A95N08.gross N - B90N09.mass N at h
  rw [A95N08.gross_eq hn,add_sub_cancel_left] at h
  exact h

def floorModel (N : ℕ) :=
  (B90N03.Lower.mass N - 1/10^12 * CN N / log N) * (box N).card

/-- Upper and lower stops compete for a single width. -/
theorem joint_cap (hn : threshold ≤ N) (he : Even N) :
    pressure N + (∑ x ∈ box N, ((returns N x).card:ℝ)) +
      B95N09.edgeSaving N + B95N09.stripBonus N + floorModel N <
      5.706844817370738595393040715321582 * H N + H N / 10^241 := by
  have hs : band N ⊆ Annulus94.support N :=
    Annulus94.support_sub hn (by norm_num [A90N09.edge])
  have hb := A88N05.band_above hn (show 0.166633 ≤ A90N09.edge by norm_num [A90N09.edge])
  have hl := (abs_le.mp (Annulus94.lower_approx hn he hs hs hb)).1
  change -((1/10^12 * CN N / log N) * (box N).card + H N / 10^241) ≤
      (∑ x ∈ box N, Annulus94.pay N false x) - B90N03.Lower.mass N * (box N).card at hl
  have hu := sum_congr (s₁:=box N) rfl fun x hx ↦ A99N09.low_exact hn hx
  rw [sum_add_distrib] at hu
  change (∑ x ∈ box N, Annulus94.pay N false x) +
      (∑ x ∈ box N, ((returns N x).card:ℝ)) = B90N09.mass N at hu
  unfold floorModel
  linarith only [hu,hl,(pressure_bounds hn).2,B95N09.mass_split hn he]

/-- All credits other than the diagonal and the measured ticket count. -/
def baseCredit (N : ℕ) :=
  J07a.credit N + V17.saving N + R70A11.refund N +
    A94N13.prices N (A94N13.slack N) +
    0.7924528 * (A94N13.lastErr N + A94N13.negative N) +
    A99N13.localGain N + A99N13.budgetGain N +
    18 * (((A95N02.far N).card:ℝ) + (A93N10.hits N).card) +
    9 * (((A95N02.other N).card:ℝ) + B90N03.falsePlus N + B95N09.edgeSaving N)

/-- Use the signed AP estimate once and the two-row count once. -/
theorem actual_upper (hn : threshold ≤ N) (he : Even N) :
    Budget64.S N + baseCredit N + 9 * (B90N03.unused N + B95N09.stripBonus N) <
    52.708422450540710358537366437894239 * H N + 18 * (D b170 N:ℝ) + Rows93.ranks N := by
  have h := J07a.pooled_upper N
  change (Budget64.S N + J07a.credit N - loss N (W N)) / 18 - (B b170 N:ℝ) ≤ _ at h
  have ht := V17.total_bound hn
  rw [A94N13.total_eq,A94N13.fees] at ht
  unfold baseCredit
  linarith only [h,ht,A99N13.fees hn he,B95N09.mass_split hn he,
    A95N02.account hn,A93N10.bad_exact hn,(A93N10.defect_bounds hn).2,P13.hpos (above hn)]

/-- Replace the measured excess by its forced, explicitly counted part.
The cross term in pressure has coefficient 9/2 in this inequality. -/
theorem incidence_upper (hn : threshold ≤ N) (he : Even N) :
    Budget64.S N + baseCredit N + 9 * (pressure N + B95N09.stripBonus N) <
    52.708422450540710358537366437894239 * H N + 18 * (D b170 N:ℝ) + Rows93.ranks N := by
  linarith only [actual_upper hn he,(pressure_bounds hn).2]

def extra (N : ℕ) := surplus N + 9 * B95N09.stripBonus N +
    (66.84211693921717265849755947684780403701065154193126020686 - 66.842115437247089287) * (H N / log N)

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  have hs : 0 ≤ B95N09.stripBonus N := le_max_left _ _
  unfold extra
  exact add_nonneg (add_nonneg (surplus_nn hn he) (by positivity))
    (mul_nonneg (by norm_num) (div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)))

/-- Retain all the R99 rank credits and the simultaneous excess.
Pressure is already contained in the unused term of the R99 credit. -/
theorem rank3 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (13.07837023597689092506444443514637348298779314 * H N +
      A98N14.credit N + A99N13.gain N + extra N -
      A99N13.tailDebt N - reduced N (charge N) 3) / 18 < (D b170 N:ℝ) := by
  have hu := actual_upper hn he
  rw [A99N13.rank_eq] at hu
  unfold baseCredit at hu
  unfold A98N14.credit A98N14.returned B95N09.refund A99N13.gain extra
  linarith only [hu,signed hn he]

/-- The signed lower bound after pooling, including both measured reserves. -/
def floorS (N : ℕ) :=
  66.84211693900028191488661572914159806873979314 * H N +
  66.84211693921717265849755947684780403701065154193126020686 * (H N / log N) +
  11.6595771 * A78N17.plus00 N + Rows94.retained N + A99N13.diagonal N + recovered N

theorem pooled (hn : threshold ≤ N) (he : Even N) :
    floorS N < Budget64.S N ∧
    Joint.Pooled N ((R - floorS N / H N) / 18) ∧
    Budget64.rowFee N < (R - floorS N / H N) / 18 := by
  have hs : floorS N < Budget64.S N := by
    unfold floorS
    linarith only [signed hn he,recovered_le hn he]
  have hf : Budget64.rowFee N < (R - floorS N / H N) / 18 := by
    unfold Budget64.rowFee
    exact div_lt_div_of_pos_right
      (sub_lt_sub_left (div_lt_div_of_pos_right hs (P13.hpos (above hn))) R) (by norm_num)
  exact ⟨hs,(Budget64.exact_rows hn _).mpr hf.le,hf⟩

/-- A failure at the requested coefficient forces a strict upper bound
on the combined incidence and signed reserves, in terms of actual ranks. -/
theorem failure_cap (hn : threshold ≤ N) (he : Even N)
    (hf : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    floorS N + baseCredit N + 9 * (pressure N + B95N09.stripBonus N) <
    52.708484357184710358537366437894239 * H N + Rows93.ranks N := by
  linarith only [hf,incidence_upper hn he,(pooled hn he).1]

end Article169.A100N09
