import Close78
import A78N18

/-! Quantitative recovery on nonfree rows and a common distribution estimate
for upper and lower tests in the signed balance. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 26000000
open scoped Classical
namespace Article169.A79N18
open Finset Real Sift BQ16 Base57 Charge55 Filter Balance78
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.R70A15.budget from R70A15
open private Article169.A78N18.loss Article169.A78N18.actual011 Article169.A78N18.actual012
  Article169.A78N18.family Article169.A78N18.incl from A78N18
open private Article169.Next75A19.marked Article169.Next75A19.subset from Next75A19
local notation "s11" => Article169.Next75A19.marked
local notation "s12" => Article169.A78N18.family
local notation "lossL" => Article169.A78N18.loss
variable {N p : ℕ}

/-- The part of the fee (in thousandths) that can still be collected
after the quartic correction. -/
def keep (k : ℕ) : ℕ :=
  [0,821,642,463,298,131,0,0,936,1000,1000,1000].getD k 0

theorem tariff : ∀ k x y : Fin 12, 100*k.val + 120*(x.val+y.val) ≤ 1148 →
    18590000 * (k.val * x.val.choose 2) + 15545000 * (k.val * (x.val*y.val)) +
      12500000 * (k.val * y.val.choose 2) + 126 * (keep k.val * units x.val y.val) ≤
      126000 * (if k.val ≠ 0 then units x.val y.val else 0) + 2028000 * k.val.choose 4 := by
  decide +kernel

def collected (N : ℕ) := ∑ p ∈ A78N18.anchored N, Balance78.fee N p
def reserve (N : ℕ) := ∑ p ∈ V20.survivors N, (keep (countAt N p 0):ℝ) * Balance78.fee N p / 1000
def untouched (N : ℕ) :=
  (∑ p ∈ (V20.survivors N \ Unified77.free N) \ A78N18.anchored N, Balance78.fee N p) +
  ∑ p ∈ Unified77.free N, max (-Balance78.weight N p) 0

theorem split (N : ℕ) : rebate N = collected N + untouched N := by
  rw [untouched,sum_sdiff_eq_sub (A78N18.sub N),rebate,collected]
  ring

theorem untouched_nn (N : ℕ) : 0 ≤ untouched N :=
  add_nonneg (sum_nonneg fun _ _ => by unfold Balance78.fee; positivity)
    (sum_nonneg fun _ _ => le_max_right _ _)

theorem reserve_nn (N : ℕ) : 0 ≤ reserve N :=
  sum_nonneg fun _ _ => by unfold Balance78.fee; positivity

private theorem capacity (hp : p ∈ V20.survivors N) :
    100*countAt N p 0 + 120*(countAt N p 1+countAt N p 2) ≤ 1148 := by
  have h := Article169.R70A15.budget hp
  rw [Article169.BQ16.side_eq hp] at h
  exact h

theorem moments (N : ℕ) :
    (1859/126000) * Fine66.tri N 0 1 + (3109/252000) * A78N18.mixed N +
      (5/504) * Fine66.tri N 0 2 + reserve N ≤ collected N + (169/105000) * Quartic70.fourth N := by
  rw [collected,A78N18.anchored,sum_filter]
  simp only [Fine66.tri,A78N18.mixed,Quartic70.fourth,reserve,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := capacity hp
  have hc := tariff ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ h
  have hh := (Nat.cast_le (α := ℝ)).mpr hc
  dsimp only at hh
  push_cast at hh
  unfold Balance78.fee
  change _ ≤ _ + (169/105000) * ((countAt N p 0).choose 4:ℝ)
  by_cases hk : countAt N p 0 ≠ 0
  · rw [ite_eq_left hk] at hh ⊢
    linarith only [hh]
  rw [ite_eq_right hk] at hh ⊢
  linarith only [hh]

/-- A second bound with no fourth moment or fourth-order error term. -/
theorem linear (N : ℕ) :
    (169/18000) * Fine66.tri N 0 1 + (7/900) * A78N18.mixed N +
      (37/6000) * Fine66.tri N 0 2 ≤ collected N := by
  rw [collected,A78N18.anchored,sum_filter]
  simp only [Fine66.tri,A78N18.mixed,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := capacity hp
  by_cases hk : countAt N p 0 ≠ 0
  · rw [ite_eq_left hk]
    by_cases hx : 2 ≤ countAt N p 1 + countAt N p 2
    · have hk' : (countAt N p 0:ℝ) ≤ 9 := by
        exact_mod_cast (show countAt N p 0 ≤ 9 by omega)
      have hh := mul_le_mul_of_nonneg_right hk' (show 0 ≤ Balance78.fee N p by unfold Balance78.fee; positivity)
      unfold Balance78.fee units at hh ⊢
      push_cast at hh ⊢
      linarith only [hh,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) (countAt N p 0))
          (Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3))]
    have h1 := Nat.choose_eq_zero_of_lt (show countAt N p 1 < 2 by omega)
    have h2 := Nat.choose_eq_zero_of_lt (show countAt N p 2 < 2 by omega)
    have hh : (countAt N p 1:ℝ) * countAt N p 2 = 0 := by
      exact_mod_cast (Nat.mul_eq_zero.mpr (show countAt N p 1 = 0 ∨ countAt N p 2 = 0 by omega))
    simp only [h1,h2,hh,Nat.cast_zero,mul_zero,add_zero]
    unfold Balance78.fee
    positivity
  simp [not_ne_iff.mp hk]

def extra (N : ℕ) := reserve N + (5/504) * Fine66.tri N 0 2 + untouched N

theorem extra_nn (N : ℕ) : 0 ≤ extra N :=
  add_nonneg (add_nonneg (reserve_nn N) (mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) (untouched_nn N)

#print axioms moments
#print axioms linear

/-- The lower and upper sieve tests can be selected independently for
each unordered set. Bounding their maximum spends just one discrepancy. -/
def worst (N : ℕ) (t : Finset ℕ) :=
  max (BG08.loss N (BE07.radius N) t) (BG17.err N t)

def chargeSet (N : ℕ) (S : Finset (Finset ℕ)) := ∑ t ∈ S, worst N t

private theorem worst_nn (N : ℕ) (t : Finset ℕ) : 0 ≤ worst N t :=
  le_trans (abs_nonneg _) (le_max_right _ _)

private theorem charge_mono (N : ℕ) {S T : Finset (Finset ℕ)} (h : S ⊆ T) :
    chargeSet N S ≤ chargeSet N T :=
  sum_le_sum_of_subset_of_nonneg h (fun t _ _ => worst_nn N t)

open A78N17 (singleCost)
open Duo55
open private Article169.A77N04.tailFee Article169.A77N04.tail_nn
  Article169.A77N04.innerRows Article169.A77N04.cell
  Article169.A77N04.cell_key Article169.A77N04.cell_sum Article169.A77N04.support
  Article169.A77N04.up Article169.A77N04.levy Article169.A77N04.mixed
  Article169.A77N04.two Article169.A77N04.three from A77N04
open private Article169.R66A14.ids Article169.R66A14.idx from R66A14
open private Article169.BE15.level_lt from Route56.E15
open private Article169.Next75A17.fee from Next75A17
section Joint
open Duo55 Kernel53 Scheme53 Ideal53
open private Article169.BG17.fits from Route57.G17
local notation "labels" => Article169.R66A14.ids
open private Article169.Next75A17.outside from Next75A17
open private Article169.Cut70.extends_dvd from Cut70
open Ux17

/-- Each progression has exactly one large-prime set. Its small-prime
part may be sifted at a different cutoff on each such set. -/
def key (N m : ℕ) := m.primeFactors.filter fun q => ordinary ≤ V04.size N q
def bucket (N : ℕ) (t : Finset ℕ) :=
  ∑ m ∈ R70A12.marked N with key N m = t, |Ux17.E N m|
def fourthBudget (N : ℕ) := ∑ t ∈ Quartic70.window N, bucket N t

theorem bucket_nn (N : ℕ) (t : Finset ℕ) : 0 ≤ bucket N t :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem fourth_nn (N : ℕ) : 0 ≤ fourthBudget N :=
  sum_nonneg fun _ _ => bucket_nn _ _

theorem buckets (N : ℕ) (S : Finset (Finset ℕ)) :
    (∑ t ∈ S, bucket N t) ≤ R70A12.markedErr N := by
  unfold bucket R70A12.markedErr
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _

theorem test_bucket (hn : threshold ≤ N) {t : Finset ℕ} (hne : 0 < t.card)
    (hs : ∃ l, t ∈ eligible N l) {c D B : ℝ} (ho : 0 < c) (hc : c ≤ ordinary)
    (hu : (modulus t:ℝ) * level N c D ≤ (N:ℝ)^(0.499899:ℝ))
    (up : Bool) (hb : |T04.beta up N c D| ≤ B) :
    |test up N (modulus t) c D (realAP N) - price up N (modulus t) c D (T09.X N)| ≤
      (1+B) * bucket N t := by
  obtain ⟨l,ht⟩ := hs
  let P := (modulus (small N c)).divisors
  let w := Kernel53.coeff up N c D
  let R := P.filter fun q => w q ≠ 0
  let F := fun q => modulus t * q
  let S := (R70A12.marked N).filter fun m => key N m = t
  have hm (q : ℕ) (hq : q ∣ modulus (small N ordinary))
      (hq' : (F q:ℝ) ≤ (N:ℝ)^(0.4999:ℝ)) : F q ∈ S :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨T02.modulus_mul_pos ht hq,Nat.le_floor hq'⟩,(T02.coprime_mul ht hq).symm⟩,
      fun h => Article169.Next75A17.outside ht hne (dvd_trans (dvd_mul_right _ _) h)⟩,
      T02.recover ht hq⟩
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hbase : modulus t ∈ S := by
    have hl : 1 ≤ level N c D := (one_le_rpow hN ho.le).trans (le_max_left _ _)
    have hh := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (modulus t)) hl).trans
      (hu.trans (rpow_le_rpow_of_exponent_le hN (by norm_num : (0.499899:ℝ) ≤ 0.4999)))
    simpa [F] using hm 1 (one_dvd _) (by simpa [F] using hh)
  have hd (q : ℕ) (hq : q ∈ P) := Article169.Cut70.extends_dvd hc (Nat.mem_divisors.mp hq).1
  have hsub : R.image F ⊆ S := by
    intro m h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hw⟩ := mem_filter.mp hq
    refine hm q (hd q hp) ?_
    rw [show F q = modulus t * q by rfl,Nat.cast_mul]
    have hle := (T17.coeff_bounds (D := D) hn ho up hp).2 hw
    exact (mul_le_mul_of_nonneg_left hle.le (Nat.cast_nonneg _)).trans (width_le hn hu)
  have htai : |test up N (modulus t) c D (realAP N) - center up N (modulus t) c D| ≤
      bucket N t := by
    rw [test_eq (Ideal53.shrink (T02.eligible_separated ht) hc)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ = ∑ q ∈ R, |w q * Ux17.E N (Nat.lcm (modulus t) q)| := by
        symm
        refine sum_subset (filter_subset _ _) fun q h hx => ?_
        have hz : w q = 0 := not_ne_iff.mp fun he => hx (mem_filter.mpr ⟨h,he⟩)
        change |w q * _| = 0
        rw [hz,zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
        rw [sum_image (show Set.InjOn F ↑R from fun _ _ _ _ h => Nat.mul_left_cancel (T02.modulus_pos ht) h)]
        refine sum_le_sum fun q hq => ?_
        have hp := (mem_filter.mp hq).1
        rw [abs_mul,(T02.coprime_of_dvd ht (hd q hp)).lcm_eq_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D:=D) hn ho up hp).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  rw [add_mul,one_mul]
  refine (abs_sub_le _ (center up N (modulus t) c D) _).trans (add_le_add htai ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul hb (single_le_sum (f:=fun m => |Ux17.E N m|) (fun _ _ => abs_nonneg _) hbase)
    (abs_nonneg _) ((abs_nonneg _).trans hb)

theorem fourth_bound (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.0018127252336441469372391 * H N + 3.9 * fourthBudget N := by
  rw [Quartic70.fourth,Quartic70.anchor_eq]
  refine le_trans ?_ (add_le_add (QuarticEnvelope74.price hn he) le_rfl)
  unfold fourthBudget
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have ho : (0:ℝ) < 0.079899 := by norm_num
  have hc : (0.079899:ℝ) ≤ ordinary := by norm_num [ordinary]
  have hne : 0 < t.card := by rw [(mem_powersetCard.mp ht).2]; decide
  have h := test_bucket hn hne (Quartic70.eligible hn ht) ho hc (Quartic70.support hn ht)
    true (Ux06.beta_abs hn ho true (BE07.radius N t))
  refine (Cut70.monotone N _ hc).trans ((Test53.tests hn he ho _ (BE07.radius N t)).2.trans ?_)
  linarith only [(le_abs_self _).trans h]

#print axioms fourth_bound
theorem distribution (hn : threshold ≤ N) (he : Even N) :
    singleCost N + (chargeSet N (duo N) + chargeSet N ((early N).powersetCard 3) + Article169.A77N04.tailFee N) ≤ 1.00000000000001 * R70A12.markedErr N - fourthBudget N := by
  let U := Article169.A77N04.innerRows N ∪ (labels).biUnion (Article169.A77N04.cell N)
  have hd : Disjoint (Article169.A77N04.innerRows N) ((labels).biUnion (Article169.A77N04.cell N)) := by
    refine disjoint_left.mpr fun t ha hb ↦ ?_
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hb
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ht).1
    have hsub : t ⊆ early N := by
      rcases mem_union.mp ha with h|h <;> exact (mem_powersetCard.mp h).1
    exact (Article169.R66A14.idx hi).1.not_gt (hlev ▸ (mem_filter.mp (hsub hq)).2)
  have hp : (↑labels : Set ℕ).PairwiseDisjoint (Article169.A77N04.cell N) := by
    refine Finset.pairwiseDisjoint_iff.mpr ?_
    rintro i hi j _ ⟨t,ht⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp ht
    obtain ⟨q,hq,hlev⟩ := (Article169.A77N04.cell_key ha).1
    have h := (Article169.A77N04.cell_key hb).2 q hq
    have hi' := Article169.R66A14.idx hi
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨by rw [(mem_powersetCard.mp h).2]; decide,BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    exact Article169.A77N04.support hn hi hit
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let flag (t : Finset ℕ) := if t.card = 1 then true else
    decide (BG08.loss N (BE07.radius N) t ≤ BG17.err N t)
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with ha|ha
    · rcases mem_union.mp ha with h|h
      · rw [(mem_powersetCard.mp h).2]; decide
      · rw [(mem_powersetCard.mp h).2]; decide
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ha
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h]; decide
    · rw [Article169.A77N04.three hi h]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have jointInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_⟩
      rw [BE07.radius,show modulus {q} = q by simp [modulus]]
      exact BD19.admissible hn _ hq
    exact info t h
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (flag t) N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have hd4 : Disjoint (A ∪ U) (Quartic70.window N) := by
    refine disjoint_left.mpr fun t ht ht4 => ?_
    have hc := (mem_powersetCard.mp ht4).2
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,_,rfl⟩ := mem_image.mp h
      simp at hc
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h <;> rw [(mem_powersetCard.mp h).2] at hc <;> contradiction
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
    rcases mem_union.mp hit with h|h
    · rw [Article169.A77N04.two h] at hc
      contradiction
    · rw [Article169.A77N04.three hi h] at hc
      contradiction
  have hp4 := buckets N ((A ∪ U) ∪ Quartic70.window N)
  rw [sum_union hd4] at hp4
  have h : (∑ t ∈ A ∪ U, |test (flag t) N (modulus t) ordinary (BE07.radius N t) (realAP N) -
      price (flag t) N (modulus t) ordinary (BE07.radius N t) (T09.X N)|) ≤
      1.00000000000001 * R70A12.markedErr N - fourthBudget N := by
    refine (sum_le_sum (s := A ∪ U) fun t ht => test_bucket hn (jointInfo t ht).1
      (jointInfo t ht).2.1 (by norm_num [ordinary]) le_rfl (jointInfo t ht).2.2 (flag t)
      (hb t ht)).trans ?_
    rw [← mul_sum]
    have h4 := fourth_nn N
    unfold fourthBudget at h4 ⊢
    linarith only [hp4,h4]
  rw [sum_union ha] at h
  unfold A at h
  rw [sum_image (by intro a _ b _ hab; simpa using hab)] at h
  have hb' : singleCost N + (∑ t ∈ U, worst N t) ≤
    1.00000000000001 * R70A12.markedErr N - fourthBudget N := by
    refine le_trans ?_ h
    refine add_le_add (sum_le_sum fun q _ ↦ ?_) (sum_le_sum fun t ht ↦ ?_)
    · rw [show flag {q} = true by simp [flag],BE07.radius,show modulus {q} = q by simp [modulus]]
      exact le_rfl
    · unfold worst
      by_cases hb : BG08.loss N (BE07.radius N) t ≤ BG17.err N t
      · rw [max_eq_right hb,show flag t = true by simp [flag,nd t ht,hb]]
        exact le_rfl
      rw [max_eq_left (le_of_not_ge hb),show flag t = false by simp [flag,nd t ht,hb]]
      exact le_rfl
  clear h
  have h := hb'
  have h23 : Disjoint (duo N) ((early N).powersetCard 3) :=
    disjoint_left.mpr fun t h₂ h₃ ↦ by
      have := (mem_powersetCard.mp h₂).2
      have := (mem_powersetCard.mp h₃).2
      omega
  unfold U at h
  rw [sum_union hd,sum_biUnion hp,Article169.A77N04.innerRows,sum_union h23] at h
  refine le_trans (add_le_add le_rfl (add_le_add le_rfl ?_)) h
  refine sum_le_sum fun i hi ↦ ?_
  rw [← Article169.A77N04.cell_sum N hi]
  refine sum_le_sum fun t _ ↦ ?_
  unfold Article169.A77N04.levy worst
  cases Article169.A77N04.up t
  · exact le_max_left _ _
  · exact le_max_right _ _
end Joint
#print axioms distribution

open private Article169.Next75A17.tag Article169.Next75A17.digit
  Article169.Next75A17.same Article169.Next75A17.crossTag from Next75A17
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.early from Route60.Q16
open private Article169.A78N13.main_bounds Article169.A78N13.nn Article169.A78N13.same
  Article169.A78N13.mixed Article169.A78N13.debit Article169.A78N13.cube2_local from A78N13
open private Article169.R70A16.code Article169.R70A16.digit Article169.R70A16.loss
  Article169.R70A16.code_band Article169.R70A16.code_rows
  Article169.R70A16.local_sieve from R70A16
open private Article169.A78N18.facts Article169.A78N18.distinct Article169.A78N18.pack from A78N18
open private Article169.Next75A19.dis from Next75A19
open private Article169.BN17.first_sub from Route58.N17

local notation "tag₂" => Article169.Next75A17.tag
local notation "tag₃" => Article169.R70A16.code
local notation "e00" => Article169.Next75A17.fee
local notation "upLoss" => Article169.R70A16.loss
private def c3 (n : ℕ) := (Duo55.early n).powersetCard 3
local notation "same₂" => Article169.A78N13.same
local notation "mix₂" => Article169.A78N13.mixed
local notation "deb" => Article169.A78N13.debit

private def cell (N : ℕ) (S : Finset (Finset ℕ)) (f : Finset ℕ → ℕ) (i : ℕ) :=
  chargeSet N (S.filter fun t => f t = i)

private theorem cells (N : ℕ) (S : Finset (Finset ℕ)) (f : Finset ℕ → ℕ) (I : Finset ℕ) :
    (∑ i ∈ I, cell N S f i) ≤ chargeSet N S := by
  unfold cell chargeSet
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => worst_nn N t

private theorem cell_bound {S T : Finset (Finset ℕ)} {f : Finset ℕ → ℕ} {i : ℕ}
    {w : Finset ℕ → ℝ} (h : ∀ t, w t ≤ worst N t) (hs : T ⊆ S)
    (ht : ∀ t ∈ T, f t = i) : (∑ t ∈ T, w t) ≤ cell N S f i :=
  (sum_le_sum fun t _ => h t).trans
    (charge_mono N fun t hx => mem_filter.mpr ⟨hs hx,ht t hx⟩)

private theorem pair_partition (N : ℕ) :
    e00 N 0 + deb N (same₂ N 1) + deb N (mix₂ N) + deb N (same₂ N 2) ≤
      chargeSet N (duo N) := by
  let C := cell N (duo N) (tag₂ N)
  have h0 : e00 N 0 ≤ C 0 := by
    refine cell_bound (fun _ => le_max_left _ _) ?_ (fun _ h => (mem_filter.mp h).2)
    intro t ht
    obtain ⟨ht,hk⟩ := mem_filter.mp ht
    rcases mem_union.mp ht with h|h
    · exact h
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp h
    obtain ⟨⟨p,q⟩,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    have hl := (mem_Ico.mp hi).1
    change tag₂ N {p,q} = 0 at hk
    rw [Article169.Next75A17.tag,sum_pair (mem_filter.mp hx).2,(mem_filter.mp hp).2,
      (mem_filter.mp hq).2] at hk
    simp [Article169.Next75A17.digit,show i ≠ 2 by omega,show ¬i < 2 by omega] at hk
  have sub (i : ℕ) (hi : i < 3) : same₂ N i ⊆ duo N := by
    intro t ht
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨fun _ hp => Article169.BQ16.early hi (ha hp),hc⟩
  have h1 : deb N (same₂ N 1) ≤ C 2 :=
    cell_bound (fun _ => le_max_right _ _) (sub 1 (by decide)) (Article169.Next75A17.same N 1)
  have h2 : deb N (same₂ N 2) ≤ C 8 :=
    cell_bound (fun _ => le_max_right _ _) (sub 2 (by decide)) (Article169.Next75A17.same N 2)
  have hx : mix₂ N ⊆ duo N := by
    intro t ht
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr
      ⟨p,q,Article169.BQ16.apart (by decide : 1 ≠ 2) hp hq,rfl⟩⟩
    intro r hr
    rcases mem_insert.mp hr with h|h
    · rw [h]; exact Article169.BQ16.early (by decide : 1 < 3) hp
    · rw [mem_singleton.mp h]; exact Article169.BQ16.early (by decide : 2 < 3) hq
  have h3 : deb N (mix₂ N) ≤ C 5 := cell_bound (fun _ => le_max_right _ _)
    hx (Article169.Next75A17.crossTag N (by decide : 1 ≠ 2))
  have ha := cells N (duo N) (tag₂ N) {0,2,5,8}
  norm_num [sum_insert] at ha
  unfold C at h0 h1 h2 h3
  linarith only [ha,h0,h1,h2,h3]

private theorem triple_partition (hn : threshold ≤ N) :
    upLoss N (fun k => k = 12) + upLoss N (fun k => k = 0) +
    lossL N (s11 N) + lossL N (s12 N) ≤ chargeSet N (c3 N) := by
  let C := cell N (c3 N) (tag₃ N)
  have up (i : ℕ) : upLoss N (fun k => k = i) ≤ C i := by
    unfold Article169.R70A16.loss
    rw [← sum_filter]
    exact sum_le_sum fun _ _ => le_max_right _ _
  have h1 : lossL N (s11 N) ≤ C 6 := cell_bound (fun _ => le_max_left _ _)
    (Article169.Next75A19.subset N) (Article169.R70A16.code_rows (Article169.Next75A19.dis N))
  have h2 : lossL N (s12 N) ≤ C 5 := by
    refine cell_bound (fun _ => le_max_left _ _) (Article169.A78N18.incl hn) ?_
    intro u hu
    obtain ⟨⟨r,s,t⟩,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨hr,hs,ht⟩ := Article169.A78N18.facts hn hx
    obtain ⟨hnr,hne⟩ := Article169.A78N18.distinct hn hx
    change tag₃ N {r,s,t} = 5
    rw [Article169.R70A16.code,sum_insert hnr,sum_pair hne,
      (mem_filter.mp hr).2,(mem_filter.mp hs).2,(mem_filter.mp ht).2]
    rfl
  have ha := cells N (c3 N) (tag₃ N) {12,0,6,5}
  norm_num [sum_insert] at ha
  have hu := up 12
  have hv := up 0
  unfold C at h1 h2 hu hv
  linarith only [ha,h1,h2,hu,hv]

private theorem pure_anchor (hn : threshold ≤ N) (he : Even N) :
    Base58.triples N ≤ 0.0207588755618 * H N + upLoss N (fun k => k = 12) := by
  rw [Base58.triples, BM17.anchor_eq]
  have hsub : (J12a.band N 0).powersetCard 3 ⊆ (Duo55.early N).powersetCard 3 := by
    intro t ht
    obtain ⟨h,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨h.trans (Article169.BN17.first_sub N),hc⟩
  have hm : (∑ t ∈ (J12a.band N 0).powersetCard 3, BG17.main N t) ≤
      0.00160892336601 * (T09.X N * Q11.density (small N ordinary)) := R66A10.main000 hn he
  refine (Article169.R70A16.local_sieve hn he hsub (P := fun k => k = 12) ?_).trans
    (add_le_add (hm.trans ?_) le_rfl)
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    rw [Article169.R70A16.code_band hs,hc]
    decide
  refine (mul_le_mul_of_nonneg_left (R71A10.scale_sharp hn he) (by norm_num)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

#print axioms pair_partition
#print axioms triple_partition
#print axioms pure_anchor

/-- Unused error budget after the 00 and 000 terms. -/
def available (N : ℕ) :=
  chargeSet N (duo N) + chargeSet N (c3 N) - e00 N 0 - upLoss N (fun k => k = 12)

def mixedErr (N : ℕ) := lossL N (s11 N) + lossL N (s12 N)

private theorem lower_nn (N : ℕ) (s : Finset (Finset ℕ)) : 0 ≤ lossL N s :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem cube_nn (N : ℕ) : 0 ≤ upLoss N (fun k => k = 0) := by
  unfold Article169.R70A16.loss
  rw [← sum_filter]
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem room (hn : threshold ≤ N) : mixedErr N ≤ available N := by
  unfold mixedErr available
  linarith only [pair_partition N,triple_partition hn,cube_nn N,
    Article169.A78N13.nn N (same₂ N 1),Article169.A78N13.nn N (same₂ N 2),
    Article169.A78N13.nn N (mix₂ N)]

theorem debited (hn : threshold ≤ N) (he : Even N) :
    spent N + 0.0845 * mixedErr N ≤
      0.033186046309568886 * H N + 0.0845 * available N := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  rw [spent_eq,mixedErr,available]
  linarith only [h1,h2,h3,pair_partition N,triple_partition hn,cube_nn N,
    Article169.A78N13.cube2_local hn he,P13.hpos (above hn),
    Article169.A78N13.nn N (same₂ N 2),Article169.A78N13.nn N (mix₂ N)]

theorem signed_floor (hn : threshold ≤ N) (he : Even N) :
    0.9853616129494378766 * (H N + 0.999999999999 * (H N / log N)) +
      0.356 * A78N17.plus00 N + 0.178 * available N + 0.178 * fourthBudget N + 0.018 * Article169.A77N04.tailFee N -
      0.17800000000000356 * totalErr N - 0.178 * (0.0207588755618 * H N) ≤ Exact78.total N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) +
      2 * A78N17.plus00 N - e00 N 0 ≤
      ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2:ℝ) := A78N17.price00 hn he
  have hp := P13.hpos (above hn)
  unfold available c3
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    pure_anchor hn he,distribution hn he,A77N04.gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

/-- The whole marked budget is paid once. The difference between
0.178 and the most expensive pair, 0.0845, remains available. -/
def buffer (N : ℕ) := (500/89) * (0.0935 * available N + 0.0845 * mixedErr N +
      0.018 * Article169.A77N04.tailFee N)

theorem buffer_ge (hn : threshold ≤ N) : mixedErr N ≤ buffer N := by
  unfold buffer
  linarith only [room hn,Article169.A77N04.tail_nn N]

theorem buffer_nn (hn : threshold ≤ N) : 0 ≤ buffer N :=
  (add_nonneg (lower_nn N (s11 N)) (lower_nn N (s12 N))).trans (buffer_ge hn)

theorem count_net (hn : threshold ≤ N) (he : Even N) :
    0.07510365193186996 * H N + 5.53573939858681188 * (H N / log N) +
      A78N09.credit N - A78N09.net N - 1.00000000000002 * totalErr N - Cover78.net N +
      buffer N + fourthBudget N < ((Reduced77.other N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold Cover78.net buffer
  linarith only [Reduced77.split hn,Exact78.book hn,signed_floor hn he,separate hn,debited hn he,
    A78N09.optimized hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

#print axioms count_net

private theorem rebate_local (hn : threshold ≤ N) (he : Even N) :
    0.0000296918674155 * H N + 0.0000326094918388 * (H N / log N) + extra N <
      rebate N + 0.006277143 * fourthBudget N + (1859/126000) * mixedErr N := by
  rw [split,extra,mixedErr]
  have hp := P13.hpos (above hn)
  linarith only [hp,div_nonneg hp.le (log_natCast_nonneg N),fourth_nn N,lower_nn N (s12 N),
    moments N,Article169.A78N18.actual011 hn he,Article169.A78N18.actual012 hn he,
    R71A08.base_tight hn he,fourth_bound hn he]

def bill (N : ℕ) := (500/89) * (Balance78.charge N - extra N) - 2 * A78N17.plus00 N

theorem paid_net (hn : threshold ≤ N) (he : Even N) :
    Cover78.net N + 0.00016680824390730 * H N + 0.0001831993923528 * (H N / log N) +
      0.917 * buffer N + 0.9647 * fourthBudget N <
      bill N + buffer N + fourthBudget N := by
  unfold bill Cover78.net
  have hp := P13.hpos (above hn)
  have hm : 0 ≤ mixedErr N := add_nonneg (lower_nn N _) (lower_nn N _)
  linarith only [rebate_local hn he,hp,div_nonneg hp.le (log_natCast_nonneg N),hm,
    buffer_ge hn,fourth_nn N]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.07527046017577726 * H N + 5.53592259797916468 * (H N / log N) +
      A78N09.credit N - A78N09.net N - 1.00000000000002 * totalErr N - bill N +
      0.917 * buffer N + 0.9647 * fourthBudget N < ((Reduced77.other N).card:ℝ) := by
  linarith only [count_net hn he,paid_net hn he]

#print axioms paid_net
#print axioms count

/-! There is a distinct source of refunds. Exact78.book drops the
signed anchored terms. Their deficit is at least the third binomial
coefficient after one anchor is removed. This costs no fourth moment. -/
open private Article169.Exact78.good Article169.Exact78.high Article169.Exact78.rest
  Article169.Exact78.row Article169.Exact78.upper from Exact78
open private Article169.Clip76.paid from Union76

def discarded (N : ℕ) :=
  ∑ p ∈ V20.survivors N, if countAt N p 0 = 0 then 0 else -Exact78.term N p

def correction (N : ℕ) :=
  ∑ p ∈ V20.survivors N, 0.178 * (((countAt N p 0 - 1).choose 3):ℝ)

theorem excess (hn : threshold ≤ N) : correction N ≤ discarded N := by
  refine sum_le_sum fun p hp => ?_
  by_cases hz : countAt N p 0 = 0
  · norm_num [hz,Nat.choose]
  rw [ite_eq_right hz]
  have h := capacity hp
  have e : (1:ℝ) + (countAt N p 0).choose 2 + (countAt N p 0 - 1).choose 3 =
      (countAt N p 0:ℝ) + (countAt N p 0).choose 3 := by
    have hk : countAt N p 0 ≤ 11 := by omega
    generalize countAt N p 0 = k at hz hk ⊢
    interval_cases k <;> norm_num [Nat.choose] at *
  have ht := Exact78.payment hn hp
  unfold Exact78.side at ht
  unfold Exact78.term Unified77.term score A77N04.bonus
  rw [ite_eq_right hz]
  linarith only [ht,e]

theorem discarded_nn (hn : threshold ≤ N) : 0 ≤ discarded N :=
  (sum_nonneg (fun _ _ => by positivity) : 0 ≤ correction N).trans (excess hn)

private theorem restore (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    Exact78.term N p + (if countAt N p 0 = 0 then 0 else -Exact78.term N p) +
      0.178 * (if p ∈ Band59.short N then (1:ℝ) else 0) ≤
      0.178 * (if p ∈ Article169.Exact78.good N then (1:ℝ) else 0) +
      0.178 * (if p ∈ Article169.Exact78.high N then (1:ℝ) else 0) +
      0.178 * (if p ∈ Article169.Exact78.rest N then (1:ℝ) else 0) +
      (if p ∈ Unified77.free N then Exact78.raw N p else 0) := by
  by_cases hz : countAt N p 0 = 0
  · rw [ite_eq_left hz,add_zero]
    exact Article169.Exact78.row hn hp
  have hf : p ∉ Unified77.free N := fun h => hz (mem_filter.mp h).2
  rw [ite_eq_right hz,add_neg_cancel,ite_eq_right hf,add_zero,zero_add]
  have h : (if p ∈ Band59.short N then (1:ℝ) else 0) ≤
      (if p ∈ Article169.Exact78.good N then (1:ℝ) else 0) := by
    by_cases hs : p ∈ Band59.short N
    · have hg : p ∈ Article169.Exact78.good N := Article169.Clip76.paid hn hs
      rw [ite_eq_left hs,ite_eq_left hg]
    rw [ite_eq_right hs]
    split <;> norm_num
  have h2 : 0 ≤ (if p ∈ Article169.Exact78.high N then (1:ℝ) else 0) := by split <;> norm_num
  have h3 : 0 ≤ (if p ∈ Article169.Exact78.rest N then (1:ℝ) else 0) := by split <;> norm_num
  linarith only [h,h2,h3]

theorem book (hn : threshold ≤ N) :
    Exact78.total N + discarded N + 0.178 * (Band59.short N).card ≤
      0.178 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ) + 2 * (H N / 10^150)) +
        Exact78.signed N := by
  have hs : Band59.short N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have h := sum_le_sum (fun _ hp => restore hn hp)
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  have hh := (Article169.Exact78.upper (N:=N) (Article169.Exact78.high N)).trans
    (Nat.cast_le.mpr (BG05.high_count N))
  have hg : (∑ p ∈ V20.survivors N, if p ∈ Article169.Exact78.good N then (1:ℝ) else 0) ≤
      (D b170 N:ℝ) := Article169.Exact78.upper _
  have hr := (Article169.Exact78.upper (N:=N) (Article169.Exact78.rest N)).trans
    (BN09.exceptional_card hn)
  have hu : (∑ p ∈ V20.survivors N, if p ∈ Unified77.free N then Exact78.raw N p else 0) =
      Exact78.signed N := by
    have ht : Unified77.free N ⊆ V20.survivors N := fun _ hp => (mem_inter.mp (Support77.clean hn hp)).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
    rfl
  unfold Exact78.total discarded
  linarith only [h,hh,hg,hr,hu]

def keep2 (k : ℕ) : ℕ :=
  [0,696,393,89,0,417,1000,1000,1000,1000,1000,1000].getD k 0

theorem tariff2 : ∀ k x y : Fin 12, 100*k.val + 120*(x.val+y.val) ≤ 1148 →
    2891000 * (k.val * x.val.choose 2) + 2456000 * (k.val * (x.val*y.val)) +
      2021000 * (k.val * y.val.choose 2) + 12 * (keep2 k.val * units x.val y.val) ≤
      12000 * (if k.val ≠ 0 then units x.val y.val else 0) +
      21360000 * (k.val - 1).choose 3 := by
  decide +kernel

def reserve2 (N : ℕ) := ∑ p ∈ V20.survivors N,
  (keep2 (countAt N p 0):ℝ) * Balance78.fee N p / 1000

theorem restored_moments (N : ℕ) :
    (2891/120000) * Fine66.tri N 0 1 + (307/15000) * A78N18.mixed N +
      (2021/120000) * Fine66.tri N 0 2 + reserve2 N ≤ collected N + correction N := by
  rw [collected,A78N18.anchored,sum_filter]
  simp only [Fine66.tri,A78N18.mixed,correction,reserve2,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h := capacity hp
  have hc := tariff2 ⟨countAt N p 0,by omega⟩ ⟨countAt N p 1,by omega⟩
    ⟨countAt N p 2,by omega⟩ h
  have hh := (Nat.cast_le (α := ℝ)).mpr hc
  dsimp only at hh
  push_cast at hh
  unfold Balance78.fee
  by_cases hk : countAt N p 0 ≠ 0
  · rw [ite_eq_left hk] at hh ⊢
    linarith only [hh]
  rw [ite_eq_right hk] at hh ⊢
  linarith only [hh]

def credit (N : ℕ) :=
  reserve2 N + (2021/120000) * Fine66.tri N 0 2 + untouched N + (discarded N - correction N)

theorem credit_nn (hn : threshold ≤ N) : 0 ≤ credit N := by
  have ha : 0 ≤ reserve2 N := sum_nonneg fun _ _ => by unfold Balance78.fee; positivity
  have ht : 0 ≤ Fine66.tri N 0 2 := sum_nonneg fun _ _ => mul_nonneg
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold credit
  linarith only [ha,ht,untouched_nn N,excess hn]

theorem restored (hn : threshold ≤ N) (he : Even N) :
    0.000053324930184691 * H N + 0.00005332493018420 * (H N / log N) + credit N <
      rebate N + discarded N + (2891/120000) * mixedErr N := by
  rw [split,credit,mixedErr]
  have hp := P13.hpos (above hn)
  linarith only [hp,div_nonneg hp.le (log_natCast_nonneg N),lower_nn N (s12 N),
    restored_moments N,Article169.A78N18.actual011 hn he,Article169.A78N18.actual012 hn he,
    R71A08.base_tight hn he]

theorem signed_count (hn : threshold ≤ N) (he : Even N) :
    0.07510365193186996 * H N + 5.53573939858681188 * (H N / log N) +
      A78N09.credit N - A78N09.net N - 1.00000000000002 * totalErr N - Cover78.net N +
      (500/89) * discarded N + buffer N + fourthBudget N < ((Reduced77.other N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold Cover78.net buffer
  linarith only [Reduced77.split hn,book hn,signed_floor hn he,separate hn,debited hn he,
    A78N09.optimized hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]

def net (N : ℕ) := (500/89) * (Balance78.charge N - credit N) - 2 * A78N17.plus00 N

theorem recovered_count (hn : threshold ≤ N) (he : Even N) :
    0.07540323019133450 * H N + 5.5360389768462736 * (H N / log N) +
      A78N09.credit N - A78N09.net N - 1.00000000000002 * totalErr N - net N +
      0.86465 * buffer N + fourthBudget N < ((Reduced77.other N).card:ℝ) := by
  have h := signed_count hn he
  unfold Cover78.net at h
  unfold net
  have hp := P13.hpos (above hn)
  linarith only [h,restored hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    buffer_ge hn,buffer_nn hn]

#print axioms book
#print axioms restored
#print axioms recovered_count

/-- Both the reduced cutoff on 0000 and the original cutoff on the
ordinary marks are charged to disjoint subsets of the same budget. -/
theorem available_bound (hn : threshold ≤ N) (he : Even N) :
    available N + fourthBudget N ≤ 1.00000000000001 * R70A12.markedErr N := by
  have ha : 0 ≤ singleCost N := sum_nonneg fun _ _ => abs_nonneg _
  have hb : 0 ≤ e00 N 0 := sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ upLoss N (fun k => k = 12) := by
    unfold Article169.R70A16.loss
    rw [← sum_filter]
    exact sum_nonneg fun _ _ => abs_nonneg _
  unfold available c3
  linarith only [distribution hn he,ha,hb,hc,Article169.A77N04.tail_nn N]

private theorem err_nn (N : ℕ) : 0 ≤ R70A12.markedErr N :=
  sum_nonneg fun _ _ => abs_nonneg _

private theorem mixed_nn (N : ℕ) : 0 ≤ mixedErr N :=
  add_nonneg (lower_nn N _) (lower_nn N _)

theorem rebate_lower (hn : threshold ≤ N) (he : Even N) :
    0.0000296918674155 * H N + 0.0000326094918388 * (H N / log N) + extra N <
      rebate N + 0.014753968253969 * R70A12.markedErr N := by
  linarith only [rebate_local hn he,available_bound hn he,room hn,fourth_nn N,err_nn N]

theorem share (hn : threshold ≤ N) (he : Even N) :
    0.00089470939 * spent N + extra N + 0.0000326094918388 * (H N / log N) <
      rebate N + 0.014753968253969 * R70A12.markedErr N := by
  linarith only [rebate_local hn he,available_bound hn he,room hn,fourth_nn N,err_nn N,
    debited hn he,P13.hpos (above hn)]

theorem restored_share (hn : threshold ≤ N) (he : Even N) :
    0.00160684794 * spent N + credit N + 0.00005332493018420 * (H N / log N) <
      rebate N + discarded N + 0.024091666666667 * R70A12.markedErr N := by
  linarith only [restored hn he,available_bound hn he,room hn,fourth_nn N,err_nn N,
    debited hn he,P13.hpos (above hn)]

theorem net_spent (hn : threshold ≤ N) (he : Even N) :
    spent N - rebate N - discarded N + credit N + 0.00005332493018420 * (H N / log N) <
      0.033132721379384195 * H N + 0.084500000000000845 * R70A12.markedErr N := by
  linarith only [restored hn he,available_bound hn he,mixed_nn N,fourth_nn N,debited hn he]

/-- A certificate for the exact printed target, retaining the short
representations, the remaining marked credit and the off-diagonal credit. -/
def margin (N : ℕ) :=
  0.07539979093333450 * H N + 5.5360389768462736 * (H N / log N) +
  A78N09.credit N + 0.86465 * buffer N + fourthBudget N + (Band59.short N).card -
  (A78N09.net N + net N + 1.00000000000002 * totalErr N)

theorem threshold_count (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + margin N < (D b170 N:ℝ) := by
  unfold margin
  linarith only [recovered_count hn he,Reduced77.split hn]

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.00002969186741549 * H N + extra N < rebate N ∧
    0.00089470939 * spent N + extra N < rebate N ∧
    0.00005332493018469 * H N + credit N < rebate N + discarded N ∧
    0.00160684794 * spent N + credit N < rebate N + discarded N := by
  filter_upwards [eventually_ge_atTop threshold,Ux17.bv_l1] with N hn hu he
  change totalErr N ≤ H N / 10^149 at hu
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (log_natCast_nonneg N)
  have ha := (R70A12.marked_le N).trans hu
  refine ⟨by linarith only [rebate_lower hn he,ha,hp,hq],?_,?_,?_⟩
  · linarith only [rebate_local hn he,available_bound hn he,room hn,fourth_nn N,ha,
      debited hn he,hp,hq]
  · linarith only [restored hn he,available_bound hn he,room hn,fourth_nn N,ha,hp,hq]
  · linarith only [restored hn he,available_bound hn he,room hn,fourth_nn N,ha,
      debited hn he,hp,hq]

#print axioms rebate_lower
#print axioms share
#print axioms restored_share
#print axioms net_spent
#print axioms signed_count
#print axioms threshold_count
#print axioms eventual

/-! Convert part of the retained fees into a further fixed refund using
the thin 011 strip. This alternative is useful when totalErr is small. -/
open private Article169.A78N18.bonus_bound from A78N18

theorem strip (hn : threshold ≤ N) : 0.61 * B76N15.bonus N ≤ reserve N := by
  have ht : ∀ k : Fin 12, 298 * ((5-k.val) * k.val) ≤ 4 * keep k.val := by decide +kernel
  have hb : B76N15.bonus N ≤ ∑ p ∈ V20.survivors N, B76N15.addend N p := by
    refine sum_le_sum_of_subset_of_nonneg
      (show Base57.clean N ⊆ V20.survivors N from inter_subset_left) (fun p _ _ => ?_)
    exact mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.61)).trans ?_
  rw [mul_sum,reserve]
  refine sum_le_sum fun p hp => ?_
  have h := capacity hp
  have hk := (Nat.cast_le (α:=ℝ)).mpr (ht ⟨countAt N p 0,by omega⟩)
  dsimp only at hk
  push_cast at hk
  have hx := mul_le_mul_of_nonneg_right hk
    (Nat.cast_nonneg (α:=ℝ) ((countAt N p 1).choose 2))
  have hf : 0.0845 * ((countAt N p 1).choose 2:ℝ) ≤ Balance78.fee N p := by
    have hu : 845 * (countAt N p 1).choose 2 ≤ units (countAt N p 1) (countAt N p 2) := by
      unfold units
      omega
    have hr := (Nat.cast_le (α:=ℝ)).mpr hu
    push_cast at hr
    unfold Balance78.fee
    linarith only [hr]
  have hk0 := Nat.cast_nonneg (α:=ℝ) (keep (countAt N p 0))
  linarith only [Article169.A78N18.bonus_bound hn p,hx,mul_le_mul_of_nonneg_left hf hk0,
    mul_nonneg hk0 (Nat.cast_nonneg (α:=ℝ) ((countAt N p 1).choose 2))]

theorem strip_lower (hn : threshold ≤ N) (he : Even N) :
    0.0000298120008155 * H N + 0.0000326094918388 * (H N / log N) +
      (5/504) * Fine66.tri N 0 2 + untouched N < rebate N + 0.139217758253969 * totalErr N := by
  have h := rebate_lower hn he
  unfold extra at h
  linarith only [h,strip hn,B76N15.bonus_lower hn he,R70A12.marked_le N]

theorem strip_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.00002981200081549 * H N + untouched N < rebate N ∧
    0.00089832939 * spent N + untouched N < rebate N := by
  filter_upwards [eventually_ge_atTop threshold,Ux17.bv_l1] with N hn hu he
  change totalErr N ≤ H N / 10^149 at hu
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (log_natCast_nonneg N)
  have ht : 0 ≤ Fine66.tri N 0 2 :=
    sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨by linarith only [strip_lower hn he,hu,hp,hq,ht],
    by linarith only [strip_lower hn he,hu,hp,hq,ht,Cover78.upper hn he,R70A12.marked_le N]⟩

/-- The recovery before applying any off-diagonal estimate. -/
theorem before_off (hn : threshold ≤ N) (he : Even N) :
    5.32884163887670380 * H N + 5.5360389768462736 * (H N / log N) -
      (OffDiagonal.count N:ℝ) - 1.00000000000002 * totalErr N - net N +
      0.86465 * buffer N + fourthBudget N < ((Reduced77.other N).card:ℝ) := by
  have hp := P13.hpos (above hn)
  have h : 5.32854206061723927 * H N + 5.53573939858681188 * (H N / log N) -
      (OffDiagonal.count N:ℝ) - 1.00000000000002 * totalErr N - Cover78.net N +
      (500/89) * discarded N + buffer N + fourthBudget N < ((Reduced77.other N).card:ℝ) := by
    unfold Cover78.net buffer
    linarith only [Reduced77.split hn,book hn,signed_floor hn he,separate hn,debited hn he,
      hp,div_nonneg hp.le (Real.log_natCast_nonneg N)]
  unfold Cover78.net at h
  unfold net
  linarith only [h,restored hn he,hp,div_nonneg hp.le (log_natCast_nonneg N),
    buffer_ge hn,buffer_nn hn]

theorem eventual_count : ∀ᶠ N : ℕ in atTop, Even N →
    0.07540323019133449 * H N + 5.5360389768462736 * (H N / log N) +
      A78N19.improvement N - net N + (Band59.short N).card < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Ux17.bv_l1,A78N19.sharp] with N hn hu hd he
  change totalErr N ≤ H N / 10^149 at hu
  linarith only [before_off hn he,hu,hd he,P13.hpos (above hn),Reduced77.split hn,
    buffer_nn hn,fourth_nn N]

#print axioms strip_lower
#print axioms strip_eventual
#print axioms before_off
#print axioms eventual_count
end Article169.A79N18
