import A101N07

/-! Rank five. Share all first- and second-order contributions among triples
before taking the upper bound on the five M69 bins. The length-five case
also keeps the upper logarithmic moment. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.A102N07
open Finset Real Tables Angle Pricing Sift Charge55
open A99N04 (cost lowKey)
open A101N07 (rows5)
open private Article169.M69.bin Article169.M69.part Article169.M69.regroup
  Article169.M69.fourth_le Article169.M69.sub_map Article169.M69.fourth
  Article169.M69.coeff Article169.M69.pair Article169.M69.mem_words
  Article169.M69.words Article169.M69.lookup Article169.M69.lookup_eq
  Article169.M69.basePrice from Article169.M69
open private Article169.M67.double Article169.M67.part from Article169.M67
variable {N p q : ℕ}

/-- The zero bin and the exceptional fourth-order key are unchanged.
The upper three bins now start at 3, 6, 12. -/
def bucket (i : ℕ) :=
  if i = 0 then 0 else if i < 3 then 1 else if i < 6 then 2 else if i < 12 then 3 else 4

/-- The 35 sorted triples of five bins. Each column uses a distinct low length.
All entries, including fees and moment, are checked in integer arithmetic below. -/

-- scaled mass 1052222988331538947321 max 18089021 bound 13.576138161012196
def fee (i : ℕ) : ℕ :=
  [13831641,13831642,14876636,18089021,13560718,14605711,6465897,0,0,0,0,2830193,3188595,56947,0,0].getD i 0
def moment (n : ℕ) : ℤ := if n = 5 then 17979951 else 0
def upper3 (n : ℕ) : List ℕ → ℤ
  | [0,0,0] => if n = 3 then -336574756000000 else if n = 4 then -273178530000000 else -64936175914080
  | [0,0,1] => if n = 3 then -336574756000000 else if n = 4 then -349985500000000 else -271675048182224
  | [0,0,2] => if n = 3 then -336032912000000 else if n = 4 then -304160626000000 else -113964081644856
  | [0,0,3] => if n = 3 then -308911472000000 else if n = 4 then -235326576000000 else 87084473172328
  | [0,0,4] => if n = 3 then -309025366000000 else if n = 4 then -186647320000000 else 250409784838472
  | [0,1,1] => if n = 3 then -336574756000000 else if n = 4 then -267169826000000 else -52753536450368
  | [0,1,2] => if n = 3 then -336032910000000 else if n = 4 then -235104026000000 else 57410250087000
  | [0,1,3] => if n = 3 then -308911472000000 else if n = 4 then -152510894000000 else 306005988904184
  | [0,1,4] => if n = 3 then -311289516000000 else if n = 4 then -133553667000000 else 361669136126232
  | [0,2,2] => if n = 3 then -344170310000000 else if n = 4 then -206086124000000 else 201536304624368
  | [0,2,3] => if n = 3 then -310633778000000 else if n = 4 then -132897930000000 else 351631866937040
  | [0,2,4] => if n = 3 then -346444930000000 else if n = 4 then -191350591000000 else 288147287961952
  | [0,3,3] => if n = 3 then -316719886000000 else if n = 4 then -158809889000000 else 317704585128880
  | [0,3,4] => if n = 3 then -344644414000000 else if n = 4 then -239323493000000 else 232587507672624
  | [0,4,4] => if n = 3 then -344644414000000 else if n = 4 then -264568610000000 else 216650097853872
  | [1,1,1] => if n = 3 then -442989848000000 else if n = 4 then -350769252000000 else -60247128718512
  | [1,1,2] => if n = 3 then -443202722000000 else if n = 4 then -341693291000000 else 2369489818856
  | [1,1,3] => if n = 3 then -415326568000000 else if n = 4 then -243076935000000 else 256723822060520
  | [1,1,4] => if n = 3 then -423967908000000 else if n = 4 then -246232059000000 else 248990744126232
  | [1,2,2] => if n = 3 then -446086128000000 else if n = 4 then -266086128000000 else 213386209780704
  | [1,2,3] => if n = 3 then -424596040000000 else if n = 4 then -247614911000000 else 233077999457440
  | [1,2,4] => if n = 3 then -468709080000000 else if n = 4 then -329463800000000 else 143770781118288
  | [1,3,3] => if n = 3 then -438984036000000 else if n = 4 then -296923095000000 else 173328082285216
  | [1,3,4] => if n = 3 then -451059508000000 else if n = 4 then -377436699000000 else 88211000828960
  | [1,4,4] => if n = 3 then -421451384000000 else if n = 4 then -402681816000000 else 72273595010208
  | [2,2,2] => if n = 3 then -454949214000000 else if n = 4 then -281741670000000 else 187607953621720
  | [2,2,3] => if n = 3 then -469337212000000 else if n = 4 then -324155800000000 else 136625236904184
  | [2,2,4] => if n = 3 then -477639098000000 else if n = 4 then -412695538000000 else 38550822110344
  | [2,3,3] => if n = 3 then -483725210000000 else if n = 4 then -380154833000000 else 68108123277272
  | [2,3,4] => if n = 3 then -450517662000000 else if n = 4 then -415800681000000 else 45237870353088
  | [2,4,4] => if n = 3 then -375626516000000 else if n = 4 then -375626516000000 else 123989862096616
  | [3,3,3] => if n = 3 then -498113208000000 else if n = 4 then -436153869000000 else -408994349640
  | [3,3,4] => if n = 3 then -423396226000000 else if n = 4 then -409433962000000 else 75063234129472
  | [3,4,4] => if n = 3 then -306792452000000 else if n = 4 then -306792452000000 else 234472388913800
  | [4,4,4] => if n = 3 then -190188678000000 else if n = 4 then -190188678000000 else 393881543698128
  | _ => 0

def scale (n : ℕ) : ℤ := ((n:ℤ)-1)*((n:ℤ)-2)

def single (n : ℕ) (k : List ℕ) : ℤ :=
  1000000 * (Article169.M69.lookup k rows - (fee (k.headD 0):ℤ)) +
    moment n * (Z18.upperPrice 5 (k.headD 0) : ℤ)

def two (k : List ℕ) : ℤ :=
  Article169.M69.lookup k rows + Article169.M69.lookup (k.map coarse) rows

def local3 (n : ℕ) (k : List ℕ) : ℤ :=
  Article169.M69.part (fun j ↦ Article169.M69.part (single n) j 1) k 2 +
    ((n:ℤ)-1)*1000000 * Article169.M69.part two k 2 +
    scale n * 1000000 * Article169.M69.lookup k rows

def lowEnd (i : ℕ) : ℕ := [1600000,1930320,2472648,3065532,4223724].getD i 0
def highEnd (i : ℕ) : ℕ := [1930320,2472648,3065532,4223724,5414088].getD i 0

def feasible (n : ℕ) (t : List ℕ) : Prop :=
  (t.map lowEnd).sum + (5-n)*5414088 < 18384000 ∧
  (n = 5 → 18384000 ≤ (t.map highEnd).sum)

instance (n : ℕ) (t : List ℕ) : Decidable (feasible n t) := by unfold feasible; infer_instance

def cap (n : ℕ) (t : List ℕ) : ℤ :=
  Article169.M69.part (upper3 n) t 3 + scale n *
    (1000000 * (Article169.M69.basePrice t + Article169.M69.part Article169.M69.fourth t 4) -
      moment n * 18384000)

theorem check_bins : ∀ n ∈ [3,4,5], (Article169.M69.words 5 n).all
    (fun t ↦ decide (feasible n t → cap n t ≤ 0)) = true := by decide +kernel

set_option maxHeartbeats 400000000 in
theorem check_triples : (Article169.M69.words 16 3).all
    (fun k ↦ [3,4,5].all (fun n ↦ decide (
      local3 n k ≤ upper3 n (k.map bucket)))) = true := by decide +kernel

#print axioms check_bins
#print axioms check_triples

private abbrev part := Article169.M69.part
private abbrev bin := bucket
private abbrev coeff := Article169.M69.coeff
private abbrev pair := Article169.M69.pair
private abbrev fourth := Article169.M69.fourth
private abbrev basePrice := Article169.M69.basePrice

lemma double (f : List ℕ → ℤ) (s : List ℕ) (k : ℕ) :
    part (fun j ↦ part f j k) s (k+1) = ((s.length:ℤ)-k) * part f s k :=
  Article169.M67.double f k s

lemma add_part (f g : List ℕ → ℤ) (s : List ℕ) (k : ℕ) :
    part (fun j ↦ f j + g j) s k = part f s k + part g s k := by
  simp only [part, Article169.M69.part, List.sum_map_add]

lemma scale_part (c : ℤ) (f : List ℕ → ℤ) (s : List ℕ) (k : ℕ) :
    part (fun j ↦ c * f j) s k = c * part f s k := by
  unfold part Article169.M69.part
  generalize s.sublistsLen k = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]

lemma single_part (n : ℕ) (s : List ℕ) :
    part (single n) s 1 =
      1000000 * (part coeff s 1 - ((s.map fee).sum:ℤ)) +
        moment n * ((s.map (Z18.upperPrice 5)).sum:ℤ) := by
  simp only [part,Article169.M69.part,List.sublistsLen_one,List.map_map,List.map_reverse,List.sum_reverse,coeff]
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,ih,single,List.headD_cons,
      Article169.M69.lookup_eq,Nat.cast_add]
    ring

lemma exact3 (s : List ℕ) (n : ℕ) (hn : s.length = n) :
    part (local3 n) s 3 =
      scale n * (1000000 * (part coeff s 1 + part pair s 2 + part coeff s 3 -
        ((s.map fee).sum:ℤ)) + moment n * ((s.map (Z18.upperPrice 5)).sum:ℤ)) := by
  have h2 : two = pair := by
    funext k
    simp only [two,pair,Article169.M69.pair,Article169.M69.lookup_eq]
  have h₁ := double (fun j ↦ part (single n) j 1) s 2
  have h₂ := double (single n) s 1
  have h₃ := double pair s 2
  simp only [hn,Nat.cast_ofNat,Nat.cast_one] at h₁ h₂ h₃
  unfold local3
  simp only [h2,Article169.M69.lookup_eq]
  rw [add_part,add_part,scale_part,scale_part,h₁,h₂,h₃,single_part]
  unfold scale coeff
  ring

private lemma bucket_zero (i : ℕ) : bucket i = 0 ↔ Article169.M69.bin i = 0 := by
  unfold bucket Article169.M69.bin
  split_ifs <;> decide

private lemma bucket_one (i : ℕ) : bucket i = 1 ↔ Article169.M69.bin i = 1 := by
  unfold bucket Article169.M69.bin
  split_ifs <;> decide

private lemma same_base (s : List ℕ) :
    Article169.M69.basePrice (s.map Article169.M69.bin) =
      Article169.M69.basePrice (s.map bucket) := by
  simp only [Article169.M69.basePrice,List.mem_map,bucket_zero]

private lemma same_fourth (k : List ℕ) (h : k.length = 4) :
    Article169.M69.fourth (k.map Article169.M69.bin) =
      Article169.M69.fourth (k.map bucket) := by
  match k with
  | [a,b,c,d] =>
    simp only [Article169.M69.fourth,beq_iff_eq,List.map_cons,List.map_nil,
      List.cons.injEq,bucket_zero,bucket_one]
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h

/-- Endpoints of the coarsened bins in units of 1/18384000. -/
lemma price (s : List ℕ) (hb : ∀ i ∈ s, i < 25) :
    ((lowKey s).map bin |>.map lowEnd).sum +
      (s.length - (lowKey s).length) * 5414088 ≤ (s.map Z18.lowerPrice).sum ∧
    ((lowKey s).length = s.length →
      (s.map (Z18.upperPrice 5)).sum ≤ ((lowKey s).map bin |>.map highEnd).sum) := by
  have table : ∀ i ∈ range 25, (i < 16 →
      lowEnd (bin i) ≤ Z18.lowerPrice i ∧ Z18.upperPrice 5 i ≤ highEnd (bin i)) ∧
      (16 ≤ i → 5414088 ≤ Z18.lowerPrice i) := by decide +kernel
  induction s with
  | nil => simp [lowKey]
  | cons i s ih =>
    have hi := table i (mem_range.mpr (hb i (by simp)))
    obtain ⟨hl,hu⟩ := ih fun j hj ↦ hb j (by simp [hj])
    have hn : (lowKey s).length ≤ s.length := List.length_filter_le _ _
    unfold lowKey at *
    by_cases he : i < 16
    · obtain ⟨h1,h2⟩ := hi.1 he
      simp only [List.filter_cons,decide_eq_true he,ite_true,List.map_cons,
        List.sum_cons,List.length_cons]
      constructor
      · omega
      intro h
      have := hu (by omega)
      omega
    have := hi.2 (by omega)
    simp only [List.filter_cons,decide_eq_false he,Bool.false_eq_true,ite_false,List.map_cons,
      List.sum_cons,List.length_cons]
    constructor
    · rw [Nat.succ_sub hn,Nat.succ_mul,← add_assoc]
      exact (add_le_add hl this).trans_eq (Nat.add_comm _ _)
    · intro h
      exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_of_le hn)) h)

lemma feasible_live (hn : threshold ≤ N) (hp : p ∈ live N)
    (hr : (N-p).primeFactorsList.length = 5) :
    feasible (V20.low N (N-p)).length ((V20.low N (N-p)).map bin) := by
  obtain ⟨he,hb,_⟩ := X08.budget hp
  obtain ⟨hl,hu⟩ := price _ hb
  obtain ⟨hl',hu'⟩ := Z18.rank_budget hn hp hr
  rw [he,hr] at hl hu
  exact ⟨hl.trans_lt hl',fun h ↦ hu'.trans (hu h)⟩

lemma local_sum (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (hb : ∀ i ∈ s, i < 16)
    {n : ℕ} (hn : n ∈ [3,4,5]) :
    part (local3 n) s 3 ≤ part (upper3 n) (s.map bin) 3 := by
  unfold part Article169.M69.part bin
  rw [Article169.M69.sub_map,List.map_map]
  refine List.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hl,he⟩ := List.mem_sublistsLen.mp hk
  have hm := Article169.M69.mem_words (by decide : 16 ≤ 25)
    (hs.sublist hl) he (fun i hi ↦ hb i (hl.subset hi))
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check_triples k hm) _ hn)

lemma cost_bound (s : List ℕ) (hs : s.Pairwise (· ≤ ·)) (hb : ∀ i ∈ s, i < 16)
    (hn : s.length ∈ [3,4,5]) (hf : feasible s.length (s.map bin))
    (hu : s.length = 5 → 18384000 ≤ (s.map (Z18.upperPrice 5)).sum) :
    units s ≤ ((s.map fee).sum:ℤ) := by
  have hm : (s.map bin).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine hs.imp fun {i j} hij ↦ ?_
    unfold bin bucket
    split_ifs <;> omega
  have hc : ∀ i ∈ s.map bin, i < 5 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    unfold bin bucket
    split_ifs <;> decide
  have hw := Article169.M69.mem_words (by decide : 5 ≤ 25) hm (List.length_map (f:=bin)) hc
  have ht := (of_decide_eq_true (List.all_eq_true.mp (check_bins _ hn) _ hw)) hf
  have h4 : part coeff s 4 ≤ part fourth (s.map bin) 4 := by
    unfold part Article169.M69.part bin
    rw [Article169.M69.sub_map,List.map_map]
    refine List.sum_le_sum fun k hk ↦ ?_
    have hi := (List.mem_sublistsLen.mp hk).2
    exact (Article169.M69.fourth_le k hi).trans_eq (same_fourth k hi)
  have hr := Article169.M69.regroup s hb
  rw [same_base] at hr
  have h₁ := local_sum s hs hb hn
  rw [exact3 s _ rfl] at h₁
  have h₂ : moment s.length * 18384000 ≤
      moment s.length * ((s.map (Z18.upperPrice 5)).sum:ℤ) := by
    by_cases h : s.length = 5
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu h) (by rw [moment,ite_eq_left h]; decide)
    simp [moment,h]
  have hpos : 0 < scale s.length := by
    simp at hn
    unfold scale
    apply mul_pos <;> omega
  have hr' := mul_le_mul_of_nonneg_left hr hpos.le
  have h4' := mul_le_mul_of_nonneg_left h4 hpos.le
  have h₂' := mul_le_mul_of_nonneg_left h₂ hpos.le
  unfold cap at ht
  simp only [part,coeff,pair,fourth,bin] at h₁ h4'
  apply le_of_mul_le_mul_left _ hpos
  linarith only [ht,h₁,hr',h4',h₂']

lemma map_fee (s : List ℕ) : ((lowKey s).map fee).sum = (s.map fee).sum := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    unfold lowKey at *
    by_cases h : i < 16
    · simp [h,ih]
    have hz : fee i = 0 := by
      unfold fee
      rw [List.getD_eq_default]
      simpa using le_of_not_gt h
    simp [h,hz,ih]

lemma ledger (hn : threshold ≤ N) (hp : p ∈ rows5 N) :
    units (marks N (N-p)) ≤ (((marks N (N-p)).map fee).sum:ℤ) := by
  obtain ⟨hl,h5⟩ := mem_filter.mp hp
  obtain ⟨he,hb,hu⟩ := X08.budget hl
  have hv := A101N07.price_length _ hb
  have heq := he.trans h5
  have hlow : 3 ≤ (lowKey (marks N (N-p))).length := by omega
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hlen : (V20.low N (N-p)).length ≤ 5 := (List.length_filter_le _ _).trans heq.le
  have hx : (V20.low N (N-p)).length ∈ [3,4,5] := by
    change 3 ≤ (V20.low N (N-p)).length at hlow
    simp
    omega
  rw [V20.units_low,← map_fee]
  refine cost_bound _ hs (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
    hx (feasible_live hn hl h5) ?_
  intro h
  have he' : V20.low N (N-p) = marks N (N-p) :=
    List.filter_sublist.eq_of_length (h.trans heq.symm)
  rw [he']
  exact (Z18.rank_budget hn hl h5).2

open private Article169.BL03.cutoff from Route55.L03
open private Article169.R66A17.pool_of_live from R66A17
def rate (i : ℕ) : ℝ := (fee i : ℝ) / 10^7
def bill (N : ℕ) (f : ℕ → ℝ) := ∑ q ∈ G19.late N, rate (level N q) * f q
def incidence (N p : ℕ) :=
  ∑ q ∈ G19.late N, if q ∣ N-p then rate (level N q) else 0

lemma rate_nn (i : ℕ) : 0 ≤ rate i := by unfold rate; positivity

lemma factor_sum (N m : ℕ) :
    (((marks N m).map fee).sum:ℝ) / 10^7 =
      ∑ q ∈ m.primeFactors, rate (level N q) := by
  unfold marks
  rw [((List.perm_insertionSort (· ≤ ·) _).map fee).sum_eq,List.map_map]
  rw [← List.sum_toFinset _ (List.nodup_dedup _),List.toFinset_dedup,Nat.toFinset_factors,
    Nat.cast_sum,sum_div]
  rfl

lemma charged (hn : threshold ≤ N) (hp : p ∈ live N) :
    (((marks N (N-p)).map fee).sum:ℝ) / 10^7 ≤ incidence N p := by
  rw [factor_sum,incidence]
  let F := (N-p).primeFactors.filter fun q ↦ level N q < 16
  have sub : F ⊆ G19.late N := by
    intro q hq
    obtain ⟨hm,hu⟩ := mem_filter.mp hq
    have hpr := Nat.prime_of_mem_primeFactors hm
    exact mem_filter.mpr ⟨F18.mem_late.mpr ⟨hpr,
      (Article169.BL03.cutoff hn hpr).mpr ((mem_filter.mp hp).2.1.2 q hm),
      (F18.low_iff (above hn) hpr).mp hu⟩,
      F11.not_dvd_of_hit (Article169.R66A17.pool_of_live hp) hpr
        (Nat.dvd_of_mem_primeFactors hm)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun q ↦
    if q ∣ N-p then rate (level N q) else 0) sub fun q _ _ ↦ ite_nonneg (rate_nn _) le_rfl)
  have eq : (∑ q ∈ F, rate (level N q)) =
      ∑ q ∈ (N-p).primeFactors, rate (level N q) := by
    refine sum_subset (filter_subset _ _) fun q hq he ↦ ?_
    have hu : ¬ level N q < 16 := fun h ↦ he (mem_filter.mpr ⟨hq,h⟩)
    have hz : fee (level N q) = 0 := by
      unfold fee
      rw [List.getD_eq_default]
      simpa using le_of_not_gt hu
    simp [rate,hz]
  rw [← eq]
  exact sum_le_sum fun q hq ↦ le_of_eq
    (ite_eq_left (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)).symm

open GoldbachBelowTwo.Sieve
open C89N02 (term)
open R70A12 (wide)

lemma mass (hn : threshold ≤ N) : bill N (term N) ≤ 1.052222988331538947321 := by
  have ht : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * A90N06.budget i) ≤
      1052222988331538947321/10^21 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr ht
  push_cast at hr
  have hm : ∀ q ∈ G19.late N, level N q ∈ range 16 :=
    fun _ hq ↦ mem_range.mpr (A100N04.small_level hn hq)
  rw [bill,← sum_fiberwise_of_maps_to hm]
  refine le_trans ?_ (hr.trans_eq (by norm_num))
  refine sum_le_sum fun i hi ↦ ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A90N06.band_mass hn (mem_range.mp hi))
    (rate_nn i))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun q hq ↦ by rw [(mem_filter.mp hq).2]; rfl)

lemma discrepancy (hn : threshold ≤ N) (he : Even N) :
    bill N (excess N (wide N)) ≤ 1.8089021 * (0.000000000000504 * H N) := by
  have h := (sum_le_sum_of_subset_of_nonneg (A100N04.late_subset hn)
    (f := excess N (wide N)) (fun _ _ _ ↦ abs_nonneg _)).trans (C89N02.fullBV hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1.8089021))
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hcap : ∀ i ∈ range 16, fee i ≤ 18089021 := by decide +kernel
  have hu : (fee (level N q):ℝ) ≤ 18089021 := by
    exact_mod_cast hcap _ (mem_range.mpr (A100N04.small_level hn hq))
  unfold rate
  linarith only [hu]

theorem sieve (hn : threshold ≤ N) (he : Even N) :
    bill N (S14.count N) ≤ 13.576138162 * H N := by
  have hm : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have ht : bill N (S14.count N) ≤
      bill N (term N) * BE11.base N + bill N (excess N (wide N)) := by
    unfold bill
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    rw [mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left
      (C89N02.upper_test hn he (Prime55.facts hn hq).1) (rate_nn _)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hb := (mul_le_mul_of_nonneg_left (R70A12.density hn he) (BL01.mass_nonneg N)).trans
    (mul_le_mul_of_nonneg_right (R66A03.mass_le hn) (by positivity))
  have hh : BE11.base N ≤ (1.000000000001 * 12.902339439024) * H N := by
    refine hb.trans_eq ?_
    unfold H
    ring
  linarith only [ht,mul_le_mul_of_nonneg_right (mass hn) hm,hh,
    discrepancy hn he,P13.hpos (above hn)]

def refund (N : ℕ) := ∑ p ∈ V20.survivors N \ rows5 N, incidence N p

lemma refund_nn (N : ℕ) : 0 ≤ refund N :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ite_nonneg (rate_nn _) le_rfl

/-- Credit only the actual capped charge on each rank-five remainder. -/
def paid (N p : ℕ) := pay (charge N) (N-p) * J19.U N p

lemma paid_nn (N p : ℕ) : 0 ≤ paid N p :=
  mul_nonneg (sum_nonneg fun _ _ ↦ charge_nonneg N _ _) (J19.U_nonneg N p)

theorem classify (hn : threshold ≤ N) (hp : p ∈ rows5 N) :
    cost N p + paid N p ≤ incidence N p := by
  have hl := (mem_filter.mp hp).1
  have h := (Int.cast_le (R:=ℝ)).mpr (ledger hn hp)
  rw [Int.cast_natCast] at h
  change U20.residual N (N-p) + pay (charge N) (N-p) * J19.U N p ≤ _
  rw [J19.residual_add_payment hl,V17.positive,W,ite_eq_left (mem_filter.mp hl).2.1]
  exact max_le ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 10^7)).trans (charged hn hl))
    (sum_nonneg fun _ _ ↦ ite_nonneg (rate_nn _) le_rfl)

def extra (N : ℕ) := refund N + ∑ p ∈ rows5 N, paid N p

lemma extra_nn (N : ℕ) : 0 ≤ extra N :=
  add_nonneg (refund_nn N) (sum_nonneg fun _ _ ↦ paid_nn _ _)

theorem rank5_refund (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 5 + extra N ≤ 13.576138162 * H N := by
  have sub : rows5 N ⊆ V20.survivors N := by
    intro p hp
    have hl := (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨Article169.R66A17.pool_of_live hl,(mem_filter.mp hl).2.1⟩
  have eq : bill N (S14.count N) = ∑ p ∈ V20.survivors N, incidence N p := by
    unfold bill incidence
    simp only [S14.count,mul_comm (rate _),← nsmul_eq_mul,← sum_const,sum_filter]
    exact sum_comm
  refine le_trans ?_ (sieve hn he)
  rw [eq,← sum_sdiff sub,extra,add_left_comm]
  refine add_le_add le_rfl ?_
  change (∑ p ∈ rows5 N, cost N p) + (∑ p ∈ rows5 N, paid N p) ≤ _
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ hp ↦ classify hn hp

theorem rank5_sieve (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 5 ≤ 13.576138162 * H N :=
  (le_add_of_nonneg_right (extra_nn N)).trans (rank5_refund hn he)

#print axioms ledger
#print axioms classify
#print axioms extra_nn
#print axioms rank5_refund
#print axioms rank5_sieve

end Article169.A102N07
