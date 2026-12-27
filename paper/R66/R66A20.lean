import Finish64

/-! Rank seven. Retain all seven costs (including marks outside the low word)
and price the surviving signed envelope with two triple and ten pair moments. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.R66A20
open Finset Filter Tables Sift Angle Pricing Charge55 BQ16 Real
open private Article169.BP12.envelope Article169.BP12.apart from Route59.P12
open private Article169.BG12.fast from Route57.G12
open private Article169.BQ12.prime Article169.BQ12.fits Article169.BQ12.incl
  from Route60.Q12
open private Article169.BQ16.keys Article169.BQ16.apart Article169.BQ16.inject
  Article169.BQ16.acts from Route60.Q16
open private Article169.R64A09.in_strip Article169.R64A09.support Article169.R64A09.budget
  Article169.R64A09.main Article169.R64A09.piece Article169.R64A09.pair_point
  Article169.R64A09.entry_nonneg Article169.R64A09.weight Article169.R64A09.grid
  Article169.R64A09.entry Article169.R64A09.rectangle from R64A09
variable {N p i j : ℕ}

private def code (i : ℕ) := if i < 16 then BG12.bin i else 14

private def cost (i : ℕ) : ℕ :=
  [87000,105000,119500,134500,142750,151750,166750,183750,195312,201500,
   229750,241250,255750,262750,294500].getD i 1000000

/-- Two cubic and ten quadratic prices, in the order used by the moment sum. -/
structure Rates where
  early : ℕ
  middle : ℕ
  w33 : ℕ
  w34 : ℕ
  w35 : ℕ
  w36 : ℕ
  w44 : ℕ
  w45 : ℕ
  w46 : ℕ
  w55 : ℕ
  w56 : ℕ
  w66 : ℕ

def linear : Rates :=
  ⟨126792455,35113210,101132073,68396228,67433960,34716984,
   84716989,54622636,36320747,71823901,41622642,17157233⟩

def quadratic : Rates :=
  ⟨1607632665,2553993583,2598373650,1315522962,1660569451,922267727,
   2192364390,1683510860,821916389,1612022080,1111393762,468981824⟩

def counting : Rates := ⟨60,0,60,20,20,31,42,20,9,20,9,4⟩

/-- Integer ledger units. Equal-band pairs always use distinct primes. -/
def amount (r : Rates) (s : List ℕ) : ℕ :=
  let a := s.count 3
  let b := s.count 4
  let c := s.count 5
  let d := s.count 6
  r.early * (Duo55.hits s).choose 3 +
    r.middle * (s.count 1 + s.count 2).choose 3 +
    r.w33 * a.choose 2 + r.w34 * (a*b) + r.w35 * (a*c) + r.w36 * (a*d) +
    r.w44 * b.choose 2 + r.w45 * (b*c) + r.w46 * (b*d) +
    r.w55 * c.choose 2 + r.w56 * (c*d) + r.w66 * d.choose 2

private def check (t : List ℕ) : Bool :=
  let s := t.filter (· < 14)
  let v := Article169.BG12.fast s
  decide (v ≤ (amount linear s : ℤ) ∧
    (559245285 < v → s = [3,3,3,4,4,4,4]) ∧
    (0 < v → (3 ≤ Duo55.hits s ∨ 2 ≤ BQ12.marksIn s) ∧
       60 ≤ amount counting s ∧ v^2 ≤ (amount quadratic s : ℤ) * 10^7))

private theorem price {m q : ℕ} (hm : m < N) (hr : rough N m) (hq : q ∈ m.primeFactors) :
    (cost (code (level N q)) : ℝ) * log N ≤ 1000000 * log q := by
  have hN : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have hl := X08.level_lt N q
  have he : ((edges.getD (level N q) 0 : ℚ) : ℝ) ≤ log q / log N := by
    cases e : level N q with
    | zero =>
      change (((100 : ℚ) / 1149 : ℚ) : ℝ) ≤ _
      push_cast
      exact hr.2 q hq
    | succ j => exact Top.edge_le (by omega : j < 24) (by omega)
  have tab : ∀ i : Fin 25, (cost (code i.val) : ℚ) ≤ 1000000 * edges.getD i.val 0 :=
    by decide +kernel
  have hc : (cost (code (level N q)) : ℝ) ≤
      1000000 * ((edges.getD (level N q) 0 : ℚ) : ℝ) := by
    exact_mod_cast tab ⟨_,hl⟩
  rw [← le_div_iff₀ hN, mul_div_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_left he (by norm_num))

-- Refine X08.rough_budget with the new grid.
private theorem rough_budget {N m : ℕ} (hm : m < N) (hr : rough N m) :
    (m.primeFactorsList.map (fun q => cost (code (level N q)))).sum < 1000000 := by
  have hpos := lt_trans Nat.zero_lt_one hr.1
  have hN : 0 < log N := log_pos (by exact_mod_cast hr.1.trans hm)
  have hlt : log m < log N := log_lt_log (by exact_mod_cast hpos) (by exact_mod_cast hm)
  have prod : (m.primeFactorsList.map fun q : ℕ => (q : ℝ)).prod = (m : ℝ) := by
    rw [← Nat.cast_list_prod, Nat.prod_primeFactorsList hpos.ne']
  have nz : ∀ x ∈ m.primeFactorsList.map (fun q : ℕ => (q : ℝ)), x ≠ 0 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (Nat.pos_of_mem_primeFactorsList hq).ne'
  rw [← prod, log_list_prod nz, List.map_map] at hlt
  have hs : (m.primeFactorsList.map fun q => (cost (code (level N q)) : ℝ) * log N).sum ≤
      (m.primeFactorsList.map fun q : ℕ => 1000000 * log (q : ℝ)).sum :=
    List.sum_le_sum fun _ h => price hm hr (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr h)
  rw [List.sum_map_mul_right, List.sum_map_mul_left] at hs
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_ofNat, Nat.cast_list_sum, List.map_map, ← mul_lt_mul_iff_left₀ hN]
  exact hs.trans_lt (mul_lt_mul_of_pos_left hlt (by norm_num))

private theorem encode (hp : p ∈ live N) (rk : (N-p).primeFactorsList.length = 7) :
    (marks N (N-p)).map code ∈ X01.enum cost 7 1000000 0 := by
  obtain ⟨hc, hr, _⟩ := mem_filter.mp hp
  obtain ⟨hp', hpN, _, _, hsq⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hp'.pos.trans hpN) hp'.pos
  refine X01.mem_enum ?_ (by rw [List.length_map,(X08.budget hp).1,rk]) ?_ ?_ ?_
  · rw [List.pairwise_map]
    refine (show (marks N (N-p)).Pairwise (· ≤ ·) from
      List.pairwise_insertionSort (· ≤ ·) _).imp fun {u v} huv ↦ ?_
    unfold code BG12.bin
    split_ifs <;> omega
  · intro j hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hj
    unfold code BG12.bin
    split_ifs <;> omega
  · have perm := List.perm_insertionSort (· ≤ ·) ((N-p).primeFactorsList.map (level N))
    rw [marks, List.dedup_eq_self.mpr hsq.nodup_primeFactorsList,
      ((perm.map code).map cost).sum_eq,List.map_map,List.map_map]
    exact rough_budget hm hr
  · have h : ∀ j i : Fin 25, i.val ≤ j.val → cost i.val ≤ cost j.val := by decide +kernel
    exact fun u v huv hv ↦ h ⟨v,hv⟩ ⟨u,huv.trans_lt hv⟩ huv

private theorem stripCode (s : List ℕ) :
    (s.map code).filter (· < 14) = (s.filter (· < 16)).map BG12.bin := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have e : code i < 14 ↔ i < 16 := by unfold code BG12.bin; split_ifs <;> omega
    by_cases h : i < 16
    · have he : BG12.bin i < 14 := by unfold BG12.bin; split_ifs <;> omega
      simp [ih,h,show code i = BG12.bin i from ite_eq_left h,he]
    · simp [ih,e,h]

private def Valid := (X01.enum cost 7 1000000 0).all check = true

def word (N p : ℕ) := (V20.low N (N-p)).map BG12.bin

private theorem facts (cert : Valid) (hp : p ∈ live N)
    (rk : (N-p).primeFactorsList.length = 7) :
    U20.residual N (N-p) ≤ (amount linear (word N p) : ℝ) / 10^7 ∧
    (55.9245285 < U20.residual N (N-p) → word N p = [3,3,3,4,4,4,4]) ∧
    (0 < U20.residual N (N-p) →
      (3 ≤ Duo55.hits (word N p) ∨ 2 ≤ BQ12.marksIn (word N p)) ∧
      60 ≤ amount counting (word N p)) ∧
    U20.residual N (N-p) ^ 2 ≤ (amount quadratic (word N p):ℝ) / 10^7 := by
  have h := List.all_eq_true.mp cert _ (encode hp rk)
  simp only [check,stripCode,decide_eq_true_eq] at h
  let s := V20.low N (N-p)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hw : W N (N-p) ≤ (Article169.BG12.fast (word N p) : ℝ) / 10^7 := by
    rw [W,ite_eq_left (mem_filter.mp hp).2.1,V20.units_low]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Article169.BP12.envelope hs hb)
      (by norm_num)
  have hz : 0 ≤ pay (charge N) (N-p) := sum_nonneg fun j _ ↦ charge_nonneg N j _
  have hx : U20.residual N (N-p) ≤ max ((Article169.BG12.fast (word N p) : ℝ) / 10^7) 0 :=
    max_le_max ((sub_le_self _ hz).trans hw) le_rfl
  have pos (hu : 0 < U20.residual N (N-p)) :
      0 < Article169.BG12.fast (word N p) := by
    have hh := (lt_max_iff.mp (hu.trans_le hx)).resolve_right (lt_irrefl _)
    have hl : (0:ℝ) < Article169.BG12.fast (word N p) := by linarith only [hh]
    exact_mod_cast hl
  refine ⟨hx.trans (max_le ?_ (by positivity)),fun hu ↦ h.2.1 ?_,
    fun hu ↦ ⟨(h.2.2 (pos hu)).1,(h.2.2 (pos hu)).2.1⟩,?_⟩
  · have hh : Article169.BG12.fast (word N p) ≤ (amount linear (word N p) : ℤ) := h.1
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by norm_num)
  · have hh := (lt_max_iff.mp (hu.trans_le hx)).resolve_right (by norm_num)
    have hl : (559245285:ℝ) < Article169.BG12.fast (word N p) := by linarith only [hh]
    exact_mod_cast hl
  · by_cases hu : 0 < U20.residual N (N-p)
    · have hv := pos hu
      have hv' : (0:ℝ) < Article169.BG12.fast (word N p) := by exact_mod_cast hv
      rw [max_eq_left (by positivity)] at hx
      have hq : (Article169.BG12.fast (word N p) : ℝ)^2 ≤
          (amount quadratic (word N p) : ℝ) * 10^7 := by
        exact_mod_cast (h.2.2 hv).2.2
      refine (pow_le_pow_left₀ hu.le hx 2).trans ?_
      rw [div_pow]
      linarith only [hq]
    · rw [le_antisymm (le_of_not_gt hu) (show 0 ≤ U20.residual N (N-p) from le_max_right _ _)]
      norm_num
      positivity

-- R60.Q16 incidence identities, now over the four R64A09 bands.
local notation "inS" => Article169.R64A09.in_strip
local notation "acts" => Article169.BQ16.acts
local notation "keys" => Article169.BQ16.keys
local notation "base" => Article169.R64A09.main
local notation "grid" => Article169.R64A09.grid
local notation "wt" => Article169.R64A09.weight
local notation "budget" => Article169.R64A09.budget

private theorem pr {q : ℕ} (hi : i ∈ Ico 3 7) (hq : q ∈ J12a.band N i) : q.Prime :=
  Article169.BQ12.prime (inS hi hq)

private theorem cross_eq (hi : i ∈ Ico 3 7) (hj : j ∈ Ico 3 7) (hne : i ≠ j) (N : ℕ) :
    cross N i j = ∑ t ∈ keys N i j, acts N t := by
  rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
  simp only [Article169.BQ16.acts,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := J12a.band N i ×ˢ J12a.band N j)]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold countAt
  rw [sum_boole,← Nat.cast_mul,← card_product]
  congr 2
  ext ⟨r,s⟩
  simp only [mem_product,mem_filter]
  by_cases h : r ∈ J12a.band N i ∧ s ∈ J12a.band N j
  · have hpr : ∀ q ∈ ({r,s} : Finset ℕ), q.Prime := by
      simp [pr hi h.1,pr hj h.2]
    rw [modulus,← Q10.forall_dvd_iff_prod_dvd _ _ hpr]
    simp [h.1,h.2]
  · tauto

private theorem diag_eq (N : ℕ) (hi : i ∈ Ico 3 7) :
    BQ16.diag N i = ∑ t ∈ (J12a.band N i).powersetCard 2, acts N t := by
  simp only [BQ16.diag,countAt,Article169.BQ16.acts,← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := (J12a.band N i).powersetCard 2)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_boole, ← card_powersetCard]
  have hpr (q : ℕ) (hq : q ∈ J12a.band N i) := pr hi hq
  congr 2
  ext t
  rw [mem_filter, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨hs,hc⟩
    have h : t ⊆ J12a.band N i := hs.trans (filter_subset _ _)
    exact ⟨⟨h,hc⟩,(Q10.forall_dvd_iff_prod_dvd t _ (fun q hq ↦ hpr q (h hq))).mp
      (fun _ hq ↦ (mem_filter.mp (hs hq)).2)⟩
  · rintro ⟨⟨hs,hc⟩,hd⟩
    have h := (Q10.forall_dvd_iff_prod_dvd t _ (fun q hq ↦ hpr q (hs hq))).mpr hd
    exact ⟨fun q hq ↦ mem_filter.mpr ⟨hs hq,h q hq⟩,hc⟩


private theorem compare_set (hn : threshold ≤ N) (he : Even N) {S : Finset (Finset ℕ)}
    (hs : S ⊆ BQ12.pairs N) :
    (∑ t ∈ S, acts N t) ≤ (∑ t ∈ S, base N t) + 3 * totalErr N := by
  have herr := BM17.mixed_abs_sum (s := S) (D := BE07.radius N) hn
    (fun _ h ↦ Article169.BQ12.fits hn (hs h))
    (fun _ h ↦ Article169.R64A09.support hn (hs h)) true
    (by norm_num : (0:ℝ) ≤ 2) (fun _ _ ↦ BL17.beta_le_two hn he _ _)
  rw [show (3:ℝ) = 1+2 by norm_num]
  refine le_trans ?_ (add_le_add le_rfl herr)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ ↦ (Test53.tests hn he
    (by norm_num [ordinary] : 0 < ordinary) (modulus t) (BE07.radius N t)).2.trans ?_
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

private def cell (N : ℕ) (x : ℕ × ℕ) :=
  (T09.X N * Q11.density (small N ordinary)) * wt N x

private theorem cell_nn (hn : threshold ≤ N) (he : Even N) (x : ℕ × ℕ) :
    0 ≤ cell N x :=
  mul_nonneg (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
    (sum_nonneg (Article169.R64A09.entry_nonneg hn x))

private theorem box (hn : threshold ≤ N) (he : Even N)
    (hi : i ∈ Ico 3 7) (hj : j ∈ Ico 3 7) :
    (∑ x ∈ J12a.band N i ×ˢ J12a.band N j, cell N x) ≤
      (T09.X N * Q11.density (small N ordinary)) * (budget i j:ℝ) := by
  unfold cell
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  refine le_trans ?_ (Article169.R64A09.rectangle hn hi hj)
  rw [sum_comm, ← sum_product']
  refine sum_le_sum fun x hx ↦ le_of_eq ?_
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  unfold Article169.R64A09.weight
  rw [sum_eq_single_of_mem (i,j) (show (i,j) ∈ grid from mem_product.mpr ⟨hi,hj⟩)]
  · exact ite_eq_left hx
  · rintro ⟨r,s⟩ _ hne
    refine ite_eq_right ?_
    intro hm
    obtain ⟨hr,hs⟩ := mem_product.mp hm
    exact hne (Prod.ext ((mem_filter.mp hr).2.symm.trans (mem_filter.mp hp).2)
      ((mem_filter.mp hs).2.symm.trans (mem_filter.mp hq).2))

private theorem cmp (hn : threshold ≤ N) (he : Even N) {q : ℕ}
    (hi : i ∈ Ico 3 7) (hj : j ∈ Ico 3 7)
    (hp : p ∈ J12a.band N i) (hq : q ∈ J12a.band N j) (hne : p ≠ q) :
    base N {p,q} ≤ cell N (p,q) :=
  Article169.R64A09.pair_point hn he (inS hi hp) (inS hj hq) hne

private theorem ordered (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 3 7) :
    2 * (∑ t ∈ (J12a.band N i).powersetCard 2, base N t) ≤
      (T09.X N * Q11.density (small N ordinary)) * (budget i i:ℝ) := by
  let S := J12a.band N i ×ˢ J12a.band N i
  let g := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hz : ∀ z ∈ S, 0 ≤ cell N z := fun z _ ↦ cell_nn hn he z
  rw [mul_sum]
  refine le_trans (b := ∑ t ∈ (J12a.band N i).powersetCard 2,
    ∑ z ∈ S with g z = t, cell N z) (sum_le_sum ?_) ?_
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hc
    have hp := hs (mem_insert_self _ _)
    have hq := hs (mem_insert_of_mem (mem_singleton_self _))
    have sub : {(p,q),(q,p)} ⊆ S.filter (fun z ↦ g z = {p,q}) := by
      intro z hz'
      rcases mem_insert.mp hz' with rfl | hz'
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      · rw [mem_singleton.mp hz']
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,pair_comm _ _⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := cell N) sub
      (fun z h _ ↦ hz z (mem_filter.mp h).1))
    rw [sum_pair (show (p,q) ≠ (q,p) by simp [hpq]), two_mul]
    refine add_le_add (cmp hn he hi hi hp hq hpq) ?_
    rw [pair_comm p q]
    exact cmp hn he hi hi hq hp hpq.symm
  · rw [sum_fiberwise_eq_sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z h _ ↦ hz z h)).trans
      (box hn he hi hi)

private theorem diag_upper (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 3 7)
    {B : ℚ} (hb : 0 ≤ budget i i ∧ 12.902353 * budget i i ≤ 2 * B) :
    BQ16.diag N i ≤ (B:ℝ) * H N + 3 * totalErr N := by
  rw [diag_eq N hi]
  have ht : (J12a.band N i).powersetCard 2 ⊆ BQ12.pairs N := by
    intro t h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨fun _ hq ↦ inS hi (hs hq),hc⟩
  refine (compare_set hn he ht).trans (add_le_add ?_ le_rfl)
  have hh := (ordered hn he hi).trans (mul_le_mul_of_nonneg_right
    (Integrated56.product hn he) (Rat.cast_nonneg.mpr hb.1))
  have hu := (Rat.cast_le (K := ℝ)).mpr hb.2
  push_cast at hu
  linarith only [hh,mul_le_mul_of_nonneg_right hu (P13.hpos (above hn)).le]

private theorem cross_upper (hn : threshold ≤ N) (he : Even N)
    (hi : i ∈ Ico 3 7) (hj : j ∈ Ico 3 7) (hne : i ≠ j)
    {B : ℚ} (hb : 0 ≤ budget i j ∧ 12.902353 * budget i j ≤ B) :
    cross N i j ≤ (B:ℝ) * H N + 3 * totalErr N := by
  rw [cross_eq hi hj hne]
  have ht : keys N i j ⊆ BQ12.pairs N := by
    intro t h
    obtain ⟨⟨p,q⟩,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    refine mem_powersetCard.mpr ⟨?_,card_eq_two.mpr
      ⟨p,q,Article169.BQ16.apart hne hp hq,rfl⟩⟩
    intro r hr
    change r ∈ ({p,q} : Finset ℕ) at hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact inS hi hp
    · exact inS hj hq
  refine (compare_set hn he ht).trans (add_le_add ?_ le_rfl)
  rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
  have hh := (box hn he hi hj).trans (mul_le_mul_of_nonneg_right
    (Integrated56.product hn he) (Rat.cast_nonneg.mpr hb.1))
  have hu := (Rat.cast_le (K := ℝ)).mpr hb.2
  push_cast at hu
  refine le_trans ?_ (show (∑ x ∈ J12a.band N i ×ˢ J12a.band N j, cell N x) ≤ (B:ℝ)*H N by
    linarith only [hh,mul_le_mul_of_nonneg_right hu (P13.hpos (above hn)).le])
  refine sum_le_sum fun x hx ↦ ?_
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  exact cmp hn he hi hj hp hq (Article169.BQ16.apart hne hp hq)

open private Article169.BQ12.counts from Route60.Q12

private theorem label (hp : p ∈ V20.survivors N) (hi : i < 8) :
    (word N p).count i = countAt N p i := by
  rw [countAt,BN01.band_card hp (by omega : i < 16),word]
  generalize V20.low N (N-p) = s
  induction s with
  | nil => rfl
  | cons j s ih =>
    have hj : BG12.bin j = i ↔ j = i := by unfold BG12.bin; split_ifs <;> omega
    simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,hj]

/-- Cost before applying any upper bound on the observable moments. -/
def tariff (r : Rates) (scale : ℝ) (N : ℕ) : ℝ :=
  ((r.early:ℝ) / scale) * (∑ p ∈ V20.survivors N,
    ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ)) +
    ((r.middle:ℝ) / scale) * BP12.third N (BP12.middle N) +
    ((r.w33:ℝ) / scale) * BQ16.diag N 3 + ((r.w34:ℝ) / scale) * cross N 3 4 +
    ((r.w35:ℝ) / scale) * cross N 3 5 + ((r.w36:ℝ) / scale) * cross N 3 6 +
    ((r.w44:ℝ) / scale) * BQ16.diag N 4 + ((r.w45:ℝ) / scale) * cross N 4 5 +
    ((r.w46:ℝ) / scale) * cross N 4 6 +
    ((r.w55:ℝ) / scale) * BQ16.diag N 5 + ((r.w56:ℝ) / scale) * cross N 5 6 +
    ((r.w66:ℝ) / scale) * BQ16.diag N 6

theorem sum_price (r : Rates) (scale : ℝ) (N : ℕ) :
    (∑ p ∈ V20.survivors N, (amount r (word N p):ℝ) / scale) = tariff r scale N := by
  simp only [tariff,BP12.third,BQ16.diag,cross,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [BP12.middle,filter_union,card_union_of_disjoint
    ((Article169.BP12.apart N).mono (filter_subset _ _) (filter_subset _ _))]
  have he : Duo55.hits (word N p) = Duo55.hits (V20.low N (N-p)) :=
    (Article169.BQ12.counts _).1
  simp only [amount,he,label hp (by decide : 1 < 8),label hp (by decide : 2 < 8),
    label hp (by decide : 3 < 8),label hp (by decide : 4 < 8),label hp (by decide : 5 < 8),
    label hp (by decide : 6 < 8),Nat.cast_add,Nat.cast_mul]
  unfold countAt
  ring

def pool (N : ℕ) := (live N).filter (fun p ↦ (N-p).primeFactorsList.length = 7)

private theorem subset_pool (hn : threshold ≤ N) : pool N ⊆ V20.survivors N :=
  (filter_subset _ _).trans (Article169.BQ12.incl hn)

/-- The estimate with the progression error retained explicitly. -/
theorem tariff_bounds (hn : threshold ≤ N) (he : Even N) :
    tariff linear (10^7) N ≤ 9.6512953694 * H N + 221.9547174 * totalErr N ∧
    tariff quadratic (10^7) N ≤ 204.462182464 * H N + 5564.5648029 * totalErr N ∧
    tariff counting 60 N ≤ 0.640656978444 * H N + 14.75 * totalErr N := by
  have h33 := diag_upper hn he (by decide : 3 ∈ Ico 3 7)
    (B := 0.0318441765) (by decide +kernel)
  have h34 := cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516964) (by decide +kernel)
  have h35 := cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1112170260) (by decide +kernel)
  have h36 := cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1244716388) (by decide +kernel)
  have h44 := diag_upper hn he (by decide : 4 ∈ Ico 3 7)
    (B := 0.0364167218) (by decide +kernel)
  have h45 := cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 5 ∈ Ico 3 7)
    (by decide) (B := 0.1193396319) (by decide +kernel)
  have h46 := cross_upper hn he (by decide : 4 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.1340895512) (by decide +kernel)
  have h55 := diag_upper hn he (by decide : 5 ∈ Ico 3 7)
    (B := 0.0981722493) (by decide +kernel)
  have h56 := cross_upper hn he (by decide : 5 ∈ Ico 3 7) (by decide : 6 ∈ Ico 3 7)
    (by decide) (B := 0.2220105652) (by decide +kernel)
  have h66 := diag_upper hn he (by decide : 6 ∈ Ico 3 7)
    (B := 0.1267596899) (by decide +kernel)
  push_cast at h33 h34 h35 h36 h44 h45 h46 h55 h56 h66
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [tariff,linear,quadratic,counting] <;>
    linarith only [h33,h34,h35,h36,h44,h45,h46,h55,h56,h66,BP17.explicit_all hn he,
    BP12.mixed hn he,P13.hpos (above hn)]

def peak (N : ℕ) := (pool N).filter (fun p ↦ 55.9245285 < U20.residual N (N-p))

private theorem peak_aux (cert : Valid) (hn : threshold ≤ N) :
    12 * ((peak N).card:ℝ) ≤ cross N 3 4 := by
  have hs : peak N ⊆ V20.survivors N := (filter_subset _ _).trans (subset_pool hn)
  have h (p : ℕ) (hp : p ∈ peak N) : (12:ℝ) ≤ (countAt N p 3:ℝ) * countAt N p 4 := by
    obtain ⟨ht,hh⟩ := mem_filter.mp hp
    have h' := (facts cert (mem_filter.mp ht).1 (mem_filter.mp ht).2).2.1 hh
    rw [← label (hs hp) (by decide : 3 < 8),← label (hs hp) (by decide : 4 < 8),h']
    norm_num
  have ht := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_comm] at ht
  exact ht.trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity))
set_option maxHeartbeats 480000000 in
private theorem certified : (X01.enum cost 7 1000000 0).all check = true := by
  decide +kernel

#print axioms certified

/-- A positive rank-seven price needs an early triple or a pair in the middle strip. -/
theorem support (hp : p ∈ pool N) (hr : 0 < U20.residual N (N-p)) :
    3 ≤ Duo55.hits (V20.low N (N-p)) ∨ 2 ≤ BQ12.marksIn (V20.low N (N-p)) := by
  have h := ((facts certified (mem_filter.mp hp).1 (mem_filter.mp hp).2).2.2.1 hr).1
  simpa only [word,(Article169.BQ12.counts _).1,(Article169.BQ12.counts _).2] using h

/-- Above the runner-up the actual sorted marks are determined, before binning. -/
theorem peak_shape (hp : p ∈ peak N) : marks N (N-p) = [3,3,3,4,4,4,4] := by
  obtain ⟨ht,hh⟩ := mem_filter.mp hp
  obtain ⟨hl,hk⟩ := mem_filter.mp ht
  have h := (facts certified hl hk).2.1 hh
  have he : ((marks N (N-p)).map code).filter (· < 14) = [3,3,3,4,4,4,4] :=
    (stripCode _).trans h
  have hsub : List.Sublist (((marks N (N-p)).map code).filter (· < 14)) ((marks N (N-p)).map code) :=
    List.filter_sublist
  have hw := hsub.eq_of_length (by rw [he,List.length_map,(X08.budget hl).1,hk]; rfl)
  rw [hw] at he
  have hi : (marks N (N-p)).map code = (marks N (N-p)).map id := by
    refine List.map_congr_left fun i hi ↦ ?_
    have hm : code i ∈ [3,3,3,4,4,4,4] := by rw [← he]; exact List.mem_map_of_mem hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hm
    change code i = i
    unfold code BG12.bin at hm ⊢
    split_ifs at hm ⊢ <;> omega
  rw [hi,List.map_id] at he
  exact he

theorem of_shape (hp : p ∈ pool N) (hm : marks N (N-p) = [3,3,3,4,4,4,4]) :
    U20.residual N (N-p) = 56.1509435 := by
  have hz := Z16.pay_eq_zero_of_no15 (N := N) (m := N-p) (by rw [hm]; decide)
  have hv : Pattern.score [3,3,3,4,4,4,4] = 561509435 := by decide +kernel
  rw [U20.residual,hz,sub_zero,W,ite_eq_left (mem_filter.mp (mem_filter.mp hp).1).2.1,
    hm,← Pattern.score_eq,hv]
  norm_num

/-- The upper tail is an atom, and it is attained arbitrarily far out. -/
theorem sharp_tail (B : ℕ) :
    ∃ N ≥ max threshold B, Even N ∧ ∃ p ∈ peak N,
      marks N (N-p) = [3,3,3,4,4,4,4] ∧ U20.residual N (N-p) = 56.1509435 := by
  obtain ⟨N,hn,he,p,hp,hk,hw⟩ := (R64A13.rank7_max B).1
  have ht : p ∈ peak N := mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hk⟩,by rw [hw]; norm_num⟩
  exact ⟨N,hn,he,p,ht,peak_shape ht,hw⟩

def positive (N : ℕ) := (pool N).filter (fun p ↦ 0 < U20.residual N (N-p))
def squares (N : ℕ) := ∑ p ∈ pool N, U20.residual N (N-p) ^ 2
def unused (N : ℕ) :=
  ∑ p ∈ V20.survivors N \ pool N, (amount linear (word N p):ℝ) / 10^7

theorem unused_nonneg (N : ℕ) : 0 ≤ unused N := sum_nonneg fun _ _ ↦ by positivity

/-- Keep the cost on the other ranks separately and return the exact overcharge
on every occurrence of the top word. -/
theorem weighted (hn : threshold ≤ N) :
    reduced N (charge N) 7 + 107.0943454 * ((peak N).card:ℝ) + unused N ≤
      tariff linear (10^7) N := by
  have aux (p : ℕ) (hp : p ∈ pool N) :
      U20.residual N (N-p) + (if 55.9245285 < U20.residual N (N-p)
        then 107.0943454 else 0) ≤ (amount linear (word N p):ℝ) / 10^7 := by
    have h := facts certified (mem_filter.mp hp).1 (mem_filter.mp hp).2
    split
    · rename_i hu
      have ht : p ∈ peak N := mem_filter.mpr ⟨hp,hu⟩
      rw [h.2.1 hu,of_shape hp (peak_shape ht),
          show amount linear [3,3,3,4,4,4,4] = 1632452889 by decide +kernel]
      norm_num
    · rw [add_zero]
      exact h.1
  have hx := sum_le_sum aux
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (107.0943454:ℝ)] at hx
  rw [← sum_price,← sum_sdiff (subset_pool hn),add_comm]
  exact add_le_add le_rfl hx

theorem weighted_sq (hn : threshold ≤ N) : squares N ≤ tariff quadratic (10^7) N := by
  rw [← sum_price]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_pool hn)
    (fun _ _ _ ↦ by positivity))
  exact sum_le_sum fun p hp ↦
    (facts certified (mem_filter.mp hp).1 (mem_filter.mp hp).2).2.2.2

theorem weighted_count (hn : threshold ≤ N) :
    ((positive N).card:ℝ) ≤ tariff counting 60 N := by
  have hs : positive N ⊆ V20.survivors N := (filter_subset _ _).trans (subset_pool hn)
  rw [← sum_price]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity))
  rw [show ((positive N).card:ℝ) = ∑ _p ∈ positive N, (1:ℝ) by simp]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨ht,hh⟩ := mem_filter.mp hp
  have hu := ((facts certified (mem_filter.mp ht).1 (mem_filter.mp ht).2).2.2.1 hh).2
  have hx : (60:ℝ) ≤ amount counting (word N p) := by exact_mod_cast hu
  linarith only [hx]

theorem finite (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 7 + 107.0943454 * ((peak N).card:ℝ) + unused N ≤
        9.6512953694 * H N + 221.9547174 * totalErr N ∧
    squares N ≤ 204.462182464 * H N + 5564.5648029 * totalErr N ∧
    ((positive N).card:ℝ) ≤ 0.640656978444 * H N + 14.75 * totalErr N ∧
    12 * ((peak N).card:ℝ) ≤ 0.0680516964 * H N + 3 * totalErr N := by
  obtain ⟨ha,hb,hc⟩ := tariff_bounds hn he
  have hd := cross_upper hn he (by decide : 3 ∈ Ico 3 7) (by decide : 4 ∈ Ico 3 7)
    (by decide) (B := 0.0680516964) (by decide +kernel)
  push_cast at hd
  exact ⟨(weighted hn).trans ha,(weighted_sq hn).trans hb,(weighted_count hn).trans hc,
    (peak_aux certified hn).trans hd⟩

/-- Unconditional pointwise bounds for all sufficiently large even integers.
No additional distribution hypothesis occurs in the conclusion. -/
theorem main : ∀ᶠ N : ℕ in atTop, Even N →
    reduced N (charge N) 7 ≤ 9.65129537 * H N ∧
    reduced N (charge N) 7 + 107.0943454 * ((peak N).card:ℝ) + unused N ≤
        9.65129537 * H N ∧
    squares N ≤ 204.462182465 * H N ∧
    ((positive N).card:ℝ) ≤ 0.640656978445 * H N ∧
    ((peak N).card:ℝ) ≤ 0.005670974701 * H N := by
  filter_upwards [Prefix54.eventual, eventually_ge_atTop threshold] with N hb hn he
  obtain ⟨ha,hq,hc,ht⟩ := finite hn he
  have hp := P13.hpos (above hn)
  have hu := Band55.small_error hn hb
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [ha,hp,hu,unused_nonneg N,Nat.cast_nonneg (α := ℝ) (peak N).card]
  · linarith only [ha,hp,hu]
  · linarith only [hq,hp,hu]
  · linarith only [hc,hp,hu]
  · linarith only [ht,hp,hu]

#print axioms support
#print axioms peak_shape
#print axioms of_shape
#print axioms sharp_tail
#print axioms tariff_bounds
#print axioms finite
#print axioms main

/-! A limitation of these twelve constraints considered in isolation. The masses
are multiples of 10^(-13) in units of H. No simultaneous realization by one N
is asserted. All marked intervals straddle total exponent one in aggregate.
There is no label 15, so no slot can alter an individual word's price. -/
abbrev Model := List (ℕ × List ℕ)

def model : Model := [
  (193338210999,[0,0,3,3,7,7,7]),
  (646539019999,[0,0,3,4,6,7,8]),
  (347970259999,[0,0,3,5,6,7,7]),
  (347178246000,[0,0,4,4,6,7,7]),
  (224533751733,[0,0,5,5,5,7,7]),
  (308121237799,[0,0,5,5,6,6,7]),
  (159912610200,[0,0,5,6,6,6,6]),
  (1291252534169,[0,1,2,3,7,7,7]),
  (125103554000,[0,1,3,3,6,7,7]),
  (1193396319000,[0,2,2,4,5,7,8]),
  (16988972000,[1,1,3,4,4,7,7]),
  (764200000000,[1,2,2,3,5,7,7])]

def moment (m : Model) (f : List ℕ → ℕ) : ℚ :=
  ((m.map fun x ↦ x.1 * f x.2).sum : ℚ) / 10^13

def pair (m : Model) (i j : ℕ) :=
  moment m fun s ↦ if i = j then (s.count i).choose 2 else s.count i * s.count j

def allowed (m : Model) : Prop :=
  (∀ x ∈ m, x.2.length = 7 ∧ x.2.Pairwise (· ≤ ·) ∧ (∀ i ∈ x.2, i < 15) ∧
    (x.2.map (fun i ↦ edges.getD i 0)).sum < 1 ∧
    1 < (x.2.map (fun i ↦ edges.getD (i+1) 0)).sum) ∧
  moment m (fun s ↦ (Duo55.hits s).choose 3) ≤ 0.324884885317 ∧
  moment m (fun s ↦ (s.count 1 + s.count 2).choose 3) ≤ 0.07642 ∧
  pair m 3 3 ≤ 0.0318441765 ∧ pair m 3 4 ≤ 0.0680516964 ∧
  pair m 3 5 ≤ 0.1112170260 ∧ pair m 3 6 ≤ 0.1244716388 ∧
  pair m 4 4 ≤ 0.0364167218 ∧ pair m 4 5 ≤ 0.1193396319 ∧
  pair m 4 6 ≤ 0.1340895512 ∧ pair m 5 5 ≤ 0.0981722493 ∧
  pair m 5 6 ≤ 0.2220105652 ∧ pair m 6 6 ≤ 0.1267596899

private instance (m : Model) : Decidable (allowed m) := by
  unfold allowed
  infer_instance

/-- Exact positive part of the original ledger, divided by both scale factors. -/
def value (m : Model) : ℚ :=
  ((m.map fun x ↦ x.1 * (Pattern.score x.2).toNat).sum : ℚ) / 10^20

theorem feasible : allowed model := by decide +kernel

set_option maxHeartbeats 120000000 in
theorem exact_score : value model = 9.6108126476676623728 := by decide +kernel

/-- An obstruction for arbitrary deductions using only the listed constraints. -/
theorem obstruction {b : ℚ} (h : ∀ m, allowed m → value m ≤ b) :
    9.6108126476676623728 ≤ b := exact_score.symm.trans_le (h model feasible)

theorem budget_gap : Angle.p 7 + 3/4 * 0.00001 < 0.029218 ∧
    (9.6108126 : ℝ) < (value model : ℝ) := by
  rw [exact_score]
  norm_num [Angle.p,Angle.numerators,Angle.common,List.getD]

#print axioms obstruction
#print axioms budget_gap
end Article169.R66A20
