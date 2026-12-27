import A90N02
import A90N07

/-! Signed sieve on squarefree marked products. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.B90N02
open Finset Real Sift A90N02 C89N08
open V04 (size)
open private Article169.A76N10.reciprocal Article169.A76N10.width from A76N10
variable {N p q r d : ℕ} {t : Finset ℕ}

theorem prime_live (hq : q ∈ live N) : q.Prime :=
  (mem_filter.mp (V04.mem_band.mp hq).1).2

theorem inject {s : Finset (Finset ℕ)} (h : ∀ t ∈ s, t ⊆ live N) :
    Set.InjOn modulus ↑s :=
  V11.modulus_injOn fun t ht _ hq ↦ prime_live (h t ht hq)

theorem size_prod (hs : t ⊆ live N) :
    size N (modulus t) = ∑ q ∈ t, size N q := by
  have hp : ∀ q ∈ t, (q:ℝ) ≠ 0 :=
    fun q hq ↦ (Nat.cast_pos.mpr (prime_live (hs hq)).pos).ne'
  unfold size modulus
  rw [Nat.cast_prod,log_prod hp,sum_div]

theorem available (hs : t ⊆ live N) (hu : ∑ q ∈ t, size N q ≤ 0.456899) :
    usable N (modulus t) := by
  refine ⟨prod_pos (fun q hq ↦ (prime_live (hs hq)).pos),
    Nat.coprime_prod_left_iff.mpr (fun q hq ↦ (live_usable (hs hq)).2.1),
    fun a ha ↦ Nat.coprime_prod_left_iff.mpr (fun q hq ↦
      (live_usable (hs hq)).2.2.1 a ha),?_⟩
  rw [size_prod hs]
  linarith only [hu]

theorem eta (hn : threshold ≤ N) :
    (∑ q ∈ live N, Z13.a q) ≤ log (0.334/0.043) + 1/10^12 :=
  Article169.A76N10.reciprocal hn (by norm_num : (0.01:ℝ) ≤ 0.043)
    (by norm_num : (0.043:ℝ) ≤ 0.334)

theorem eta_nn (hq : q ∈ live N) : 0 ≤ Z13.a q := by
  unfold Z13.a
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (prime_live hq).one_le))

theorem product_mass (hn : threshold ≤ N) :
    (∑ t ∈ (live N).powerset, (1:ℝ)/(modulus t).totient) ≤ 7.768 := by
  have he : (∑ t ∈ (live N).powerset, (1:ℝ)/(modulus t).totient) =
      ∏ q ∈ live N, (1 + Z13.a q) := by
    rw [prod_one_add]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [← Z13.rho_eq (fun q hq ↦ prime_live (mem_powerset.mp ht hq)),Y05.rho]
  rw [he]
  refine le_trans (b:=∏ q ∈ live N, exp (Z13.a q)) (prod_le_prod₀
    (fun _ hq ↦ add_nonneg zero_le_one (eta_nn hq)) (fun q _ ↦ ?_)) ?_
  · rw [add_comm]
    exact add_one_le_exp _
  rw [← exp_sum]
  refine (exp_le_exp.mpr (eta hn)).trans ?_
  rw [exp_add,exp_log (by norm_num)]
  have hx : exp ((1:ℝ)/10^12) ≤ 1.000001 := by
    have h := Real.add_one_le_exp (-((1:ℝ)/10^12))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at h
    linarith only [h]
  linarith only [hx]

/-- A single simultaneous bound. There is no factor for the number of ranks. -/
theorem full_family (hn : threshold ≤ N) (he : Even N)
    (s : Finset (Finset ℕ)) (w : Finset ℕ → ℝ)
    (hs : ∀ t ∈ s, t ⊆ live N) (hu : ∀ t ∈ s, ∑ q ∈ t, size N q ≤ 0.456899)
    (hw : ∀ t ∈ s, |w t| ≤ 1) :
    (∑ t ∈ s, w t * oriented N (modulus t) (w t)) -
      (∑ t ∈ s, w t * siftAP N (modulus t)) ≤ 6.31e-12 * H N := by
  let W (d : ℕ) := w d.primeFactors
  have eq (t : Finset ℕ) (ht : t ∈ s) : W (modulus t) = w t := by
    unfold W
    rw [show (modulus t).primeFactors = t from Nat.primeFactors_prod
      (fun q hq ↦ prime_live (hs t ht hq))]
  have h := signed_family hn he (s.image modulus) W (by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact available (hs t ht) (hu t ht)) (by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    rw [eq t ht]
    exact hw t ht)
  rw [sum_image (inject hs),sum_image (inject hs),sum_image (inject hs)] at h
  have hm : (∑ t ∈ s, (1:ℝ)/(modulus t).totient) ≤ 7.768 :=
    (sum_le_sum_of_subset_of_nonneg (show s ⊆ (live N).powerset from
      fun t ht ↦ mem_powerset.mpr (hs t ht)) (fun _ _ _ ↦ by positivity)).trans (product_mass hn)
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · congr 1
    · exact sum_congr rfl fun t ht ↦ by rw [eq t ht]
    exact sum_congr rfl fun t ht ↦ by rw [eq t ht]
  linarith only [mul_le_mul_of_nonneg_left hm (P13.hpos (above hn)).le,P13.hpos (above hn)]

#print axioms available
#print axioms product_mass
#print axioms full_family


theorem pair_table : ∀ i ∈ range 12, ∀ j ∈ range 12,
    twoFee i j ≤ 814080012 ∧
      (twoFee i j ≠ 0 → edge (i+1) + edge (j+1) ≤ 425) := by decide +kernel

theorem label_upper (hq : q ∈ live N) :
    size N q < (edge (label N q + 1) : ℝ) / 1000 := by
  have h : q ∈ active N (label N q) := mem_filter.mpr ⟨hq,rfl⟩
  rw [active_eq_band N (active_map hq)] at h
  exact (V04.mem_band.mp h).2.2.2

theorem pair_support (hq : q ∈ live N) (hr : r ∈ live N)
    (hf : twoFee (label N q) (label N r) ≠ 0) :
    size N q + size N r < 0.425 := by
  have hh := (pair_table _ (active_map hq) _ (active_map hr)).2 hf
  have hx : (edge (label N q + 1) : ℝ) + edge (label N r + 1) ≤ 425 := by
    exact_mod_cast hh
  linarith only [hx,label_upper hq,label_upper hr]

#print axioms pair_support

/-- Count distinct sets of marks. On duplicate-free rows this is exact. -/
theorem sublist_mass (l : List ℕ) (k : ℕ) (f : List ℕ → ℕ) (g : Finset ℕ → ℕ)
    (h : ∀ v : List ℕ, v.Sublist l → v.Nodup → v.length = k → f v = g v.toFinset) :
    let a := ∑ t ∈ l.toFinset.powersetCard k, g t
    let b := ((l.sublistsLen k).map f).sum
    a ≤ b ∧ (l.Nodup → a = b) := by
  induction l generalizing k f g with
  | nil =>
    cases k with
    | zero => simp [h [] (by simp) (by simp) rfl]
    | succ k => simp [powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < k+1)]
  | cons a l ih =>
    cases k with
    | zero => simp [h [] (by simp) (by simp) rfl]
    | succ k =>
      have tail := ih (k+1) f g (fun v hv ↦ h v (hv.cons a))
      dsimp only at tail ⊢
      rw [List.sublistsLen_succ_cons,List.map_append,List.sum_append,List.map_map,
        List.toFinset_cons]
      by_cases ha : a ∈ l.toFinset
      · rw [insert_eq_of_mem ha]
        exact ⟨tail.1.trans (Nat.le_add_right _ _),fun hn ↦
          ((List.nodup_cons.mp hn).1 (List.mem_toFinset.mp ha)).elim⟩
      have head := ih k (f ∘ List.cons a) (g ∘ insert a) (by
        intro v hv hvn hvk
        have hav : a ∉ v := fun hm ↦ ha (List.mem_toFinset.mpr (hv.subset hm))
        simpa only [Function.comp_apply,List.toFinset_cons] using
          h (a::v) (hv.cons_cons a) (List.nodup_cons.mpr ⟨hav,hvn⟩) (by simp [hvk]))
      have hd : Disjoint (l.toFinset.powersetCard (k+1))
          ((l.toFinset.powersetCard k).image (insert a)) := by
        refine disjoint_left.mpr ?_
        intro t ht ht'
        obtain ⟨u,_,rfl⟩ := mem_image.mp ht'
        exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
      have inj : Set.InjOn (fun t : Finset ℕ ↦ insert a t) ↑(l.toFinset.powersetCard k) := by
        intro t ht u hu e
        have h1 : a ∉ t := fun hx ↦ ha ((mem_powersetCard.mp ht).1 hx)
        have h2 : a ∉ u := fun hx ↦ ha ((mem_powersetCard.mp hu).1 hx)
        simpa only [erase_insert h1,erase_insert h2] using congrArg (fun s : Finset ℕ ↦ s.erase a) e
      rw [powersetCard_succ_insert ha,sum_union hd,sum_image inj]
      exact ⟨Nat.add_le_add tail.1 head.1,fun hn ↦
        congrArg₂ Nat.add (tail.2 (List.nodup_cons.mp hn).2) (head.2 (List.nodup_cons.mp hn).2)⟩

def word (N : ℕ) (t : Finset ℕ) :=
  (t.toList.map (label N)).insertionSort (· ≤ ·)

def charge (N : ℕ) (t : Finset ℕ) := C89N08.fee (word N t)

theorem word_eq {l : List ℕ} (hn : l.Nodup)
    (hs : (l.map (label N)).Pairwise (· ≤ ·)) :
    word N l.toFinset = l.map (label N) := by
  have he : l.toFinset.toList.Perm l :=
    List.perm_ext_iff_of_nodup (nodup_toList _) hn |>.mpr (by simp)
  unfold word
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (List.pairwise_insertionSort _ _) hs
    ((List.perm_insertionSort _ _).trans (he.map _))

theorem map_subsets (l : List ℕ) (k : ℕ) (f : ℕ → ℕ) :
    (l.map f).sublistsLen k = (l.sublistsLen k).map (List.map f) := by
  induction l generalizing k with
  | nil => cases k <;> simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.map_cons,List.sublistsLen_succ_cons,List.sublistsLen_succ_cons,
        List.map_append,ih,ih,List.map_map,List.map_map]
      rfl

theorem row (N m k : ℕ) :
    let x := ∑ t ∈ m.primeFactors.powersetCard k, charge N t
    x ≤ atRank k (tags N m) ∧ (Squarefree m → x = atRank k (tags N m)) := by
  let R := fun a b ↦ label N a ≤ label N b
  let l := m.primeFactorsList.insertionSort R
  have he : l.Perm m.primeFactorsList := List.perm_insertionSort _ _
  have ht : l.map (label N) = tags N m :=
    List.map_insertionSort R (· ≤ ·) (label N) _ (fun _ _ _ _ ↦ Iff.rfl)
  have hs : (l.map (label N)).Pairwise (· ≤ ·) := by
    rw [ht]
    exact List.pairwise_insertionSort _ _
  have h := sublist_mass l k (fun v ↦ C89N08.fee (v.map (label N))) (charge N) (by
    intro v hv hn _
    rw [charge,word_eq hn (hs.sublist (hv.map _))])
  have h1 : l.toFinset = m.primeFactors := by
    ext q
    rw [← Nat.toFinset_factors,List.mem_toFinset,List.mem_toFinset,he.mem_iff]
  dsimp only at h ⊢
  rw [h1] at h
  rw [atRank,← ht,map_subsets,List.map_map]
  exact ⟨h.1,fun hm ↦ h.2 (he.nodup_iff.mpr hm.nodup_primeFactorsList)⟩

#print axioms row


def batch (N k : ℕ) := (live N).powersetCard k
def hits (N p : ℕ) := (live N).filter fun q ↦ q ∣ N-p
def seen (N p k : ℕ) : ℕ := ∑ t ∈ (hits N p).powersetCard k, charge N t
def actual (N k : ℕ) := ∑ t ∈ batch N k, (charge N t:ℝ) * siftAP N (modulus t)

theorem transpose (N k : ℕ) :
    actual N k = ∑ p ∈ rows N, (seen N p k:ℝ) := by
  simp only [actual,sift_sum,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_filter,seen,Nat.cast_sum]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext t
  rw [mem_filter,batch,mem_powersetCard,mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,hc⟩,hd⟩
    exact ⟨fun q hq ↦ mem_filter.mpr ⟨hs hq,dvd_trans (dvd_prod_of_mem (fun i ↦ i) hq) hd⟩,hc⟩
  rintro ⟨hs,hc⟩
  have ht : t ⊆ live N := hs.trans (filter_subset _ _)
  exact ⟨⟨ht,hc⟩,prod_primes_dvd _ (fun _ hq ↦ (prime_live (ht hq)).prime)
    (fun _ hq ↦ (mem_filter.mp (hs hq)).2)⟩

theorem hit_sub (hp : p ∈ rows N) : hits N p ⊆ (N-p).primeFactors := by
  intro q hq
  obtain ⟨hl,hd⟩ := mem_filter.mp hq
  exact Nat.mem_primeFactors.mpr ⟨prime_live hl,hd,(Nat.sub_pos_of_lt (row_info hp).1).ne'⟩

theorem actual_le (N k : ℕ) : actual N k ≤ rank N k := by
  rw [transpose,rank]
  refine sum_le_sum fun p hp ↦ Nat.cast_le.mpr (le_trans ?_ (row N (N-p) k).1)
  apply sum_le_sum_of_subset
  intro t ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  exact mem_powersetCard.mpr ⟨hs.trans (hit_sub hp),hc⟩

theorem pair_word (h : q ≠ r) (hl : label N q ≤ label N r) :
    charge N {q,r} = twoFee (label N q) (label N r) := by
  have hw := word_eq (N:=N) (l:=[q,r]) (by simp [h]) (by simp [hl])
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,List.map_cons,
    List.map_nil] at hw
  rw [charge,hw]
  rfl

theorem pair_cover (ht : t ∈ batch N 2) (h : charge N t ≠ 0) :
    charge N t ≤ 814080012 ∧ (∑ q ∈ t, size N q) < 0.425 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  obtain ⟨q,r,hqr,rfl⟩ := card_eq_two.mp hc
  have hq := hs (mem_insert_self _ _)
  have hr := hs (mem_insert_of_mem (mem_singleton_self _))
  rw [sum_pair hqr]
  rcases le_total (label N q) (label N r) with hl|hl
  · rw [pair_word hqr hl] at h ⊢
    exact ⟨(pair_table _ (active_map hq) _ (active_map hr)).1,pair_support hq hr h⟩
  rw [show ({q,r}:Finset ℕ) = {r,q} by ext; simp [or_comm],pair_word hqr.symm hl] at h ⊢
  rw [add_comm]
  exact ⟨(pair_table _ (active_map hr) _ (active_map hq)).1,pair_support hr hq h⟩

def paying (N k : ℕ) := (batch N k).filter fun t ↦ charge N t ≠ 0
def rate (N : ℕ) (t : Finset ℕ) : ℝ := charge N t / (1000000000:ℝ)
def pairMain (N : ℕ) := ∑ t ∈ paying N 2, rate N t * exactPrice false N (modulus t)

theorem actual_paying (N k : ℕ) :
    (∑ t ∈ paying N k, rate N t * siftAP N (modulus t)) = actual N k / 1000000000 := by
  rw [actual,sum_div]
  have eq : (∑ t ∈ paying N k, rate N t * siftAP N (modulus t)) =
      ∑ t ∈ batch N k, rate N t * siftAP N (modulus t) := by
    apply sum_subset (filter_subset _ _)
    intro t ht h
    have hz : charge N t = 0 := Classical.byContradiction fun hh ↦ h (mem_filter.mpr ⟨ht,hh⟩)
    simp [rate,hz]
  rw [eq]
  refine sum_congr rfl fun t _ ↦ ?_
  unfold rate
  ring

theorem pair_lower (hn : threshold ≤ N) (he : Even N) :
    pairMain N - 6.31e-12 * H N ≤ rank N 2 / 1000000000 := by
  have h := full_family hn he (paying N 2) (rate N)
    (fun _ ht ↦ (mem_powersetCard.mp (mem_filter.mp ht).1).1)
    (fun _ ht ↦ (pair_cover (mem_filter.mp ht).1 (mem_filter.mp ht).2).2.le.trans (by norm_num))
    (by
      intro t ht
      have hb := (pair_cover (mem_filter.mp ht).1 (mem_filter.mp ht).2).1
      have hbr : (charge N t:ℝ) ≤ 814080012 := by exact_mod_cast hb
      unfold rate
      rw [abs_of_nonneg (by positivity)]
      linarith only [hbr])
  have eq (t : Finset ℕ) : oriented N (modulus t) (rate N t) = exactPrice false N (modulus t) :=
    ite_eq_left (by unfold rate; positivity)
  simp only [eq,actual_paying] at h
  unfold pairMain
  linarith only [h,actual_le N 2]

#print axioms actual_le
#print axioms pair_cover
#print axioms pair_lower


def cap (i : ℕ) := edge (i+1)

theorem book : ∀ z ∈ higherBook, z.2 ≤ 1000000000 ∧ (∀ i ∈ z.1, i < 12) ∧
    (z.1.map cap).sum ≤ (if z.1.length = 4 then 496 else 490) := by decide +kernel

theorem fee_facts {w : List ℕ} (hl : 3 ≤ w.length) :
    C89N08.fee w ≤ 1000000000 ∧ (C89N08.fee w ≠ 0 →
      (∀ i ∈ w, i < 12) ∧ (w.map cap).sum ≤ (if w.length = 4 then 496 else 490)) := by
  have hh : C89N08.fee w = (higherBook.lookup w).getD 0 := by
    match w with
    | [] | [_] | [_,_] => simp at hl
    | _::_::_::_ => rfl
  rw [hh]
  cases he : higherBook.lookup w with
  | none => simp
  | some a =>
    obtain ⟨l,r,h,_⟩ := List.lookup_eq_some_iff.mp he
    have ht := book (w,a) (by rw [h]; simp)
    exact ⟨ht.1,fun _ ↦ ht.2⟩

theorem word_len (N : ℕ) (t : Finset ℕ) : (word N t).length = t.card := by simp [word]

theorem word_mem (N : ℕ) (hq : q ∈ t) : label N q ∈ word N t := by
  rw [word,List.mem_insertionSort]
  exact List.mem_map.mpr ⟨q,mem_toList.mpr hq,rfl⟩

theorem clean_eq (hp : p ∈ rows N) (hd : ¬p ∣ N) (hsq : Squarefree (N-p))
    {k : ℕ} (hk : 3 ≤ k) : seen N p k = atRank k (tags N (N-p)) := by
  rw [seen,← (row N (N-p) k).2 hsq]
  apply sum_subset
  · intro t ht
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨hs.trans (hit_sub hp),hc⟩
  intro t ht hout
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  by_contra hz
  have hw := ((fee_facts (w:=word N t) (by rw [word_len,hc]; exact hk)).2 hz).1
  apply hout
  refine mem_powersetCard.mpr ⟨?_,hc⟩
  intro q hq
  obtain ⟨pr,hdiv,hne⟩ := Nat.mem_primeFactors.mp (hs hq)
  obtain ⟨hlt,pp,hkeep⟩ := row_info hp
  have hqn := (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv).trans_lt
    (Nat.sub_lt (by omega) pp.pos)
  have hu : size N q < 0.334 := lt_of_not_ge fun h ↦ (hw _ (word_mem N hq)).ne (label_end h)
  have hl := hkeep.2.2.2 q ((Nat.mem_primeFactorsList hne).mpr ⟨pr,hdiv⟩)
  have pool : p ∈ Sift.pool N := (mem_filter.mp (in_pool hp hd)).1
  exact mem_filter.mpr ⟨V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,pr⟩,
    F11.not_dvd_of_hit pool pr hdiv,hl,hu⟩,hdiv⟩

theorem row_cap (hp : p ∈ rows N) {k : ℕ} (hk : 3 ≤ k) :
    atRank k (tags N (N-p)) ≤ 8388608000000000 := by
  let w := tags N (N-p)
  have hl : w.length ≤ 23 := by
    have h1 := (A90N07.window (row_info hp).2.2).1
    have h2 := A90N07.width (tags N (N-p))
    unfold w
    omega
  have h : ((w.sublistsLen k).map C89N08.fee).sum ≤
      ((w.sublistsLen k).map C89N08.fee).length • 1000000000 := by
    apply List.sum_le_length_nsmul
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact (fee_facts ((List.mem_sublistsLen.mp hv).2.symm ▸ hk : 3 ≤ v.length)).1
  rw [List.length_map,List.length_sublistsLen,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hl)))

def spoiled (N : ℕ) := (rows N).filter fun p ↦ ¬ Squarefree (N-p)

theorem spoiled_cost (hn : threshold ≤ N) :
    ((spoiled N).card:ℝ) ≤ H N / 10^150 := by
  have h : spoiled N ⊆ (marks N).biUnion fun q ↦ (rows N).filter fun p ↦ q^2 ∣ N-p := by
    intro p hp
    obtain ⟨hr,hs⟩ := mem_filter.mp hp
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨q,hq,hd⟩ := hs
    obtain ⟨hl,pp,hk⟩ := row_info hr
    have hqm : q ∣ N-p := dvd_trans (dvd_mul_right q q) hd
    have hm := Nat.sub_pos_of_lt hl
    have hqn := (Nat.le_of_dvd hm hqm).trans_lt (Nat.sub_lt (by omega) pp.pos)
    refine mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hqn,hq⟩,
      hk.2.2.2 q ((Nat.mem_primeFactorsList hm.ne').mpr ⟨hq,hqm⟩)⟩,
      mem_filter.mpr ⟨hr,by rwa [sq]⟩⟩
  have hc := (card_le_card h).trans card_biUnion_le
  refine le_trans (Nat.cast_le.mpr hc) (le_trans ?_ (power_tail hn))
  rw [Nat.cast_sum]
  refine sum_le_sum fun q _ ↦ ?_
  have h2 : 2 ∈ Icc 2 N := mem_Icc.mpr ⟨le_rfl,above hn⟩
  refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun j ↦ siftAP N (q^j))
    (fun _ _ ↦ Nat.cast_nonneg _) h2)
  rw [sift_sum,sum_boole]

theorem discarded_cost (hn : threshold ≤ N) :
    ((bad N ∪ spoiled N).card:ℝ) ≤ 2 * (H N / 10^150) := by
  have hN : 0 < N := zero_lt_one.trans (above hn)
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have sub : bad N ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hr,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(row_info hr).2.1,hd,hN.ne'⟩
  have hc : ((bad N).card:ℝ) ≤ 2 * log N :=
    (Nat.cast_le.mpr (card_le_card sub)).trans (factor_card hn hN le_rfl)
  have ht : 2 * log N ≤ Sector.tiny N := by
    rw [← log_le_log_iff (by positivity) (tiny_log hn).1,log_mul (by norm_num) hl.ne']
    have h := log_le_log hl (show log N ≤ 1 + log N by linarith)
    linarith only [h,small_log hn,(tiny_log hn).2,Real.log_two_lt_d9,K15.huge hn]
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add]
  linarith only [hc,ht,Sector.tiny_bound hn,spoiled_cost hn]

theorem higher_AP (hn : threshold ≤ N) {k : ℕ} (hk : 3 ≤ k) :
    rank N k / 1000000000 ≤ actual N k / 1000000000 + 1.68e-143 * H N := by
  let s := bad N ∪ spoiled N
  have h (p : ℕ) (hp : p ∈ rows N) :
      (atRank k (tags N (N-p)):ℝ) ≤ (seen N p k:ℝ) +
        if p ∈ s then 8388608000000000 else 0 := by
    by_cases he : p ∈ s
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (by exact_mod_cast row_cap hp hk)
    rw [ite_eq_right he,add_zero,clean_eq hp (fun hd ↦ he (mem_union_left _
      (mem_filter.mpr ⟨hp,hd⟩))) (by
        by_contra hsq
        exact he (mem_union_right _ (mem_filter.mpr ⟨hp,hsq⟩))) hk]
  have hh := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hh
  have ht : (((rows N).filter fun p ↦ p ∈ s).card:ℝ) ≤ 2 * (H N / 10^150) :=
    (Nat.cast_le.mpr (card_le_card (show ((rows N).filter fun p ↦ p ∈ s) ⊆ s from
      fun _ hp ↦ (mem_filter.mp hp).2))).trans (discarded_cost hn)
  rw [rank,transpose]
  linarith only [hh,ht,P13.hpos (above hn)]

#print axioms clean_eq
#print axioms spoiled_cost
#print axioms higher_AP


def support (N : ℕ) := (live N).powerset.filter fun t ↦
  (2 ≤ t.card ∧ t.card ≤ 5) ∧ charge N t ≠ 0

def negative (t : Finset ℕ) : Prop := t.card = 3 ∨ t.card = 5

def weight (N : ℕ) (t : Finset ℕ) := if negative t then -rate N t else rate N t

def inside (N : ℕ) (t : Finset ℕ) : Prop := (∑ q ∈ t, size N q) ≤ 0.456899

def regular (N : ℕ) := (support N).filter (inside N)

def fringe (N : ℕ) := (support N).filter fun t ↦ ¬inside N t ∧ negative t

theorem data_mem (ht : t ∈ support N) :
    t ⊆ live N ∧ 2 ≤ t.card ∧ t.card ≤ 5 ∧ charge N t ≠ 0 := by
  obtain ⟨hs,⟨ha,hb⟩,hc⟩ := mem_filter.mp ht
  exact ⟨mem_powerset.mp hs,ha,hb,hc⟩

theorem bounded (ht : t ∈ support N) : |weight N t| ≤ 1 := by
  obtain ⟨hs,ha,_,hc⟩ := data_mem ht
  have h : charge N t ≤ 1000000000 := by
    rcases eq_or_lt_of_le ha with h|h
    · exact (pair_cover (mem_powersetCard.mpr ⟨hs,h.symm⟩) hc).1.trans (by decide)
    exact (fee_facts (w:=word N t) (by rw [word_len]; omega)).1
  have hh : (charge N t:ℝ) ≤ 1000000000 := by exact_mod_cast h
  have hr : 0 ≤ rate N t := by unfold rate; positivity
  unfold weight
  split <;> simp only [abs_neg,abs_of_nonneg hr] <;> unfold rate <;> linarith only [hh]

theorem split_sum (N : ℕ) (f : Finset ℕ → ℝ) :
    (∑ t ∈ support N, f t) =
      (∑ t ∈ paying N 2, f t) + (∑ t ∈ paying N 3, f t) +
      (∑ t ∈ paying N 4, f t) + (∑ t ∈ paying N 5, f t) := by
  have h : ∀ t ∈ support N, t.card ∈ Icc 2 5 :=
    fun t ht ↦ mem_Icc.mpr ⟨(data_mem ht).2.1,(data_mem ht).2.2.1⟩
  have eq (k : ℕ) (hk : k ∈ Icc 2 5) :
      ((support N).filter fun t ↦ t.card = k) = paying N k := by
    ext t
    simp only [support,paying,batch,mem_filter,mem_powerset,mem_powersetCard]
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    constructor
    · rintro ⟨⟨hs,_,hc⟩,e⟩
      exact ⟨⟨hs,e⟩,hc⟩
    rintro ⟨⟨hs,e⟩,hc⟩
    exact ⟨⟨hs,by omega,hc⟩,e⟩
  rw [← sum_fiberwise_of_maps_to h]
  have hs : (∑ k ∈ Icc 2 5, ∑ t ∈ support N with t.card = k, f t) =
      ∑ k ∈ Icc 2 5, ∑ t ∈ paying N k, f t :=
    sum_congr rfl fun k hk ↦ by rw [eq k hk]
  rw [hs,show Icc 2 5 = ({2,3,4,5} : Finset ℕ) by decide]
  simp [add_assoc]

def packet (N : ℕ) := ∑ t ∈ support N, weight N t * siftAP N (modulus t)

theorem packet_eq (N : ℕ) :
    packet N = (actual N 2 - actual N 3 + actual N 4 - actual N 5) / 1000000000 := by
  have eq (k : ℕ) :
      (∑ t ∈ paying N k, weight N t * siftAP N (modulus t)) =
        if k = 3 ∨ k = 5 then -(actual N k / 1000000000) else actual N k / 1000000000 := by
    rw [← actual_paying,← sum_neg_distrib,← sum_ite_irrel]
    refine sum_congr rfl fun t ht ↦ ?_
    have hc := (mem_powersetCard.mp (mem_filter.mp ht).1).2
    simp only [weight,negative,hc,ite_mul,neg_mul]
  rw [packet,split_sum,eq,eq,eq,eq]
  norm_num
  ring

theorem high_bound (hn : threshold ≤ N) :
    packet N - 3.36e-143 * H N ≤ high N / 1000000000 := by
  have hx : high N = rank N 2 - rank N 3 + rank N 4 - rank N 5 := by
    simp only [high,rank_AP,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [packet_eq,hx]
  linarith only [actual_le N 2,actual_le N 4,higher_AP hn (k:=3) le_rfl,
    higher_AP hn (k:=5) (by decide)]

def higherMain (N : ℕ) := ∑ t ∈ regular N,
  weight N t * oriented N (modulus t) (weight N t)

def outerCost (N : ℕ) := ∑ t ∈ fringe N, rate N t * siftAP N (modulus t)

theorem combined (hn : threshold ≤ N) (he : Even N) :
    higherMain N - outerCost N - 6.31e-12 * H N ≤ packet N := by
  have ha := full_family hn he (regular N) (weight N)
    (fun _ ht ↦ (data_mem (mem_filter.mp ht).1).1)
    (fun _ ht ↦ (mem_filter.mp ht).2)
    (fun _ ht ↦ bounded (mem_filter.mp ht).1)
  let f := fun t ↦ weight N t * siftAP N (modulus t)
  have heq : packet N = (∑ t ∈ regular N, f t) +
      ∑ t ∈ support N with ¬inside N t, f t :=
    (sum_filter_add_sum_filter_not (support N) (inside N) f).symm
  have hout : -outerCost N ≤ ∑ t ∈ support N with ¬inside N t, f t := by
    rw [outerCost,fringe,← filter_filter,← sum_neg_distrib,sum_filter]
    refine sum_le_sum fun t _ ↦ ?_
    dsimp only [f,weight]
    split
    · rw [neg_mul]
    unfold rate siftAP
    positivity
  change higherMain N - (∑ t ∈ regular N, f t) ≤ _ at ha
  linarith only [heq,hout,ha]

def floor (N : ℕ) :=
  exactPrice false N 1 - firstMain N + higherMain N - outerCost N

theorem floor_bound (hn : threshold ≤ N) (he : Even N) :
    floor N - 6.311e-12 * H N ≤ linearFloor N := by
  unfold floor linearFloor
  linarith only [high_bound hn,combined hn he,P13.hpos (above hn)]

theorem loss_bound (hn : threshold ≤ N) (he : Even N) :
    linearLoss N ≤ (mainRate + 9.581e-12) * H N - floor N := by
  linarith only [floor_bound hn he,loss_upper hn he]

#print axioms packet_eq
#print axioms combined
#print axioms floor_bound
#print axioms loss_bound


/-- Only these table entries can need a reduced cutoff. -/
def outerBook := higherBook.filter fun z ↦
  (z.1.length = 3 ∨ z.1.length = 5) ∧ 456 < (z.1.map cap).sum

theorem outer_check : outerBook.length = 38 ∧
    (∀ z ∈ outerBook, z.2 ≤ 90543849 ∧ (z.1.map cap).sum ≤ 490) := by decide +kernel

theorem upper_word (ht : t ∈ support N) :
    1000 * size N (modulus t) < (( (word N t).map cap).sum:ℝ) := by
  obtain ⟨hs,hc,_,_⟩ := data_mem ht
  have hne : t.Nonempty := card_pos.mp (by omega)
  have eq : ((word N t).map cap).sum = ∑ q ∈ t, cap (label N q) := by
    rw [word,((List.perm_insertionSort _ _).map cap).sum_eq,List.map_map,sum_map_toList]
    rfl
  rw [eq,size_prod hs,Nat.cast_sum,mul_sum]
  refine sum_lt_sum_of_nonempty hne fun q hq ↦ ?_
  unfold cap
  linarith only [label_upper (hs hq)]

theorem outer_entry (ht : t ∈ fringe N) : (word N t,charge N t) ∈ outerBook := by
  obtain ⟨hs,hl,hk⟩ := mem_filter.mp ht
  have hw := (data_mem hs).2.2.2
  have hh : 3 ≤ (word N t).length := by rw [word_len]; unfold negative at hk; omega
  have h1 : (word N t,charge N t) ∈ higherBook := by
    unfold charge at hw ⊢
    generalize word N t = w at hw hh ⊢
    match w with
    | [] | [_] | [_,_] => simp at hh
    | a::b::c::l =>
      have ef : C89N08.fee (a::b::c::l) = (higherBook.lookup (a::b::c::l)).getD 0 := rfl
      rw [ef] at hw ⊢
      cases he : higherBook.lookup (a::b::c::l) with
      | none => rw [he] at hw; exact (hw rfl).elim
      | some v =>
        obtain ⟨l,r,h,_⟩ := List.lookup_eq_some_iff.mp he
        rw [h]
        simp
  have h2 : 456 < ((word N t).map cap).sum := by
    have hx := upper_word hs
    rw [size_prod (data_mem hs).1] at hx
    unfold inside at hl
    have hh' : (456:ℝ) < (((word N t).map cap).sum:ℝ) := by linarith only [hx,hl]
    exact_mod_cast hh'
  apply List.mem_filter.mpr
  exact ⟨h1,by simpa only [decide_eq_true_eq,word_len] using
    (show (t.card = 3 ∨ t.card = 5) ∧ 456 < ((word N t).map cap).sum from ⟨hk,h2⟩)⟩

theorem fringe_bounds (ht : t ∈ fringe N) :
    0.456899 < size N (modulus t) ∧ size N (modulus t) < 0.490 ∧
      0 ≤ rate N t ∧ rate N t ≤ 0.090543849 := by
  have h := outer_check.2 _ (outer_entry ht)
  have hs := (mem_filter.mp ht).1
  have h1 : (charge N t:ℝ) ≤ 90543849 := by exact_mod_cast h.1
  have h2 : (((word N t).map cap).sum:ℝ) ≤ 490 := by exact_mod_cast h.2
  refine ⟨?_,by linarith only [h2,upper_word hs],by unfold rate; positivity,?_⟩
  · rw [size_prod (data_mem hs).1]
    exact lt_of_not_ge (mem_filter.mp ht).2.1
  unfold rate
  linarith only [h1]

theorem reduced_fits (hn : threshold ≤ N) (ht : t ∈ fringe N) :
    BL18.Fits N (modulus t) 0.009899 (BL18.radius N (modulus t)) := by
  have hs := (data_mem (mem_filter.mp ht).1).1
  exact BL18.fits_radius hn (prod_pos fun _ hq ↦ (prime_live (hs hq)).pos)
    (by linarith only [(fringe_bounds ht).2.1])

theorem outer_mass (hn : threshold ≤ N) :
    (∑ t ∈ fringe N, rate N t / (modulus t).totient) ≤ 0.704 := by
  have sub : fringe N ⊆ (live N).powerset := fun _ ht ↦
    mem_powerset.mpr (data_mem (mem_filter.mp ht).1).1
  have h : (∑ t ∈ fringe N, (1:ℝ)/(modulus t).totient) ≤ 7.768 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity)).trans (product_mass hn)
  refine le_trans (b:=0.090543849 * ∑ t ∈ fringe N, (1:ℝ)/(modulus t).totient)
    ?_ (by linarith only [h])
  rw [mul_sum]
  refine sum_le_sum fun t ht ↦ ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (fringe_bounds ht).2.2.2 (by positivity)

#print axioms outer_check
#print axioms outer_entry
#print axioms fringe_bounds
#print axioms reduced_fits
#print axioms outer_mass


/-- The remaining signed debit can be passed to actual upper tests at the
smaller cutoff. This does not estimate their distribution errors. -/
def shortTest (N d : ℕ) :=
  Kernel53.test true N d 0.009899 (BL18.radius N d) (Kernel53.realAP N)

theorem outer_point (hn : threshold ≤ N) (he : Even N) (ht : t ∈ fringe N) :
    siftAP N (modulus t) ≤ shortTest N (modulus t) +
      H N / 10^150 / (modulus t).totient := by
  let d := modulus t
  let S := (pool N).filter fun p ↦ Sift.cut 0.009899 N (N-p)
  have heq : V04.restricted N 0.009899 (fun _ ↦ 1) d =
      (((S.filter fun p ↦ d ∣ N-p).card):ℝ) := by
    unfold S
    rw [V04.restricted,ap,← sum_boole,sum_filter]
    refine sum_congr rfl fun p hp ↦ ?_
    have h := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
    simp only [indicator,Nat.modEq_iff_dvd' h.le,← root_iff hp]
    split_ifs <;> norm_num
  have hu := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.009899) d (BL18.radius N d)).2
  rw [heq] at hu
  have hsub : ((rows N).filter fun p ↦ d ∣ N-p) ⊆
      (S.filter fun p ↦ d ∣ N-p) ∪ N.primeFactors := by
    intro p hp
    obtain ⟨hr,hd⟩ := mem_filter.mp hp
    by_cases hx : p ∣ N
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨(row_info hr).2.1,hx,(show N ≠ 0 by have := above hn; omega)⟩)
    obtain ⟨hpool,hm,hc⟩ := mem_filter.mp (in_pool hr hx)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hpool,hm,
      fun q hq ↦ le_trans (by norm_num) (hc q hq)⟩,hd⟩)
  rw [sift_sum,sum_boole]
  refine le_trans (Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le _ _))) ?_
  rw [Nat.cast_add]
  refine add_le_add hu ?_
  have hd : 0 < d := prod_pos fun _ hq ↦
    (prime_live ((data_mem (mem_filter.mp ht).1).1 hq)).pos
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : 2 * log N * d ≤ Sector.tiny N := by
    have hp : (0:ℝ) < d := Nat.cast_pos.mpr hd
    rw [← log_le_log_iff (by positivity) (tiny_log hn).1,
      log_mul (by positivity) hp.ne',log_mul (by norm_num) hl.ne']
    have h1 := log_le_log hl (show log N ≤ 1 + log N by linarith)
    have h2 : size N d < 0.490 := (fringe_bounds ht).2.1
    linarith only [h1,(div_lt_iff₀ hl).mp h2,Real.log_two_lt_d9,K15.huge hn,
      (tiny_log hn).2,small_log hn]
  have hN : 0 < N := zero_lt_one.trans (above hn)
  have h := (factor_card hn hN le_rfl).trans ((le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
    (hs.trans (Sector.tiny_bound hn)))
  exact h.trans (div_le_div_of_nonneg_left (div_nonneg (P13.hpos (above hn)).le (by positivity))
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)) (Nat.cast_le.mpr (Nat.totient_le d)))

theorem outer_sieve (hn : threshold ≤ N) (he : Even N) :
    outerCost N ≤ (∑ t ∈ fringe N, rate N t * shortTest N (modulus t)) +
      7.04e-151 * H N := by
  have h (t : Finset ℕ) (ht : t ∈ fringe N) :
      rate N t * siftAP N (modulus t) ≤ rate N t * shortTest N (modulus t) +
        H N / 10^150 * (rate N t / (modulus t).totient) :=
    (mul_le_mul_of_nonneg_left (outer_point hn he ht) (fringe_bounds ht).2.2.1).trans_eq (by ring)
  have hu := sum_le_sum h
  rw [sum_add_distrib,← mul_sum] at hu
  refine hu.trans (add_le_add le_rfl ?_)
  linarith only [mul_le_mul_of_nonneg_left (outer_mass hn) (P13.hpos (above hn)).le]

#print axioms outer_point
#print axioms outer_sieve

end Article169.B90N02
