import Route60.Pool60

/-! Positive angular residuals on actual live complements, with unbounded even targets. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.R64A13
open Tables Angle Pricing Finset Real
open private Article169.V16.live_three from Article169.V16

/-- Each pair prescribes a power of the common base and its desired ledger level.
One unit of slack in the exponent absorbs the Bertrand interval and the shift by 3. -/
private def fits (x : ℕ × ℕ) : Prop :=
  1 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 24 ∧
  10000 * edges.getD x.2 0 + 1 ≤ (x.1 : ℚ) ∧
  (x.2 < 24 → (x.1 : ℚ) + 1 ≤ 10000 * edges.getD (x.2+1) 0)

private instance (x : ℕ × ℕ) : Decidable (fits x) := by unfold fits; infer_instance

private theorem product_bounds {T : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i, Nat.Prime (f i) ∧ T^i < f i ∧ f i ≤ 2*T^i) (xs : List ℕ) :
    T ^ xs.sum ≤ (xs.map f).prod ∧ (xs.map f).prod ≤ 2^xs.length * T^xs.sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.sum_cons, pow_add, List.length_cons, List.map_cons, List.prod_cons]
    exact ⟨Nat.mul_le_mul (hf i).2.1.le ih.1,
      (Nat.mul_le_mul (hf i).2.2 ih.2).trans_eq (by rw [pow_succ]; ring)⟩

private theorem base_le {T N n : ℕ} (h : T^n ≤ N) (hn : n ≠ 0) : T ≤ N :=
  (Nat.le_self_pow hn T).trans h

private theorem place {T N : ℕ} (ht : threshold ≤ T)
    (hn : T^10000 ≤ N) (hu : N ≤ 256*T^10000)
    {x : ℕ × ℕ} (hx : fits x) {q : ℕ} (hl : T^x.1 < q) (hq : q ≤ 2*T^x.1) :
    level N q = x.2 ∧ 100/1149 ≤ log q / log N := by
  have hT : 0 < (T:ℝ) := by exact_mod_cast zero_lt_one.trans (above ht)
  have hlog := Sector.at_tower ht
  have hN : T ≤ N := base_le hn (by decide)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above (ht.trans hN))
  have hnlog : 0 < log N := log_pos (by exact_mod_cast (show 1 < N from above (ht.trans hN)))
  have hq' : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hl
  have lower := log_le_log (by positivity : (0:ℝ) < (T:ℝ)^10000)
    (show (T:ℝ)^10000 ≤ N by exact_mod_cast hn)
  have upper := log_le_log hN' (show (N:ℝ) ≤ 256*(T:ℝ)^10000 by exact_mod_cast hu)
  rw [log_pow,Nat.cast_ofNat] at lower
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at upper
  have lo := log_le_log (by positivity : (0:ℝ) < (T:ℝ)^x.1)
    (show (T:ℝ)^x.1 ≤ q by exact_mod_cast hl.le)
  have hi := log_le_log hq' (show (q:ℝ) ≤ 2*(T:ℝ)^x.1 by exact_mod_cast hq)
  rw [log_pow] at lo
  rw [log_mul (by norm_num) (by positivity),log_pow] at hi
  obtain ⟨_,hj,hj',ha,hb⟩ := hx
  have hfloor : (100:ℝ)/1149 < (edges.getD x.2 0 : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (V18.edge_gt_floor hj hj')
    push_cast at h
    exact h
  have hcap : (edges.getD x.2 0 : ℝ) ≤ 1 := by
    have h : ∀ i : Fin 25, edges.getD i.val 0 ≤ 1 := by decide +kernel
    exact_mod_cast h ⟨x.2,by omega⟩
  have he : (edges.getD x.2 0 : ℝ) ≤ log q / log N := by
    apply (le_div_iff₀ hnlog).mpr
    have ha' : 10000 * (edges.getD x.2 0 : ℝ) + 1 ≤ x.1 := by exact_mod_cast ha
    have hc : log N ≤ 255 + 10000 * log T := by
      linarith only [upper, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 256)]
    linarith only [lo, hlog, hcap, mul_le_mul_of_nonneg_right ha' (by linarith only [hlog] :
      0 ≤ log T), mul_le_mul_of_nonneg_left hc (by linarith only [hfloor] :
      0 ≤ (edges.getD x.2 0 : ℝ))]
  refine ⟨le_antisymm ?_ ((V18.le_level_iff hj hj').mpr he),hfloor.le.trans he⟩
  by_contra! he'
  have hj24 := he'.trans_le (Nat.le_of_lt_succ (X08.level_lt N q))
  have hb' : (x.1:ℝ)+1 ≤ 10000 * (edges.getD (x.2+1) 0 : ℝ) := by
    exact_mod_cast hb hj24
  have hcut := (le_div_iff₀ hnlog).mp (Top.edge_le hj24 he')
  linarith only [hi,hlog,hcut,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_right hb' (by linarith only [hlog] : 0 ≤ log T),
    mul_le_mul_of_nonneg_left lower (by linarith only [hb',Nat.cast_nonneg (α:=ℝ) x.1] :
      0 ≤ (edges.getD (x.2+1) 0 : ℝ))]


private theorem shift_bound {m a : ℕ} (h4 : 4 ≤ m) (hm : m ≤ 2^7 * a) :
    m+3 ≤ 256*a := by omega

private theorem odd_product (l : List ℕ) (h : ∀ q ∈ l, Odd q) : Odd l.prod := by
  induction l with
  | nil => exact odd_one
  | cons q l ih =>
    rw [List.prod_cons]
    exact (h q List.mem_cons_self).mul (ih fun r hr ↦ h r (List.mem_cons_of_mem _ hr))

/-- Realize a whole prescribed word, with no assumptions on the distribution of primes
in arithmetic progressions. The complementary factors lie in disjoint dyadic intervals. -/
private theorem realize (T : ℕ) (ht : threshold ≤ T) (s : List (ℕ × ℕ))
    (hs : (s.map Prod.fst).sum = 10000) (hk : 3 ≤ s.length) (hk' : s.length ≤ 7)
    (ho : (s.map Prod.fst).Pairwise (· < ·)) (hw : (s.map Prod.snd).Pairwise (· ≤ ·))
    (ha : ∀ x ∈ s, fits x) :
    ∃ N ≥ T, Even N ∧ 3 ∈ live N ∧ (N-3).primeFactorsList.length = s.length ∧
      marks N (N-3) = s.map Prod.snd := by
  have h4 := tower_facts.2.1.trans ht
  have ht0 : 0 < T := by omega
  choose f hf using fun i : ℕ ↦ Nat.exists_prime_lt_and_le_two_mul (T^i) (by positivity)
  have hfmono : StrictMono f := by
    intro i j hij
    refine lt_of_le_of_lt ((hf i).2.2.trans ?_) (hf j).2.1
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (above ht)).trans
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right ht0 hij)
  let l := (s.map Prod.fst).map f
  let m := l.prod
  have nd : l.Nodup := (List.pairwise_map.mpr
    (ho.imp fun {_ _} h ↦ hfmono h) : l.Pairwise (· < ·)).nodup
  have prime : ∀ q ∈ l, Nat.Prime q := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact (hf i).1
  have big : ∀ q ∈ l, 3 < q := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact lt_trans (lt_of_lt_of_le (show 3 < T by omega)
      (Nat.le_self_pow (Nat.ne_of_gt (ha x hx).1) T)) (hf x.1).2.1
  have oddm : Odd m := odd_product l fun q hq ↦
    (prime q hq).odd_of_ne_two (by have := big q hq; omega)
  have hp := Nat.primeFactorsList_unique (show l.prod = m from rfl) prime
  have hfactors (q : ℕ) : q ∈ m.primeFactors ↔ q ∈ l :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.trans hp.mem_iff.symm
  have rank : m.primeFactorsList.length = s.length := by
    rw [← hp.length_eq,show l = (s.map Prod.fst).map f from rfl,List.length_map,List.length_map]
  obtain ⟨lower,upper⟩ := product_bounds hf (s.map Prod.fst)
  rw [hs] at lower
  rw [hs,List.length_map] at upper
  change T^10000 ≤ m at lower
  change m ≤ 2^s.length * T^10000 at upper
  have tm : T ≤ m := base_le lower (by decide)
  have mpos : m ≠ 0 := (ht0.trans_le tm).ne'
  have sq := (Nat.squarefree_iff_nodup_primeFactorsList mpos).mpr (hp.nodup_iff.mp nd)
  have hnd : ¬ 3 ∣ m := fun h ↦ (lt_irrefl 3)
    (big 3 ((hfactors 3).mp (Nat.prime_three.mem_primeFactors h mpos)))
  have bound : m+3 ≤ 256*T^10000 := by
    have h := upper.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < 2) hk'))
    exact shift_bound (h4.trans tm) h
  have assign (x : ℕ × ℕ) (hx : x ∈ s) :=
    place ht (lower.trans (Nat.le_add_right _ 3)) bound (ha x hx) (hf x.1).2.1 (hf x.1).2.2
  have hr : rough (m+3) m := by
    refine ⟨by omega, fun q hq ↦ ?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((hfactors q).mp hq)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact (assign x hx).2
  have hl := Article169.V16.live_three (ht.trans tm) hr sq (rank.symm ▸ hk) hnd
  refine ⟨m+3,by omega,oddm.add_odd (by decide : Odd 3),hl,?_⟩
  rw [Nat.add_sub_cancel]
  refine ⟨rank,?_⟩
  have hm : l.map (level (m+3)) = s.map Prod.snd := by
    rw [show l = (s.map Prod.fst).map f from rfl, List.map_map,List.map_map]
    exact List.map_congr_left fun x hx ↦ (assign x hx).1
  rw [marks,List.dedup_eq_self.mpr sq.nodup_primeFactorsList]
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) hw
  rw [← hm]
  exact (List.perm_insertionSort _ _).trans (hp.symm.map _)


/-- Exponents in ten-thousandths of the total, paired with ledger labels. -/
private def recipe : ℕ → List (ℕ × ℕ)
  | 3 => [(3305,18),(3333,18),(3362,18)]
  | 4 => [(1100,1),(2960,16),(2965,16),(2975,16)]
  | 5 => [(1350,3),(1360,3),(1370,3),(1440,4),(4480,24)]
  | 6 => [(1350,3),(1360,3),(1370,3),(1440,4),(1450,4),(3030,16)]
  | 7 => [(1390,3),(1400,3),(1410,3),(1435,4),(1445,4),(1455,4),(1465,4)]
  | _ => []

/-- Exact residual of the summand at 3, in units of the unscaled integer ledger. -/
def residualUnits : ℕ → ℤ
  | 3 => 180000000
  | 4 => 39622642
  | 5 => 57169811
  | 6 => 169811321
  | 7 => 561509435
  | _ => 0

private theorem certificate {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 7) :
    let s := recipe k
    (s.map Prod.fst).sum = 10000 ∧ s.length = k ∧
    (s.map Prod.fst).Pairwise (· < ·) ∧ (s.map Prod.snd).Pairwise (· ≤ ·) ∧
    (∀ x ∈ s, fits x) ∧ 15 ∉ s.map Prod.snd ∧
    Pattern.score (s.map Prod.snd) = residualUnits k ∧ 0 < residualUnits k := by
  interval_cases k <;> decide +kernel

/-- In each remaining group there are arbitrarily large even targets with a strictly
positive live summand at 3. No slot of the tariff absorbs any part of that summand. -/
theorem positive_witness (B : ℕ) {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 7) :
    ∃ N ≥ max threshold B, Even N ∧ 3 ∈ live N ∧ (N-3).primeFactorsList.length = k ∧
      pay (charge N) (N-3) = 0 ∧ W N (N-3) = (residualUnits k : ℝ) / 10^7 ∧
      0 < (residualUnits k : ℝ) / 10^7 ∧
      (residualUnits k : ℝ) / 10^7 ≤ reduced N (charge N) k := by
  obtain ⟨hs,hl,ho,hw,ha,hn,hu,hpos⟩ := certificate hk hk'
  obtain ⟨N,hN,he,hv,hr,hm⟩ := realize (max threshold B) (le_max_left _ _) (recipe k)
    hs (by rwa [hl]) (by rwa [hl]) ho hw ha
  have hz := Z16.pay_eq_zero_of_no15 (N := N) (m := N-3) (by rwa [hm])
  have hweight : W N (N-3) = (residualUnits k : ℝ) / 10^7 := by
    rw [W,ite_eq_left (mem_filter.mp hv).2.1,hm,← Pattern.score_eq,hu]
  refine ⟨N,hN,he,hv,hr.trans hl,hz,hweight,by positivity,?_⟩
  have hmem : 3 ∈ (live N).filter (fun q ↦ (N-q).primeFactorsList.length = k) :=
    mem_filter.mpr ⟨hv,hr.trans hl⟩
  unfold reduced
  refine le_trans ?_ (single_le_sum (fun q _ ↦ le_max_right _ _) hmem)
  rw [hz, sub_zero,hweight]
  exact le_max_left _ _

/-- The existing elimination of ranks eight to eleven is sharp for vanishing on
all sufficiently large even integers. This does not rule out a positive upper price. -/
theorem vanishing_iff {k : ℕ} (hk : 3 ≤ k) (hk' : k < 12) :
    (∀ᶠ N : ℕ in Filter.atTop, Even N → reduced N (charge N) k = 0) ↔ 8 ≤ k := by
  constructor
  · intro h
    obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 h
    by_contra! hlt
    obtain ⟨N,hN,he,_,_,_,_,hp,hr⟩ := positive_witness B hk (by omega : k ≤ 7)
    exact (hp.trans_le hr).ne' (hB N ((le_max_right _ _).trans hN) he)
  · exact fun h ↦ Filter.Eventually.of_forall fun N _ ↦ Five.vanish N h (by omega)

open private Article169.BE12.units_le Article169.BE12.capUnits from Route56.E12

private theorem fee_sum (s : List ℕ) (hs : ∀ i ∈ s, i < 11) :
    (s.map BE12.fee).sum ≤ s.length * 561509435 := by
  have table : ∀ j : Fin 11, BE12.fee j.val ≤ 561509435 := by decide +kernel
  have h := List.sum_le_length_nsmul (s.map BE12.fee) 561509435 (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact table ⟨j,hs j hj⟩)
  rwa [List.length_map,smul_eq_mul] at h

/-- The high-sector surcharge cannot coexist with the high per-letter fee. -/
private theorem cap_bound (s : List ℕ) (hl : s.length ≤ 7) (hs : ∀ i ∈ s, i < 11) :
    Article169.BE12.capUnits s ≤ 7 * 561509435 := by
  unfold Article169.BE12.capUnits
  split
  · rename_i hall
    have table : ∀ j : Fin 11, 6 ≤ j.val → BE12.fee j.val ≤ 162859270 := by decide +kernel
    have h := List.sum_le_length_nsmul (s.map BE12.fee) 162859270 (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact table ⟨j,hs j hj⟩ (hall j hj))
    rw [List.length_map,smul_eq_mul] at h
    omega
  · have h := fee_sum s hs
    omega

/-- A uniform upper bound for every individual residual, including the tariff. -/
theorem residual_le {N q : ℕ} (hq : q ∈ live N) :
    U20.residual N (N-q) ≤ 56.1509435 := by
  have hz : 0 ≤ pay (charge N) (N-q) := sum_nonneg fun j _ ↦ charge_nonneg N j _
  refine max_le ((sub_le_self _ hz).trans ?_) (by norm_num)
  by_cases hw : 0 < W N (N-q)
  · obtain ⟨hc,hr,_⟩ := mem_filter.mp hq
    obtain ⟨hp,hl,_⟩ := Exceptions.conditions hc hr
    let s := V20.low N (N-q)
    have hs : s.Pairwise (· ≤ ·) :=
      (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
    have hb : ∀ i ∈ s, i < 16 := fun _ h ↦ of_decide_eq_true (List.mem_filter.mp h).2
    have hlen : s.length ≤ 7 :=
      (List.length_filter_le _ _).trans ((X08.budget hq).1.trans_le (Z19.rank_le_seven hq hw))
    have h := Article169.BE12.units_le hs hb hlen
      (BD16.low_cost (Nat.sub_lt (hp.pos.trans hl) hp.pos) hr)
    have hu := h.trans (cap_bound _ (by rwa [List.length_map]) (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      unfold BE12.bin
      split_ifs <;> omega))
    have hc' : (units s : ℝ) ≤ 561509435 := by
      exact_mod_cast (show units s ≤ 561509435 by omega)
    rw [W,ite_eq_left hr,V20.units_low]
    change (units s:ℝ)/10^7 ≤ _
    linarith only [hc']
  · exact (le_of_not_gt hw).trans (by norm_num)

/-- Every tail of the even targets attains the global maximum already at rank seven. -/
theorem rank7_max (B : ℕ) :
    IsGreatest {r : ℝ | ∃ N ≥ max threshold B, Even N ∧ ∃ q ∈ live N,
      (N-q).primeFactorsList.length = 7 ∧ U20.residual N (N-q) = r} 56.1509435 := by
  constructor
  · obtain ⟨N,hN,he,hv,hr,hz,hw,_,_⟩ :=
      positive_witness B (by decide : 3 ≤ 7) le_rfl
    refine ⟨N,hN,he,3,hv,hr,?_⟩
    rw [U20.residual,hz,sub_zero,hw]
    norm_num [residualUnits]
  · rintro r ⟨N,_,_,q,hq,_,rfl⟩
    exact residual_le hq

#print axioms positive_witness
#print axioms vanishing_iff
#print axioms residual_le
#print axioms rank7_max

end Article169.R64A13
