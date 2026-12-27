import Rank86
import B86N11
import B86N18

/-! Diagonal pairs on the unanchored three-prime rows.
Keep the positive weight in its short interval before paying the sieve. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6200000
open scoped Classical
namespace Article169.C86N01
open Finset Real Sift Charge55 BQ16 Base57
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (u)
open A85N11 (live adjusted)
open B86N11 (thin due refund)
open private Article169.A81N07.facts Article169.A81N07.moment from A81N07
open private Article169.Next75A19.strip from Next75A19
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.BQ16.side_eq from Route60.Q16
local notation "strip" => Article169.Next75A19.strip
local notation "facts" => Article169.A81N07.facts
attribute [local irreducible] Mertens52.eps
variable {N p r q s : ℕ} {t : Finset ℕ} {a b : ℝ}

private theorem enter (hn : threshold ≤ N) (pr : r.Prime) (hr : r.Coprime N)
    (ha : a ≤ size N r) (hb : size N r < b) : r ∈ strip N a b := by
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Article169.BP11.cut_iff hn pr).mpr hb),pr⟩,?_⟩,
    pr.coprime_iff_not_dvd.mp hr⟩
  intro h
  exact ha.not_gt ((Article169.BP11.cut_iff hn pr).mp (mem_range.mp (mem_filter.mp h).1))

private theorem tag (hn : threshold ≤ N) (ht : ∀ q ∈ t, q.Prime ∧ q.Coprime N ∧
    0.16675 ≤ size N q ∧ size N q < 0.26) : ∃ l, t ∈ Scheme53.eligible N l := by
  have he (q : ℕ) (hq : q ∈ t) : Tables.level N q < 16 := by
    by_contra! h
    have h' := (V18.le_level_iff (by decide : 1 ≤ 16) (by decide)).mp h
    change (((589/2000:ℚ):ℝ)) ≤ size N q at h'
    push_cast at h'
    linarith only [h',(ht q hq).2.2.2]
  let l := Core53.labels (Tables.level N) t
  have hh : l.headD 0 < 100 := by
    have hu : ∀ i ∈ l, i < 16 := by
      intro i hi
      simp only [l,Core53.labels,List.mem_insertionSort,List.mem_map,mem_toList] at hi
      obtain ⟨q,hq,rfl⟩ := hi
      exact he q hq
    generalize l = w at hu ⊢
    cases w with
    | nil => decide
    | cons a b => exact (hu a (by simp)).trans (by decide : 16 < 100)
  have htag : Core53.tag N l = Tables.level N :=
    funext fun _ => ite_eq_right (not_le_of_gt hh)
  refine ⟨l,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,?_⟩,?_⟩⟩
  · intro q hq
    obtain ⟨pr,_,_,hu⟩ := ht q hq
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,pr⟩,he q hq⟩
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h : log q < log N := by
      have hq' := (div_lt_iff₀ (log_pos hN)).mp hu
      linarith only [hq',log_pos hN]
    exact_mod_cast (log_lt_log_iff (by exact_mod_cast pr.pos) (zero_lt_one.trans hN)).mp h
  · exact congrArg (fun f => Core53.labels f t) htag
  · exact fun q hq => le_trans (by norm_num [ordinary]) (ht q hq).2.2.1
  · exact Nat.coprime_prod_right_iff.mpr fun q hq => (ht q hq).2.1.symm

private theorem scale (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N 0.079899) ≤ 14.055 * H N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.079899) (by norm_num))
  refine (mul_le_mul (R66A03.mass_le hn) hd
    (positive_density he 0.079899).le (by positivity)).trans ?_
  rw [show 1.000000000001 * (N:ℝ) / log N * (1.12291902 / 0.079899 * CN N / log N) =
    (1.000000000001 * (1.12291902 / 0.079899)) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

private theorem kernel (hn : threshold ≤ N) :
    Kernel53.factor true N 0.079899 (Core53.z N 0.079899) ≤ 3.562146 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl : 0 < log (Core53.z N 0.079899) :=
    log_pos (one_lt_rpow hN (by norm_num))
  simp only [Kernel53.factor,ite_true,Kernel53.level,max_self,div_self hl.ne']
  rw [buchstabF_on_zero_three _ (by norm_num : (0:ℝ)<1) (by norm_num)]
  have hp := BP15.constant_upper
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  linarith only [hp,he]

private theorem cover {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (w : β → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ j ∈ s.biUnion f, w j ≤ ∑ i ∈ s, ∑ j ∈ f i, w j := by
  classical
  let U := s.biUnion f
  calc
    _ ≤ ∑ j ∈ U, ∑ i ∈ s, if j ∈ f i then w j else 0 := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨i,hi,h⟩ := mem_biUnion.mp hj
      exact (ite_eq_left h : (if j ∈ f i then w j else 0) = w j).ge.trans
        (single_le_sum (f:=fun k => if j ∈ f k then w j else 0)
          (fun k _ => by split <;> simp [hw]) hi)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter,show U.filter (· ∈ f i) = f i by
        ext j; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hj => mem_biUnion.mpr ⟨i,hi,hj⟩]

private def outer (N : ℕ) := strip N 0.16675 0.21
private def inner (N : ℕ) (a b : ℝ) (r : ℕ) :=
  (strip N (a-size N r) (b-size N r)).erase r
private def family (N : ℕ) (a b : ℝ) : Finset (Finset ℕ) :=
  (outer N).biUnion fun r => (inner N a b r).biUnion fun q => {({r,q} : Finset ℕ)}

private theorem unpack (ht : t ∈ family N a b) :
    ∃ r ∈ outer N, ∃ q ∈ inner N a b r, t = {r,q} := by
  simpa only [family,mem_biUnion,mem_singleton] using ht

private theorem mass (hn : threshold ≤ N) (ha : 0.411 ≤ a) (hab : a ≤ b) :
    (∑ t ∈ family N a b, 1/((modulus t).totient:ℝ)) ≤ 1.064*(b-a+1/10^12) := by
  let w (t : Finset ℕ) := 1/((modulus t).totient:ℝ)
  have hw (t : Finset ℕ) : 0 ≤ w t := by unfold w; positivity
  let v (q : ℕ) := size N q * Z13.a q
  have hv (q : ℕ) (pq : q.Prime) (h : 0 ≤ size N q) : 0 ≤ v q := by
    have hq : 1 < (q:ℝ) := by exact_mod_cast pq.one_lt
    unfold v Z13.a
    exact mul_nonneg h (by positivity)
  have hz {a b : ℝ} (ha : 0.01 ≤ a) (hab : a ≤ b) :
      ∑ q ∈ strip N a b, v q ≤ b-a+1/10^12 := by
    simpa only [v,size,Z13.a,mul_one_div] using Article169.A81N07.moment hn ha hab
  have h0 : 0 ≤ b-a+1/10^12 := by linarith
  refine (cover _ _ w hw).trans ?_
  calc
    _ ≤ ∑ r ∈ outer N, v r * (24.58 * (b-a+1/10^12)) := by
      refine sum_le_sum fun r hr => (cover _ _ w hw).trans ?_
      obtain ⟨pr,_,hl,hu⟩ := facts hn hr
      have hvr := hv r pr (by linarith only [hl])
      have hi : ∑ q ∈ inner N a b r, v q ≤ b-a+1/10^12 := by
        refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) ?_).trans
          ((hz (a:=a-size N r) (b:=b-size N r) (by linarith) (by linarith)).trans (by linarith))
        intro q hq _
        obtain ⟨pq,_,hq',_⟩ := facts hn hq
        exact hv q pq (by linarith)
      rw [← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hne,hq'⟩ := mem_erase.mp hq
      obtain ⟨pq,_,hq₀,_⟩ := facts hn hq'
      have hh : ∀ i ∈ ({r,q} : Finset ℕ), i.Prime := by simp [pr,pq]
      simp only [sum_singleton,w,← Z13.rho_eq hh,Y05.rho,prod_pair hne.symm]
      have hprod : 1 ≤ size N r * 24.58 * size N q := by
        nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le),
          mul_le_mul_of_nonneg_left (show 0.411 - size N r ≤ size N q by linarith)
            (show 0 ≤ size N r by linarith)]
      have hn' : 0 ≤ Z13.a r * Z13.a q := by
        have hr : 1 < (r:ℝ) := by exact_mod_cast pr.one_lt
        have hq : 1 < (q:ℝ) := by exact_mod_cast pq.one_lt
        unfold Z13.a
        positivity
      unfold v
      linarith only [mul_le_mul_of_nonneg_right hprod hn']
    _ ≤ _ := by
      rw [← sum_mul]
      have ho : ∑ r ∈ outer N, v r ≤ 0.21-0.16675+1/10^12 := hz (by norm_num) (by norm_num)
      exact (mul_le_mul_of_nonneg_right ho (by positivity)).trans (by linarith only [h0])

private theorem spec (hn : threshold ≤ N) (ha : 0.411 ≤ a) (hb : b ≤ 0.42)
    (ht : t ∈ family N a b) :
    (∃ l, t ∈ Scheme53.eligible N l) ∧ t.card = 2 ∧
    (modulus t:ℝ) * Kernel53.level N 0.079899 (Core53.z N 0.079899) ≤ (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨r,hr,q,hq,rfl⟩ := unpack ht
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  obtain ⟨pr,cr,lr,ur⟩ := facts hn hr
  obtain ⟨pq,cq,lq,uq⟩ := facts hn hq
  refine ⟨tag hn ?_,by simp [hne.symm],?_⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨pr,cr,lr,by linarith⟩
    exact ⟨pq,cq,by linarith,by linarith⟩
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hpow (q : ℕ) (hp : q.Prime) : (N:ℝ)^size N q = q := by
    rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
      exp_log (by exact_mod_cast hp.pos)]
  rw [modulus,prod_pair hne.symm,Nat.cast_mul,Kernel53.level,max_self,Core53.z,
    ← hpow r pr,← hpow q pq,← rpow_add h0,← rpow_add h0]
  exact rpow_le_rpow_of_exponent_le hN.le (by linarith only [uq,hb])

private theorem count (hn : threshold ≤ N) (he : Even N) (ha : 0.411 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 0.42) :
    ∑ t ∈ family N a b, (S14.count N (modulus t):ℝ) ≤
      (53.3*(b-a)+0.000188)*H N := by
  obtain ⟨A⟩ := A85N12.exists_account hn he
  have hc : (0.079899:ℝ) ≤ ordinary := by norm_num [ordinary]
  have hp := P13.hpos (above hn)
  have h := A85N12.localized A (s:=family N a b) (D:=fun _ => Core53.z N 0.079899)
    (k:=2) hn he le_rfl hc (fun _ ht => (spec hn ha hb ht).1)
    (fun _ ht => (spec hn ha hb ht).2.1) (fun _ ht => (spec hn ha hb ht).2.2) true
  have hd : 1.00000000000001 * A85N12.fee A 2 ≤ 0.000187*H N := by
    linarith only [A85N12.split_fee A,A85N12.fee_nn A hn 1,A85N12.fee_nn A hn 3,
      A85N12.fee_nn A hn 4,hp]
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.079899).le
  have hk : T09.X N * Q11.density (small N 0.079899) *
      Kernel53.factor true N 0.079899 (Core53.z N 0.079899) ≤ 50.07*H N := by
    linarith only [mul_le_mul_of_nonneg_left (kernel hn) hx,scale hn he,hp]
  have hmain := mul_le_mul_of_nonneg_left (mass hn ha hab) (show 0 ≤ 50.07*H N by positivity)
  refine le_trans ?_ ((add_le_add hmain (h.trans hd)).trans ?_)
  · rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [Prime55.count_eq]
    refine (Cut70.monotone N _ hc).trans ((Test53.tests hn he (by norm_num :
      (0:ℝ)<0.079899) _ (Core53.z N 0.079899)).2.trans ?_)
    have hi : Ideal53.price true N (modulus t) 0.079899 (Core53.z N 0.079899) (T09.X N)
        ≤ 50.07*H N * (1/((modulus t).totient:ℝ)) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (by positivity))
      unfold Ideal53.price
      ring
    refine le_trans ?_ (add_le_add_left hi _)
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  linarith only [mul_nonneg (sub_nonneg.mpr hab) hp.le,hp]

def blank (N : ℕ) := (thin N).filter fun p => Base60.b N p = 0 ∧ u N p = 0

private theorem good (hn : threshold ≤ N) (hp : p ∈ blank N) :
    p ∈ clean N ∧ 0 < adjusted N p ∧ adjusted N p ≤ score N p ∧
    p ∈ Support77.left N := by
  obtain ⟨ht,hb,hu⟩ := mem_filter.mp hp
  have hl := (mem_filter.mp ht).1
  obtain ⟨hf,ha⟩ := mem_filter.mp hl
  have hc := Support77.clean hn hf
  have hs := (mem_inter.mp hc).1
  have hs' := Article169.BQ16.side_eq hs
  have h1 : countAt N p 1 = 0 := by omega
  have h2 : countAt N p 2 = 0 := by omega
  have h := A85N11.adjusted_eq hf hn
  have hm := Exact78.side_cap N p
  norm_num [A81N07.hits,Exact78.raw,hb,h1,h2,Nat.choose] at h hm
  have hle : adjusted N p ≤ score N p := by linarith only [h,hm]
  have hk := A85N11.ranks hn hl
  refine ⟨hc,ha,hle,mem_filter.mpr ⟨hf,by omega,?_⟩⟩
  norm_num [Unified77.side,h1,h2]
  exact ha.trans_le hle

open private Article169.A81N07.side_cnt Article169.A81N07.mid_cnt
  Article169.A81N07.cnt from A81N07

theorem geometry (hn : threshold ≤ N) (hp : p ∈ blank N) :
    (N-p).primeFactors.card = 3 ∧ ∀ r ∈ (N-p).primeFactors,
      r.Prime ∧ r.Coprime N ∧ 0.16675 ≤ size N r := by
  obtain ⟨hc,_,_,h⟩ := good hn hp
  obtain ⟨_,hb,hu⟩ := mem_filter.mp hp
  obtain ⟨_,_,_,hl,_,hz,hk⟩ := Support77.geometry hn h
  refine ⟨(BG19.clean_sizes hc).1.trans (by omega),?_⟩
  intro r hr
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hs := (mem_inter.mp hc).1
  obtain ⟨pp,hpn,hnp,_⟩ := Exceptions.conditions (mem_inter.mp hc).2 (mem_filter.mp hs).2
  have cr : r.Coprime N := by
    refine pr.coprime_iff_not_dvd.mpr fun hdiv => ?_
    have hrp : r ∣ p := by
      have h := Nat.dvd_sub hdiv hd
      rwa [Nat.sub_sub_self hpn.le] at h
    exact hnp (((Nat.prime_dvd_prime_iff_eq pr pp).mp hrp) ▸ hdiv)
  refine ⟨pr,cr,?_⟩
  have lo := hz r hr
  by_contra! hu'
  by_cases hv : size N r < 0.1345
  · have hcnt := (Article169.A81N07.side_cnt hn hs).trans hb
    exact (card_pos.mpr ⟨r,mem_filter.mpr ⟨enter hn pr cr lo hv,hd⟩⟩).ne' hcnt
  have hcnt := (Article169.A81N07.mid_cnt hn p).trans hu
  exact (card_pos.mpr ⟨r,mem_filter.mpr ⟨enter hn pr cr (le_of_not_gt hv) hu',hd⟩⟩).ne' hcnt

/-- The two smaller factors have product below N^b. -/
def pairs (N : ℕ) (b : ℝ) := (blank N).filter fun p =>
  ∃ r ∈ (N-p).primeFactors, ∃ q ∈ (N-p).primeFactors,
    r ≠ q ∧ size N r ≤ size N q ∧ size N r + size N q < b

theorem large (hn : threshold ≤ N) (hp : p ∈ blank N) (hs : s ∈ (N-p).primeFactors)
    (hl : 1-b ≤ size N s) : p ∈ pairs N b := by
  have hc := (good hn hp).1
  have hk : ((N-p).primeFactors.erase s).card = 2 := by
    rw [card_erase_of_mem hs,(geometry hn hp).1]
  obtain ⟨r,q,hne,heq⟩ := card_eq_two.mp hk
  have hr : r ∈ (N-p).primeFactors := mem_of_mem_erase (a:=s) (by rw [heq]; simp)
  have hq : q ∈ (N-p).primeFactors := mem_of_mem_erase (a:=s) (by rw [heq]; simp)
  have hv := (BG19.clean_sizes hc).2
  rw [← add_sum_erase _ _ hs,heq,sum_pair hne] at hv
  obtain ⟨pp,hpn,_⟩ := Exceptions.conditions (mem_inter.mp hc).2
    (mem_filter.mp (mem_inter.mp hc).1).2
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hu : size N (N-p) < 1 := by
    rw [size,div_lt_iff₀ (log_pos hN),one_mul]
    exact log_lt_log (by exact_mod_cast Nat.sub_pos_of_lt hpn)
      (by exact_mod_cast Nat.sub_lt (by omega : 0 < N) pp.pos)
  refine mem_filter.mpr ⟨hp,?_⟩
  rcases le_total (size N r) (size N q) with h|h
  · exact ⟨r,hr,q,hq,hne,h,by linarith only [hl,hv,hu]⟩
  exact ⟨q,hq,r,hr,hne.symm,h,by linarith only [hl,hv,hu]⟩

private theorem paid_pair (hn : threshold ≤ N) (hp : p ∈ blank N)
    (hr : r ∈ (N-p).primeFactors) (hq : q ∈ (N-p).primeFactors) (hne : r ≠ q) :
    adjusted N p ≤ size N r + size N q - 0.411 := by
  have h := (good hn hp).2.2.1
  have ht : ({r,q} : Finset ℕ) ⊆ (N-p).primeFactors := insert_subset hr (singleton_subset_iff.mpr hq)
  have hcost := sum_le_sum_of_subset_of_nonneg (f:=pay N) ht (fun i _ _ => BG01.pay_nonneg N i)
  rw [sum_pair hne] at hcost
  unfold score cost at h
  linarith only [h,hcost,show 0.2945-size N r ≤ pay N r from le_max_right _ _,
    show 0.2945-size N q ≤ pay N q from le_max_right _ _]

theorem tail_card (hn : threshold ≤ N) (he : Even N) (hb : b ≤ 0.42) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ b-0.411) :
    (((pairs N b).filter fun p => z < adjusted N p).card:ℝ) ≤
      (53.3*(b-0.411-z)+0.000188)*H N := by
  let S := family N (0.411+z) b
  let f (t : Finset ℕ) := (V20.survivors N).filter fun p => modulus t ∣ N-p
  have hsub : ((pairs N b).filter fun p => z < adjusted N p) ⊆ S.biUnion f := by
    intro p hp
    obtain ⟨hp,hz₀⟩ := mem_filter.mp hp
    obtain ⟨h,r,hr,q,hq,hne,hle,hlt⟩ := mem_filter.mp hp
    obtain ⟨pr,cr,lr⟩ := (geometry hn h).2 r hr
    obtain ⟨pq,cq,_⟩ := (geometry hn h).2 q hq
    have hw := paid_pair hn h hr hq hne
    refine mem_biUnion.mpr ⟨{r,q},mem_biUnion.mpr ⟨r,enter hn pr cr lr
      (by linarith only [hle,hlt,hb]),mem_biUnion.mpr ⟨q,mem_erase.mpr
        ⟨hne.symm,enter hn pq cq (by linarith only [hz₀,hw]) (by linarith only [hlt])⟩,
          mem_singleton_self _⟩⟩,mem_filter.mpr ⟨(mem_inter.mp (good hn h).1).1,?_⟩⟩
    rw [modulus,prod_pair hne]
    exact ((Nat.coprime_primes pr pq).mpr hne).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hq)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans card_biUnion_le)
  rw [Nat.cast_sum] at ht
  refine ht.trans ?_
  rw [show b-0.411-z = b-(0.411+z) by ring]
  exact count hn he (by linarith) (by linarith) hb

private def excess (N : ℕ) (b z : ℝ) :=
  ∑ p ∈ pairs N b, max (adjusted N p - z) 0

private theorem step (hn : threshold ≤ N) (he : Even N) (hb : b ≤ 0.42) {z d : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ b-0.411) (hd : 0 ≤ d) :
    excess N b z ≤ excess N b (z+d) + d*((53.3*(b-0.411-z)+0.000188)*H N) := by
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (tail_card hn he hb hz hz') hd) _)
  rw [mul_comm d,← nsmul_eq_mul,← sum_const,sum_filter,excess,excess,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  split
  · exact max_le (by linarith only [le_max_left (adjusted N p-(z+d)) (0:ℝ)])
      (add_nonneg (le_max_right _ _) hd)
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h)),add_zero]
    exact le_max_right _ _

private theorem layers (hn : threshold ≤ N) (he : Even N) (hb : b ≤ 0.42) {d : ℝ}
    (hd : 0 ≤ d) (k : ℕ) (hk : k*d ≤ b-0.411) :
    excess N b (b-0.411-k*d) ≤
      (26.65 * (k*d) * (k*d+d) + 0.000188 * (k*d)) * H N := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,sub_zero,mul_zero,zero_add,excess]
    refine sum_nonpos fun p hp => max_le ?_ le_rfl
    obtain ⟨h,r,hr,q,hq,hne,_,hs⟩ := mem_filter.mp hp
    linarith only [hs,paid_pair hn h hr hq hne]
  | succ k ih =>
    push_cast at hk ⊢
    have h := step hn he hb (z:=b-0.411-((k:ℝ)+1)*d) (sub_nonneg.mpr hk)
      (sub_le_self _ (by positivity)) hd
    rw [show b-0.411-((k:ℝ)+1)*d+d = b-0.411-k*d by ring] at h
    linarith only [h,ih (by linarith only [hk,hd])]

theorem pair_bound (hn : threshold ≤ N) (he : Even N) (hl : 0.411 ≤ b) (hb : b ≤ 0.42) :
    (∑ p ∈ pairs N b, adjusted N p) ≤
      (26.65002665*(b-0.411)^2+0.000188*(b-0.411))*H N := by
  have h := layers hn he hb (d:=(b-0.411)/1000000)
    (div_nonneg (sub_nonneg.mpr hl) (by norm_num)) 1000000 (by push_cast; exact le_of_eq (by ring))
  rw [show ((1000000:ℕ):ℝ) * ((b-0.411)/1000000) = b-0.411 by push_cast; ring,
    sub_self,excess] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  refine sum_congr rfl fun p hp => ?_
  rw [sub_zero,max_eq_left (good hn (mem_filter.mp hp).1).2.1.le]

theorem pair_paid (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ pairs N 0.42, adjusted N p) ≤ 0.002160345*H N := by
  linarith only [pair_bound hn he (by norm_num : (0.411:ℝ) ≤ 0.42) le_rfl,P13.hpos (above hn)]

def remainder (N : ℕ) := ∑ p ∈ thin N \ pairs N 0.42, adjusted N p

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N ≤ remainder N + 0.002160345*H N := by
  have hs : pairs N 0.42 ⊆ thin N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  rw [remainder,sum_sdiff_eq_sub hs,B86N11.due]
  linarith only [pair_paid hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.01051386423605943 * H N + (89/500) *
      (6.189014563191332844 * (H N / log N) + Rank86.kept N) <
      remainder N - refund N + (89/500)*((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Rank86.joint hn he
  unfold Rank86.openCost at h
  linarith only [h,B86N18.residual_bound hn he,B86N11.net_cap hn he,reduced hn he]

/- Intervals of the least prime. The modulus may be too large to keep
a second mark. Retain the stronger .105 cutoff on this branch. -/
open private Article169.A85N11.Shift.corrected from A85N11
open private Article169.A81N07.stage_eq from A81N07
open private Article169.A78N02.scale from A78N02
open Duo55
variable {d : ℝ}

private theorem harmonic (hn : threshold ≤ N) (ha : 0.16675 ≤ a) (hab : a ≤ b) :
    (∑ q ∈ strip N a b, (1:ℝ)/q.totient) ≤ (b-a+1/10^12)/a := by
  rw [le_div_iff₀ (by linarith only [ha] : 0 < a),sum_mul]
  refine le_trans ?_ (Article169.A81N07.moment hn (by linarith : 0.01 ≤ a) hab)
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,hl,_⟩ := facts hn hq
  rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,mul_comm,mul_one_div]
  exact div_le_div_of_nonneg_right hl (sub_nonneg.mpr (by exact_mod_cast pr.one_le))

private theorem discrepancy (hn : threshold ≤ N) (he : Even N)
    (ha : 0.16675 ≤ a) (hab : a ≤ b) (hd : 0.105 ≤ d) (hsum : b+d ≤ 0.499899) :
    (∑ m ∈ strip N a b, |Kernel53.test true N m 0.105 (Core53.z N d) (Kernel53.realAP N) -
      Ideal53.price true N m 0.105 (Core53.z N d) (T09.X N)|) ≤ 0.000187 * H N := by
  obtain ⟨A⟩ := A85N12.exists_account hn he
  have hb := A.cost
  have hp := P13.hpos (above hn)
  let G : ℕ → ℝ := fun _ => Core53.z N d
  have hf : ∀ m ∈ strip N a b, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.105 := by
    intro m hm
    obtain ⟨pr,cr,lr,_⟩ := facts hn hm
    exact ⟨pr.pos,cr,V04.coprime_small pr (by linarith only [ha,lr])⟩
  have hs : ∀ m ∈ strip N a b, (m:ℝ) * Kernel53.level N 0.105 (G m) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro m hm
    obtain ⟨pr,_,_,ur⟩ := facts hn hm
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    have hq : (N:ℝ)^size N m = m := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast pr.pos)]
    unfold G
    rw [Kernel53.level,Core53.z,Core53.z,max_eq_right (rpow_le_rpow_of_exponent_le hN.le hd),
      ← hq,← rpow_add h0]
    exact rpow_le_rpow_of_exponent_le hN.le (by linarith only [ur,hsum])
  rcases A.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    refine (A76N02.Triangle.shared_error_at hn (by norm_num : (0:ℝ) < 0.105)
      (by norm_num : (0:ℝ) ≤ 0.000001) _ G ?_ hf hs).trans ?_
    · exact fun _ _ => A81N07.small_beta hn he (by norm_num) (by norm_num) true _
    linarith only [ht,hp]
  refine (Article169.A85N11.Shift.corrected hn he hm true _ G hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.105)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)
  have hh := (harmonic hn ha hab).trans ((div_le_iff₀ (by linarith only [ha] : 0 < a)).mpr
    (by linarith only [ha,hd,hsum] : b-a+1/10^12 ≤ 2*a))
  linarith only [hb,hp,mul_le_mul_of_nonneg_left hh hk,Article169.A78N02.scale hn he]

private theorem factor (hn : threshold ≤ N) (hd : 0.105 ≤ d) (hu : d ≤ 0.315) :
    Kernel53.factor true N 0.105 (Core53.z N d) ≤ (3.562146 * 0.105) / d := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.105 (Core53.z N d)) / log (Core53.z N 0.105) =
      d/0.105 := by
    simp only [Kernel53.level,Core53.z,max_eq_right (rpow_le_rpow_of_exponent_le hN.le hd),
      log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have hx : 0 < d/0.105 := div_pos (by linarith only [hd]) (by norm_num)
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hx ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hu])),
    div_div_eq_mul_div]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right BP15.constant_upper (by norm_num : (0:ℝ) ≤ 0.105))
    (by linarith only [hd] : 0 ≤ d)) he).trans ?_
  rw [← le_sub_iff_add_le',← sub_div,le_div_iff₀ (by linarith only [hd] : 0 < d)]
  linarith only [hu]

private theorem stage_count (N m : ℕ) :
    (((A81N07.stage N).filter (fun p => m ∣ N-p)).card : ℝ) =
      V04.restricted N 0.105 (fun _ => 1) m := by
  rw [← mul_one (((A81N07.stage N).filter (fun p => m ∣ N-p)).card:ℝ),← nsmul_eq_mul,← sum_const,sum_filter]
  rw [← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold indicator V04.mark
  split_ifs <;> ring

theorem stage_strip (hn : threshold ≤ N) (he : Even N)
    (ha : 0.16675 ≤ a) (hab : a ≤ b) (hd : 0.105 ≤ d) (hu : d ≤ 0.315)
    (hsum : b+d ≤ 0.499899) :
    (∑ m ∈ strip N a b, (((A81N07.stage N).filter (fun p => m ∣ N-p)).card:ℝ)) ≤
        (4.000002/d * ((b-a+1/10^12)/a) + 0.000187)*H N := by
  have hp := P13.hpos (above hn)
  have h0 : 0 < d := by linarith only [hd]
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le
  have hk : T09.X N * Q11.density (small N 0.105) *
      Kernel53.factor true N 0.105 (Core53.z N d) ≤ 4.000002/d*H N := by
    refine (mul_le_mul_of_nonneg_left (factor hn hd hu) hx).trans
      ((mul_le_mul_of_nonneg_right (Article169.A78N02.scale hn he) (by positivity)).trans ?_)
    rw [show 10.694467*H N * (3.562146*0.105/d) =
      (10.694467*3.562146*0.105)/d*H N by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) h0.le) hp.le
  have hmain := mul_le_mul_of_nonneg_left (harmonic hn ha hab) (show 0 ≤ 4.000002/d*H N by positivity)
  refine le_trans ?_ ((add_le_add hmain (discrepancy hn he ha hab hd hsum)).trans_eq (by ring))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [stage_count]
  refine (Test53.tests hn he (by norm_num : (0:ℝ)<0.105) _ (Core53.z N d)).2.trans ?_
  have hi : Ideal53.price true N m 0.105 (Core53.z N d) (T09.X N)
      ≤ 4.000002/d*H N * (1/(m.totient:ℝ)) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (by positivity))
    unfold Ideal53.price
    ring
  refine le_trans ?_ (add_le_add_left hi _)
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _

def first (N : ℕ) (a b : ℝ) := (blank N).filter fun p =>
  a ≤ size N (N-p).minFac ∧ size N (N-p).minFac < b

private theorem least (hn : threshold ≤ N) (hp : p ∈ blank N) :
    (N-p).minFac ∈ (N-p).primeFactors ∧ p ∈ A81N07.stage N := by
  have hs := (mem_inter.mp (good hn hp).1).1
  have hm := (mem_filter.mp hs).2.1
  exact ⟨Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm.ne',Nat.minFac_dvd _,(zero_lt_one.trans hm).ne'⟩,
    mem_filter.mpr ⟨hs,(mem_filter.mp (mem_filter.mp (good hn hp).2.2.2).1).2⟩⟩

theorem first_bound (hn : threshold ≤ N) (he : Even N)
    (ha : 0.16675 ≤ a) (hab : a ≤ b) (hd : 0.105 ≤ d) (hu : d ≤ 0.315)
    (hsum : b+d ≤ 0.499899) :
    (∑ p ∈ first N a b, adjusted N p) ≤
      (min 0.178 (b-0.1165) * (4.000002/d * ((b-a+1/10^12)/a) + 0.000187))*H N := by
  let f (m : ℕ) := (A81N07.stage N).filter fun p => m ∣ N-p
  have hsub : first N a b ⊆ (strip N a b).biUnion f := by
    intro p hp
    obtain ⟨h,hl,hs⟩ := mem_filter.mp hp
    obtain ⟨hr,hp'⟩ := least hn h
    obtain ⟨pr,cr,_⟩ := (geometry hn h).2 _ hr
    exact mem_biUnion.mpr ⟨_,enter hn pr cr hl hs,mem_filter.mpr ⟨hp',Nat.minFac_dvd _⟩⟩
  have ht := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans card_biUnion_le)
  rw [Nat.cast_sum] at ht
  have hc := ht.trans (stage_strip hn he ha hab hd hu hsum)
  have hw : 0 ≤ min (0.178:ℝ) (b-0.1165) := le_min (by norm_num) (by linarith only [ha,hab])
  rw [mul_assoc (min _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hw)
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h,_,hs⟩ := mem_filter.mp hp
  have ht := single_le_sum (f:=pay N) (fun i _ => BG01.pay_nonneg N i) (least hn h).1
  have hh := (good hn h).2.2.1
  unfold score cost at hh
  exact le_min (by linarith only [hh,ht,BG01.pay_nonneg N (N-p).minFac])
    (by linarith only [hh,ht,hs,show 0.2945-size N (N-p).minFac ≤ pay N (N-p).minFac from le_max_right _ _])

private theorem first_split (N : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ p ∈ first N a c, adjusted N p) =
      (∑ p ∈ first N a b, adjusted N p) + ∑ p ∈ first N b c, adjusted N p := by
  have hd : Disjoint (first N a b) (first N b c) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact (mem_filter.mp hp).2.2.not_ge (mem_filter.mp hq).2.1
  rw [← sum_union hd]
  suffices first N a c = first N a b ∪ first N b c by rw [this]
  ext p
  simp only [first,mem_filter,mem_union]
  constructor
  · rintro ⟨h,hl,hu⟩
    rcases lt_or_ge (size N (N-p).minFac) b with hv|hv
    · exact Or.inl ⟨h,hl,hv⟩
    exact Or.inr ⟨h,hv,hu⟩
  rintro (⟨h,hl,hu⟩|⟨h,hl,hu⟩)
  · exact ⟨h,hl,hu.trans_le hbc⟩
  exact ⟨h,hab.trans hl,hu⟩

theorem first_paid (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ first N 0.16675 0.16935, adjusted N p) ≤ 0.010242614*H N := by
  have h0 : (∑ p ∈ first N 0.16675 0.16727, adjusted N p) ≤ 0.002019949*H N := by
    refine (first_bound hn he (d:=0.315) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num [min_def]) (P13.hpos (above hn)).le
  have h1 : (∑ p ∈ first N 0.16727 0.16779, adjusted N p) ≤ 0.002034324*H N := by
    refine (first_bound hn he (d:=0.315) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num [min_def]) (P13.hpos (above hn)).le
  have h2 : (∑ p ∈ first N 0.16779 0.16831, adjusted N p) ≤ 0.002048611*H N := by
    refine (first_bound hn he (d:=0.315) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num [min_def]) (P13.hpos (above hn)).le
  have h3 : (∑ p ∈ first N 0.16831 0.16883, adjusted N p) ≤ 0.002062809*H N := by
    refine (first_bound hn he (d:=0.315) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num [min_def]) (P13.hpos (above hn)).le
  have h4 : (∑ p ∈ first N 0.16883 0.16935, adjusted N p) ≤ 0.002076921*H N := by
    refine (first_bound hn he (d:=0.315) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num [min_def]) (P13.hpos (above hn)).le
  rw [first_split N (c:=0.16935) (b:=0.16727) (by norm_num) (by norm_num)]
  rw [first_split N (c:=0.16935) (b:=0.16779) (by norm_num) (by norm_num)]
  rw [first_split N (c:=0.16935) (b:=0.16831) (by norm_num) (by norm_num)]
  rw [first_split N (c:=0.16935) (b:=0.16883) (by norm_num) (by norm_num)]
  linarith only [h0,h1,h2,h3,h4]

def covered (N : ℕ) := pairs N 0.42 ∪ first N 0.16675 0.16935

theorem covered_paid (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ covered N, adjusted N p) ≤ 0.012402959*H N := by
  have h : 0 ≤ ∑ p ∈ pairs N 0.42 ∩ first N 0.16675 0.16935, adjusted N p :=
    sum_nonneg fun _ hp => (good hn (mem_filter.mp (mem_inter.mp hp).1).1).2.1.le
  unfold covered
  linarith only [sum_union_inter (s₁:=pairs N 0.42) (s₂:=first N 0.16675 0.16935) (f:=adjusted N),
    h,pair_paid hn he,first_paid hn he]

def unpaid (N : ℕ) := thin N \ covered N

theorem interior (hn : threshold ≤ N) (hp : p ∈ unpaid N) (hb : Base60.b N p = 0)
    (hu : u N p = 0) :
    (N-p).primeFactors.card = 3 ∧ 0.16935 ≤ size N (N-p).minFac ∧
    (∀ s ∈ (N-p).primeFactors, size N s < 0.58) ∧
    ∀ r ∈ (N-p).primeFactors, ∀ q ∈ (N-p).primeFactors, r ≠ q →
      0.42 ≤ size N r + size N q := by
  obtain ⟨ht,hm⟩ := mem_sdiff.mp hp
  have h : p ∈ blank N := mem_filter.mpr ⟨ht,hb,hu⟩
  obtain ⟨hk,hf⟩ := geometry hn h
  refine ⟨hk,le_of_not_gt fun hv => hm (mem_union_right _
    (mem_filter.mpr ⟨h,(hf _ (least hn h).1).2.2,hv⟩)),?_,?_⟩
  · intro s hs
    by_contra! hv
    exact hm (mem_union_left _ (large hn h hs (by linarith only [hv])))
  intro r hr q hq hne
  by_contra! hv
  apply hm
  refine mem_union_left _ (mem_filter.mpr ⟨h,?_⟩)
  rcases le_total (size N r) (size N q) with hl|hl
  · exact ⟨r,hr,q,hq,hne,hl,hv⟩
  exact ⟨q,hq,r,hr,hne.symm,hl,by rwa [add_comm]⟩

theorem paid (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N ≤ (∑ p ∈ unpaid N, adjusted N p) + 0.012402959 * H N := by
  have hs : covered N ⊆ thin N := by
    intro p hp
    rcases mem_union.mp hp with h|h <;> exact (mem_filter.mp (mem_filter.mp h).1).1
  rw [unpaid,sum_sdiff_eq_sub hs,B86N11.due]
  linarith only [covered_paid hn he]

theorem joint_full (hn : threshold ≤ N) (he : Even N) :
    0.00027125023605943 * H N + (89/500) *
      (6.189014563191332844 * (H N / log N) + Rank86.kept N) <
      (∑ p ∈ unpaid N, adjusted N p) - refund N +
        (89/500)*((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Rank86.joint hn he
  unfold Rank86.openCost at h
  linarith only [h,B86N18.residual_bound hn he,B86N11.net_cap hn he,paid hn he]

#print axioms large
#print axioms tail_card
#print axioms pair_bound
#print axioms pair_paid
#print axioms joint
#print axioms first_bound
#print axioms covered_paid
#print axioms interior
#print axioms paid
#print axioms joint_full
end Article169.C86N01
