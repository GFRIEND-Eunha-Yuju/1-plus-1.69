import A98N14

/-! A lossless change of variables for the full third angular rank.
The last variable is a prime in a shifted prime row.  Labels record both
the original angle and the finer tariff cuts, including repeated angles. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
open scoped Classical
namespace Article169.A99N02
open Finset Tables Angle Pricing
variable {N p a b c : ℕ}

abbrev Triple := ℕ × ℕ × ℕ
def prod3 (t : Triple) := t.1 * t.2.1 * t.2.2
def shift (N : ℕ) (t : Triple) := N - prod3 t
def rank3 (N : ℕ) := (live N).filter fun p => (N-p).primeFactorsList.length = 3

def triples (N : ℕ) : Finset Triple :=
  (primes N ×ˢ primes N ×ˢ primes N).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ prod3 t < N ∧
    shift N t ∈ Exceptions.clean N ∧ rough N (prod3 t)

theorem recover (h : (a,b,c) ∈ triples N) :
    shift N (a,b,c) ∈ rank3 N ∧ (a*b*c).primeFactorsList = [a,b,c] ∧
    N - shift N (a,b,c) = a*b*c := by
  obtain ⟨ht,hab,hbc,hl,hp,hr⟩ := mem_filter.mp h
  obtain ⟨ha,hbc'⟩ := mem_product.mp ht
  obtain ⟨hb,hc⟩ := mem_product.mp hbc'
  have pa : a.Prime := (mem_filter.mp ha).2
  have pb : b.Prime := (mem_filter.mp hb).2
  have pc : c.Prime := (mem_filter.mp hc).2
  change a < b at hab
  change b < c at hbc
  have e : N - shift N (a,b,c) = a*b*c := Nat.sub_sub_self hl.le
  have hf : (a*b*c).primeFactorsList = [a,b,c] := by
    have u := (Nat.primeFactorsList_unique (n:=a*b*c) (l:=[a,b,c])
      (by simp [mul_assoc]) (by simp [pa,pb,pc])).symm
    exact u.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise
      (by simp [hab.le,hbc.le,(hab.trans hbc).le])
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp,?_,?_⟩,by rw [e,hf]; rfl⟩,hf,e⟩
  · rw [e]; exact hr
  · rw [e]
    rintro (hm | ⟨x,y,hx,hy,_,he⟩)
    · rw [Nat.primeFactorsList_prime hm] at hf
      simp at hf
    · have hh := (Nat.perm_primeFactorsList_mul hx.ne_zero hy.ne_zero).length_eq
      rw [← he,hf,Nat.primeFactorsList_prime hx,Nat.primeFactorsList_prime hy] at hh
      simp at hh

theorem ordered (hp : p ∈ rank3 N) : ∃ t ∈ triples N, shift N t = p := by
  obtain ⟨hl,hi⟩ := mem_filter.mp hp
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hl
  obtain ⟨hpr,hpN,_,_,hsq⟩ := Exceptions.conditions hc hr
  have hs := ((Nat.primeFactorsList_sorted _).sortedLT_of_nodup hsq.nodup_primeFactorsList).pairwise
  have ht := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt hpN)
  obtain ⟨a,b,c,hf⟩ : ∃ a b c, (N-p).primeFactorsList = [a,b,c] := by
    match he : (N-p).primeFactorsList with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [he] at hi
  rw [hf] at hs ht
  have hab := (List.pairwise_cons.mp hs).1 b (by simp)
  have hbc := (List.pairwise_cons.mp hs.tail).1 c (by simp)
  have he : prod3 (a,b,c) = N-p := by simpa [prod3,mul_assoc] using ht
  have hlt := Nat.sub_lt (hpr.pos.trans hpN) hpr.pos
  have hm (t : ℕ) (hx : t ∈ [a,b,c]) : t ∈ primes N := by
    have hy : t ∈ (N-p).primeFactors := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by rwa [hf])
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_mem_primeFactors hy).trans_lt hlt),
      Nat.prime_of_mem_primeFactors hy⟩
  have e : shift N (a,b,c) = p := by rw [shift,he,Nat.sub_sub_self hpN.le]
  exact ⟨(a,b,c),mem_filter.mpr ⟨mem_product.mpr ⟨hm a (by simp),
    mem_product.mpr ⟨hm b (by simp),hm c (by simp)⟩⟩,hab,hbc,he.trans_lt hlt,
    e.symm ▸ hc,by rw [he]; exact hr⟩,e⟩

theorem unique : Set.InjOn (shift N) (triples N) := by
  rintro ⟨a,b,c⟩ h ⟨d,e,f⟩ k u
  obtain ⟨_,hx,ex⟩ := recover h
  obtain ⟨_,hy,ey⟩ := recover k
  rw [← ex,u,ey,hy] at hx
  simp only [List.cons.injEq] at hx
  exact Prod.ext hx.1.symm (Prod.ext hx.2.1.symm hx.2.2.1.symm)

theorem image_eq (N : ℕ) : (triples N).image (shift N) = rank3 N := by
  ext p
  rw [mem_image]
  exact ⟨by rintro ⟨⟨a,b,c⟩,h,rfl⟩; exact (recover h).1,ordered⟩

abbrev Digit := ℕ × Finset ℕ
abbrev Key := Digit × Digit × Digit

abbrev inside (N i q : ℕ) : Prop :=
    (cuts.getD i 0:ℝ)/1838400000 ≤ Real.log q / Real.log N ∧
    Real.log q / Real.log N < (cuts.getD (i+1) 0:ℝ)/1838400000

def digit (N q : ℕ) : Digit := (level N q,(range 20).filter fun i => inside N i q)
def label (N : ℕ) (t : Triple) : Key := (digit N t.1,digit N t.2.1,digit N t.2.2)
def slot (u : Digit) (i : ℕ) : ℝ := if i ∈ u.2 then 1 else 0
def bill (k : Key) (i : ℕ) :=
  (slot k.1 i + (slot k.2.1 i + slot k.2.2 i)) * (penalties.getD i 0:ℝ) / 10^7
def rawWeight (k : Key) : ℝ :=
  (units ([k.1.1,k.2.1.1,k.2.2.1].insertionSort (· ≤ ·)):ℝ) / 10^7
def weight (k : Key) := max (rawWeight k - ∑ i ∈ range 20, bill k i) 0

theorem charge_eq (h : (a,b,c) ∈ triples N) {i : ℕ} (hi : i ∈ range 20) :
    charge N i (a*b*c) = bill (label N (a,b,c)) i := by
  obtain ⟨_,hab,hbc,_⟩ := mem_filter.mp h
  change a < b at hab
  change b < c at hbc
  have hf := (recover h).2.1
  have hc : (((a*b*c).primeFactors.filter (inside N i)).card:ℝ) =
      slot (digit N a) i + (slot (digit N b) i + slot (digit N c) i) := by
    rw [← Nat.toFinset_factors,hf]
    have hs : [a,b,c].toFinset = ({a,b,c} : Finset ℕ) := by simp
    rw [hs,← Finset.sum_boole]
    rw [sum_insert (by simp [hab.ne,(hab.trans hbc).ne]),
      sum_insert (by simp [hbc.ne]),sum_singleton]
    simp [slot,digit,hi]
  change (((a*b*c).primeFactors.filter (inside N i)).card:ℝ) * (penalties.getD i 0:ℝ) / 10^7 = _
  rw [hc]
  rfl

theorem exact_weight (h : (a,b,c) ∈ triples N) :
    U20.residual N (a*b*c) = weight (label N (a,b,c)) := by
  obtain ⟨_,hab,hbc,_,_,hr⟩ := mem_filter.mp h
  change a < b at hab
  change b < c at hbc
  change rough N (a*b*c) at hr
  have hd : [a,b,c].Nodup := by simp [hab.ne,hbc.ne,(hab.trans hbc).ne]
  have hw : W N (a*b*c) = rawWeight (label N (a,b,c)) := by
    rw [W,ite_eq_left hr,marks,(recover h).2.1,List.dedup_eq_self.mpr hd]
    rfl
  have he : pay (charge N) (a*b*c) = ∑ i ∈ range 20, bill (label N (a,b,c)) i :=
    sum_congr rfl fun _ hi => charge_eq h hi
  rw [U20.residual,hw,he,weight]

def keys (N : ℕ) := (triples N).image (label N)
def cell (N : ℕ) (k : Key) := (triples N).filter fun t => label N t = k

theorem disjoint (N : ℕ) {k l : Key} (h : k ≠ l) :
    Disjoint (cell N k) (cell N l) := by
  exact disjoint_left.mpr fun _ hx hy => h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

theorem rank3_count (N : ℕ) :
    (rank3 N).card = ∑ k ∈ keys N, (cell N k).card := by
  rw [← image_eq,card_image_of_injOn unique]
  have h := sum_fiberwise_of_maps_to (s:=triples N) (t:=keys N) (g:=label N)
    (fun t ht => mem_image_of_mem _ ht) (fun _ => (1:ℕ))
  simpa [cell] using h.symm

theorem rank3_weighted (N : ℕ) :
    reduced N (charge N) 3 = ∑ k ∈ keys N, (cell N k).card * weight k := by
  change (∑ p ∈ rank3 N, U20.residual N (N-p)) = _
  rw [← image_eq,sum_image unique]
  have hf := sum_fiberwise_of_maps_to (s:=triples N) (t:=keys N) (g:=label N)
    (fun t ht => mem_image_of_mem _ ht) (fun t => U20.residual N (N-shift N t))
  rw [← hf]
  refine sum_congr rfl fun k _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl ?_
  rintro ⟨a,b,c⟩ ht
  obtain ⟨h,e⟩ := mem_filter.mp ht
  rw [(recover h).2.2,exact_weight h,e]

#print axioms charge_eq
#print axioms rank3_count
#print axioms rank3_weighted

/-- Exact shifted prime row for fixed first and second prime. -/
def ends (N : ℕ) (k : Key) (a b : ℕ) := (primes N).filter fun c =>
  (a < b ∧ b < c ∧ a*b*c < N ∧ N-a*b*c ∈ Exceptions.clean N ∧ rough N (a*b*c)) ∧
  label N (a,b,c) = k

theorem cell_price (N : ℕ) (k : Key) :
    ((cell N k).card:ℝ) = ∑ a ∈ primes N, ∑ b ∈ primes N, ((ends N k a b).card:ℝ) := by
  unfold cell triples ends
  rw [filter_filter,← sum_boole,sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_boole]
  rfl

def transfer (N : ℕ) :=
  ∑ k ∈ keys N, (∑ a ∈ primes N, ∑ b ∈ primes N, ((ends N k a b).card:ℝ)) * weight k

def tailPrice (N : ℕ) := ∑ i ∈ Ico 4 8, reduced N (charge N) i

theorem ranks (N : ℕ) : Rows93.ranks N = transfer N + tailPrice N := by
  have hs : Ico 3 8 = insert (3:ℕ) (Ico 4 8) := by
    ext i
    simp only [mem_Ico,mem_insert]
    omega
  rw [Rows93.ranks,hs,sum_insert (by simp),rank3_weighted]
  unfold transfer tailPrice
  simp_rw [cell_price]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (14.13363107984548818 * H N + A98N14.credit N - transfer N - tailPrice N)/18 <
      (D b170 N:ℝ) := by
  have h := A98N14.margin hn he
  rw [A98N14.gap,ranks] at h
  linarith only [h]

#print axioms cell_price
#print axioms ranks
#print axioms margin
end Article169.A99N02
