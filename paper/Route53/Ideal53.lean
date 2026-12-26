import Route53.Signed53
import Route53.S09

/-! The exact Euler main term of each one-sided test on the reciprocal
totient sequence, including both Buchstab generations. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Ideal53
open Finset Sift Core53 Kernel53 Scheme53
variable {N d q : ℕ} {b c : ℝ}

def ideal (X : ℝ) : Data := fun m => X / (m.totient:ℝ)
def separated (N d : ℕ) (c : ℝ) := ∀ p ∈ small N c, Nat.Coprime d p

theorem shrink (h : separated N d c) (hb : b ≤ c) : separated N d b := by
  intro p hp
  obtain ⟨ht,hs,hd⟩ := mem_filter.mp hp
  exact h p (mem_filter.mpr ⟨ht,hs.trans_le hb,hd⟩)

theorem extend (h : separated N d c) (hq : q ∈ small N c) :
    separated N (Nat.lcm d q) (V04.size N q) := by
  have hs : V04.size N q < c := (mem_filter.mp hq).2.1
  rw [(h q hq).lcm_eq_mul]
  intro p hp
  exact Nat.coprime_mul_iff_left.mpr ⟨shrink h hs.le p hp,
    V04.coprime_small (is_prime N c _ hq) le_rfl p hp⟩

theorem cancel (hs : separated N d c) (X : ℝ) (w : ℕ → ℝ) :
    Kernel53.tail (small N c) d w (ideal X) = 0 := by
  have ht : Squarefree (modulus (small N c)) := by
    have h := Nat.squarefree_prod_primeFactors (modulus (small N c))
    rw [show (modulus (small N c)).primeFactors = small N c from
      Nat.primeFactors_prod (is_prime N c)] at h
    exact h
  have hc : Nat.Coprime d (modulus (small N c)) := Nat.coprime_prod_right_iff.mpr hs
  refine sum_eq_zero (fun q hq => ?_)
  have hd : q ∣ modulus (small N c) := (Nat.mem_divisors.mp hq).1
  have h := Nat.Coprime.of_dvd_right hd hc
  rw [h.lcm_eq_mul,S09.gMul_gShift (ht.squarefree_of_dvd hd)]
  simp only [ideal,Nat.totient_mul h,Nat.cast_mul,← div_div,one_div,inv_mul_eq_div,sub_self,mul_zero]

def price (up : Bool) (N d : ℕ) (c D X : ℝ) :=
  (X / d.totient) * (Q11.density (small N c) * Kernel53.factor up N c D)

theorem value (hs : separated N d c) (up : Bool) (D X : ℝ) :
    test up N d c D (ideal X) = price up N d c D X := by
  rw [test,cancel hs,add_zero]
  rfl

def buchstab (N d : ℕ) (s : Schedule) (X : ℝ) :=
  price false N d s.initial s.base X -
  (∑ q ∈ V04.band N s.initial ordinary, price true N (d*q) (s.cutoff q) (s.third q) X) +
  ∑ q ∈ V04.band N s.initial ordinary, ∑ l ∈ V04.band N (s.cutoff q) (V04.size N q),
    price false N (d*q*l) (V04.size N l) (s.fourth q l) X

theorem generations (h : separated N d ordinary) (s : Schedule) (hv : Valid N s) (X : ℝ) :
    opened N d s (ideal X) = buchstab N d s X := by
  rw [opened,buchstab,value (shrink h hv.2.1)]
  refine congrArg₂ (· + ·) (congrArg (_ - ·) (sum_congr rfl fun q hq => ?_))
    (sum_congr rfl fun q hq => sum_congr rfl fun l hl => ?_)
  · have hq' := (mem_sdiff.mp hq).1
    rw [value (shrink (extend h hq') (hv.2.2 q hq).2),(h q hq').lcm_eq_mul]
  · have hq' := (mem_sdiff.mp hq).1
    have hl' := (mem_sdiff.mp hl).1
    have h₁ := extend h hq'
    rw [value (extend h₁ hl'),(h₁ l hl').lcm_eq_mul,(h q hq').lcm_eq_mul]

def markPrice (N : ℕ) (a : Plan) (X : ℝ) (r : Tables.Row) :=
  (r.sign:ℝ) * ∑ t ∈ eligible N r.key,
    if 0 ≤ r.sign then buchstab N (modulus t) (a.step r t) X
    else price true N (modulus t) ordinary (a.step r t).base X

def main (N : ℕ) (a : Plan) (X : ℝ) :=
  12.6792453 * price false N 1 ordinary a.first X +
  5.3207547 * price false N 1 shifted a.second X +
  Book52.total (markPrice N a X) Book52.marked / 10^7

theorem row_eq {a : Plan} (ha : Legal N a) (X : ℝ) {r : Tables.Row} (hr : r ∈ Book52.marked) :
    line N a (ideal X) r = markPrice N a X r := by
  unfold line markPrice
  refine congrArg ((r.sign:ℝ) * ·) (sum_congr rfl fun t ht => ?_)
  have h : separated N (modulus t) ordinary := S16.modulus_coprime (mem_filter.mp ht).1
  unfold subtotal
  split
  · rename_i hp
    exact generations h _ (ha r hr hp t ht) X
  · exact value h true _ _

theorem main_eq {a : Plan} (ha : Legal N a) (X : ℝ) :
    bound N a (ideal X) = main N a X := by
  have h₁ (c : ℝ) : separated N 1 c := fun _ _ => Nat.coprime_one_left _
  rw [bound,main,value (h₁ ordinary),value (h₁ shifted)]
  have he : Book52.total (line N a (ideal X)) Book52.marked =
      Book52.total (markPrice N a X) Book52.marked := by
    unfold Book52.total
    exact congrArg List.sum (List.map_congr_left fun _ hr => by rw [row_eq ha X hr])
  rw [he]

def remainder (N : ℕ) (a : Plan) (X : ℝ) :=
  bound N a (fun d => ap N (fun _ => 1) d - X / d.totient)

theorem signed (hn : threshold ≤ N) (he : Even N) {a : Plan} (ha : Legal N a) (X : ℝ) :
    main N a X + remainder N a X ≤ sumAP N (small N ordinary) (Joint.combined N) := by
  rw [← main_eq ha]
  exact Signed53.signed hn he ha (ideal X)

theorem pooled (hn : threshold ≤ N) (he : Even N) {a : Plan} (ha : Legal N a) (X e : ℝ)
    (h : (R-18*e)*H N ≤ main N a X + remainder N a X) : Joint.Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact h.trans (signed hn he ha X)

theorem sharp (hn : threshold ≤ N) (he : Even N) {a : Plan} (ha : Legal N a) (X : ℝ)
    (h : 94.34597928 * H N ≤ main N a X + remainder N a X)
    (hc : Transfer52.Active N (5/10^6)) (hu : Pricing.Upper N (1/10^5)) :
    (3439258:ℝ) / 10^12 * H N < (D b170 N:ℝ) := by
  have hp := pooled hn he ha X (23333/10^9) ((mul_le_mul_of_nonneg_right
    (by norm_num [R] : R-18*(23333/10^9) ≤ 94.34597928) (P13.hpos (above hn)).le).trans h)
  have ht := Transfer52.transfer hn hp (by norm_num) hc hu
    (c:=3439258/10^12) (by norm_num)
  linarith only [ht,J07a.credit_nonneg N,V17.saving_nonneg N]

theorem article (h : ∀ N, Even N → threshold ≤ N → ∃ (a : Plan) (X : ℝ),
    Legal N a ∧ 94.34597928 * H N ≤ main N a X + remainder N a X ∧
    Transfer52.Active N (5/10^6) ∧ Pricing.Upper N (1/10^5)) : Statement312 := by
  intro N he hn
  obtain ⟨a,X,ha,hp,hc,hu⟩ := h N he hn
  exact sharp hn he ha X hp hc hu

end Article169.Ideal53
