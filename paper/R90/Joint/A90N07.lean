import C89N08
/-!
R90 task 07. Exact sign of the long words for C89N08.

Each step appends a label a to a sorted prefix. A column w of the new
state has value F(w) - F(a :: w). This is the ordinary signed subword
recursion on positions, so repeated labels and repeated primes are kept.
The price is the sum of lower endpoints plus 25 per position. At the
root the complete fee table vanishes above price 512 or rank five.
These properties persist under every step. This allows the kernel to
skip empty columns. The original endpoint sums, without the extra 25,
are used for the feasibility test. Depth is justified in walk_sound by
the number of remaining positions plus the unused band increments.
No statement about the analytic model is used in the combinatorial proof.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A90N07
open C89N08

def lo (a : ℕ) : ℕ := ([43,58,78,100,125,150,180,210,240,270,300,320,334] : List ℕ).getD a 1000
def hi (a : ℕ) : ℕ := edges.getD a 1000
def cost (a : ℕ) := if a < 13 then lo a + 25 else 0
abbrev State := ℕ → List ℕ → ℤ
def step (a : ℕ) (f : State) : State := fun c w =>
  if c + cost a ≤ 512 then f c w - f (c + cost a) (a::w) else f c w
def initial : State := fun _ w => C89N08.fee w

/-- Magnitudes in the original integer units. Only lengths 4 through 23
occur in the long-word certificate. -/
def rebate (n : ℕ) : ℕ :=
  max 1 (([1, 2, 6, 12, 41, 64, 138, 278, 371, 673,
    17382492434, 109068890396, 353540603087, 852388474939, 1510782099288,
    2443579885491, 3621694109732, 5347375983486, 7865733702464, 10384198691631] : List ℕ).getD (n-4) 1)

def walk : ℕ → ℕ → ℕ → ℕ → ℕ → State → Bool
  | 0, _, _, _, _, _ => true
  | d+1, a, l, h, n, f =>
    if l + lo a < 1000 then
      let g := step a f
      (if 3 ≤ n ∧ 1000 ≤ h + hi a then decide (g 0 [] ≤ -(rebate (n+1) : ℤ)) else true) &&
      walk d a (l + lo a) (h + hi a) (n+1) g &&
      walk d (a+1) l h n f
    else true

def price : List ℕ → ℕ
  | [] => 0
  | a::w => price w + cost a

def view (f : State) (w : List ℕ) : ℤ := f (price w) w
def Good (f : State) : Prop :=
  ∀ w, 512 < price w ∨ 5 < w.length → view f w = 0

theorem cost_small (a : ℕ) : cost a ≤ 359 := by
  have ht : ∀ i ∈ Finset.range 13, cost i ≤ 359 := by decide +kernel
  by_cases h : a < 13
  · exact ht a (Finset.mem_range.mpr h)
  simp [cost,h]

theorem good_initial : Good initial := by
  have ht : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 13,
      512 < price [i,j] → twoFee i j = 0 := by decide +kernel
  have hb : ∀ u ∈ higherBook, price u.1 ≤ 512 ∧ u.1.length ≤ 5 := by decide +kernel
  intro w hw
  change (C89N08.fee w : ℤ) = 0
  match w with
  | [] => simp [price] at hw
  | [a] =>
    simp [price] at hw
    exact False.elim ((not_lt.mpr ((cost_small a).trans (by decide : 359 ≤ 512))) hw)
  | [a,b] =>
    have hp : 512 < price [a,b] := hw.resolve_right (by simp)
    have ha : a < 13 := by
      by_contra h
      have he : cost a = 0 := by simp [cost,h]
      simp [price,he] at hp
      have := cost_small b
      omega
    have hbb : b < 13 := by
      by_contra h
      have he : cost b = 0 := by simp [cost,h]
      simp [price,he] at hp
      have := cost_small a
      omega
    rw [C89N08.fee,ht a (Finset.mem_range.mpr ha) b (Finset.mem_range.mpr hbb) hp]
    rfl
  | a::b::c::t =>
    change (↑((higherBook.lookup (a::b::c::t)).getD 0) : ℤ) = 0
    cases he : higherBook.lookup (a::b::c::t) with
    | none => rfl
    | some z =>
      obtain ⟨l,r,heq,_⟩ := List.lookup_eq_some_iff.mp he
      have hm : (a::b::c::t,z) ∈ higherBook := by rw [heq]; simp
      obtain ⟨h₁,h₂⟩ := hb _ hm
      exact False.elim (hw.elim (not_lt.mpr h₁) (not_lt.mpr h₂))

theorem step_view {f : State} (hf : Good f) (a : ℕ) (w : List ℕ) :
    view (step a f) w = view f w - view f (a::w) := by
  by_cases h : price w + cost a ≤ 512
  · simp only [view,step,price,ite_eq_left h]
  rw [hf (a::w) (.inl (by rw [price]; omega)),sub_zero]
  simp only [view,step,ite_eq_right h]

theorem step_good {f : State} (hf : Good f) (a : ℕ) : Good (step a f) := by
  intro w h
  rw [step_view hf,hf w h,hf (a::w) (by rw [price,List.length_cons]; omega),sub_zero]

def mass (g : List ℕ → ℤ) (k : ℕ) (w : List ℕ) :=
  ((w.sublistsLen k).map g).sum

def score (f : State) (w : List ℕ) : ℤ :=
  view f [] - mass (view f) 1 w + mass (view f) 2 w - mass (view f) 3 w +
    mass (view f) 4 w - mass (view f) 5 w

theorem mass_succ (g : List ℕ → ℤ) (k a : ℕ) (w : List ℕ) :
    mass g (k+1) (a::w) = mass g (k+1) w + mass (g ∘ List.cons a) k w := by
  simp only [mass,List.sublistsLen_succ_cons,List.map_append,List.sum_append,List.map_map]

theorem mass_step {f : State} (hf : Good f) (k a : ℕ) (w : List ℕ) :
    mass (view (step a f)) k w =
      mass (view f) k w - mass (view f ∘ List.cons a) k w := by
  unfold mass
  generalize w.sublistsLen k = l
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,step_view hf,ih]
    abel

theorem score_cons {f : State} (hf : Good f) (a : ℕ) (w : List ℕ) :
    score f (a::w) = score (step a f) w := by
  have hz : mass (view f ∘ List.cons a) 5 w = 0 := by
    have hz (l : List (List ℕ)) (hl : ∀ v ∈ l, v.length = 5) :
        (l.map (view f ∘ List.cons a)).sum = 0 := by
      induction l with
      | nil => rfl
      | cons v l ih =>
        rw [List.map_cons,List.sum_cons,Function.comp_apply,
          hf _ (.inr (by rw [List.length_cons,hl v (by simp)]; decide)),
          ih (fun u h => hl u (List.mem_cons_of_mem _ h)),add_zero]
    exact hz _ fun _ h => (List.mem_sublistsLen.mp h).2
  have h0 : mass (view f ∘ List.cons a) 0 w = view f [a] := by simp [mass]
  unfold score
  rw [mass_succ _ 0,mass_succ _ 1,mass_succ _ 2,mass_succ _ 3,mass_succ _ 4,
    step_view hf,mass_step hf,mass_step hf,mass_step hf,mass_step hf,mass_step hf,hz,h0]
  abel

theorem score_nil (f : State) : score f [] = f 0 [] := by
  simp [score,mass,view,price]

theorem mass_initial (k : ℕ) (w : List ℕ) :
    mass (view initial) k w = (atRank k w : ℤ) := by
  unfold mass atRank
  generalize w.sublistsLen k = l
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,ih]
    rfl

theorem score_eq (w : List ℕ) (hw : 4 ≤ w.length) : score initial w = units w := by
  unfold score
  simp only [mass_initial]
  match w with
  | [] | [_] | [_,_] => simp at hw
  | _::_::_::_ => rfl

theorem lower_mono : ∀ i ∈ Finset.range 13, ∀ j ∈ Finset.range 13,
    i ≤ j → lo i ≤ lo j := by decide +kernel

theorem walk_sound {d a l h n : ℕ} {f : State} {w : List ℕ}
    (hc : walk d a l h n f = true) (hf : Good f)
    (hb : ∀ i ∈ w, a ≤ i ∧ i < 13)
    (hs : w.Pairwise (· ≤ ·)) (hd : w.length + 12 ≤ d + a)
    (hl : l + (w.map lo).sum < 1000) (hu : 1000 ≤ h + (w.map hi).sum)
    (hn : 4 ≤ n + w.length) (hw : w ≠ []) : score f w ≤ -(rebate (n+w.length) : ℤ) := by
  induction d generalizing a l h n f w with
  | zero =>
    cases w with
    | nil => contradiction
    | cons b v =>
      have := hb b (by simp)
      rw [List.length_cons] at hd
      omega
  | succ d ih =>
    cases w with
    | nil => contradiction
    | cons b v =>
      obtain ⟨hab,hb'⟩ := hb b (by simp)
      have hm := lower_mono a (Finset.mem_range.mpr (hab.trans_lt hb')) b
        (Finset.mem_range.mpr hb') hab
      simp only [List.map_cons,List.sum_cons] at hl hu
      have ha : l + lo a < 1000 := by omega
      rw [walk,ite_eq_left ha] at hc
      simp only [Bool.and_eq_true] at hc
      rcases hab.eq_or_lt with he | he
      · subst b
        rw [score_cons hf]
        rw [List.length_cons] at hn hd
        by_cases hv : v = []
        · subst v
          simp only [List.map_nil,List.sum_nil,List.length_nil] at hu hn
          have hh := hc.1.1
          rw [ite_eq_left (show 3 ≤ n ∧ 1000 ≤ h + hi a by omega)] at hh
          rw [score_nil]
          exact of_decide_eq_true hh
        rw [List.length_cons,show n + (v.length + 1) = n + 1 + v.length by omega]
        refine ih hc.1.2 (step_good hf a) (fun i hi' =>
          hb i (List.mem_cons_of_mem _ hi')) (List.pairwise_cons.mp hs).2
          (by omega) (by omega) (by omega) (by omega) hv
      refine ih hc.2 hf ?_ hs (by omega) ?_ ?_ hn hw
      · intro i hi'
        have hbi : b ≤ i := by
          rcases List.mem_cons.mp hi' with hi' | hi'
          · exact hi'.symm.le
          exact (List.pairwise_cons.mp hs).1 _ hi'
        exact ⟨he.trans_le hbi,(hb i hi').2⟩
      · simpa only [List.map_cons,List.sum_cons] using hl
      · simpa only [List.map_cons,List.sum_cons] using hu

theorem width (w : List ℕ) : 43 * w.length ≤ (w.map lo).sum := by
  have hh (i : ℕ) : 43 ≤ lo i := by
    by_cases h : i < 13
    · exact (show ∀ j ∈ Finset.range 13, 43 ≤ lo j by decide +kernel)
        i (Finset.mem_range.mpr h)
    simp [lo,List.getD,List.getElem?_eq_none (show
      ([43,58,78,100,125,150,180,210,240,270,300,320,334] : List ℕ).length ≤ i by
        simp; omega)]
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons]
    have := hh a
    omega

theorem restrict_words (hc : walk 36 0 0 0 0 initial = true)
    (w : List ℕ) (hb : ∀ i ∈ w, i < 13)
    (hs : w.Pairwise (· ≤ ·)) (hl : (w.map lo).sum < 1000)
    (hu : 1000 ≤ (w.map hi).sum) (hn : 4 ≤ w.length) : units w ≤ -(rebate w.length : ℤ) := by
  rw [← score_eq w hn]
  have := width w
  simpa only [Nat.zero_add] using walk_sound (w:=w) hc good_initial (fun i hi' => ⟨Nat.zero_le i,hb i hi'⟩) hs
    (by omega) (by omega) (by omega) (by omega) (by intro h; simp [h] at hn)

open V04 (size)

/-- Filtering sorted edges counts exactly the endpoints on the left.
An equality at an internal edge goes in the band on its right. -/
theorem band_aux {x : ℝ} {b : ℕ} {es : List ℕ}
    (hp : es.Pairwise (· ≤ ·)) (hs : (b:ℝ) ≤ x) (hx : x ≤ 1000) :
    let i := (es.filter fun a => (a:ℝ) ≤ x).length
    (((b::es).getD i 1000 : ℕ) : ℝ) ≤ x ∧ x ≤ ((es.getD i 1000 : ℕ) : ℝ) := by
  induction es generalizing b with
  | nil => simpa [List.getD] using And.intro hs hx
  | cons a es ih =>
    obtain ⟨ha,hp'⟩ := List.pairwise_cons.mp hp
    by_cases h : (a:ℝ) ≤ x
    · simpa [List.filter_cons,h,List.getD] using ih hp' h
    have hf : (es.filter fun i => (i:ℝ) ≤ x) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi'
      change i ∈ es.flatMap (fun k : ℕ => [(k:ℝ)]) at hi'
      simp only [List.mem_flatMap,List.mem_singleton] at hi'
      obtain ⟨j,hj,rfl⟩ := hi'
      exact fun ht => h ((Nat.cast_le.mpr (ha _ hj)).trans (of_decide_eq_true ht))
    change ((es.flatMap (fun k : ℕ => [(k:ℝ)])).filter fun i => i ≤ x) = [] at hf
    simp [h,List.getD]
    rw [hf]
    exact ⟨hs,(not_le.mp h).le⟩

theorem band {N m q : ℕ} (hk : kept N m) (hq : q ∈ m.primeFactorsList) :
    (lo (label N q) : ℝ) ≤ 1000 * size N q ∧
    1000 * size N q ≤ (hi (label N q) : ℝ) := by
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactorsList hq).pos
  have hm : m ≠ 0 := (Nat.zero_lt_one.trans hk.1).ne'
  have hd : q ∣ m := by
    have h := List.dvd_prod hq
    rwa [Nat.prod_primeFactorsList hm] at h
  have hlog : 0 ≤ Real.log (N:ℝ) := by
    cases N with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
  have hqm : size N q ≤ size N m :=
    div_le_div_of_nonneg_right
      (Real.log_le_log hq0 (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd))) hlog
  have h1 : (↑(43:ℕ) : ℝ) ≤ 1000 * size N q := by
    push_cast
    linarith only [hk.2.2.2 q hq]
  have h2 : 1000 * size N q ≤ 1000 := by linarith only [hqm,hk.2.2.1]
  have he : (edges.filter fun a => (a:ℝ) ≤ 1000 * size N q).length ≤ 12 :=
    List.length_filter_le _ (edges : List ℝ)
  unfold label
  rw [min_eq_right he]
  exact band_aux (es:=edges) (by decide +kernel) h1 h2

theorem log_prod (N : ℕ) (l : List ℕ) (h : l.prod ≠ 0) :
    (l.map (size N)).sum = size N l.prod := by
  induction l with
  | nil => simp [V04.size]
  | cons a l ih =>
    rw [List.prod_cons] at h
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
    rw [List.map_cons,List.sum_cons,ih hb,List.prod_cons]
    simp only [V04.size,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr ha)
      (Nat.cast_ne_zero.mpr hb),add_div]

theorem window {N m : ℕ} (hk : kept N m) :
    ((tags N m).map lo).sum < 1000 ∧ 1000 ≤ ((tags N m).map hi).sum := by
  have hm : m ≠ 0 := (Nat.zero_lt_one.trans hk.1).ne'
  have hp := Nat.prod_primeFactorsList hm
  have hv := log_prod N m.primeFactorsList (hp.symm ▸ hm)
  rw [hp] at hv
  have hw (l : List ℕ) (hl : ∀ q ∈ l, q ∈ m.primeFactorsList) :
      (↑(((l.map (label N)).map lo).sum) : ℝ) ≤ 1000 * (l.map (size N)).sum ∧
      1000 * (l.map (size N)).sum ≤ (↑(((l.map (label N)).map hi).sum) : ℝ) := by
    induction l with
    | nil => simp
    | cons q l ih =>
      obtain ⟨h₁,h₂⟩ := band hk (hl q (by simp))
      obtain ⟨h₃,h₄⟩ := ih (fun i h => hl i (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      exact ⟨add_le_add h₁ h₃,add_le_add h₂ h₄⟩
  obtain ⟨hl,hu⟩ := hw m.primeFactorsList (fun _ h => h)
  rw [hv] at hl hu
  have hs : (tags N m).Perm (m.primeFactorsList.map (label N)) :=
    List.perm_insertionSort _ _
  rw [(hs.map lo).sum_eq,(hs.map hi).sum_eq]
  constructor
  · have hh := hl.trans_lt (show 1000 * size N m < 1000 by linarith only [hk.2.2.1])
    exact_mod_cast hh
  · have hh := lt_of_lt_of_le (show 999 < 1000 * size N m by linarith only [hk.2.1]) hu
    exact_mod_cast hh

theorem tag_range (N m : ℕ) : ∀ i ∈ tags N m, i < 13 := by
  intro i h
  rw [tags,List.mem_insertionSort] at h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  exact (min_le_left _ _).trans_lt (by decide : 12 < 13)

def witness (n : ℕ) : List ℕ :=
  ([[2, 2, 12, 12],
    [2, 2, 2, 12, 12],
    [0, 0, 0, 4, 12, 12],
    [0, 0, 6, 6, 6, 6, 6],
    [0, 0, 0, 0, 3, 6, 7, 12],
    [0, 0, 0, 0, 3, 6, 6, 6, 6],
    [0, 0, 0, 2, 2, 2, 5, 5, 5, 5],
    [0, 0, 0, 1, 2, 2, 2, 4, 5, 5, 5],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3],
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2],
    [0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2],
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] : List (List ℕ)).getD (n-4) []

def fast (f : State) : List ℕ → ℤ
  | [] => f 0 []
  | a::w => fast (step a f) w

theorem fast_eq {f : State} (hf : Good f) (w : List ℕ) : fast f w = score f w := by
  induction w generalizing f with
  | nil => exact (score_nil f).symm
  | cons a w ih => rw [fast,score_cons hf,ih (step_good hf a)]

def WindowWord (n : ℕ) (w : List ℕ) : Prop :=
  w.length = n ∧ (∀ i ∈ w, i < 13) ∧ w.Pairwise (· ≤ ·) ∧
    (w.map lo).sum < 1000 ∧ 1000 ≤ (w.map hi).sum

instance (n : ℕ) (w : List ℕ) : Decidable (WindowWord n w) := by
  unfold WindowWord
  infer_instance

theorem witness_check : ∀ n ∈ Finset.Icc 4 23,
    WindowWord n (witness n) ∧ fast initial (witness n) = -(rebate n : ℤ) := by
  decide +kernel

/-- The upper bound is attained for the discrete endpoint constraints.
This does not assert that any particular prime tuple realizes a witness. -/
theorem attained {n : ℕ} (hn : 4 ≤ n) (hn' : n ≤ 23) :
    WindowWord n (witness n) ∧ units (witness n) = -(rebate n : ℤ) := by
  obtain ⟨hw,he⟩ := witness_check n (Finset.mem_Icc.mpr ⟨hn,hn'⟩)
  rw [fast_eq good_initial,score_eq _ (hw.1.symm ▸ hn)] at he
  exact ⟨hw,he⟩

#print axioms attained

theorem all_checked : walk 36 0 0 0 0 initial = true := by decide +kernel

theorem units_cap (w : List ℕ) (hb : ∀ i ∈ w, i < 13)
    (hs : w.Pairwise (· ≤ ·)) (hl : (w.map lo).sum < 1000)
    (hu : 1000 ≤ (w.map hi).sum) (hn : 4 ≤ w.length) : units w ≤ -(rebate w.length : ℤ) :=
  restrict_words all_checked w hb hs hl hu hn

theorem units_nonpos (w : List ℕ) (hb : ∀ i ∈ w, i < 13)
    (hs : w.Pairwise (· ≤ ·)) (hl : (w.map lo).sum < 1000)
    (hu : 1000 ≤ (w.map hi).sum) (hn : 4 ≤ w.length) : units w ≤ 0 :=
  (units_cap w hb hs hl hu hn).trans (by simp)

#print axioms units_cap
#print axioms units_nonpos

theorem long_nonpos {N m : ℕ} (hn : 4 ≤ m.primeFactorsList.length) :
    C89N08.value N m ≤ 0 := by
  unfold C89N08.value
  split
  · rename_i hk
    obtain ⟨hl,hu⟩ := window hk
    have ht := units_nonpos (tags N m) (tag_range N m)
      (List.pairwise_insertionSort _ _) hl hu (by simpa [tags] using hn)
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ht) (by norm_num)
  exact le_rfl

theorem higherAt_zero (N m : ℕ) : higherAt N m = 0 := by
  unfold higherAt
  split
  · rename_i h
    exact max_eq_right (long_nonpos h)
  rfl

theorem spill_zero (N : ℕ) : spill N = 0 := by
  simp [spill,signed,higherAt_zero]

theorem transfer_clean (N : ℕ) : linear N - triples N ≤ (D12 N : ℝ) := by
  simpa only [spill_zero,sub_zero] using C89N08.transfer N

theorem unpaid_exact (N : ℕ) : unpaid N = linearLoss N + switchLoss N := by
  rw [unpaid,spill_zero,add_zero]

#print axioms long_nonpos
#print axioms higherAt_zero
#print axioms spill_zero
#print axioms transfer_clean
#print axioms unpaid_exact

/-- Guaranteed magnitude of the negative contribution for long kept words. -/
def creditAt (N m : ℕ) : ℝ :=
  if kept N m ∧ 4 ≤ m.primeFactorsList.length then
    (rebate m.primeFactorsList.length : ℝ) / 1000000000 else 0

def credit (N : ℕ) := signed N (creditAt N)

theorem credit_nn (N : ℕ) : 0 ≤ credit N := by
  unfold credit signed
  apply Finset.sum_nonneg
  intro p _
  unfold creditAt
  split <;> positivity

theorem long_bound {N m : ℕ} (hk : kept N m) (hn : 4 ≤ m.primeFactorsList.length) :
    C89N08.value N m ≤ -(rebate m.primeFactorsList.length : ℝ) / 1000000000 := by
  obtain ⟨hl,hu⟩ := window hk
  have ht := units_cap (tags N m) (tag_range N m)
    (List.pairwise_insertionSort _ _) hl hu (by simpa [tags] using hn)
  rw [show (tags N m).length = m.primeFactorsList.length by simp [tags]] at ht
  rw [C89N08.value,ite_eq_left hk]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (by norm_num)

theorem long_strict {N m : ℕ} (hk : kept N m) (hn : 4 ≤ m.primeFactorsList.length) :
    C89N08.value N m < 0 := by
  have hr : (0:ℝ) < rebate m.primeFactorsList.length :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  exact (long_bound hk hn).trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hr) (by norm_num))

theorem strengthened_row (N m : ℕ) :
    C89N08.value N m - tripleAt N m + creditAt N m ≤ if Two m then (1:ℝ) else 0 := by
  unfold creditAt
  split
  · rename_i h
    have hv := long_bound h.1 h.2
    rw [neg_div] at hv
    rw [tripleAt,ite_eq_right (show m.primeFactorsList.length ≠ 3 by omega),sub_zero]
    split <;> linarith only [hv]
  simpa only [higherAt_zero,sub_zero,add_zero] using C89N08.pointwise N m

theorem earned_transfer (N : ℕ) :
    linear N - triples N + credit N ≤ (D12 N : ℝ) := by
  unfold linear triples credit signed D12
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  have h := Finset.sum_le_sum (s:=primes N) fun p _ => strengthened_row N (N-p)
  rwa [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h

theorem b170_balance (N : ℕ) :
    1.014133264562 * H N + credit N ≤
      (D b170 N : ℝ) + B b170 N + linearLoss N + switchLoss N := by
  have ht := earned_transfer N
  rw [P01.split b170, Nat.cast_add] at ht
  unfold linearLoss switchLoss mainRate switchRate
  linarith only [ht]

#print axioms credit_nn
#print axioms long_strict
#print axioms earned_transfer
#print axioms b170_balance
end Article169.A90N07
