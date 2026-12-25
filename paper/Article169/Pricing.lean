import Article169.FiniteSieve
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.Pricing
open Tables Angle OffDiagonal FiniteSieve

/-- Grid for the 20 deductions inside label 15. The initial endpoint
is 1051/4000. The remaining values are from advance-extra-mass-all-17-35. -/
def cuts : List ℕ := [483039600,498543918,499455937,500367956,501279975,
  502191993,503104012,504016031,504928050,505840068,506752087,507664106,
  508576125,509488143,510400162,511312181,512224200,513136218,514048237,
  514960256,515872275]

theorem grid : cuts.length = 21 ∧ cuts.Pairwise (· < ·) ∧
    cuts.headD 0 * 4000 = 1051 * 1838400000 ∧
    cuts.getLastD 0 * 2000 < 589 * 1838400000 ∧
    penalties.length = 20 ∧ penalties.Pairwise (· ≥ ·) := by decide +kernel

def charge (N i m : ℕ) : ℝ :=
  let seg := m.primeFactors.filter fun q : ℕ =>
    (cuts.getD i 0:ℝ)/1838400000 ≤ Real.log q / Real.log N ∧
    Real.log q / Real.log N < (cuts.getD (i+1) 0:ℝ)/1838400000
  (seg.card:ℝ) * (penalties.getD i 0:ℝ) / 10^7

theorem charge_nonneg (N i m : ℕ) : 0 ≤ charge N i m := by
  unfold charge
  dsimp only
  positivity

theorem live_rank {N q : ℕ} (hn : threshold ≤ N) (h : q ∈ live N) :
    3 ≤ (N-q).primeFactorsList.length ∧ (N-q).primeFactorsList.length ≤ 11 := by
  obtain ⟨hc,hr,hnt⟩ := Finset.mem_filter.mp h
  have hp := (Exceptions.conditions hc hr).1
  have hN := above hn
  refine ⟨?_,Q05.rough_length (le_trans tower_facts.2.1 hn)
    (Nat.sub_lt (by omega) hp.pos) hr⟩
  have hgt := hr.1
  have he := Nat.prod_primeFactorsList (show N-q ≠ 0 by omega)
  have hpr : ∀ x ∈ (N-q).primeFactorsList, x.Prime :=
    fun _ h => Nat.prime_of_mem_primeFactorsList h
  generalize (N-q).primeFactorsList = l at *
  match l with
  | [] => simp at he; omega
  | [x] =>
    simp at he
    exact False.elim (hnt (Or.inl (he ▸ hpr x (by simp))))
  | [x,y] =>
    simp at he
    exfalso
    apply hnt
    rcases le_total x y with hxy|hyx
    · exact Or.inr ⟨x,y,hpr x (by simp),hpr y (by simp),hxy,he.symm⟩
    · exact Or.inr ⟨y,x,hpr y (by simp),hpr x (by simp),hyx,he.symm.trans (Nat.mul_comm _ _)⟩
  | _::_::_::_ => simp

/-- No auxiliary payment function has to be supplied. -/
def AngularBounds (N : ℕ) (e : ℝ) : Prop :=
  (∀ i : ℕ, 3 ≤ i → i < 12 → reduced N (charge N) i ≤ (p i + e/2) * H N) ∧
  (∀ i : ℕ, i < 20 → (∑ q ∈ live N, charge N i (N-q)) ≤ (a i + e/2) * H N)

theorem to_angle {N : ℕ} (hn : threshold ≤ N) {e : ℝ} (he : 0 ≤ e)
    (ha : AngularBounds N e) : Angle.Input N e := by
  refine ⟨charge N,fun i _ m => charge_nonneg N i m,?_,ha.2⟩
  intro i hi
  by_cases h : 3 ≤ i
  · exact ha.1 i h hi
  have emp : (live N).filter (fun q => (N-q).primeFactorsList.length = i) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem ?_
    intro q hq
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hq
    exact h (hr ▸ (live_rank hn hl).1)
  rw [reduced,emp, Finset.sum_empty]
  have hp : 0 ≤ p i := by unfold p; positivity
  exact mul_nonneg (add_nonneg hp (by positivity)) (P13.hpos (above hn)).le

/-- The ordered seventh level *replaces* its earlier value exactly once. -/
def seventh : ℕ :=
  699451324537 + (51546902705+3462634342+102888101) + 1757854 +
  18135477471 + 1624588847 + 99309734103 + 6995450138

def saving : ℕ := 689989129550 + (seventh-699451324537) + 2551067488

theorem credits : seventh = 880630758098 ∧ saving = 873719630599 ∧
    99320643930 - 99309734103 ≤ 10932623 := by decide +kernel

def revised : ℝ := (6634649736931880 - (saving:ℝ)) / 10^15
def adjusted : ℝ := revised * (1 + 1/10^99) / (1 - 1/10^7) + 3/10^90

theorem rounding : revised = 6633776017301281 / 10^15 ∧
    6633776680678 / 10^12 < adjusted ∧ adjusted ≤ 6633776680679 / 10^12 := by
  norm_num [adjusted,revised,credits.2.1]

def Upper (N : ℕ) (e : ℝ) : Prop :=
  (count N:ℝ) ≤ (adjusted * Real.log (500000/349999) + e) * H N

theorem to_upper {N : ℕ} (hn : threshold ≤ N) {e : ℝ} (h : Upper N e) :
    (count N:ℝ) ≤ (badCost + e)*H N := by
  have hlog : 0 ≤ Real.log (500000/349999) := Real.log_nonneg (by norm_num)
  exact le_trans h (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right rounding.2.2 hlog) le_rfl)
    (P13.hpos (above hn)).le)

theorem from_prices {N : ℕ} (hn : threshold ≤ N) (skip : Bool)
    (hr : RowsAt skip N) (ha : AngularBounds N (angularFee skip))
    (hu : Upper N (exclusionFee skip)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  count_of_three hn (skip:=skip)
    ⟨hr,to_angle hn (by cases skip <;> norm_num [angularFee]) ha, to_upper hn hu⟩

end Article169.Pricing
