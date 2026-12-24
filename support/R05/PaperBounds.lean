import Reverse151
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

variable {q : ℕ} [NeZero q]


open Article4 WitnessMove Paper39 P39
namespace Article5
theorem energy_of_paper (u : Topa24) : B1.HighEnergy := by
  intro b
  obtain ⟨S,G,H,C,L,R,A,hs,hr,ha,t,m⟩ := B1.samples_of_topa u b
  exact ⟨S,G,H,C,L,R,A,hs,hr,ha, fun X hx g hg r h hr _ => t X hx g hg r h hr,
    fun X hx n hn g hg r h e a _ => m X hx n hn g hg r h e a⟩

theorem sieve_of_paper (s : P39.Pascadi39) : Sieve39 := by
  intro ε hε
  obtain ⟨Ch,Cm,w⟩ := s ε hε
  refine ⟨Ch,Cm,?_⟩
  intro q hq D σ hc m hm N hN u hu
  obtain ⟨l,c⟩ : ∃ l, Chart q l σ := by
    rcases hc with h|h
    · exact ⟨q,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨1,Or.inr ⟨rfl,h⟩⟩
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hs,he⟩ := chart_data (NeZero.pos q) c
  have t := w q (NeZero.pos q) l σ c hs m (by linarith) N hN u
  have nrm : bandNorm N u ^ 2 = 1 := by
    rw [bandNorm,Real.sq_sqrt (by positivity),hu.2]
  simp only [he,nrm,mul_one,one_div,inv_mul_eq_div] at t
  refine ⟨t.1 _ D.hol _ (slashExpansion D.hol hs),?_⟩
  intro ρ H
  have A := t.2 _ D.base ρ H
  simp only [maassSum,spectralRows_eq,← spectral_weight,Complex.ofReal_re] at A
  exact A

def atI (D : Pair q) : AtM (table D.F D.K) q 1 :=
  ⟨D.base,fun i => D.ei.read (D.base.pos i) D.K⟩

theorem point_of_paper (r : Transfer38.Printed27) : Point27 := by
  intro d hd
  obtain ⟨M,H,w⟩ := r d hd
  refine ⟨M,H,?_⟩
  intro q hq D N hN n hn
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp := NeZero.pos q
  obtain ⟨F,K,S,b,p,cut,col,a,c⟩ := w q hp N hN' n hn
  constructor
  · have e := B13.identify (atI D) hN' hn b cut col
    have k := B13.identify (atI D) hN' hn D.base
      (S:=mc17 D.base.discrete N)
      (fun i => mc17_iff D.base.discrete (D.base.pos i) hN') (by
        intro i _ z
        have proj := (D.ei.read (i:=i) (D.base.pos i) D.K).project z (n:ℤ)
        simpa only [table,one_smul,Int.natAbs_natCast] using proj)
    exact (k.symm.trans e).trans_le a
  · have eq (A : Maa) (L : HolData) (hL : Petersson (areaAt q) q L) :
        B5.qMoment D.K N n = 4 * Real.pi *
          (∑ i ∈ hc17 (table A L) (N:ℝ), ((i.1.val-1).factorial : ℝ) *
            ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (L.form i.1.val i.2)) /
              holoScale i.1.val n‖^2 * n) := by
      rw [B5.invariant hp D.hol hL N hn,← B5.sum_eq hp hL N hn,
        bhmPoint72 A L, Audit236.point]
      apply congrArg ((4 * Real.pi) * ·)
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : slashH 1 i.1.val (L.form i.1.val i.2) = L.form i.1.val i.2 := by
        funext z
        simp [slashH,ent]
      simp only [rh17,wh17,table,psiQ,Int.toNat_natCast,hs]
    exact (mul_left_cancel₀ (show 4 * Real.pi ≠ 0 by positivity)
      ((eq D.F D.K D.hol).symm.trans (eq F K p))).trans_le c

theorem maass_of_paper (s : Selected39) (m : B4.Printed215) : Maass215 := by
  intro ε hε
  obtain ⟨C,w⟩ := B4.finite_of_printed s m ε hε
  refine ⟨C,?_⟩
  intro q hq D k Y n hn _ S hS
  have hy : 1 ≤ Y := one_le_pow₀ (by norm_num)
  have cut : S = mc17 D.base.discrete Y := Finset.ext fun i =>
    (hS i).trans (mc17_iff D.base.discrete (D.base.pos i) hy).symm
  rw [cut]
  exact (B4.rotate (atI D) (B4.refAt s q) Y hn).trans_le (w q Y hy n hn)

theorem hol_of_paper (s : Selected39) (h : Upper215) : Hol215 := by
  intro d hd
  obtain ⟨C,z⟩ := (B5.tail_iff s).mpr h d hd
  refine ⟨C,?_⟩
  intro q hq D n T m hm _
  exact (B5.invariant (NeZero.pos q) D.hol (B5.basis_ok s (NeZero.pos q)) T
    (lt_of_le_of_lt (Nat.zero_le _) hm)).trans_le (z q (NeZero.pos q) n m hm)

#print axioms energy_of_paper
#print axioms sieve_of_paper
#print axioms point_of_paper
#print axioms maass_of_paper
#print axioms hol_of_paper
end Article5
end GoldbachBelowTwo.Hydra051.Independent
