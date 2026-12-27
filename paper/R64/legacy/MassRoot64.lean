import RootFinalCond
import G2MassAssembleNoTac

/-! Assemble G2Mass from the 17 concrete replacement blocks.
The remaining six track inputs and the external analytic assumptions are explicit. -/
namespace GoldbachBelowTwo.TrackG6Final
open Upper170 Upper170.TrackG Upper170.TreeMass.Sample Rows170 Rows170G
open GoldbachBelowTwo.Distribution Distribution.TransferEuler.Inputs
open Lower170.Bridge.IwaniecT4 V7Port.Spectral Zhu

theorem six_inputs_1p699998
    (hZ : DirichletZeroTheorem) {D : SpectralFamily}
    (hH : ZhuHeckeHyp D) (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D) (hR : ZhuReflectHyp D)
    (hD : DusartBounds) (hM : MertensRSPremise) (hI : IwaniecThm4UpperCanon Flin)
    (hStages : FinalBinders.G4Stages) (hRate : FinalBinders.G2Rate)
    (hRows : FinalBinders.Rows) (h46 : FinalBinders.Repl46) (h04 : FinalBinders.Repl04)
    (h24 : FinalBinders.Repl24) :
    ∃ threshold : ℕ, ∀ N : ℕ, Even N → threshold ≤ N → LiLiu b170 N :=
  one_plus_1p699998_G_final_cond hZ hH hK hKS hR hD hM hI hStages hRate
    (TrackGPos.final_g2_mass_of_fine_parts_no_tac hM hD) hRows h46 h04 h24

#print axioms six_inputs_1p699998
end GoldbachBelowTwo.TrackG6Final
