import ReplacementAssembly
import MassPartG04_8
import MassPartG05_5
import MassPartG11_5
import MassPartG11_6
import MassPartG12_2
import MassPartG12_3
import MassPartG12_6
import MassPartG12_7
import MassPartG12_8
import MassPartG13_2
import MassPartG13_3
import MassPartG13_4
import MassPartG13_6
import MassPartG13_8
import MassPartG14_1
import MassPartG14_3
import MassPartG14_5

namespace GoldbachBelowTwo.Upper170.TrackGPos

open GoldbachBelowTwo.Distribution.TransferEuler.Inputs

set_option Elab.async false
set_option maxRecDepth 120000
set_option maxHeartbeats 5000000

attribute [local irreducible] MassBlock FrozenNetMassGap Pos170G.posPatsG

theorem final_g2_mass_of_fine_parts_no_tac (hM : MertensRSPremise) (hD : DusartBounds) :
    TrackG6Final.FinalBinders.G2Mass := by
  have key := frozen_net_mass_gap_of_replacement_parts
    massG04_8 massG05_5 massG11_5 massG11_6 massG12_2 massG12_3 massG12_6 massG12_7 massG12_8
    massG13_2 massG13_3 massG13_4 massG13_6 massG13_8 massG14_1 massG14_3 massG14_5
  exact final_g2_mass_of_frozen_net_gap hM hD key

end GoldbachBelowTwo.Upper170.TrackGPos

#print axioms GoldbachBelowTwo.Upper170.TrackGPos.final_g2_mass_of_fine_parts_no_tac
