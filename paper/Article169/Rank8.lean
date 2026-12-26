import Article169.X01
import Article169.X08
import Article169.Check0800
import Article169.Check0801
import Article169.Check0802
import Article169.Check0803
import Article169.Check0804
import Article169.Check0805
import Article169.Check0806
import Article169.Check0807
import Article169.Check0808
import Article169.Check0809
import Article169.Check0810
import Article169.Check0811
import Article169.Check0812
import Article169.Check0813
import Article169.Check0814
import Article169.Check0815
import Article169.Check0816
import Article169.Check0817
import Article169.Check0818
import Article169.Check0819
import Article169.Check0820
import Article169.Check0821
import Article169.Check0822
import Article169.Check0823
import Article169.Check0824
import Article169.Check0825
import Article169.Check0826

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 50000000
namespace Article169.Pattern

theorem sign8 : (X01.enum X08.pr 8 1149 0).all (fun s => decide (score s ≤ -23037739)) = true := by
  have h : X01.enum X08.pr 8 1149 0 =
      dataCheck0800 ++
      dataCheck0801 ++
      dataCheck0802 ++
      dataCheck0803 ++
      dataCheck0804 ++
      dataCheck0805 ++
      dataCheck0806 ++
      dataCheck0807 ++
      dataCheck0808 ++
      dataCheck0809 ++
      dataCheck0810 ++
      dataCheck0811 ++
      dataCheck0812 ++
      dataCheck0813 ++
      dataCheck0814 ++
      dataCheck0815 ++
      dataCheck0816 ++
      dataCheck0817 ++
      dataCheck0818 ++
      dataCheck0819 ++
      dataCheck0820 ++
      dataCheck0821 ++
      dataCheck0822 ++
      dataCheck0823 ++
      dataCheck0824 ++
      dataCheck0825 ++
      dataCheck0826 := by decide +kernel
  rw [h]
  simp only [List.all_append, okCheck0800, okCheck0801, okCheck0802, okCheck0803, okCheck0804, okCheck0805, okCheck0806, okCheck0807, okCheck0808, okCheck0809, okCheck0810, okCheck0811, okCheck0812, okCheck0813, okCheck0814, okCheck0815, okCheck0816, okCheck0817, okCheck0818, okCheck0819, okCheck0820, okCheck0821, okCheck0822, okCheck0823, okCheck0824, okCheck0825, okCheck0826, Bool.and_true]

end Article169.Pattern
