module

public import P.M54562
import P.M72865
import P.M88585

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v622112
variable {A : v746865} (d : v622112 A)

theorem w935337 : ∀ᶠ C in atTop, d.w002778 C := by
  obtain ⟨C₀, hC₀⟩ := d.w606018.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨w645948.w099884 E, w645948.w398764 E, w645948.w752800 d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => w645948.w123694 d E ℓ h₀ hu hoff fin hz⟩

end v622112
end w357961
