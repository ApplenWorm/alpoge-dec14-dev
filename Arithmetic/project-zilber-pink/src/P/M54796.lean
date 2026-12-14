module

public import P.M62650
public import P.M72865
public import P.M88585
public import P.M35638

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865

variable {A : v746865} (d : v622112 A)

theorem w347758 {C : ℝ} (hC : 90 + 96 ≤ C) : d.w002778 C := by
  intro k E h₀
  refine ⟨w645948.w099884 E, w645948.w398764 E,
    fun s => w645948.w752800 d E (w714885 d le_rfl) hC h₀ s, ?_⟩
  intro u ℓ z' R' hu hoff fin hz
  exact w645948.w123694 d E ℓ h₀ hu hoff fin hz

end w883580.v602443
