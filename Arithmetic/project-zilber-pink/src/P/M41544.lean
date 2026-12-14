module

public import P.M01621
public import P.M63701
public import P.M35638

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865

variable {A : v746865} (d : v622112 A)

theorem w744899 {C : ℝ} (hC : 16 * 90 + 416 ≤ C) : d.w666657 C := by
  intro k E p hp
  obtain ⟨hD, w032394⟩ := w272062.w694178 d E (by norm_num : (0 : ℝ) ≤ 90)
    (w714885 d le_rfl) hC hp
  exact ⟨v746865.w696187 E.tov999155 E.fin (w272062.v141600 ℚ hp), hD, w032394⟩

end w883580.v602443
