import P.M44110
import P.M98400
import P.M88122

namespace w439130.E.v208099.w727035.w243111
open w357961 w439130.E w439130.E.v208099

theorem w780057 : w422924 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP w982678 E hE => (h P hP w982678 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem w658917 : w819009 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  rw [w357961.w080701.Lift.w767305]
  exact (w560912.w473092 (show w357961.v296260 ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
      (h P hP w982678 E hE)

theorem w926150 (hV : w994447) : w392817 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w217514, _, _, _, _, _, w968128,
      _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => h P hP w982678 E ?_⟩
  have := w217514 _ Z' Z E (p - π) π hE (w968128 Z Z' π hoff)
  rwa [sub_add_cancel] at this

theorem w668746 : w414601 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  have h1 : dist (A.w420401 P y') (A.w420401 P y) ≤ dist y' y := by
    simpa using (v746865.w586893 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.w420401 P y') (A.w420401 P y) (w P E), h P hP w982678 E hE]

theorem w799165 : w547043 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  linarith [dist_triangle (A.w420401 P y) (w P E) (w' P E), h P hP w982678 E hE, hw P hP E hE.1]

theorem w339349 : w072366 := fun _ _ => w780057
theorem w241776 : w253343 := fun _ _ => w658917
theorem w018572 : w961249 := fun hV _ => w926150 hV
theorem w902296 : w707929 := fun _ _ => w668746
theorem w861737 : w716360 := fun _ _ => w799165

end w439130.E.v208099.w727035.w243111
