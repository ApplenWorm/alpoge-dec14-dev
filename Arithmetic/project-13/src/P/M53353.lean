import P.M44110

namespace w439130.E.v208099.w727035.w261835
open w357961 w357961.w075803 w439130.E w439130.E.v208099

theorem w609547 : w433035 := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, w975856, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP w982678 g E hE => ?_⟩
  have w512847 : w060389 g⁻¹ (w060389 g Z) = Z := funext fun α => w080701.w046331.w455801 g (Z α)
  have w745764 : w395727 ((P : ℕ) ^ n) Z (fun α => w205776 g⁻¹ (E α)) p := by
    have := w975856 _ (w060389 g Z) E p hE (fun α => (hL α).w205776 g) g⁻¹
    rwa [w512847] at this
  have w004449 : (fun α => w205776 g (w205776 g⁻¹ (E α))) = E := funext fun α => by
    simpa using w080701.w046331.w455801 g⁻¹ (E α)
  have key := hw P hP (fun α => w205776 g⁻¹ (E α)) g w745764.1
  rw [w004449] at key
  have w418967 : A.w420401 P (g • y) = g • A.w420401 P y := v746865.w925127 P g y
  rw [← key, w418967, dist_smul]
  exact hT P hP w982678 _ w745764

theorem w583191 : w007289 := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP w982678 E hE => h' P hP w982678 g E hE⟩

end w439130.E.v208099.w727035.w261835
