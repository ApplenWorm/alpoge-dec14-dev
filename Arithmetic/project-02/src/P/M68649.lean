import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

theorem w587827 : w041649 := by
  intro w130779 wedge decompose L K _ _ _ _ p m ω f hX hind w463900
  have : CharZero L := (algebraMap L ℂ).charZero
  obtain ⟨w713276, g, hg, hgi⟩ := hind
  have hT : (PiTensorProduct.tprod K fun _ : Fin m => ω : V.w052580.w187923 L K p m) ≠ 0 ∧
      f 0 ≠ 0 := by
    have h0 := w713276
    simp only [v532100] at h0
    exact ⟨right_ne_zero_of_smul h0, left_ne_zero_of_smul h0⟩
  have hgf : ∀ i, f i.succ = g i * f 0 := by
    intro i
    have h := hgi i
    simp only [v532100] at h
    rw [smul_smul] at h
    exact smul_left_injective K hT.1 h
  have hs : (fun i => f i.succ / f 0) = g := funext fun i => by
    rw [hgf, mul_div_cancel_right₀ (g i) hT.2]
  obtain ⟨t, c, y, rfl⟩ := (w130779 L K p).1 ω
  have hw : ∀ i, v489398 L c (fun a => (Fin.cons (g i) (y a) : Fin (p + 1) → K)) = 0 := fun i =>
    wedge L K p m t c y (f 0) (g i) hX hT.2 fun O hO =>
      ⟨w463900 0 O hO, by rw [← hgf]; exact w463900 i.succ O hO⟩
  obtain ⟨a, ha⟩ := (decompose L K p t c y hX).1 g hg hw
  exact ⟨a, by rw [hs]; exact ha⟩

end w439130.w691679
