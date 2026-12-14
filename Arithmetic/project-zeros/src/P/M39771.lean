module

public import P.M25853
public import P.M34393

@[expose] public section

noncomputable section

namespace w920300

open w883580 w883580.Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w947835 (hH : w883580.Field.v690086.w416668 L) (hR : w597149 L) (hC : w636409 (w761053 L)) : w636186 L := by
  intro w₀ β₀ w814361 w195375
  obtain ⟨K₀, Q, cH, w907166⟩ := w467734 hH hR hC
  refine ⟨K₀, Fintype.card (L ≃ₐ[ℚ] L) * Real.log Q, 12, fun a => ?_⟩
  by_cases ha : 0 ≤ a
  · obtain ⟨c₀, w137697⟩ := w497097.v044035 hH hR hC β₀ 12 a K₀ Q cH
    obtain ⟨w908345, w066321, c₁, w943852⟩ := w907166 β₀ 12 a w814361 w195375 le_rfl ha c₀
    refine ⟨c₁, fun B => ?_⟩
    obtain ⟨x₁, hx₁⟩ := w943852 c₁ le_rfl B
    obtain ⟨x₂, hx₂⟩ := w137697 c₀ le_rfl w908345 w066321 c₁ B
    refine ⟨max x₁ x₂, ?_⟩
    intro x hx η w387727 w527486 K hK w _ sc h hS q _ w094685 w423175 N I w683382 hN hI w465220 start num ψ hψ hnum w774950 hst hap D J
      w852486
    let w231743 : w177254 L β₀ 12 a c₁ B :=
      { x := x, η := η, K := K, w := w, sc := sc, h := h, q := q, w107780 := inferInstance, N := N, I := I,
        w683382 := w683382, start := start, num := num, ψ := ψ, D := D, J := J, w835297 := w387727, w551512 := w527486, w749008 := hK,
        w370779 := hS, w455381 := w094685, w141350 := w423175, w880545 := hN, w420302 := hI, w335799 := w465220, w267505 := hψ,
        num_le := hnum, ψ_zero := w774950, w944765 := hst, w560302 := hap, w978209 := w852486 }
    by_cases hI0 : I = 0
    · exact w177254.w869233 w231743 hI0 K₀ _
    · obtain ⟨R⟩ := hx₁ w231743 (le_of_max_le_left hx) (Nat.one_le_iff_ne_zero.mpr hI0)
      exact hx₂ w231743 R (le_of_max_le_right hx)
  · refine ⟨0, fun B => ⟨1, ?_⟩⟩
    intro x hx η w387727 w527486
    have h1 : (1 : ℝ) ≤ x ^ (-a) := Real.one_le_rpow hx (by linarith)
    linarith

end w920300
