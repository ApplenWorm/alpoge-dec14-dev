module
public import P.M08997
public import P.M02695
public import P.M48806

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem w653780 {S S' : h.W.M.Sub κ} (hS : h.W.v968609 S) (hS' : h.W.v968609 S') (hle : S' ≤ S)
    (g : Matrix κ' κ (𝓞 L)) (hg : Function.Injective (v675756 h.ω g).mulVec) {N : ℕ} (hN : 1 ≤ N)
    (w469849 : w027489 (w837720 ℚ (v675756 h.ω g)) N) :
    h.w445346 S - h.w445346 S' - (w322504.w553964 S - w322504.w553964 S') * Real.log N -
        3 * w894435 (Fintype.card κ + 2 * Fintype.card κ') -
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D) ≤
      h.w445346 (S.map (toF g)) - h.w445346 (S'.map (toF g)) := by
  have w102701 : ∀ T : h.W.M.Sub κ, h.e κ' (T.map (toF g)) = v746865.w373349 (v675756 h.ω g) (h.e κ T) := by
    intro T
    rw [h.e_map, w671212 h.ω h.b h.b_eq]
  have key := w883580.w284324 h.deg (h.w918207 S hS) (h.w918207 S' hS') (OrderHomClass.mono (h.e κ) hle)
    (v675756 h.ω g) hg hN w469849
  rw [h.w878645, h.w878645, Fintype.card_prod, Fintype.card_prod] at key
  have w713276 : Nonempty h.D := h.ω.index_nonempty
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos
  have w575453 : w894435 (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      (Fintype.card h.D : ℝ) * (w894435 (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
    have hc : Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
        (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D := by ring
    rw [hc]
    unfold w894435
    rcases Nat.eq_zero_or_pos (Fintype.card κ + 2 * Fintype.card κ') with h0 | h0
    · have w918091 : (Fintype.card κ : ℝ) + 2 * Fintype.card κ' = 0 := by exact_mod_cast h0
      rw [h0]
      simp [w918091]
    · have w918091 : (0 : ℝ) < Fintype.card κ + 2 * Fintype.card κ' := by exact_mod_cast h0
      push_cast
      rw [show (2 : ℝ) * ((Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D) =
          (2 * (Fintype.card κ + 2 * Fintype.card κ')) * Fintype.card h.D  by ring,
        Real.log_mul (by positivity) hd.ne']
      ring
  rw [w575453] at key
  unfold w445346
  rw [w102701 S, w102701 S']
  have w157548 := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) - h.deg.deg (h.e κ S') -
          (Fintype.card h.D * w322504.w553964 S - Fintype.card h.D * w322504.w553964 S') * Real.log N -
          3 * ((Fintype.card h.D : ℝ) * (w894435 (Fintype.card κ + 2 * Fintype.card κ') +
            (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)))) /
          Fintype.card h.D := by
        field_simp
        ring
    _ ≤ _ := w157548
    _ = _ := by ring

end Ext

end w883580.Field
