module
public import P.M52652

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
private theorem w856661 (P : v921748 k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.v121985 (f / g) = P.v121985 f - P.v121985 g := by
  have hinv := P.w674486 g (-1)
  rw [zpow_neg_one] at hinv
  rw [div_eq_mul_inv, P.v232594 hf (inv_ne_zero hg)]
  linarith

omit [IsAlgClosed k] [w523590 k F] in
private theorem w874396 {s : F} (hs : s ≠ 0) (V : Submodule k F) :
    Module.finrank k (V.map (LinearMap.mulLeft k s)) = Module.finrank k V :=
  (Submodule.equivMapOfInjective (LinearMap.mulLeft k s) (mul_right_injective₀ hs) V).finrank_eq.symm

private theorem w883611 {A B : w385141 k F} {f : F} (hAB : A ≤ B + w269440 k f)
    (hB : v750528 B = 0) : v750528 A = 0 := by
  have hle : v750528 A ≤ v750528 (B + w269440 k f) := Submodule.finrank_mono (w916034 hAB)
  rw [w099364 (w799159 f)] at hle
  omega

omit [IsAlgClosed k] [w523590 k F] in
private theorem w342680 {D D' : w385141 k F} {s s' : F} (hs : s ∈ w169090 D')
    (hs' : s' ∈ w169090 D') (hs0 : s ≠ 0) (w936455 : s' ≠ 0)
    (w559697 : ∀ P : v921748 k F, P.v121985 s = -D' P ∨ P.v121985 s' = -D' P) :
    (w169090 D).map (LinearMap.mulLeft k s) ⊓ (w169090 D).map (LinearMap.mulLeft k s') =
      (w169090 (D - D')).map (LinearMap.mulLeft k (s * s')) := by
  apply le_antisymm
  · rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    simp only [LinearMap.mulLeft_apply] at hab ⊢
    refine ⟨a / s', ?_, by simp only [LinearMap.mulLeft_apply]; field_simp⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have w055743 : b ≠ 0 := by
      rintro rfl
      simp [hs0, ha0] at hab
    have hba : a / s' = b / s := by
      rw [div_eq_div_iff w936455 hs0]
      linear_combination -hab
    show a / s' ∈ w169090 (D - D')
    rw [w904456 (div_ne_zero ha0 w936455)]
    intro P
    rcases w559697 P with h | h
    · rw [hba, w856661 P w055743 hs0, h, Finsupp.sub_apply]
      have := (w904456 w055743).1 hb P
      linarith
    · rw [w856661 P ha0 w936455, h, Finsupp.sub_apply]
      have := (w904456 ha0).1 ha P
      linarith
  · rintro x ⟨c, hc, rfl⟩
    have hD : D' + (D - D') = D := add_sub_cancel D' D
    refine ⟨⟨s' * c, hD ▸ w491780 hs' hc, ?_⟩, ⟨s * c, hD ▸ w491780 hs hc, ?_⟩⟩ <;>
      simp only [LinearMap.mulLeft_apply] <;> ring

theorem w309956 {W D D' : w385141 k F} (hW : v410370 W) {s s' : F} (hs : s ∈ w169090 D') (hs' : s' ∈ w169090 D')
    (hs0 : s ≠ 0) (w936455 : s' ≠ 0) (w559697 : ∀ P : v921748 k F, P.v121985 s = -D' P ∨ P.v121985 s' = -D' P)
    (w307406 : v750528 (W - D + D') = 0) :
    w169090 (D + D') = (w169090 D).map (LinearMap.mulLeft k s) ⊔ (w169090 D).map (LinearMap.mulLeft k s') := by
  have hE : 0 ≤ w269440 k s + D' := (w756711 hs0).1 hs
  have w285079 : v750528 (W - D) = 0 := w883611 (f := s) (B := W - D + D') (by
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) w307406
  have w049570 : v750528 (W - (D + D')) = 0 := w883611 (f := s * s) (B := W - D + D') (by
    rw [w837436 hs0 hs0]
    rw [Finsupp.le_def] at hE ⊢
    intro P
    have := hE P
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    linarith) w307406
  have r1 := hW (D + D')
  have r2 := hW D
  have w080042 := hW (D - D')
  rw [show W - (D - D') = W - D + D' by abel, w307406] at w080042
  rw [w049570] at r1
  rw [w285079] at r2
  rw [map_add] at r1
  rw [map_sub] at w080042
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq ((w169090 D).map (LinearMap.mulLeft k s))
    ((w169090 D).map (LinearMap.mulLeft k s'))
  rw [w342680 hs hs' hs0 w936455 w559697, w874396 (mul_ne_zero hs0 w936455),
    w874396 hs0, w874396 w936455] at hinf
  have hle : (w169090 D).map (LinearMap.mulLeft k s) ⊔ (w169090 D).map (LinearMap.mulLeft k s') ≤
      w169090 (D + D') := by
    refine sup_le (Submodule.map_le_iff_le_comap.2 fun a ha => ?_)
      (Submodule.map_le_iff_le_comap.2 fun a ha => ?_) <;>
    · rw [Submodule.mem_comap, LinearMap.mulLeft_apply, add_comm]
      exact w491780 (by assumption) ha
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  change _ = v750528 (D + D')
  change _ + v750528 (D - D') = v750528 D + v750528 D at hinf
  omega
end w655421
