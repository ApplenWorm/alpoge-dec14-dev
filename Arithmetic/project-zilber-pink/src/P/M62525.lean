import Mathlib
import P.M33870

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

variable {Q : Type*} [CommMonoid Q] [Finite Q] [IsCancelMul Q]

private theorem v020430 (x : Q) : ∃ y, x * y = 1 := by
  have hinj : Function.Injective (fun y : Q => x * y) := fun a b h => mul_left_cancel h
  exact (Finite.injective_iff_surjective.mp hinj) 1

private theorem w498485 (x : Q) : IsUnit x := by
  obtain ⟨y, hy⟩ := v020430 x
  exact ⟨⟨x, y, hy, by rw [mul_comm]; exact hy⟩, rfl⟩

private noncomputable def w283393 (R : Type*) [CommMonoid R] [Finite R] [IsCancelMul R] :
    Rˣ ≃* R :=
  MulEquiv.ofBijective (Units.coeHom R)
    ⟨fun _ _ h => Units.ext h, fun x => ⟨(w498485 x).unit, rfl⟩⟩

omit [IsCancelMul Q] in
private theorem w597299 : Finite Qˣ :=
  Finite.of_injective (fun u : Qˣ => (u : Q)) Units.val_injective

omit [IsCancelMul Q] in
private theorem w743218 : HasEnoughRootsOfUnity ℂ (Monoid.exponent Qˣ) := by
  have := w597299 (Q := Q)
  have : NeZero ((Monoid.exponent Qˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

private theorem v759138 : Nat.card Qˣ = Nat.card Q :=
  Nat.card_congr (w283393 Q).toEquiv

theorem w828331 : Finite (Q →* ℂˣ) := by
  have := w597299 (Q := Q)
  have := w743218 (Q := Q)
  apply Nat.finite_of_card_ne_zero
  rw [Nat.card_congr ((w283393 Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, v759138]
  exact Nat.card_pos.ne'

theorem w210180 : Nat.card (Q →* ℂˣ) = Nat.card Q := by
  have := w597299 (Q := Q)
  have := w743218 (Q := Q)
  rw [Nat.card_congr ((w283393 Q).monoidHomCongrLeft (N := ℂˣ)).symm.toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, v759138]

theorem w184596 (χ : Q →* ℂˣ) (x : Q) : ‖(χ x : ℂ)‖ = 1 := by
  have := w597299 (Q := Q)
  have hu : (w498485 x).unit ^ Nat.card Qˣ = 1 := pow_card_eq_one'
  have hx : x ^ Nat.card Q = 1 := by
    rw [← v759138 (Q := Q), ← (w498485 x).unit_spec, ← Units.val_pow_eq_pow_val, hu,
      Units.val_one]
  have h2 : (χ x : ℂ) ^ Nat.card Q = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hx, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 Nat.card_pos.ne'

open scoped Classical in
theorem w514873 (x : Q) :
    ∑ᶠ χ : Q →* ℂˣ, (χ x : ℂ) = if x = 1 then (Nat.card Q : ℂ) else 0 := by
  have := w597299 (Q := Q)
  have := w743218 (Q := Q)
  have := w828331 (Q := Q)
  have : Fintype (Q →* ℂˣ) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  split_ifs with hx
  · subst hx
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, w210180]
  · set u := (w498485 x).unit with w428303
    have w960908 : (u : Q) = x := (w498485 x).unit_spec
    have hu : u ≠ 1 := by
      intro h
      apply hx
      rw [← w960908, h, Units.val_one]
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Qˣ ℂ hu
    set ψ : Q →* ℂˣ := φ.comp (w283393 Q).symm.toMonoidHom with w988442
    have hsymm : (w283393 Q).symm x = u := by
      rw [MulEquiv.symm_apply_eq]
      exact w960908.symm
    have hψ : ψ x ≠ 1 := by
      simp only [w988442, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, hsymm]
      exact hφ
    have key : (ψ x : ℂ) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = ∑ χ : Q →* ℂˣ, (χ x : ℂ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ψ) _ _
        (fun χ => by simp [MonoidHom.mul_apply, Units.val_mul])
    have h0 : ((ψ x : ℂ) - 1) * ∑ χ : Q →* ℂˣ, (χ x : ℂ) = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (Units.val_eq_one.mp (sub_eq_zero.mp h)) hψ
    · exact h

end v043024

end w507089

end v648205
