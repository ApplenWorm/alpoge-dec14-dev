import P.M92620

open scoped ENNReal
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 w439130.w906888 w439130.w906888.w682013

namespace w625538
variable {T : v556251}

theorem w449074 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.w668624 X (X ⊓ Y') _).trans ?_
  rw [T.w961613, add_comm]
  exact add_le_add (T.w800780 X Y Y') le_rfl

theorem w104773 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (w391512 : T.rel B W + T.rel (S ⊓ S') W = T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.w680505 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.w899563, T.w899563, ← sup_sup_distrib_right, T.w899563,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.w899563, ← w391512, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.w473026 le W)
  have w881442 := T.w668624 B (S ⊔ S') W
  rw [key, add_comm] at w881442
  exact (ENNReal.add_le_add_iff_right fin).1 w881442

end w625538

open w625538 in
theorem w548243 (hb : w968291) (h : w497794) : w625538 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.w455992 ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * w322504.w553964 S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (w322504.w847496 S)
  have w391512 : (A.B.pl ℓ).T.rel (A.B.w199037 ℓ (U ⊔ U')) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.w199037 ℓ U ⊓ A.B.w199037 ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.w199037 ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.w199037 ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, w322504.w863387]
  have w694825 : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.w199037 ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top) ((A.B.pl ℓ).T.w895721 _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.w668624 (A.B.w199037 ℓ V)
      ((A.B.w199037 ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.w199037 ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (w449074 _ _ _) (w104773 ((A.B.w199037 ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) w391512)))
  rw [← hb A ℓ U U'] at bound
  unfold w585747.w928336 w585747.w640768
  rw [← ENNReal.toReal_add (w694825 _ _) (w694825 _ _), ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨w694825 _ _, w694825 _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨w694825 _ _, w694825 _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end w439130.w906888.v602443.w961244
