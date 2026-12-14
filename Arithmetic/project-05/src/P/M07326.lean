module
public import P.M07793

@[expose] public section

noncomputable section

namespace w439130.w165611

open Matrix

namespace w002293

variable {F : Type} [Field F]

theorem w588895 (M : GL (Fin 2) F) {v : Fin 2 → F} (w573381 : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) F) *ᵥ v ≠ 0 := by
  intro h
  apply w573381
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) h
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this

def w027594 (M : GL (Fin 2) F) (P : Projectivization F (Fin 2 → F)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (w588895 M P.rep_nonzero)

theorem w799992 (M : GL (Fin 2) F) (v : Fin 2 → F) (w573381 : v ≠ 0) :
    w027594 M (Projectivization.mk F v w573381) =
      Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ v) (w588895 M w573381) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v w573381
  unfold w027594
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, Matrix.mulVec_smul]⟩

theorem w762430 (M : GL (Fin 2) F) : Function.Injective (w027594 M) := by
  intro P Q h
  unfold w027594 at h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨a, ?_⟩
  rw [Units.smul_def, ← Matrix.mulVec_smul] at ha
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) ha
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  rwa [Units.smul_def]

theorem w659781 (M : GL (Fin 2) F) : Function.Surjective (w027594 M) := by
  intro Q
  refine ⟨w027594 M⁻¹ Q, ?_⟩
  rw [show w027594 M⁻¹ Q = Projectivization.mk F (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec Q.rep)
      (w588895 M⁻¹ Q.rep_nonzero) from rfl, w799992]
  conv_rhs => rw [← Q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨1, by rw [one_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩

theorem w733738 (hC : w232638) (hS : w933987) {δ : ℕ}
    {f g : w247009 F δ} {M : GL (Fin 2) F} (h : f.v089376 g M) (P : Projectivization F (Fin 2 → F)) :
    g.w504043 (w027594 M P).rep ↔ f.w504043 P.rep := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
    ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (w588895 M P.rep_nonzero)
  unfold w027594
  rw [← ha, Units.smul_def, hS F δ g _ _ a.ne_zero]
  exact hC F δ f g M h P.rep

end w002293

open w002293 in
theorem w284776 : w002293 := by
  intro hC hS F _ δ f g M B h
  have w181343 : {P : Projectivization F (Fin 2 → F) | g.w504043 P.rep} =
      w027594 M '' {P | f.w504043 P.rep} := by
    ext Q
    obtain ⟨P, rfl⟩ := w659781 M Q
    rw [Set.mem_ofPred_eq, (w762430 M).mem_set_image, Set.mem_ofPred_eq]
    exact w733738 hC hS h P
  unfold w247009.w153270
  rw [w181343, (w762430 M).encard_image]

end w439130.w165611
