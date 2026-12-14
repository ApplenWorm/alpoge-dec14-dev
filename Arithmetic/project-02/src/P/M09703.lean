module
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963

theorem w474515 (S : w192698) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a)
    {w101355 : S.G.v294081 Ω} {ξ : Fin (S.r + 1) → Ω} (w892859 : ∀ l, ξ l ∈ A) (w755951 : w101355.v753664 ξ) {P : S.G.v294081 S.E}
    (hP : P.v753664 fun l => φ ⟨ξ l, w892859 l⟩) (R : ℕ) {o' : Fin (S.r + 1)} {w005195 : Fin (S.r + 1) → Ω}
    (w474137 : (R • w101355).v753664 w005195) (ho' : w005195 o' = 1)
    (w132038 : ∀ (a : A) (l : Fin (S.r + 1)), (a : Ω) * w005195 l = 1 → φ a ≠ 0) :
    ∃ w652495 : ∀ l, w005195 l ∈ A, (R • P).v753664 fun l => φ ⟨w005195 l, w652495 l⟩ := by
  classical
  obtain ⟨J, w513829, -⟩ := S.w255103 A.val Subtype.val_injective φ
  have hmem : (w101355, P) ∈ J := (w513829 w101355 P).2 ⟨fun l => ⟨ξ l, w892859 l⟩, w755951, hP⟩
  have w465604 : (R • w101355, R • P) ∈ J := by simpa using J.nsmul_mem hmem R
  obtain ⟨z, w925840, w138866⟩ := (w513829 _ _).1 w465604
  obtain ⟨u, -, hu⟩ := w925840.w317189 w474137
  have w995904 : ∀ l, w005195 l = u * (z l : Ω) := fun l => by simp [hu]
  obtain ⟨w041592, w936555⟩ : ∃ w041592, φ (z w041592) ≠ 0 := by
    by_contra h
    push Not at h
    exact w138866.v915263 (funext h)
  obtain ⟨v, w573381⟩ := hunit _ w936555
  have w884877 : φ (z o') ≠ 0 := by
    have h1 : ((z o' * ↑v⁻¹ : A) : Ω) * w005195 w041592 = 1 := by
      have w920957 : ((v : A) : Ω) * ((↑v⁻¹ : A) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      rw [w995904, Subalgebra.coe_mul, ← w573381]
      calc (z o' : Ω) * ((↑v⁻¹ : A) : Ω) * (u * ((v : A) : Ω)) = u * (z o' : Ω) * (((v : A) : Ω) * ((↑v⁻¹ : A) : Ω)) := by ring
        _ = 1 := by rw [w920957, mul_one, ← w995904, ho']
    have h2 := w132038 _ w041592 h1
    rw [map_mul] at h2
    exact left_ne_zero_of_mul h2
  obtain ⟨w, hw⟩ := hunit _ w884877
  have hwu : (((w⁻¹ : Aˣ) : A) : Ω) = u := by
    have h1 : u * (z o' : Ω) = 1 := by rw [← w995904, ho']
    have h2 : (((w⁻¹ : Aˣ) : A) : Ω) * (z o' : Ω) = 1 := by
      rw [← hw, ← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
    have w333658 : (z o' : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one h1
    exact mul_right_cancel₀ w333658 (h2.trans h1.symm)
  have w207513 : ∀ l, w005195 l ∈ A := fun l => by
    rw [w995904, ← hwu]
    exact A.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
  refine ⟨w207513, ?_⟩
  have w990265 : (fun l => φ ⟨w005195 l, w207513 l⟩) = φ ((w⁻¹ : Aˣ) : A) • fun l => φ (z l) := by
    funext l
    have : (⟨w005195 l, w207513 l⟩ : A) = ((w⁻¹ : Aˣ) : A) * z l := Subtype.ext (by simp [w995904, hwu])
    simp [this, map_mul]
  rw [w990265]
  refine w138866.smul ?_
  exact ((w⁻¹).isUnit.map φ).ne_zero

end w387988.w430892.w736963
