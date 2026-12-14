module
public import P.M43648

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem w168932 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem w351262 (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  have hS : ModularGroup.S * ModularGroup.S = -1 := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.S_mul_S_eq, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
  rw [← mul_smul, hS, ModularGroup.SL_neg_smul, one_smul]

theorem w831107.w937043 (hL : w286646) {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : w831107 F)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) : F (-X) τ = F X τ := by
  symm
  calc F X τ = F X (ModularGroup.S • (ModularGroup.S • τ)) := by rw [w351262]
    _ = ((p : ℂ) ^ 4)⁻¹ * ∑ Y, ∑ Z,
          ZMod.stdAddChar (w624301 X Y) * ZMod.stdAddChar (w624301 Y Z) * F Z τ := by
        simp only [hF.2, w390277, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
        ring
    _ = F (-X) τ := (hL p).1 (fun Z => F Z τ) X

theorem w288755.w308854 (hL : w286646) {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ} (hF : w831107 F) (hP : w288755 F P) :
    (∀ m X, P (m, -X) = P (m, X)) ∧ ∀ m X, P (m, X) ≠ 0 → (m : ZMod p) = X.det := by
  obtain ⟨A, c, hc, hPc⟩ := hP
  have hneg : ∀ X, F (-X) = F X := fun X => funext fun τ => hF.w937043 hL X τ
  have hc' : w016627 F A (fun m X => c m (-X)) := by
    intro X
    obtain ⟨h1, h2, h3⟩ := hc (-X)
    refine ⟨by simpa only [hneg] using h1, h2, fun m hm => h3 m ?_⟩
    rwa [w168932]
  have hcc := hc.v525716 hc'
  refine ⟨fun m X => ?_, fun m X w290392 => ?_⟩
  · have h := congrFun (congrFun hcc (-(m : ℤ))) X
    exact_mod_cast (hPc m (-X)).symm.trans (h.symm.trans (hPc m X))
  · have w713276 : c (-(m : ℤ)) X ≠ 0 := by
      rw [hPc]
      exact_mod_cast w290392
    by_contra h
    refine w713276 ((hc X).2.2 _ ?_)
    push_cast
    exact fun h' => h (neg_injective h')

private theorem w277512 {R : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (hR : R ∈ w367238 p) {m : ℕ} {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hm : (m : ZMod p) = X.det) : R (m, X) + R (m, -X) = 0 := by
  let l : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ :=
    Finsupp.lapply (m, X) + Finsupp.lapply (m, -X)
  suffices h : w367238 p ≤ LinearMap.ker l from LinearMap.mem_ker.1 (h hR)
  refine Submodule.span_le.2 ?_
  rintro _ (⟨m', X', hm', rfl⟩ | ⟨m', X', rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, l, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.single_apply, Prod.mk.injEq]
    have h1 : ¬(m' = m ∧ X' = X) := by
      rintro ⟨rfl, rfl⟩
      exact hm' hm
    have h2 : ¬(m' = m ∧ X' = -X) := by
      rintro ⟨rfl, rfl⟩
      exact hm' (hm.trans (w168932 X).symm)
    simp [h1, h2]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, l, LinearMap.add_apply, Finsupp.lapply_apply,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply, Prod.mk.injEq, neg_eq_iff_eq_neg, neg_neg]
    ring

theorem w635276 (hL : w286646) {P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ}
    (heven : ∀ m X, P (m, -X) = P (m, X)) (w963259 : ∀ m X, P (m, X) ≠ 0 → (m : ZMod p) = X.det)
    (hP : P ∈ w431246 p ⊔ w367238 p) :
    ∃ F, w935269 F ∧ w288755 F P := by
  obtain ⟨Q, hQ, R, hR, rfl⟩ := Submodule.mem_sup.1 hP
  obtain ⟨F, hF, w133356⟩ := w651233.1 hQ
  obtain ⟨hQe, w894379⟩ := w133356.w308854 hL hF.1
  have w924505 : ∀ m X, R (m, -X) = R (m, X) := fun m X => by
    have h := heven m X
    rw [Finsupp.add_apply, Finsupp.add_apply, hQe] at h
    exact add_left_cancel h
  have w797648 : ∀ m X, R (m, X) ≠ 0 → (m : ZMod p) = X.det := fun m X h => by
    by_cases hq : Q (m, X) = 0
    · exact w963259 m X (by rwa [Finsupp.add_apply, hq, zero_add])
    · exact w894379 m X hq
  have w221876 : R = 0 := by
    refine Finsupp.ext fun ⟨m, X⟩ => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra h
    have h2 := w277512 hR (w797648 m X h)
    rw [w924505] at h2
    exact h (add_self_eq_zero.1 h2)
  subst w221876
  exact ⟨F, hF, by rwa [add_zero]⟩

end w387988
