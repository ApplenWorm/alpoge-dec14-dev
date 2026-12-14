module
public import P.M37235
public import P.M38237
public import P.M38682

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963

theorem w664050 (S : w192698) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {w101355 : S.G.v294081 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.w101886 g₁ w101355 o ξ T) {R : ℕ} (hR : R ≠ 0)
    {o' : Fin (S.r + 1)} {w005195 : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.w778601 g₂ θ (R • w101355) o' w005195 C)
    {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (w225853 : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0) (D : Derivation S.E Ω Ω)
    (hD : ∀ j l, D (algebraMap C Ω (y j l)) = 0) (l : Fin (S.r + 1)) : D (Ψ.η l) = 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap S.E C).injective
  have hC : ∀ c : C, D (algebraMap C Ω c) = 0 := fun c => by
    have halg := v425403.w703060 (E := S.E) (fun w560522 : Fin N × Fin (S.r + 1) => y w560522.1 w560522.2) c
      fun D' hD' => by rw [w225853 D' fun j l => hD' (j, l), Derivation.zero_apply]
    exact w671996.w715105
      (((D.compAlgebraMap C) : Derivation S.E C Ω).restrictScalars ℚ) (x := c) (by
        rintro _ ⟨w560522, rfl⟩
        exact hD w560522.1 w560522.2) halg
  have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := fun i => hC _
  have hΓ : ∀ i, ∑ b, Γ.lam i b • S.w911943 D w101355 b = 0 := fun i => by
    have h := (Γ.kernel D).1 hu i
    rw [w669770.w319717] at h
    simp only [Pi.smul_apply, smul_comm (Γ.lam i _) R, ← Finset.smul_sum] at h
    exact (smul_eq_zero.1 h).resolve_left hR
  have himp : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, Γ.lam i b * v b = 0) → ∀ i, ∑ a, Ψ.lam i a * v a = 0 := by
    intro v w573381
    obtain ⟨D', hD'⟩ := (Γ.constant v).1 w573381
    have hR' : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    have hw : ∃ D'', S.w911943 D'' w101355 = fun a => algebraMap S.E Ω ((R : S.E)⁻¹ * v a) := by
      refine ⟨D', funext fun a => ?_⟩
      have h := congrFun hD' a
      rw [w669770.w319717, Pi.smul_apply, nsmul_eq_mul] at h
      have w271975 : (R : Ω) ≠ 0 := Nat.cast_ne_zero.2 hR
      rw [map_mul, map_inv₀, map_natCast, ← h]
      field_simp
    intro i
    have h := (Ψ.frame _).2 hw i
    simp only [mul_left_comm (Ψ.lam i _), ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hR')
  exact Ψ.w061424 D (v425403.w246032 Γ.lam Ψ.lam himp _ hΓ) l

end w387988.w430892.w736963
