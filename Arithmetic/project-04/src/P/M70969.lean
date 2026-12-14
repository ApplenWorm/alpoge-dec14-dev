module
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace w387988.v622112

open Matrix

private lemma w383279 {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d) {n e : ℤ} (hn : n ≠ 0)
    (h : ∀ i j, n ∣ e * A i j) : n ∣ e := by
  obtain ⟨g, n', e', hg, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left e hn)
  have w627120 : IsCoprime n' e' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have w157548 : ∀ i j, n' ∣ A i j := fun i j ↦ by
    have h' : n' * g ∣ e' * A i j * g := by
      rw [mul_right_comm]
      exact h i j
    exact w627120.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_right hg0).mp h')
  exact mul_dvd_mul_right (hprim n' w157548).dvd _

theorem w227312 {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : 0 < A.det)
    (hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d) :
    ∃ g : (Fin 2 → ℤ) ⧸ LinearMap.range (toLin' A), (addOrderOf g : ℤ) = A.det ∧
      ∀ x, x ∈ AddSubgroup.zmultiples g := by
  set N := LinearMap.range (toLin' A)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hA.le
  have w143865 : n ≠ 0 := by rintro rfl; simp [hn] at hA
  have w686884 : ∀ v, A *ᵥ (A.adjugate *ᵥ v) = A.det • v := fun v ↦ by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have hinj : Function.Injective (toLin' A) := by
    refine (injective_iff_map_eq_zero _).mpr fun v w573381 ↦ ?_
    rw [toLin'_apply] at w573381
    have h := congrArg (A.adjugate *ᵥ ·) w573381
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hA.ne'
  have hcard : Nat.card ((Fin 2 → ℤ) ⧸ N) = n := by
    rw [← Submodule.natAbs_det_equiv N (LinearEquiv.ofInjective _ hinj)]
    have : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap
        ((LinearEquiv.ofInjective _ hinj : (Fin 2 → ℤ) ≃ₗ[ℤ] N) : (Fin 2 → ℤ) →+ N) = toLin' A := by
      ext v : 1
      rfl
    rw [this, LinearMap.det_toLin', hn, Int.natAbs_natCast]
  have : Finite ((Fin 2 → ℤ) ⧸ N) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact w143865)
  have w354342 : AddMonoid.exponent ((Fin 2 → ℤ) ⧸ N) = n := by
    refine Nat.dvd_antisymm (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x ↦ ?_) ?_
    · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective N x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨A.adjugate *ᵥ v, ?_⟩
      rw [toLin'_apply, w686884, hn, natCast_zsmul]
    · have hcol : ∀ j, ∃ m, A *ᵥ m = (AddMonoid.exponent ((Fin 2 → ℤ) ⧸ N) : ℤ) • Pi.single j 1 :=
        fun j ↦ by
          have h0 := AddMonoid.exponent_nsmul_eq_zero (Submodule.Quotient.mk (p := N)
            (Pi.single j (1 : ℤ)))
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
          obtain ⟨m, hm⟩ := h0
          exact ⟨m, by rw [← toLin'_apply, hm, natCast_zsmul]⟩
      have hdvd : ∀ i j, (n : ℤ) ∣ (AddMonoid.exponent ((Fin 2 → ℤ) ⧸ N) : ℤ) * A.adjugate i j :=
        fun i j ↦ by
          obtain ⟨m, hm⟩ := hcol j
          refine ⟨m i, ?_⟩
          have h1 : A.adjugate *ᵥ (A *ᵥ m) = A.det • m := by
            rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
          rw [hm, mulVec_smul] at h1
          have h2 := congrFun h1 i
          simp only [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at h2
          rw [hn] at h2
          linarith
      have w259098 : ∀ d : ℤ, (∀ i j, d ∣ A.adjugate i j) → IsUnit d := fun d hd ↦ by
        refine hprim d fun i j ↦ ?_
        have h := fun i j ↦ (dvd_neg).mpr (hd i j)
        fin_cases i <;> fin_cases j
        · simpa [adjugate_fin_two] using hd 1 1
        · simpa [adjugate_fin_two] using h 0 1
        · simpa [adjugate_fin_two] using h 1 0
        · simpa [adjugate_fin_two] using hd 0 0
      exact Int.ofNat_dvd.mp (w383279 w259098 (by exact_mod_cast w143865) hdvd)
  have : IsAddCyclic ((Fin 2 → ℤ) ⧸ N) := IsAddCyclic.of_exponent_eq_card (by rw [w354342, hcard])
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := (Fin 2 → ℤ) ⧸ N)
  refine ⟨g, ?_, hg⟩
  rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hcard, hn]

theorem w740083 {G : Type*} [AddCommGroup G] {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : 0 < A.det) (hprim : ∀ d : ℤ, (∀ i j, d ∣ A i j) → IsUnit d) (φ : (Fin 2 → ℤ) →+ G)
    (w441061 : ∀ w, φ w = 0 ↔ ∃ m, A *ᵥ m = w) :
    ∃ w₀, (addOrderOf (φ w₀) : ℤ) = A.det ∧ ∀ w, φ w ∈ AddSubgroup.zmultiples (φ w₀) := by
  set N := LinearMap.range (toLin' A)
  have hle : N ≤ LinearMap.ker φ.toIntLinearMap := by
    rintro _ ⟨m, rfl⟩
    exact (w441061 _).mpr ⟨m, rfl⟩
  let ψ := N.liftQ φ.toIntLinearMap hle
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot _ _ _ fun w hw ↦ ?_
    obtain ⟨m, hm⟩ := (w441061 w).mp hw
    exact ⟨m, by rw [toLin'_apply, hm]⟩
  obtain ⟨g, w815993, hg⟩ := w227312 hA hprim
  obtain ⟨w₀, rfl⟩ := Submodule.Quotient.mk_surjective N g
  refine ⟨w₀, ?_, fun w ↦ ?_⟩
  · have h := addOrderOf_injective ψ.toAddMonoidHom hψ (Submodule.Quotient.mk w₀)
    change addOrderOf (φ w₀) = _ at h
    rw [← w815993, h]
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg (Submodule.Quotient.mk w))
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    have h := congrArg ψ hk
    rwa [map_zsmul] at h

end w387988.v622112
