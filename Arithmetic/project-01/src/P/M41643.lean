import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.w870640
open Module
open w810138.w645496 (w870640)

abbrev w391106 : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom

theorem w170962 (z : ℂ) : w391106 z = star z := rfl

theorem w554814 (z : ℂ) : w391106 (w391106 z) = z := by simp

theorem w006465 (K : w870640) : ∀ x ∈ K ⊔ K.map w391106, w391106 x ∈ K ⊔ K.map w391106 := by
  have h : (K ⊔ K.map w391106).map w391106 ≤ K ⊔ K.map w391106 := by
    rw [IntermediateField.map_sup]
    refine sup_le le_sup_right ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    obtain ⟨w, hw, rfl⟩ := (IntermediateField.mem_map _).1 hz
    rw [w554814]
    exact (le_sup_left : K ≤ K ⊔ K.map w391106) hw
  exact fun x hx => h ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem w768921 {k : w870640} {τ : RingAut ℂ} : τ ∈ w409063 k ↔ ∀ y ∈ k, τ y = y := by
  simp only [w409063, mem_fixingSubgroup_iff, RingAut.smul_def, SetLike.mem_coe]

def v325187 (k : w870640) (hk : ∀ x ∈ k, w391106 x ∈ k) : w409063 k →* w409063 k where
  toFun σ := ⟨starRingAut.trans (σ.1.trans starRingAut), w768921.2 fun y hy => by
    have h1 : star y ∈ k := hk y hy
    have h2 : σ.1 (star y) = star y := w768921.1 σ.2 _ h1
    show star (σ.1 (star y)) = y
    rw [h2, star_star]⟩
  map_one' := Subtype.ext <| RingEquiv.ext fun z => by
    show star (star z) = z
    exact star_star z
  map_mul' σ τ := Subtype.ext <| RingEquiv.ext fun z => by
    show star (σ.1 (τ.1 (star z))) = star (σ.1 (star (star (τ.1 (star z)))))
    rw [star_star]

end w872523.P.w870640

open w872523.P.w870640 in
theorem w872523.P.w397363 : w872523.w663842 := by
  intro k₁ k₂ h₁ h₂
  let K : w810138.w645496.w870640 := k₁ ⊔ k₂
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup k₁ k₂
  have : FiniteDimensional ℚ (K.map w391106) :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap K w391106).toLinearEquiv
  have hm : Module.finrank ℚ (K.map w391106) = Module.finrank ℚ K :=
    (IntermediateField.equivMap K w391106).toLinearEquiv.finrank_eq.symm
  refine ⟨K ⊔ K.map w391106, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    IntermediateField.finiteDimensional_sup _ _, ?_, v325187 _ (w006465 K), fun σ z => rfl⟩
  calc Module.finrank ℚ ↥(K ⊔ K.map w391106) ≤ Module.finrank ℚ K * Module.finrank ℚ (K.map w391106) :=
        IntermediateField.finrank_sup_le _ _
    _ = Module.finrank ℚ K ^ 2 := by rw [hm, sq]
    _ ≤ (Module.finrank ℚ k₁ * Module.finrank ℚ k₂) ^ 2 :=
        Nat.pow_le_pow_left (IntermediateField.finrank_sup_le k₁ k₂) 2
