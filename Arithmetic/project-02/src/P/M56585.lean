module
public import P.M54717

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

private theorem w511343 {x : F} (hx : w903725 k x) (P : v921748 k F) :
    v711957 k x P 0 = 0 :=
  w694222 hx P (by simp)

private theorem w100373 {x : F} (hx : w903725 k x) {D : w385141 k F}
    {α : v921748 k F → F} (hα : α ∈ w691908 D) {P : v921748 k F} (hP : D P ≤ w963748 k x P) :
    v711957 k x P (α P) = 0 := by
  refine w694222 hx P ?_
  rw [map_mul]
  rcases eq_or_ne (w093574 k P.u x) 0 with hd | hd
  · simp [hd]
  have w472461 : w084503 k x P = P.v121985 (w093574 k P.u x) := rfl
  rw [w038727 hx P, w472461] at hP
  calc P.1 (α P) * P.1 (w093574 k P.u x)
      ≤ WithZero.exp (D P) * WithZero.exp (-P.v121985 (w093574 k P.u x)) := by
        rw [← P.w719894 hd]
        exact mul_le_mul' (hα P) le_rfl
    _ ≤ 1 := by
        rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega

private theorem w641398 {x : F} (hx : w903725 k x) {α : v921748 k F → F}
    (hα : α ∈ w365380 k F) : (Function.support fun P => v711957 k x P (α P)).Finite := by
  obtain ⟨D, hD⟩ := hα
  refine (D - w963748 k x).support.finite_toSet.subset fun P hP => ?_
  simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff,
    Finsupp.coe_sub, Pi.sub_apply] at hP ⊢
  exact fun h => hP (w100373 hx hD (by omega))

private def w244718 {x : F} (hx : w903725 k x) : (w365380 k F).restrictScalars k →ₗ[k] k where
  toFun α := ∑ᶠ P : v921748 k F, v711957 k x P (α.1 P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, w484795 hx]
    exact finsum_add_distrib (w641398 hx α.2) (w641398 hx β.2)
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, w544606 hx,
      RingHom.id_apply]
    exact (mul_finsum _ _).symm

theorem w823919 {x : F} (hx : w903725 k x) :
    ∃ ω : (v921748 k F → F) →ₗ[k] k, w028951 ω (w963748 k x) ∧
      ∀ α ∈ w365380 k F, ω α = ∑ᶠ P : v921748 k F, v711957 k x P (α P) := by
  classical
  obtain ⟨ω, e⟩ := LinearMap.exists_extend (p := (w365380 k F).restrictScalars k) (w244718 hx)
  have e' : ∀ α ∈ w365380 k F, ω α = ∑ᶠ P : v921748 k F, v711957 k x P (α P) :=
    fun α h => LinearMap.congr_fun e ⟨α, h⟩
  refine ⟨ω, ⟨fun f => (e' _ (w726293 f)).trans (w315687 hx f), fun D => ⟨?_, ?_⟩⟩,
    e'⟩
  · intro h
    by_contra hle
    rw [Finsupp.le_def] at hle
    push Not at hle
    obtain ⟨P, hP⟩ := hle
    have hd : w093574 k P.u x ≠ 0 := (w646193 (w847504 P)).1 hx
    have w472461 : w084503 k x P = P.v121985 (w093574 k P.u x) := rfl
    rw [w038727 hx P, w472461] at hP
    have hα : Pi.single P (P.u⁻¹ * (w093574 k P.u x)⁻¹) ∈ w691908 D := fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Pi.single_eq_same, map_mul, map_inv₀, map_inv₀, Q.w622521.1, Q.w719894 hd,
          ← WithZero.exp_neg, ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
        omega
      · simp [Pi.single_eq_of_ne hQ]
    have h1 : v711957 k x P (P.u⁻¹ * (w093574 k P.u x)⁻¹) = 1 := by
      have hu : v711957 k P.u P (P.u ^ (-1 : ℤ)) = 1 := by
        simpa using w092040 (k := k) P (-1)
      simp only [v711957, zpow_neg_one, w853243 (w847504 P), mul_one] at hu ⊢
      rwa [inv_mul_cancel_right₀ hd]
    have h0 := h _ hα
    rw [e' _ ⟨D, hα⟩, finsum_eq_single _ P fun Q hQ => by
      simp [Pi.single_eq_of_ne hQ, w511343 hx], Pi.single_eq_same, h1] at h0
    exact one_ne_zero h0
  · intro hle α hα
    rw [e' α ⟨D, hα⟩]
    exact finsum_eq_zero_of_forall_eq_zero fun P =>
      w100373 hx hα (Finsupp.le_def.1 hle P)

end w655421
