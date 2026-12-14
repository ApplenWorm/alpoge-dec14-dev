module
public import P.M52630

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w619381 {g : ℕ} {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (w935068 g M) L) :
    P ∈ w798904 L i τ M ↔ ∀ z, eval₂ i (fun c => w304546 M τ z c) P = 0 := by
  unfold w798904
  rw [RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => w304546 M τ z c) P
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := by
    ext a; rfl
  rw [hc] at h
  simp only [coe_eval₂Hom, Pi.zero_apply]
  exact iff_of_eq (congrArg (fun x => x = 0) h)

private theorem w564522 {g M : ℕ} (σ : w935068 g M ≃ w935068 g M)
    (ε : w935068 g M → ℂ) (P : MvPolynomial (w935068 g M) ℂ)
    (v : w935068 g M → ℂ) :
    eval v (aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval (fun c' => (ε (σ.symm c'))⁻¹ * v (σ.symm c')) P := by
  rw [aeval_def, algebraMap_eq]
  show eval v (eval₂ C _ P) = _
  rw [show eval v (eval₂ C (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P) =
      eval₂ ((eval v).comp C) ((eval v) ∘ fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P from
    MvPolynomial.eval₂_comp_left _ _ _ _]
  have hc : (eval v).comp C = RingHom.id ℂ := by ext a; simp
  rw [hc]
  congr 1
  funext c'
  simp

theorem w566409 : w581919 := by
  intro g M L _ i s φ τ τ' σ ε hε w096076 w799057 hiff hclosed F _ _ ρ hcone p hp w441061
  set p' : w935068 g M → ℂ := fun c' => p (σ.symm c') / ε (σ.symm c') with w603548
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    funext c
    have := congrFun h0 (σ c)
    simp only [w603548, Equiv.symm_apply_apply, Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hε c)
  have w398641 : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext w096076
  have w062250 : ∀ P ∈ w798904 ℂ (RingHom.id ℂ) τ' M, eval p' P = 0 := by
    intro P hP
    rw [w619381] at hP
    set P₁ := aeval (fun c' => C (ε (σ.symm c'))⁻¹ * X (σ.symm c')) P with hP₁
    have w282163 : ∀ z, eval (w978366 M τ' σ ε z) P₁ = 0 := by
      intro z
      rw [hP₁, w564522]
      have w573381 : (fun c' => (ε (σ.symm c'))⁻¹ * w978366 M τ' σ ε z (σ.symm c')) =
          fun c' => w304546 M τ' z c' := by
        funext c'
        simp only [w978366, Equiv.apply_symm_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (hε _), one_mul]
      rw [w573381]
      exact hP z
    have w083547 : eval p P₁ = eval p' P := by
      rw [hP₁, w564522]
      have w573381 : (fun c' => (ε (σ.symm c'))⁻¹ * p (σ.symm c')) = p' := by
        funext c'
        simp only [w603548, div_eq_mul_inv, mul_comm]
      rw [w573381]
    set P₂ := P₁.map (φ.symm : ℂ →+* ℂ) with hP₂
    have w535347 : P₂.map (φ : ℂ →+* ℂ) = P₁ := by
      rw [hP₂, MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ := by
        ext x; simp
      rw [this, map_id]
    have w072690 : P₂ ∈ w798904 ℂ (RingHom.id ℂ) τ M := by
      rw [w619381]
      have := (hiff P₂).mpr (by rw [w535347]; exact w282163)
      intro z
      exact this z
    rw [← w799057] at w072690
    have w210436 : P₁ ∈ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (w798904 L i τ M)) := by
      rw [← w535347]
      exact Ideal.mem_map_of_mem _ w072690
    have hle : Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ))
        (Ideal.map (MvPolynomial.map i) (w798904 L i τ M)) ≤
          RingHom.ker (eval p) := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro Q hQ
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [MvPolynomial.map_map, w398641, eval_map]
      exact w441061 Q (hcone ▸ hQ)
    have := hle w210436
    rw [RingHom.mem_ker, w083547] at this
    exact this
  obtain ⟨z, κ, hκ, hz⟩ := hclosed p' hp' w062250
  refine ⟨z, κ, hκ, ?_⟩
  funext c
  have h := hz (σ c)
  simp only [w603548, Equiv.symm_apply_apply] at h
  rw [div_eq_iff (hε c)] at h
  simp only [Pi.smul_apply, smul_eq_mul, w978366]
  rw [h]
  ring

end w439130.w611278
