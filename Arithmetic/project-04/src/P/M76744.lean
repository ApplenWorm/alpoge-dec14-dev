module
public import P.M59205

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups


private lemma w384233 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have w557112 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, w557112, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma w722085 {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private def w192835 (p : ℕ) (g : SL(2, ℤ)) : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0} where
  toFun b := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, w384233 g b.2⟩
  invFun b := ⟨(g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b.1, w384233 g⁻¹ b.2⟩
  left_inv b := Subtype.ext (by simp only [← w722085, inv_mul_cancel]; simp)
  right_inv b := Subtype.ext (by simp only [← w722085, mul_inv_cancel]; simp)

theorem w108503 (hT : w434199) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {τ₀ : ℍ} (hj : IsIntegral ℤ (w949631 τ₀)) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) :
    IsIntegral ℤ ((w258430 k p : ℂ) * w709496 k p v τ₀) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  classical
  let F : {b : Fin 2 → ZMod p // b ≠ 0} → ℍ → ℂ :=
    fun b τ => (w258430 k p : ℂ) * w709496 k p b.1 τ
  have hE := fun b : {b : Fin 2 → ZMod p // b ≠ 0} => hT.w596854 k p b.1 b.2
  have w063764 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {b : Fin 2 → ZMod p // b ≠ 0},
      ∀ i τ, F i (γ • τ) = F (e i) τ := by
    intro γ
    refine ⟨(w192835 p γ).symm, fun i τ => ?_⟩
    have hi : (γ.1.map ((↑) : ℤ → ZMod p)).mulVec (((w192835 p γ).symm i).1) = i.1 :=
      congrArg Subtype.val ((w192835 p γ).apply_symm_apply i)
    simp only [F]
    rw [← hT.w958072 k p γ ((w192835 p γ).symm i).1 τ, hi]
  exact w350029 hT.w816061 F p (fun b => (hE b).choose) w063764
    (fun b => (hE b).choose_spec.1) (fun b => (hE b).choose_spec.2) hj ⟨v, w573381⟩

theorem w499350 (hT : w434199) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) {l : ℕ} (hl : l.Prime)
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (w807303 : w891620 A τ₀ τ₀) (k : Fin 3)
    (v : Fin 2 → ZMod p) (w573381 : v ≠ 0) (x : M) (hx : ιM x = w258430 k p * w709496 k p v τ₀) :
    w'.valuation M x ≤ 1 := by
  have hC : IsIntegral ℤ (ιM.toIntAlgHom x) := by
    rw [RingHom.toIntAlgHom_apply, hx]
    exact w108503 hT k p (w406443 hT hl hA w807303) w573381
  have hxi : IsIntegral ℤ x := (isIntegral_algHom_iff _ ιM.injective).1 hC
  exact w'.valuation_le_one (K := M) (⟨x, hxi⟩ : 𝓞 M)

end w387988
