import Mathlib

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace w341306.w782715
theorem w553964 {Ω n : Type} [CommRing Ω] [Fintype n] [DecidableEq n] (A : Subring Ω) (g : GL n Ω) (h : ∀ i j, g.val i j ∈ A) (h' : ∀ i j, (g⁻¹).val i j ∈ A) :
    ∃ G : GL n A, G.val.map A.subtype = g.val := by
  have i : Function.Injective (A.subtype.mapMatrix (m := n)) := Matrix.map_injective A.subtype_injective
  exact ⟨⟨fun i j => ⟨_, h i j⟩, fun i j => ⟨_, h' i j⟩, i ((map_mul _ _ _).trans (g.mul_inv.trans (map_one _).symm)), i ((map_mul _ _ _).trans (g.inv_mul.trans (map_one _).symm))⟩, rfl⟩
theorem v537254 {K Ω F L ι κ : Type} [Field K] [CharZero K] [Field Ω] [Field F] [CharZero F] [Field L] [CharZero L] (j : K →+* Ω) (f : F →+* L) {x : ι → K} {y : ι → F} {τ : κ → K}
    {u₀ : MvPolynomial ι ℚ} {w : κ → MvPolynomial ι ℚ} {A : Subring Ω} (ψ : A →+* L) (hw : ∀ a, aeval x (w a) = aeval x u₀ * τ a) (u0 : aeval y u₀ ≠ 0) (w966285 : ∀ a, j (τ a) ∈ A)
    (h : ∀ P : MvPolynomial ι ℚ, ∃ h : j (aeval x P) ∈ A, ψ ⟨_, h⟩ = f (aeval y P)) {Q : Polynomial (MvPolynomial κ ℚ)} (z : A) (w702372 : aeval τ Q.leadingCoeff ≠ 0)
    (w222759 : j (aeval τ Q.leadingCoeff)⁻¹ ∈ A) (e : Q.eval₂ (j.comp (aeval τ : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom) z = 0) :
    aeval (fun a => f (aeval y (w a) / aeval y u₀)) Q.leadingCoeff ≠ 0 ∧ Q.eval₂ (aeval (fun a => f (aeval y (w a) / aeval y u₀)) : MvPolynomial κ ℚ →ₐ[ℚ] L).toRingHom (ψ z) = 0 := by
  choose m hm using h
  let φ : MvPolynomial κ ℚ →+* A := eval₂Hom (((j.comp (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom).codRestrict A m).comp C) fun a => ⟨_, w966285 a⟩
  have e1 : A.subtype.comp φ = j.comp (aeval τ : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom := ringHom_ext' (RingHom.ext_rat _ _) fun a => by simp [φ]
  have e2 : ψ.comp φ = (aeval (fun a => f (aeval y (w a) / aeval y u₀)) : MvPolynomial κ ℚ →ₐ[ℚ] L).toRingHom := ringHom_ext' (RingHom.ext_rat _ _) fun a => by
    have : (⟨_, m (w a)⟩ : A) = ⟨_, w966285 a⟩ * ⟨_, m u₀⟩ := Subtype.ext (by simp [hw, mul_comm])
    have := congrArg ψ this
    rw [map_mul, hm, hm] at this
    refine (congrArg ψ (eval₂Hom_X' _ _ a)).trans (Eq.trans ?_ (aeval_X _ a).symm)
    rw [map_div₀, this, mul_div_cancel_right₀ _ ((_root_.map_ne_zero f).2 u0)]
  refine ⟨fun o => ?_, ?_⟩
  · have : φ Q.leadingCoeff * ⟨_, w222759⟩ = 1 := Subtype.ext ((congrArg (· * _) (RingHom.congr_fun e1 _)).trans ((map_mul j _ _).symm.trans ((congrArg j (mul_inv_cancel₀ w702372)).trans (map_one j))))
    have := congrArg ψ this
    rw [map_mul, map_one, show ψ (φ Q.leadingCoeff) = 0 from (RingHom.congr_fun e2 _).trans o, zero_mul] at this
    exact zero_ne_one this
  · rw [← e2, ← Polynomial.hom_eval₂, show Q.eval₂ φ z = 0 from A.subtype_injective (by rw [Polynomial.hom_eval₂, e1, map_zero]; exact e), map_zero]
theorem mono {a c : ℕ} {H : ℝ} (h : 1 ≤ H) (l : a ≤ c) : a * H ^ a ≤ c * H ^ c := by gcongr
theorem v122109 {c : ℕ} {H : ℝ} (h : 1 ≤ H) (l : 1 ≤ c) : ((1 : ℕ) : ℝ) ≤ c * H ^ c := by simpa using one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 l) (one_le_pow₀ h)
theorem v957260 {n d : ℕ} {α : Fin n →₀ ℕ} : α ∈ Finset.finsuppAntidiag Finset.univ d ↔ α.degree = d := by simp [Finsupp.degree_eq_sum]
end w341306.w782715
