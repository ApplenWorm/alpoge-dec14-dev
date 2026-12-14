import P.M19561
set_option autoImplicit false
noncomputable section
namespace v805736.w446365
open Matrix Complex MvPolynomial w810138 v805736.w199456

variable {g : ℕ} {W : Set (w300491 g)} {Δ : Subgroup (w467740 g)}

section w738162

variable {M : ℕ}

lemma w187181 (c : ℂ) : w543006 W Δ M 0 fun _ => c := by
  refine ⟨differentiableOn_const c, fun _ _ _ _ s _ => by simp, ‖c‖, fun τ _ => by simp⟩

lemma w306294 (k : ℕ) : w543006 W Δ M k fun _ => 0 := by
  refine ⟨differentiableOn_const 0, fun _ _ _ _ s _ => by simp, 0, fun τ _ => by simp⟩

lemma w969963 {k : ℕ} {u v : w300491 g → ℂ} (hu : w543006 W Δ M k u) (w573381 : w543006 W Δ M k v) :
    w543006 W Δ M k fun τ => u τ + v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := w573381.bdd
  refine ⟨hu.w499379.add w573381.w499379, fun τ hτ τ' hτ' s h => ?_, C₁ + C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, w573381.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ + v τ‖ ≤ ‖u τ‖ + ‖v τ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖w814753 M τ‖ ^ k + C₂ * ‖w814753 M τ‖ ^ k := add_le_add (hC₁ τ hτ) (hC₂ τ hτ)
      _ = (C₁ + C₂) * ‖w814753 M τ‖ ^ k := by ring

lemma w042044 {a b : ℕ} {u v : w300491 g → ℂ} (hu : w543006 W Δ M a u) (w573381 : w543006 W Δ M b v) :
    w543006 W Δ M (a + b) fun τ => u τ * v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := w573381.bdd
  refine ⟨hu.w499379.mul w573381.w499379, fun τ hτ τ' hτ' s h => ?_, C₁ * C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, w573381.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ * v τ‖ = ‖u τ‖ * ‖v τ‖ := norm_mul _ _
      _ ≤ (C₁ * ‖w814753 M τ‖ ^ a) * (C₂ * ‖w814753 M τ‖ ^ b) :=
        mul_le_mul (hC₁ τ hτ) (hC₂ τ hτ) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ τ hτ))
      _ = C₁ * C₂ * ‖w814753 M τ‖ ^ (a + b) := by ring

end w738162

section Line

variable {κ : Type}

def v532100 (b : κ → ℕ) (u : κ → w300491 g → ℂ) (τ : w300491 g) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (u i τ) * Polynomial.X ^ b i

lemma w700977 (b : κ → ℕ) (u : κ → w300491 g → ℂ) (τ : w300491 g) (P : MvPolynomial κ ℂ) (s : ℂ) :
    (v532100 b u τ P).eval s = eval (fun i => s ^ b i * u i τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [v532100]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp only [v532100, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

lemma w617498 {M : ℕ} {b : κ → ℕ} {u : κ → w300491 g → ℂ}
    (hu : ∀ i, w543006 W Δ M (b i) (u i)) (P : MvPolynomial κ ℂ) (k : ℕ) :
    w543006 W Δ M k fun τ => (v532100 b u τ P).coeff k := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C a =>
    rcases k with _ | k
    · have h : (fun τ => (v532100 b u τ (C a)).coeff 0) = fun _ => a := by
        funext τ
        simp [v532100]
      rw [h]
      exact w187181 a
    · have h : (fun τ => (v532100 b u τ (C a)).coeff (k + 1)) = fun _ => 0 := by
        funext τ
        simp [v532100]
      rw [h]
      exact w306294 _
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add]
    exact w969963 (hp k) (hq k)
  | mul_X p i hp =>
    have key : ∀ τ, (v532100 b u τ (p * X i)).coeff k =
        if b i ≤ k then (v532100 b u τ p).coeff (k - b i) * u i τ else 0 := by
      intro τ
      have h : v532100 b u τ (p * X i) =
          v532100 b u τ p * Polynomial.X ^ b i * Polynomial.C (u i τ) := by
        rw [map_mul]
        simp only [v532100, aeval_X]
        ring
      rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
    simp_rw [key]
    by_cases h : b i ≤ k
    · simp only [h, ↓reduceIte]
      have := w042044 (hp (k - b i)) (hu i)
      rwa [Nat.sub_add_cancel h] at this
    · simp only [h, ↓reduceIte]
      exact w306294 k

end Line

end v805736.w446365
