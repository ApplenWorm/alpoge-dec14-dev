import P.M64320
import P.M77392
import P.M26085
import P.M32523

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w891328.w710869
open w581521 w581521.w063846 MvPolynomial K
open w964983.P (w733844 w893910 w963817 w099627 w350410)
variable {κ μ ι : Type} {N k j e b : ℕ}

theorem v804236 {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, w228282.w145791 (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]
theorem w514368 (𝒯 : Finset (Finset κ)) (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) : w011396 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • w011396 𝒯 j x v := by
  ext ⟨p, i | a⟩ <;> simp only [w011396, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem w606434 (Ψ : MvPolynomial (κ ⊕ Option μ) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : μ → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp
section
variable {D : w063846} {u : w295602 D.n ℝ → Fin N → μ → ℂ} {α β : w473129 D.n} {p q r : Fin N} (cn : w964983.w731612) (a : w323984 D.L D.y₀ β)
include cn a
theorem w873907 (h : w737117 D k u α p q) (h' : w737117 D k u β q r) : w737117 D k u (α * β) p r := fun y m => by
  rw [w963817, h _ (w893910 a m), h' y m, w099627, (w733844 cn a m).2.1, smul_smul, mul_pow]
theorem w345414 (i : Function.Injective (u D.y₀)) (h : w737117 D k u β p q) (h' : w737117 D k u β p r) : q = r :=
  i (smul_right_injective _ (pow_ne_zero k (w733844 cn a w350410).1) ((h _ w350410).symm.trans (h' _ w350410)))
theorem w764554 (h : w737117 D k u β⁻¹ p q) : w737117 D k u β q p := fun y m => by
  have e := h _ (w893910 a m)
  rw [← w963817, inv_mul_cancel, w964983.P.v834731] at e
  rw [e, smul_smul, ← mul_pow, mul_comm, ← (w733844 cn a m).2.1, ← w099627, inv_mul_cancel, show w964983.v930430 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    w964983.P.w827375 cn m, one_pow, one_smul]
omit a in
theorem w129485 : w737117 D k u 1 p p := fun y m => by
  rw [w964983.P.v834731, show w964983.v930430 D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, w964983.P.w827375 cn m, one_pow, one_smul]
end
variable {r m : ℕ} (B : w524132 b) (l : r + j + N + m ≤ b) {Y : Set (Fin r → ℂ)} (d : w671894 b (· ∈ Y))
include B l d
theorem w424872 (𝒯 : Finset (Finset (Fin r))) {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (h : v071449 b Φ) :
    w671894 (A 1 b) fun z : {p // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
      ∀ p : {p // {p} ∈ 𝒯}, (∀ i, z (p, .inl i) = c * (x p ^ j * x i)) ∧ ∀ a, z (p, .inr a) = c * (x p * v a) := by
  have : w219439 (w407511 B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : w219439 (w407511 B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : w219439 (w407511 B) j 0 := ⟨by change _ ≤ b; omega⟩
  have := (w673381.v376620 (s := w407511 B) d).comp
  have := v921748.w130823 (s := w407511 B) h
  exact w078961 B
theorem w961920 : w671894 (A 1 b) fun c : w463224 (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ => ∀ x : Fin r → ℂ, x ∈ Y → ∃ u : Fin N → Fin m → ℂ,
    (∀ p q, u p = u q → p = q) ∧ ∀ (s : ℂ) (w : Fin r ⊕ Option (Fin m) → ℂ), s ≠ 0 → (∀ i, w (.inl i) = s * x i) →
      eval w (w855738 c) = ∏ q, (w (.inr none) - ∑ a, w (.inr (some a)) * (s ^ j * u q a)) := by
  have : w219439 (w407511 B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : w219439 (w407511 B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : w219439 (w407511 B) j 0 := ⟨by change _ ≤ b; omega⟩
  have : w219439 (w407511 B) N 0 := ⟨by change _ ≤ b; omega⟩
  have := (w673381.v376620 (s := w407511 B) d).comp
  exact w078961 B
end w399838.w891328.w710869
