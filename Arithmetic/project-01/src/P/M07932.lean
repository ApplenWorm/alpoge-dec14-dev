import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.v973332
open Matrix MvPolynomial
variable {F G ι : Type} [Field F] [AddCommGroup G] [Fintype ι] (L : Matrix (ι × ι) ((Fin 2 → ι) × (Fin 2 → ι)) F)
def v663616 (u v : ι → F) : ι × ι → F := L *ᵥ fun p => (∏ s, u (p.1 s)) * ∏ s, v (p.2 s)
variable {L} {x : G → ι → F} (ne : ∀ a, x a ≠ 0) (add : ∀ a b, ∃ c : F, c ≠ 0 ∧ v663616 L (x a) (x b) = c • fun p => x (a + b) p.1 * x (a - b) p.2)
include ne add
theorem v089970 (Γ : Subgroup (RingAut F)) (fix : ∀ g ∈ Γ, ∀ p w, g (L p w) = L p w) (inj : ∀ a b, (∃ c : F, c ≠ 0 ∧ x a = c • x b) → a = b)
    (ex : ∀ g ∈ Γ, ∀ a, ∃ a', ∃ c : F, c ≠ 0 ∧ x a' = c • (g ∘ x a)) : ∃ _ : DistribMulAction Γ G, ∀ (g : Γ) a, ∃ c : F, (fun i => g.1 (x a i)) = c • x (g • a) := by
  choose ρ c c0 h using fun g : Γ => ex g.1 g.2
  have un : ∀ (g : Γ) a b (d : F), x b = d • (g.1 ∘ x a) → ρ g a = b := fun g a b d e => by
    have d0 : d ≠ 0 := fun z => ne b (by rw [e, z, zero_smul])
    exact inj _ _ ⟨c g a * d⁻¹, mul_ne_zero (c0 g a) (inv_ne_zero d0), by rw [h, e, smul_smul, inv_mul_cancel_right₀ d0]⟩
  have ad : ∀ g a b, ρ g (a + b) = ρ g a + ρ g b := fun g a b => by
    obtain ⟨r, -, p⟩ := add a b
    obtain ⟨s, s0, q⟩ := add (ρ g a) (ρ g b)
    obtain ⟨k, n⟩ := Function.ne_iff.1 (ne (ρ g a - ρ g b))
    refine un g _ _ ((s * x (ρ g a - ρ g b) k)⁻¹ * (c g a ^ 2 * c g b ^ 2 * g.1 r * g.1 (x (a - b) k))) (_root_.funext fun i => ?_)
    have w : v663616 L (x (ρ g a)) (x (ρ g b)) (i, k) = c g a ^ 2 * c g b ^ 2 * g.1 (v663616 L (x a) (x b) (i, k)) := by
      simp only [v663616, h, mulVec, dotProduct, map_sum, map_mul, fix g.1 g.2, Finset.mul_sum, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [p, q] at w
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Function.comp_apply] at w ⊢
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero s0 n)]
    linear_combination w
  exact ⟨{ smul := ρ
           one_smul := fun a => un 1 a a 1 (one_smul _ _).symm
           mul_smul := fun g g' a => un _ a (ρ g (ρ g' a)) (c g (ρ g' a) * g.1 (c g' a)) ((h _ _).trans (_root_.funext fun i => by simp [h g' a, mul_assoc]))
           smul_zero := fun g => map_zero (AddMonoidHom.mk' (ρ g) (ad g))
           smul_add := ad }, fun g a => ⟨(c g a)⁻¹, ((inv_smul_eq_iff₀ (c0 g a)).2 (h g a)).symm⟩⟩
theorem w727006 (a₀ : G × G) : ∃ (p : ι → MvPolynomial (Σ _ : Fin 2, ι) F) (d : Fin 2 →₀ ℕ), (∀ k, IsWeightedHomogeneous (fun s : Σ _ : Fin 2, ι => Finsupp.single s.1 1) (p k) d) ∧
    (fun k => eval₂ (RingHom.id F) (fun s => x (![a₀.1, a₀.2] s.1) s.2) (p k)) ≠ 0 ∧
      ∀ a : G × G, ∃ c : F, (fun k => eval₂ (RingHom.id F) (fun s => x (![a.1, a.2] s.1) s.2) (p k)) = c • x (a.1 - a.2) := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 (ne (a₀.1 + a₀.2))
  choose c c0 h using add
  have e : ∀ a : G × G, (fun k => eval₂ (RingHom.id F) (fun s : Σ _ : Fin 2, ι => x (![a.1, a.2] s.1) s.2) (∑ w, C (L (i, k) w) * ((∏ s, X ⟨0, w.1 s⟩) * ∏ s, X ⟨1, w.2 s⟩))) =
      (c a.1 a.2 * x (a.1 + a.2) i) • x (a.1 - a.2) := fun a => _root_.funext fun k => by
    simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod, eval₂_X]
    exact (congrFun (h a.1 a.2) (i, k)).trans (mul_assoc _ _ _).symm
  exact ⟨_, ∑ _ : Fin 2, .single 0 1 + ∑ _ : Fin 2, .single 1 1, fun k => .sum _ _ _ fun w _ => .C_mul (.mul (.prod _ _ _ fun s _ => isWeightedHomogeneous_X F _ _)
    (.prod _ _ _ fun s _ => isWeightedHomogeneous_X F _ _)) _, (e a₀).trans_ne (smul_ne_zero (mul_ne_zero (c0 _ _) n) (ne _)), fun a => ⟨_, e a⟩⟩
omit ne add
theorem w663527 {e : ℕ} (q : (Fin e → ι) → F) (i : ι) : ∃ q' : (Fin (e + 1) → ι) → F, ∀ y : ι → F, (q' ⬝ᵥ fun w => ∏ s, y (w s)) = y i * (q ⬝ᵥ fun w => ∏ s, y (w s)) := by
  classical
  refine ⟨fun w => if w 0 = i then q (Fin.tail w) else 0, fun y => ?_⟩
  rw [dotProduct, dotProduct, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by simp [Fin.consEquiv, Fin.prod_univ_succ, mul_left_comm]
theorem v489398 (p : MvPolynomial ι F) (j : ι) : ∃ (e : ℕ) (q : (Fin e → ι) → F), ∀ y : ι → F, ((q ⬝ᵥ fun w => ∏ s, y (w s)) ≠ 0 → y j ≠ 0) ∧
    ∀ t, y j ≠ 0 → (∀ i, y i = y j * t i) → ((q ⬝ᵥ fun w => ∏ s, y (w s)) ≠ 0 ↔ eval t p ≠ 0) := by
  have key : ∃ e₀, ∀ e ≥ e₀, ∃ q : (Fin e → ι) → F, ∀ y, y j = 1 → (q ⬝ᵥ fun w => ∏ s, y (w s)) = eval y p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, fun e l => ?_⟩
      induction e, l using Nat.le_induction with
      | base => exact ⟨fun _ => a, fun y _ => by simp [dotProduct]⟩
      | succ e _ ih => exact ih.elim fun q h => (w663527 q j).imp fun _ k y o => by rw [k, o, one_mul, h y o]
    | add p p' a b =>
      obtain ⟨e, a⟩ := a
      obtain ⟨e', b⟩ := b
      exact ⟨max e e', fun n l => (a n (le_of_max_le_left l)).elim fun q h => (b n (le_of_max_le_right l)).elim fun q' h' => ⟨q + q', fun y o => by rw [add_dotProduct, h y o, h' y o, map_add]⟩⟩
    | mul_X p i a =>
      obtain ⟨e, a⟩ := a
      refine ⟨e + 1, fun n l => ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt l)
      exact (a n (Nat.le_of_succ_le_succ l)).elim fun q h => (w663527 q i).imp fun _ k y o => by rw [k, h y o, map_mul, eval_X, mul_comm]
  obtain ⟨e, h⟩ := key
  obtain ⟨q, h⟩ := h e le_rfl
  obtain ⟨q', k⟩ := w663527 q j
  refine ⟨_, q', fun y => ⟨fun n => left_ne_zero_of_mul (k y ▸ n), fun t n u => ?_⟩⟩
  have w : (fun w : Fin e → ι => ∏ s, y (w s)) = y j ^ e • fun w => ∏ s, t (w s) := _root_.funext fun w => by
    rw [Finset.prod_congr rfl fun s _ => u (w s), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rfl
  rw [k, w, dotProduct_smul, h t (mul_left_cancel₀ n ((u j).symm.trans (mul_one _).symm)), smul_eq_mul, mul_ne_zero_iff_left n, mul_ne_zero_iff_left (pow_ne_zero e n)]
end w249175.P.v973332
