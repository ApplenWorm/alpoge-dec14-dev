import Mathlib

namespace w277889

open MvPolynomial Module

theorem w310208 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {r : ℕ} (h : P.IsHomogeneous r)
    (c : ℂ) (x : σ → ℂ) : eval (c • x) P = c ^ r * eval x P := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  have : ∑ i, d i = r := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h (mem_support_iff.1 m)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem w126808 {α β : Type} [Fintype α] [Fintype β] (π : (α → ℂ) →ₗ[ℂ] (β → ℂ)) {V : Set (α → ℂ)}
    (hV : IsClosed V) (hs : ∀ (c : ℂ), ∀ x ∈ V, c • x ∈ V) (hk : ∀ x ∈ V, π x = 0 → x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ V, ‖x‖ ≤ C * ‖π x‖ := by
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere 0 1).inter_left hV).exists_forall_le' (a := 0)
    π.continuous_of_finiteDimensional.norm.continuousOn fun x m => norm_pos_iff.2 fun z => by
      simpa [hk x m.1 z] using m.2
  refine ⟨c⁻¹, by positivity, fun x m => ?_⟩
  rcases eq_or_ne x 0 with rfl | z
  · simp
  have n : 0 < ‖x‖ := norm_pos_iff.2 z
  have := hc _ ⟨hs (‖x‖⁻¹ : ℝ) x m, by simp [norm_smul, n.ne']⟩
  rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, le_inv_mul_iff₀ n] at this
  rwa [le_inv_mul_iff₀ c0, mul_comm]

theorem w704754 {σ : Type} [Fintype σ] {n r : ℕ} (M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (σ → ℂ))
    (hM : Function.Surjective M) {P : MvPolynomial σ ℂ} (P0 : P ≠ 0) (h : P.IsHomogeneous r)
    {S : Submodule ℂ (Fin (n + 1) → ℂ)} (hS : S ≠ ⊤) :
    ∃ (π : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (C : ℝ), 0 ≤ C ∧ (∀ x ∈ S, π x = 0 → x = 0) ∧
      ∀ x, eval (M x) P = 0 → ‖x‖ ≤ C * ‖π x‖ := by
  have cl : IsClosed {x | eval (M x) P = 0} :=
    isClosed_eq (P.continuous_eval.comp M.continuous_of_finiteDimensional) continuous_const
  obtain ⟨a, a₁, a₂⟩ : ∃ a, eval (M a) P ≠ 0 ∧ a ∉ S := by
    by_contra! k
    obtain ⟨b, hb⟩ : ∃ b, eval b P ≠ 0 := by
      by_contra! z
      exact P0 (MvPolynomial.funext fun b => by simp [z b])
    obtain ⟨b, rfl⟩ := hM b
    exact hS (S.eq_top_of_nonempty_interior' ⟨b, interior_maximal k cl.isOpen_compl hb⟩)
  have a0 : a ≠ 0 := fun z => a₂ (z ▸ S.zero_mem)
  have e : ((Fin (n + 1) → ℂ) ⧸ ℂ ∙ a) ≃ₗ[ℂ] (Fin n → ℂ) := .ofFinrankEq _ _ (by
    simp [Submodule.finrank_quotient, finrank_span_singleton a0])
  have k : ∀ x, (e.toLinearMap ∘ₗ (ℂ ∙ a).mkQ) x = 0 → ∃ c : ℂ, c • a = x := fun x z => by
    simpa [Submodule.mem_span_singleton] using z
  obtain ⟨C, C0, hC⟩ := w126808 (e.toLinearMap ∘ₗ (ℂ ∙ a).mkQ) cl
    (fun c x (m : _ = _) => show _ = _ by rw [map_smul, w310208 h, m, mul_zero])
    fun x (m : _ = _) z => by
      obtain ⟨c, rfl⟩ := k x z
      rw [map_smul, w310208 h] at m
      rw [pow_eq_zero_iff'.1 ((mul_eq_zero.1 m).resolve_right a₁) |>.1, zero_smul]
  refine ⟨_, C, C0, fun x m z => ?_, hC⟩
  obtain ⟨c, rfl⟩ := k x z
  exact smul_eq_zero_of_left (by_contra fun o => a₂ ((S.smul_mem_iff o).1 m)) a

theorem w381583 {κ τ E : Type} [Fintype κ] [Fintype τ] [AddCommGroup E] [Module ℂ E]
    (hτ : Fintype.card τ = finrank ℂ E) {T : Set (κ → ℂ)} {A : E →ₗ[ℂ] (κ → ℂ)} (hA : Function.Injective A) {r : ℕ}
    (dep : ∀ L : (κ → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ P : MvPolynomial (Option τ) ℂ, P ≠ 0 ∧ P.IsHomogeneous r ∧
      ∀ p ∈ T, eval (L p) P = 0) :
    ∃ (w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)) (C : ℝ), Function.Injective (w ∘ₗ A) ∧ ∀ p ∈ T, ‖p‖ ≤ C * ‖w p‖ := by
  have : FiniteDimensional ℂ E := .of_injective A hA
  have key : ∀ n, Fintype.card τ ≤ n → ∀ (L : (κ → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (C : ℝ), 0 ≤ C →
      Function.Injective (L ∘ₗ A) → (∀ p ∈ T, ‖p‖ ≤ C * ‖L p‖) →
      ∃ (w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)) (C : ℝ), Function.Injective (w ∘ₗ A) ∧ ∀ p ∈ T, ‖p‖ ≤ C * ‖w p‖ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro L C C0 i b
      have e : (Fin (Fintype.card τ) → ℂ) ≃ₗ[ℂ] (τ → ℂ) := .ofFinrankEq _ _ (by simp)
      obtain ⟨D, -, hD⟩ := w126808 e.toLinearMap isClosed_univ (fun _ _ _ => trivial)
        fun x _ => e.map_eq_zero_iff.1
      refine ⟨e.toLinearMap ∘ₗ L, C * D, ?_, fun p m => ?_⟩
      · rw [LinearMap.comp_assoc, LinearMap.coe_comp]
        exact e.injective.comp i
      · rw [mul_assoc, LinearMap.comp_apply]
        exact (b p m).trans (mul_le_mul_of_nonneg_left (hD _ trivial) C0)
    | succ n hn ih =>
      intro L C C0 i b
      obtain ⟨ι⟩ : Nonempty (Option τ ↪ Fin (n + 1)) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
      obtain ⟨P, P0, h, z⟩ := dep (LinearMap.funLeft ℂ ℂ ι ∘ₗ L)
      obtain ⟨π, D, w109557, k, hD⟩ := w704754 _ (LinearMap.funLeft_surjective_of_injective ℂ ℂ ι ι.injective)
        P0 h (S := LinearMap.range (L ∘ₗ A)) fun o => by
          have := LinearMap.finrank_range_le (L ∘ₗ A)
          rw [o, finrank_top, finrank_fin_fun] at this
          omega
      refine ih (π ∘ₗ L) (C * D) (mul_nonneg C0 w109557) ((injective_iff_map_eq_zero _).2 fun x o => ?_) fun p m => ?_
      · exact (map_eq_zero_iff _ i).1 (k _ ⟨x, rfl⟩ o)
      · rw [mul_assoc, LinearMap.comp_apply]
        exact (b p m).trans (mul_le_mul_of_nonneg_left (hD (L p) (z p m)) C0)
  have e : (κ → ℂ) ≃ₗ[ℂ] (Fin (Fintype.card κ) → ℂ) := .ofFinrankEq _ _ (by simp)
  obtain ⟨D, w109557, hD⟩ := w126808 e.toLinearMap isClosed_univ (fun _ _ _ => trivial)
    fun x _ => e.map_eq_zero_iff.1
  exact key _ (by simpa [hτ] using LinearMap.finrank_le_finrank_of_injective hA) e.toLinearMap D w109557
    (by rw [LinearMap.coe_comp]; exact e.injective.comp hA) fun p _ => hD p trivial

end w277889
