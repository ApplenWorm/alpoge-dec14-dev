module
public import P.M85885

@[expose] public section

noncomputable section
namespace w439130.w966260.w279396
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

private theorem w413573 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
    (M : Submodule K (w007973 K n ι)) {k₁ κ k₂ : ℝ} (hk : k₁ + κ ≤ k₂) {x y : w007973 K n ι}
    (hx : x ∈ M * w271546 p (fun _ : ι => n) K 1 k₁) (hy : y ∈ w271546 p (fun _ : ι => n) K 1 κ) :
    x * y ∈ M * w271546 p (fun _ : ι => n) K 1 k₂ := by
  have hle : M * w271546 p (fun _ : ι => n) K 1 k₁ * w271546 p (fun _ : ι => n) K 1 κ ≤
      M * w271546 p (fun _ : ι => n) K 1 k₂ := by
    rw [mul_assoc]
    refine Submodule.mul_le.2 fun m hm z hz => Submodule.mul_mem_mul hm ?_
    exact (Submodule.mul_le.2 fun u hu v w573381 =>
      w606670.2 fun b hb => (w606670.1 (w294710 hu w573381) b hb).trans hk) hz
  exact hle (Submodule.mul_mem_mul hx hy)

end w439130.w966260.w279396

open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 in
theorem w439130.w966260.w279396.w361602 : w439130.w966260.w279396.w493294 := by
  intro s n k θ a κ w655704 p _ w493947 K _ _ _ α β _ _ den num σ _ _ e M E k₁ k₂ Q γ hn hcard hθ he w887421 w307765 hQ hγ hk hH
  classical
  have w681963 : Function.Injective fun x : σ => (Sum.inl (e x) : α ⊕ β) := Sum.inl_injective.comp he
  have h1 : ∀ _ : σ, 1 ≤ n := fun _ => hn
  have hsum : ∑ _l : σ, (n - 1) ≤ s * (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  have hγ' : ((a + θ : ℕ) : ℝ) * γ ≤ (((a + θ) * k : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg _)
  obtain ⟨h₀, δ, hh₀, hhom, hδ, w468990⟩ := w655704 p w493947 K σ (fun _ => n) (Q ^ (a + θ)) ((a + θ : ℕ) * γ) h1 hsum
    (pow_ne_zero _ w307765) (w595802 hQ _) hγ'
  have w640775 : w199037 p (fun _ : σ => n) K h₀ ∈ w548977 p (fun _ : σ => n) K 1 δ := w952297 h1 hhom
  have hG := w202732 (w595802 hQ _) w640775 w468990
  obtain ⟨s₀⟩ := ‹Nonempty σ›
  set B := w199037 p (fun _ : σ => n) K (X s₀ ^ (κ - δ)) with w332491
  have hB : B ∈ w271546 p (fun _ : σ => n) K 1 (κ - δ : ℕ) :=
    w606670.2 fun b hb => (w423200.1 (w952297 h1 (isHomogeneous_X_pow s₀ (κ - δ))) b hb).le
  have w781590 : ((κ - δ : ℕ) : ℝ) + δ = κ := by rw [← Nat.cast_add, Nat.sub_add_cancel hδ]
  have w425588 : (2 * ((s * (n - 1) : ℕ) : ℝ)) ≤ (θ : ℝ) - 1 := by
    have h2 : ((2 * (s * (n - 1)) + 1 : ℕ) : ℝ) ≤ θ := by
      exact_mod_cast (show 2 * (s * (n - 1)) + 1 ≤ θ by rw [← mul_assoc]; exact hθ)
    push_cast at h2 ⊢
    linarith
  let Φ : w007973 K n σ →ₗ[K] w007973 K n (α ⊕ β) :=
    (LinearMap.mulLeft K (w445050 p K n (β := β) den ^ E)).comp
      ((pull p K n fun x : σ => (Sum.inl (e x) : α ⊕ β)).toLinearMap.comp (LinearMap.mulLeft K B))
  have hΦ : Φ (w199037 p (fun _ : σ => n) K h₀) ∈ M * w271546 p _ K 1 (k₂ : ℝ) := by
    refine (Submodule.span_le (p := (M * w271546 p _ K 1 (k₂ : ℝ)).comap Φ)).2 ?_ hG
    rintro x ⟨I, hI, A, hA, rfl⟩
    have w427001 : v957260 p 1 I ≤ (θ : ℝ) - 1 := by
      push_cast at hI w425588 ⊢
      linarith
    have hBA : B * A ∈ w271546 p (fun _ : σ => n) K 1 κ := by
      have := w294710 hB hA
      rwa [w781590] at this
    have w275348 := (w887421 _ w681963).1 1 κ (B * A) hBA
    have hk' : (k₁ : ℝ) + κ ≤ k₂ := by exact_mod_cast hk
    have hmem := w413573 M hk' (hH I w427001) w275348
    show Φ (D p K I (Q ^ (a + θ)) * A) ∈ M * w271546 p _ K 1 (k₂ : ℝ)
    simp only [Φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    convert hmem using 1
    rw [map_mul, map_mul, map_mul]
    ring
  refine ⟨X s₀ ^ (κ - δ) * h₀, mul_ne_zero (pow_ne_zero _ (X_ne_zero s₀)) hh₀, ?_, ?_⟩
  · have := (isHomogeneous_X_pow s₀ (κ - δ)).mul hhom
    rwa [Nat.sub_add_cancel hδ] at this
  · rw [← (w887421 _ w681963).2.2.2.1, map_mul]
    exact hΦ
