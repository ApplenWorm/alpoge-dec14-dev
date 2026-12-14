module
public import P.M98144

@[expose] public section

noncomputable section
namespace w387988.w607049
open Module

theorem w044357 {K : Type} [Field K] {n m : ℕ} (N : Submodule K (Fin n → K))
    (e : Fin m → Fin n → K) (σ : Fin m → Fin n) (he : ∀ s, e s ∈ N)
    (w755944 : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (w477261 : ∀ v ∈ N, v = ∑ s, v (σ s) • e s) : finrank K N = m := by
  let f : N →ₗ[K] (Fin m → K) := (LinearMap.funLeft K K σ).comp N.subtype
  have hinj : Function.Injective f := by
    intro v w h
    have h' : ∀ s, (v : Fin n → K) (σ s) = (w : Fin n → K) (σ s) := fun s => congrFun h s
    apply Subtype.ext
    rw [w477261 v v.2, w477261 w w.2]
    simp only [h']
  have hsurj : Function.Surjective f := by
    intro c
    refine ⟨⟨∑ s, c s • e s, N.sum_mem fun s _ => N.smul_mem _ (he s)⟩, ?_⟩
    funext s'
    simp [f, LinearMap.funLeft_apply, Finset.sum_apply, w755944]
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
  {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} {ω : w352902 ρ} {Z : v963597 k r}

namespace v963597

theorem w199185 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (w775088 : ∀ I, Z.v455516 ω I₀ I = (Matrix.of fun i p => Z.v489398 ω (I i) (δ p)).det)
    (w107972 : ∀ a p, Z.v489398 ω a (δ p) = Z.v455516 ω I₀ (Function.update I₀ p a)) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (he : ∀ s a q, ∑ p, e s p * δ p (Z.v489398 ω a (δ q)) = 0)
    (w755944 : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (w477261 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.v489398 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s) :
    finrank Z.K ↥(⨅ I, LinearMap.ker (w288557 (Z.v455516 ω I₀ I))) = m := by
  set M := ⨅ I, LinearMap.ker (w288557 (Z.v455516 ω I₀ I)) with hM
  set N := w536540 (fun p => δ p) fun w564880 : Fin ω.g × Fin Z.n =>
    Z.v489398 ω w564880.1 (δ w564880.2) with hN
  have w000881 : ∀ (X : Derivation ℚ Z.K Z.K) y, X y = ∑ p, δ.equivFun X p * δ p y := by
    intro X y
    rw [← w356308 y X]
    conv_lhs => rw [← δ.sum_equivFun X]
    simp only [map_sum, map_smul, w356308, smul_eq_mul]
  have hmem : ∀ X, X ∈ M ↔ δ.equivFun X ∈ N := by
    intro X
    rw [hM, Submodule.mem_iInf]
    simp only [LinearMap.mem_ker, w356308]
    rw [w035462 (δ := ⇑δ) w775088 w107972 X, hN, w578533, Prod.forall]
    simp only [w000881 X]
  have w428092 : M.map (δ.equivFun : Derivation ℚ Z.K Z.K →ₗ[Z.K] (Fin Z.n → Z.K)) = N := by
    ext u
    rw [Submodule.mem_map_equiv, hmem, LinearEquiv.apply_symm_apply]
  rw [← LinearEquiv.finrank_map_eq δ.equivFun M, w428092]
  exact w044357 N e σ (fun s => w578533.2 fun w564880 => he s w564880.1 w564880.2)
    w755944 fun u hu => w477261 u fun a q => w578533.1 hu (a, q)

end v963597

end w387988.w607049
