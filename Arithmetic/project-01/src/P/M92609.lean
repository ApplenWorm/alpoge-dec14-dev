import Mathlib
set_option autoImplicit false
noncomputable section
namespace w341306.w303645

variable {K M N P : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  [AddCommMonoid P] [Module K P] {p q m : ℕ}

theorem w368697 (ω : M [⋀^Fin p]→ₗ[K] N) (v : Fin q → M) (t : Fin p → Fin q → K) :
    (p.factorial : K) • ω (fun a => ∑ i, t a i • v i) =
      ∑ I : Fin p → Fin q, (Matrix.of fun a b => t a (I b)).det • ω fun b => v (I b) := by
  have h1 : ω (fun a => ∑ i, t a i • v i) = ∑ I : Fin p → Fin q, (∏ a, t a (I a)) • ω fun b => v (I b) := by
    have h := ω.toMultilinearMap.map_sum (fun a i => t a i • v i)
    refine h.trans (Finset.sum_congr rfl fun I _ => ?_)
    exact ω.map_smul_univ (fun a => t a (I a)) fun b => v (I b)
  have h2 : ∀ σ : Equiv.Perm (Fin p), ∑ I : Fin p → Fin q,
      ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) * ∏ b, t (σ b) (I b)) • ω (fun b => v (I b)) =
        ∑ I : Fin p → Fin q, (∏ a, t a (I a)) • ω fun b => v (I b) := by
    intro σ
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun J => ?_
    have e1 : ∏ b, t (σ b) (J (σ b)) = ∏ a, t a (J a) := Equiv.prod_comp σ fun a => t a (J a)
    have e2 : ω (fun b => v (J (σ b))) = Equiv.Perm.sign σ • ω fun b => v (J b) := ω.map_perm (fun b => v (J b)) σ
    show _ = (_ * ∏ b, t (σ b) (J (σ b))) • ω (fun b => v (J (σ b)))
    rw [e1, e2]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun σ _ => h2 σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, h1, Nat.cast_smul_eq_nsmul]

theorem v891008 [CharZero K] (ω : M [⋀^Fin p]→ₗ[K] N) (μ : MultilinearMap K (fun _ : Fin m => N) P) (x : Fin p → M)
    (y : Fin q → M) (z : Fin q → K) (t : Fin p → Fin q → K) (hx : ∀ a, x a = ∑ i, t a i • (z i)⁻¹ • y i) (f : K) :
    f • μ (fun _ => ω x) = ∑ r : Fin m → Fin p → Fin q,
      ((f * ∏ e, ((Matrix.of fun a b => t a (r e b)).det * (p.factorial : K)⁻¹)) / ∏ e, ∏ i, z (r e i)) •
        μ fun e => ω fun i => y (r e i) := by
  have hp : (p.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 p.factorial_ne_zero
  have h : ω x = ∑ I : Fin p → Fin q,
      ((Matrix.of fun a b => t a (I b)).det * (p.factorial : K)⁻¹ * (∏ i, z (I i))⁻¹) • ω fun i => y (I i) := by
    have h := w368697 ω (fun i => (z i)⁻¹ • y i) t
    rw [← funext hx, ← eq_inv_smul_iff₀ hp, Finset.smul_sum] at h
    refine h.trans (Finset.sum_congr rfl fun I _ => ?_)
    rw [ω.map_smul_univ (fun b => (z (I b))⁻¹) fun b => y (I b), smul_smul, smul_smul, Finset.prod_inv_distrib]
    congr 1
    ring
  rw [h, μ.map_sum (fun (_ : Fin m) (I : Fin p → Fin q) =>
    ((Matrix.of fun a b => t a (I b)).det * (p.factorial : K)⁻¹ * (∏ i, z (I i))⁻¹) • ω fun i => y (I i)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [μ.map_smul_univ, smul_smul, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv, mul_assoc]

theorem omega {k : Type} [Field k] [Algebra k K] (τ : K) (z t : Fin q → K)
    (h : ∀ D : Derivation k K K, D τ = ∑ i, t i * (D (z i) / z i)) :
    KaehlerDifferential.D k K τ = ∑ i, t i • (z i)⁻¹ • KaehlerDifferential.D k K (z i) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have e := h (φ.compDer (KaehlerDifferential.D k K))
  rw [map_sub, map_sum, sub_eq_zero]
  refine Eq.trans e (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]
  rfl

theorem v616541 (O : ValuationSubring K) (f ρ u : K) (d : Fin m → K) (hu : u ∈ O) (hf : f * ρ ^ m ∈ O)
    (hd : ∀ e, O.valuation (d e) ≤ O.valuation ρ) : f * ∏ e, (d e * u) ∈ O := by
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  refine mul_mem ?_ (prod_mem fun _ _ => hu)
  rw [← O.valuation_le_one_iff] at hf ⊢
  refine le_trans ?_ hf
  rw [map_mul, map_mul, map_prod, map_pow]
  refine mul_le_mul_right ?_ _
  simpa using Finset.prod_le_pow_card Finset.univ (fun e => O.valuation (d e)) _ fun e _ => hd e

end w341306.w303645
