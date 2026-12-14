import P.M76195

namespace w277889

open Complex MvPolynomial

private theorem w854048 {τ ρ : Type} [Fintype τ] [Fintype ρ] {e D : ℕ} (hD : Fintype.card τ * e ≤ D)
    (hρ : Fintype.card ρ < (e + 1) ^ Fintype.card τ) (T : MvPolynomial (Option τ) ℂ →ₗ[ℂ] (ρ → ℂ)) :
    ∃ P, P ≠ 0 ∧ P.IsHomogeneous D ∧ T P = 0 := by
  classical
  let ex : (τ → Fin (e + 1)) → Option τ →₀ ℕ := fun m =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim (D - ∑ j, (m j : ℕ)) fun j => m j
  have inj : Function.Injective ex := fun m m' h => funext fun j => Fin.ext (DFunLike.congr_fun h (some j))
  have deg : ∀ m, (ex m).degree = D := fun m => by
    have : ∑ j, (m j : ℕ) ≤ D := (Finset.sum_le_card_nsmul _ _ e fun j _ => (m j).is_le).trans hD
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel this
  let Φ := Fintype.linearCombination ℂ fun m => (monomial (ex m) 1 : MvPolynomial (Option τ) ℂ)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T ∘ₗ Φ) (by simpa using hρ))
  refine ⟨Φ c, fun h => c0 (funext fun m => ?_), ?_, hc⟩
  · simpa [Φ, Fintype.linearCombination_apply, coeff_sum, coeff_monomial, inj.eq_iff] using
      congrArg (fun P => P.coeff (ex m)) h
  · rw [Fintype.linearCombination_apply]
    exact IsHomogeneous.sum _ _ _ fun m _ =>
      (homogeneousSubmodule _ ℂ D).smul_mem _ (isHomogeneous_monomial _ (deg m))

private theorem w731278 {B g n e : ℕ} (hg : g ≤ B) (hn : n ≤ B) (he : B * (B ^ 2 * (B + 1) + 1) ^ B < e) :
    n * (B ^ 2 * ((B + 1) * e) + 1) ^ g < (e + 1) ^ (g + 1) := by
  have e0 : 0 < e := he.trans_le' (Nat.zero_le _)
  calc n * (B ^ 2 * ((B + 1) * e) + 1) ^ g ≤ B * ((B ^ 2 * (B + 1) + 1) * e) ^ g := by
        gcongr
        nlinarith
    _ ≤ B * (B ^ 2 * (B + 1) + 1) ^ B * e ^ g := by
        rw [mul_pow, ← mul_assoc]
        gcongr
    _ < e * e ^ g := by gcongr
    _ ≤ (e + 1) ^ (g + 1) := by
        rw [← pow_succ']
        gcongr
        exact e.le_succ

theorem w307082 : w761936 := by
  classical
  intro σ ι S _ _ _ B Y L
  let l : Option (Option σ) → MvPolynomial ι ℂ := fun o => ∑ i, C (L (Pi.single i 1) o) * X i
  have hl : ∀ o, (l o).IsHomogeneous 1 := fun o =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have hL : ∀ p, (fun o => eval p (l o)) = L p := fun p => funext fun o => by
    conv_rhs => rw [pi_eq_sum_univ' p]
    simp [l, mul_comm]
  let T : MvPolynomial (Option (Option σ)) ℂ →ₗ[ℂ] (S × (σ → Fin (B ^ 2 * w742928 B + 1)) → ℂ) :=
    LinearMap.pi fun r => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j => (r.2 j : ℕ)) ∘ₗ
      (aeval (Y.w930249 r.1)).toLinearMap ∘ₗ (aeval l).toLinearMap
  obtain ⟨P, P0, hP, hT⟩ := w854048 (e := B * (B ^ 2 * (B + 1) + 1) ^ B + 1) (D := w742928 B)
    (Nat.mul_le_mul_right _ (by simpa using Y.w455934))
    (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
      exact w731278 Y.w455934 Y.w323271 (Nat.lt_succ_self _)) T
  refine ⟨P, P0, hP, fun p hp => ?_⟩
  have h := Y.w712243 (P := aeval l P) (k := w742928 B) (by simpa using hP.aeval l hl)
    (fun s d hd => by
      have := congrFun hT (s, fun j => ⟨d j, Nat.lt_succ_of_le ((Finsupp.le_degree j d).trans hd)⟩)
      simpa [T] using this) p hp
  rwa [← coe_aeval_eq_eval, RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval, ← RingHom.coe_coe, coe_aeval_eq_eval,
    show (fun o => aeval p (l o)) = L p from hL p] at h

end w277889
