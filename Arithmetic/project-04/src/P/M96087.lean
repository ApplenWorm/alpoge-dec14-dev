import P.M32806
import P.M93094

set_option autoImplicit false
noncomputable section
namespace w803620.w449964
open MvPowerSeries Set

section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {τ : F →ₐ[k] MvPowerSeries σ F}

theorem w516983 {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : v762676 τ u c ∈ w380327 τ U := by
  refine ⟨Fintype.card ι, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact h _
  · exact ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * map (algebraMap F K) (τ (c i))).symm

theorem w370546 {U U' : Submodule k K} {s s' : MvPowerSeries σ K} (h : s ∈ w380327 τ (U : Set K)) (h' : s' ∈ w380327 τ (U' : Set K)) :
    s * s' ∈ w380327 τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨n', u', c', hu', rfl⟩ := h'
  have e : v762676 τ u c * v762676 τ u' c' = v762676 τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [v762676, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact w516983 _ _ fun p => Submodule.mul_mem_mul (hu ⟨_, rfl⟩) (hu' ⟨_, rfl⟩)

theorem w009431 : (1 : MvPowerSeries σ K) ∈ w380327 τ ((1 : Submodule k K) : Set K) := by
  have e : (1 : MvPowerSeries σ K) = v762676 τ (fun _ : Unit => (1 : K)) fun _ => 1 := by simp [v762676]
  rw [e]
  exact w516983 _ _ fun _ => Submodule.one_le.1 le_rfl

theorem w302275 {ι : Type} (T : Finset ι) {U : Submodule k K} {s : ι → MvPowerSeries σ K} (h : ∀ i, s i ∈ w380327 τ (U : Set K)) :
    ∏ i ∈ T, s i ∈ w380327 τ ((U ^ T.card :) : Set K) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, pow_zero]; exact w009431
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']; exact w370546 (h a) ih

theorem w131162 [Fintype σ] [DecidableEq σ] {t : σ → F} {D : σ → Derivation k F F} (T : w169058 t D τ) {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) (i : σ) (α : σ →₀ ℕ) :
    coeff α (v762676 τ u fun j => D i (c j)) = (α i + 1) * coeff (α + Finsupp.single i 1) (v762676 τ u c) := by
  simp only [v762676, map_sum, coeff_C_mul, coeff_map, T.w107538, Finset.mul_sum, map_mul, map_add, map_natCast, map_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end

theorem w049549 {K ι : Type} [Field K] {q : ℕ} (T : Finset ι) {s : ι → MvPowerSeries (Fin q) K} {γ : ι → Fin q →₀ ℕ} (h : ∀ i, w813283 (s i) (γ i)) :
    w813283 (∏ i ∈ T, s i) (∑ i ∈ T, γ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact w881717
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (h a).mul ih

theorem w938558 : w803620.w920300 := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U T _
  haveI := w684624 k K
  have low : IsLowerSet (w047340 τ (U : Set K)) := by
    refine v388482 ?_
    rintro γ i ⟨_, ⟨n, u, c, hu, rfl⟩, h⟩
    exact ⟨_, ⟨n, u, fun j => D i (c j), hu, rfl⟩, w813283.w107538 h (w131162 T u c i)⟩
  refine ⟨low, fun s hs h0 => ?_, fun B N hB hN => ?_⟩
  · obtain ⟨γ, h⟩ := w496704 h0
    exact ⟨γ, ⟨s, hs, h⟩, h.order⟩
  have w273546 : ∀ i, ∃ s ∈ w380327 τ (U : Set K), w813283 s (Finsupp.single i N) := by
    intro i
    obtain ⟨γ, hγ, l⟩ := w984732 hB hN i
    exact low (Finsupp.single_le_iff.2 l) hγ
  choose s hs hl using w273546
  have L := w049549 Finset.univ hl
  have S := w302275 Finset.univ hs
  rw [Finset.card_univ, Fintype.card_fin] at S
  obtain ⟨ω, hω, hw⟩ := w791935 (∑ i : Fin q, Finsupp.single i N)
  refine ⟨Fin q, inferInstance, inferInstance, t, D, τ, ω, _, T, fun i => ⟨hω i, ?_⟩, _, S, L.1, fun γ' w713276 h => hw γ' ?_⟩
  · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  · exact lt_of_le_of_ne (L.2 γ' h) fun e => w713276 (toDegLex.injective e).symm

end w803620.w449964
