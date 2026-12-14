import P.M45289
import P.M71501

set_option autoImplicit false
noncomputable section

open MvPolynomial w341306 w341306.w618655
open Filter hiding map

namespace w675311.E
theorem w924744 : v119115 → w990209 → w563437 → w783066 → w687482 → w140877 → w230302 → v875870 w726573 := by
  rintro o w802353 gi w648733 w525304 tr fib ⟨s, N, n, d, a, b, e, T, G, y, g₀⟩
  by_cases h : ∀ e, v090508 n d a b e G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ u => (hk (u k le_rfl)).elim⟩
  by_cases w085426 : 0 < a ∧ 0 < b
  swap
  · exact ⟨0, fun _ u => (w085426 u).elim⟩
  by_cases gc : w837877 (w536605 y) (N - (n + 1)) e (w258717 G)
  swap
  · exact ⟨0, fun _ _ _ u => (gc u).elim⟩
  have w281695 := (gi s N n d a b G (h 0).2.1).2 h
  obtain ⟨K, _, _, _, z, rfl, top⟩ := w182288.gen y
  have en : ∀ S : Set K, 0 ∈ S → Set.range z ⊆ S → w536605 (algebraMap K ℂ ∘ z) ⊆ algebraMap K ℂ '' S := by
    rintro S s0 l _ (rfl | ⟨i, rfl⟩)
    · exact ⟨0, s0, map_zero _⟩
    · exact ⟨z i, l ⟨i, rfl⟩, rfl⟩
  obtain ⟨F, w357546⟩ : ∃ F : w572068 s N K, map (algebraMap K ℂ) F = w258717 G := by
    choose c _ hc using fun α => en Set.univ trivial (Set.subset_univ _) (gc.1 α)
    refine ⟨∑ α ∈ (w258717 G).support, monomial α (c α), ?_⟩
    simp only [map_sum, map_monomial, hc]
    exact (as_sum _).symm
  suffices ∀ᶠ k in atTop, ∀ E, ∃ p ≤ k, ∃ τ : Fin p → ℂ, w073324 E k (algebraMap K ℂ ∘ z) τ ∧ w492574 k (w258717 G) (algebraMap K ℂ ∘ z) τ from
    this.exists.imp fun k u E _ _ _ => u E
  rw [← w357546] at w281695 gc ⊢
  have w586492 := ((o.w149801 s N n d a b K F).2 ℂ _).1 w281695
  obtain ⟨p, m, τ, π, g, w465623, w085608, ga, fr⟩ := fib s N n d a b K F {Set.range z} w085426.1 w085426.2 w586492 (Set.finite_singleton _) fun T t O _ l => by
    subst t
    exact ⟨F, 1, (w648733 s N _ d e K ℂ _ F w586492.w248965).2 O _ (en O (zero_mem O) l) gc, (o.w547636 s N _ _).1.symm⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicClosure K →+* ℂ, ψ.comp (algebraMap K _) = algebraMap K ℂ := ⟨_, (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩
  have e1 : w547636 (g.val.map ψ) (map (algebraMap K ℂ) F) = map ψ (w547636 g.val (map (algebraMap K _) F)) := by
    rw [((o.w547636 s N _ _).2.2.2.2.2.1 ℂ ψ).1, MvPolynomial.map_map, hψ]
  have a1 := eventually_all.2 fun i => eventually_all.2 fun j => ((w802353.sized _ ℂ (algebraMap K ℂ ∘ z) _).2 (w182288.v784864 (K := K) ψ
    (fun a => (RingHom.congr_fun hψ a).symm ▸ w182288.v509008 (algebraMap K ℂ) (top.ge trivial)) (Algebra.IsAlgebraic.isAlgebraic (g.val i j)))).1
  have a2 := (eventually_all_finite (w182288.fin _)).2 (Set.forall_mem_range (p := fun c => ∀ᶠ b in atTop, w851393 b (algebraMap K ℂ ∘ τ) (ψ c)).2 fun α =>
    ((w802353.sized _ ℂ (algebraMap K ℂ ∘ τ) _).2 (w182288.v784864 ψ (fun a => hψ ▸ w182288.v509008 ψ a.2) (ga α))).1)
  filter_upwards [eventually_ge_atTop p, w525304 _ K p m z τ π top w465623 w085608 fun O o => by simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O o,
    a1, a2] with k l c u v E
  exact ⟨p, l, _, (tr _ K ℂ _ E k p z _).2 ⟨τ, rfl, c E⟩, g.val.map ψ, g⁻¹.val.map ψ, by rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero ψ) (map_one ψ)], u,
    fun α => by rw [e1, coeff_map]; exact v _ ⟨α, rfl⟩⟩
end w675311.E
