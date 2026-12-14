module
public import P.M44924
public import P.M61376
public import P.M30698
public import P.M29458
public import P.M47618

@[expose] public section

noncomputable section
namespace w387988.w430892.w630122
open Module w387988.w607049

namespace w478602

private theorem w623761 {K : Type} [Field K] [CharZero K] (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem w372995 {K : Type} [Field K] [CharZero K] {n : ℕ} {T : Fin n → K}
    (hT : IsTranscendenceBasis ℚ T) : Nonempty (Basis (Fin n) K (Derivation ℚ K K)) := by
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 hT
  obtain ⟨D, -, hD⟩ := w439130.V.w850248.w207820 K ⊥ (Fin n) T hbot
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ K K => d (T i)) hg
    simpa [hD, Finset.sum_ite_eq'] using h
  have w217862 : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro d _
    have w579418 : d - ∑ i, d (T i) • D i = 0 := by
      refine w439130.V.w850248.w122785 K ⊥ K (Fin n) T hbot _ (fun x hx => ?_) (fun j => ?_)
      · simp [w623761 _ hx]
      · simp [hD, Finset.sum_ite_eq']
    rw [sub_eq_zero.1 w579418]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli w217862⟩

end w478602

open w478602 in
theorem w807512 {K : Type} [Field K] [CharZero K] (hK : (⊤ : IntermediateField ℚ K).FG)
    {p m : ℕ} (V : Fin p → Fin m → K) (z : Fin m → K) (w713276 : ∃ D : Derivation ℚ K K, D ≠ 0)
    (hinj : ∀ D : Derivation ℚ K K, (∀ i, ∑ l, V i l * D (z l) = 0) → D = 0)
    (w860526 : ∀ D : Derivation ℚ K K, (∀ u : Derivation ℚ K K, ∃ s : Derivation ℚ K K,
      ∀ i, D (∑ l, V i l * u (z l)) = ∑ l, V i l * s (z l)) → D = 0) :
    ∃ (n : ℕ) (w107538 : Basis (Fin n) K (Derivation ℚ K K)) (J : Fin (n + 1) → Fin n → Fin p), 0 < n ∧
      (Matrix.of fun i j => ∑ l, V (J 0 i) l * w107538 j (z l)).det ≠ 0 ∧
      AlgebraicIndependent ℚ fun s : Fin n =>
        (Matrix.of fun i j => ∑ l, V (J s.succ i) l * w107538 j (z l)).det /
          (Matrix.of fun i j => ∑ l, V (J 0 i) l * w107538 j (z l)).det := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Fin p → Derivation ℚ K K →ₗ[K] K, ∀ i D, W i D = ∑ l, V i l * D (z l) :=
    ⟨fun i =>
      { toFun := fun D => ∑ l, V i l * D (z l)
        map_add' := fun D D' => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c D => by simp [Finset.mul_sum, mul_left_comm] }, fun _ _ => rfl⟩
  obtain ⟨n, w107538, -⟩ := w448911 hK
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · obtain ⟨D, hD⟩ := w713276
      have h0 := w107538.sum_repr D
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0
      exact absurd h0.symm hD
    · exact h
  let w : Fin p → Fin n → K := fun i j => W i (w107538 j)
  have w477261 : Submodule.span K (Set.range w) = ⊤ := by
    by_contra h
    obtain ⟨f, w029106, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    let c : Fin n → K := fun j => f fun k => if j = k then 1 else 0
    have hD : ∑ j, c j • w107538 j = 0 := by
      refine hinj _ fun i => ?_
      rw [← hW, map_sum]
      have h1 : f (w i) = 0 := hf (Submodule.subset_span ⟨i, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [w, c, mul_comm]
    have hc : ∀ j, c j = 0 := Fintype.linearIndependent_iff.1 w107538.linearIndependent c hD
    apply w029106
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    simp [show ∀ j, (f fun k => if j = k then (1 : K) else 0) = 0 from hc]
  obtain ⟨J₀, hJ₀⟩ := w379107 w w477261
  have w713156 : (Matrix.of fun i j => W (J₀ i) (w107538 j)).det ≠ 0 := hJ₀
  obtain ⟨δ, -, w775088, w107972⟩ := w996701 w107538 W J₀ w713156
  let r : (Fin n → Fin p) → K := fun I =>
    (Matrix.of fun i j => W (I i) (w107538 j)).det / (Matrix.of fun i j => W (J₀ i) (w107538 j)).det
  have w616323 : ∀ a q, W a (δ q) = r (Function.update J₀ q a) := fun a q => by
    rw [w107972, ← w775088]
  let K' : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range r)
  have w036682 : ∀ D : Derivation ℚ K K, (∀ y ∈ K', D y = 0) → D = 0 := by
    intro D hD
    have w378662 : ∀ a q, D (W a (δ q)) = 0 := fun a q => by
      rw [w616323]; exact hD _ (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
    refine w860526 D fun u => ⟨∑ q, D (δ.repr u q) • δ q, fun i => ?_⟩
    rw [← hW, ← hW]
    conv_lhs => rw [← δ.sum_repr u]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [map_smul, smul_eq_mul, Derivation.leibniz, w378662, mul_zero, zero_add]
    ring
  have halg : Algebra.IsAlgebraic K' K :=
    ⟨fun x => w505944 K' fun D hD => by rw [w036682 D hD]; rfl⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range r)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range r)
  haveI : Finite t := ((Set.finite_range r).subset w082701).to_subtype
  obtain ⟨w740927⟩ := w372995 (ht.comp_equiv (Finite.equivFin t).symm)
  have hcard : Nat.card t = n := by
    have h1 := Module.finrank_eq_card_basis w107538
    have h2 := Module.finrank_eq_card_basis w740927
    simp only [Fintype.card_fin] at h1 h2
    omega
  let e : t ≃ Fin n := (Finite.equivFin t).trans (finCongr hcard)
  have hmem : ∀ s : Fin n, ∃ I, r I = (e.symm s : K) := fun s => w082701 (e.symm s).2
  choose I hI using hmem
  refine ⟨n, w107538, Fin.cons J₀ I, hn, ?_, ?_⟩
  · simpa only [Fin.cons_zero, hW] using w713156
  · have w990265 : (fun s : Fin n =>
        (Matrix.of fun i j => ∑ l, V ((Fin.cons J₀ I : Fin (n + 1) → Fin n → Fin p) s.succ i) l * w107538 j (z l)).det /
          (Matrix.of fun i j => ∑ l, V ((Fin.cons J₀ I : Fin (n + 1) → Fin n → Fin p) 0 i) l * w107538 j (z l)).det) =
        ((↑) : t → K) ∘ e.symm := by
      funext s
      rw [Function.comp_apply, ← hI s]
      simp only [Fin.cons_succ, Fin.cons_zero, r, hW]
    rw [w990265]
    exact (ht.comp_equiv e.symm).1

end w387988.w430892.w630122
