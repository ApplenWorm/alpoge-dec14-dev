import P.M01964

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704 MvPolynomial
open scoped Classical

namespace w857605

theorem first (k : Type) [Field k] (s n : ℕ) (g : Fin n → Fin s → k)
    (hg : LinearIndependent k g) : ∃ (r : ℕ) (T : Fin r → Fin s), Function.Injective T ∧
    n + r = s ∧ ∀ y : Fin s → k, y ≠ 0 → (∀ i ∉ Set.range T, y i = 0) →
      LinearIndependent k (Fin.cons y g : Fin (n + 1) → Fin s → k) := by
  let W := Submodule.span k (Set.range g)
  let P := W.mkQ
  let e : Fin s → Fin s → k := fun i j => if i = j then 1 else 0
  have htop : Submodule.span k (Set.range (P ∘ e)) = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨x, rfl⟩ := W.mkQ_surjective q
    rw [pi_eq_sum_univ x, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨κ, a, ha, w217862, hli⟩ : ∃ (κ : Type) (a : κ → Fin s), Function.Injective a ∧
      Submodule.span k (Set.range ((P ∘ e) ∘ a)) = Submodule.span k (Set.range (P ∘ e)) ∧
      LinearIndependent k ((P ∘ e) ∘ a) := exists_linearIndependent' k (P ∘ e)
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  let B := Basis.mk hli (w217862.trans htop).ge
  have hB : finrank k ((Fin s → k) ⧸ W) = Fintype.card κ := finrank_eq_card_basis B
  have hW : finrank k W = n := by
    rw [finrank_span_eq_card hg, Fintype.card_fin]
  have hsum := W.finrank_quotient_add_finrank
  rw [hB, hW, Module.finrank_fin_fun] at hsum
  let eqv := Fintype.equivFin κ
  refine ⟨Fintype.card κ, a ∘ eqv.symm, ha.comp eqv.symm.injective, by omega, ?_⟩
  intro y hy0 hsupp
  rw [linearIndependent_finCons]
  refine ⟨hg, fun hy => hy0 ?_⟩
  have hmem : y ∈ Submodule.span k (Set.range (e ∘ a ∘ eqv.symm)) := by
    rw [pi_eq_sum_univ y]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : y i = 0
    · rw [hi, zero_smul]; exact Submodule.zero_mem _
    · have : i ∈ Set.range (a ∘ eqv.symm) := by
        by_contra h; exact hi (hsupp i h)
      obtain ⟨t, rfl⟩ := this
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hmem
  have w595624 : P y = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hy
  have w382661 : LinearIndependent k ((P ∘ e) ∘ a ∘ eqv.symm) := hli.comp _ eqv.symm.injective
  have hc0 : ∀ t, c t = 0 := by
    refine Fintype.linearIndependent_iff.mp w382661 c ?_
    rw [← w595624, ← hc, map_sum]
    simp only [map_smul, Function.comp_apply]
  rw [← hc]
  simp [hc0]

theorem v258391 (k : Type) [Field k] (s r r' : ℕ) (u : Fin r' → Fin s → k) (T : Fin r → Fin s)
    (hu : LinearIndependent k fun t a => u a (T t)) :
    ∃ σ : Fin r → Fin r', LinearIndependent k fun a => u (σ a) := by
  let A : Matrix (Fin r') (Fin r) k := Matrix.of fun a t => u a (T t)
  have h1 : A.rank = r := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have : A.col = fun t a => u a (T t) := rfl
    rw [this, finrank_span_eq_card hu, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at h1
  obtain ⟨κ, a, ha, w217862, hli⟩ : ∃ (κ : Type) (a : κ → Fin r'), Function.Injective a ∧
      Submodule.span k (Set.range (A.row ∘ a)) = Submodule.span k (Set.range A.row) ∧
      LinearIndependent k (A.row ∘ a) := exists_linearIndependent' k A.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hc : Fintype.card κ = r := by rw [← finrank_span_eq_card hli, w217862, h1]
  let eqv : κ ≃ Fin r := Fintype.equivFinOfCardEq hc
  refine ⟨a ∘ eqv.symm, ?_⟩
  have h2 : LinearIndependent k (A.row ∘ a ∘ eqv.symm) := hli.comp _ eqv.symm.injective
  exact LinearIndependent.of_comp (LinearMap.funLeft k k T) h2

end w857605

theorem w857605 : w332797 := by
  intro k _ s
  exact ⟨fun n g hg => w857605.first k s n g hg,
    fun r r' u T hu => w857605.v258391 k s r r' u T hu⟩

end w439130.w893729.v010040
