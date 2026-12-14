module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w250134

open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

private lemma w130231 {α : Type*} [Finite α] (u : α → V) {r : ℕ}
    (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧
      Submodule.span k (Set.range (u ∘ J)) = Submodule.span k (Set.range u) := by
  obtain ⟨κ, a, ha, w217862, hli⟩ := exists_linearIndependent' k u
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin r := Fintype.equivFinOfCardEq (by rw [← hr, ← w217862, finrank_span_eq_card hli])
  refine ⟨a ∘ e.symm, hli.comp _ e.symm.injective, ?_⟩
  rw [← w217862]
  exact congrArg _ (e.symm.surjective.range_comp (u ∘ a))

theorem w373689 (v : AbsoluteValue k ℝ) {α : Type*} [Finite α] (u : α → V) {r : ℕ}
    (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧
      ∀ j, ∃ c : Fin r → k, (∀ i, v (c i) ≤ 1) ∧ u j = ∑ i, c i • u (J i) := by
  classical
  obtain ⟨J₀, w540390, -⟩ := w130231 u hr
  set U := Submodule.span k (Set.range u)
  have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range u)
  let w : α → U := fun a => ⟨u a, Submodule.subset_span ⟨a, rfl⟩⟩
  have w879650 : LinearIndependent k (w ∘ J₀) := LinearIndependent.of_comp U.subtype w540390
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin r) k U, ⇑b = w ∘ J₀ :=
    ⟨_, Basis.coe_mk w879650 (w879650.span_eq_top_of_card_eq_finrank' (by simp [U, hr])).ge⟩
  have hb₀ : b.det (w ∘ J₀) = 1 := by rw [← hb, b.det_self]
  have : Nonempty (Fin r → α) := ⟨J₀⟩
  obtain ⟨J, w513829⟩ := Finite.exists_max fun J : Fin r → α => v (b.det (w ∘ J))
  have w557112 : b.det (w ∘ J) ≠ 0 := by
    intro h
    have h₀ : v (b.det (w ∘ J₀)) ≤ v (b.det (w ∘ J)) := w513829 J₀
    rw [h, hb₀, map_zero, map_one] at h₀
    exact absurd h₀ (by norm_num)
  obtain ⟨w214412, w815419⟩ := b.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 w557112)
  refine ⟨J, w214412.map' U.subtype (Submodule.ker_subtype U), fun j => ?_⟩
  let w521249 := Basis.mk w214412 w815419.ge
  refine ⟨fun i => w521249.coord i (w j), fun i => ?_, ?_⟩
  · have h := congrArg (fun f => f (w j)) (b.det_smul_mk_coord_eq_det_update w214412 w815419.ge i)
    simp only [LinearMap.smul_apply, smul_eq_mul, MultilinearMap.toLinearMap_apply,
      ← Function.comp_update] at h
    have h' : b.det (w ∘ J) * w521249.coord i (w j) = b.det (w ∘ Function.update J i j) := h
    have h₁ : v (b.det (w ∘ Function.update J i j)) ≤ v (b.det (w ∘ J)) := w513829 _
    rw [← h', map_mul] at h₁
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (v.pos w557112)
  · have h := congrArg Subtype.val (w521249.sum_repr (w j))
    simpa [w521249, w, Basis.coord_apply] using h.symm

theorem w229648 {α : Type*} [Finite α] (u : α → V) {r : ℕ}
    (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧
      Submodule.span k (Set.range (u ∘ J)) = Submodule.span k (Set.range u) := by
  exact w130231 u hr

theorem w005117 (v : AbsoluteValue k ℝ) (w573381 : IsNonarchimedean v)
    {α : Type*} [Fintype α] (u : α → V) {r : ℕ} (hr : finrank k (Submodule.span k (Set.range u)) = r) :
    ∃ J : Fin r → α, LinearIndependent k (u ∘ J) ∧ ∀ b : α → k, (∀ j, v (b j) ≤ 1) →
      ∃ c : Fin r → k, (∀ i, v (c i) ≤ 1) ∧ ∑ j, b j • u j = ∑ i, c i • u (J i) := by
  obtain ⟨J, hli, hc⟩ := w373689 v u hr
  choose c hc₁ hc₂ using hc
  refine ⟨J, hli, fun b hb => ⟨fun i => ∑ j, b j * c j i, fun i => ?_, ?_⟩⟩
  · refine Finset.sum_induction _ (fun x => v x ≤ 1) (fun x y hx hy => (w573381 x y).trans (max_le hx hy))
      (by simp) fun j _ => ?_
    rw [map_mul]
    simpa using mul_le_mul (hb j) (hc₁ j i) (v.nonneg _) zero_le_one
  · calc ∑ j, b j • u j = ∑ j, b j • ∑ i, c j i • u (J i) :=
          Finset.sum_congr rfl fun j _ => congrArg _ (hc₂ j)
      _ = _ := by simp_rw [Finset.smul_sum, Finset.sum_smul, smul_smul]; exact Finset.sum_comm

theorem w693691 {m r : Type*} [Finite m] [Fintype r] [DecidableEq r] (A : Matrix m r k)
    (hA : LinearIndependent k A.col) : ∃ I : r → m, (A.submatrix I id).det ≠ 0 := by
  classical
  let := Fintype.ofFinite m
  have w908846 : LinearIndependent k A.transpose.row := by rwa [Matrix.row_transpose]
  have hr : finrank k (Submodule.span k (Set.range A.row)) = Fintype.card r := by
    rw [← A.rank_eq_finrank_span_row, ← A.rank_transpose, w908846.rank_matrix]
  obtain ⟨J, w513829, -⟩ := w130231 A.row hr
  refine ⟨J ∘ Fintype.equivFin r, ?_⟩
  have h : LinearIndependent k (A.submatrix (J ∘ Fintype.equivFin r) id).row :=
    w513829.comp _ (Fintype.equivFin r).injective
  exact ((A.submatrix _ id).isUnit_iff_isUnit_det.1 (Matrix.linearIndependent_rows_iff_isUnit.1 h)).ne_zero

end w439130.w250134
