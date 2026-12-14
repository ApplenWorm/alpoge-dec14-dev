module
public import P.M27645

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v477383

namespace w788669

def w581994 {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ ℚ) (ν : Matrix (Fin r') σ ℚ) :
    Fin s' ⊕ Fin r' → σ → ℚ :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem w491831 {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ ℚ)
    (ν : Matrix (Fin r') σ ℚ) (h : ∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span ℚ (Set.range (w581994 A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end w788669

open w788669 in
theorem w617173 : w788669 := by
  intro σ _ _ s' r' A ν h
  obtain ⟨κ, a, -, w477261, hli⟩ := exists_linearIndependent' ℚ (w581994 A ν)
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range (w581994 A ν ∘ a)) := by
    rw [w477261, w491831 A ν h]
  let e : σ ≃ κ := (Pi.basisFun ℚ σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent ℚ
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (w581994 A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, w581994]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end w439130.v262029.w988133.v477383
