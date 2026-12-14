module
public import P.M94209
public import P.M63816

@[expose] public section

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial Module w408040.w064542

namespace w835178

theorem w379107 {K : Type} [Field K] {κ : Type} [Fintype κ] {m : ℕ} (w : Fin m → κ → K)
    (hw : LinearIndependent K w) : ∃ I : Fin m → κ, (Matrix.of fun j i => w j (I i)).det ≠ 0 := by
  classical
  set A : Matrix (Fin m) κ K := Matrix.of w
  obtain ⟨s, a, -, w477261, hli⟩ := exists_linearIndependent' K A.col
  have hrank : finrank K (Submodule.span K (Set.range A.col)) = m := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hw).trans (Fintype.card_fin m)
  have : Finite s := hli.finite
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = m := by
    rw [← finrank_span_eq_card hli, w477261, hrank]
  let σ : Fin m ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hcols : LinearIndependent K (Matrix.of fun j i => w j ((a ∘ σ) i)).col :=
    hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end w835178

theorem w989103 : w835178 := by
  intro K _ κ _ q z y
  refine ⟨fun p => w143933 z y p, fun hind j => ?_⟩
  obtain ⟨I, hI⟩ := w835178.w379107 _ hind
  set A : Matrix (Fin (q + 1)) (Fin (q + 1)) K :=
    Matrix.of fun a b => (Fin.cons z y : Fin (q + 1) → κ → K) a (I b)
  have w557112 : A.det ≠ 0 := hI
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact w557112 (Matrix.det_eq_zero_of_row_eq_zero 0 fun b => by simp [A, h])
  rw [w042774 z y I A⁻¹ (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr w557112)) hi j]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end w439130.v861911.w063824
