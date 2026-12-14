module
public import P.M07010

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open Matrix Module

theorem w319509 {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    w539149 (N := m + 1) j i = j.succAbove i := by
  ext
  simp only [w539149, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all

theorem w600891 {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (v : Fin (m + 1) → R) :
    ∑ j, w267720 (N := m + 1) y j * v j =
      (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).submatrix Fin.succ j.succAbove
      = Matrix.of fun b i => y b (w539149 (N := m + 1) j i) := by
    ext b i
    simp [w319509]
  rw [h]
  simp only [w267720, Matrix.of_apply, Fin.cons_zero]
  exact mul_right_comm _ _ _

theorem w166189 {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (b : Fin m) : w267720 (N := m + 1) y ⬝ᵥ y b = 0 := by
  rw [dotProduct, w600891]
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm ?_
  funext k
  simp

theorem w656230 {F : Type} [Field F] {m : ℕ} (y : Fin m → Fin (m + 1) → F)
    (hy : LinearIndependent F y) : w267720 (N := m + 1) y ≠ 0 := by
  have hlt : finrank F (Submodule.span F (Set.range y)) < finrank F (Fin (m + 1) → F) := by
    rw [finrank_span_eq_card hy, Module.finrank_fin_fun]
    simp
  obtain ⟨v, w573381⟩ : ∃ v, v ∉ Submodule.span F (Set.range y) := by
    by_contra h
    push_neg at h
    have htop : Submodule.span F (Set.range y) = ⊤ := eq_top_iff.2 fun v _ => h v
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have hli : LinearIndependent F (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F) :=
    linearIndependent_finCons.2 ⟨hy, w573381⟩
  have hunit : IsUnit (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have w557112 : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  intro h0
  apply w557112
  rw [← w600891, h0]
  simp

theorem w659666 : w770676 := by
  intro N F _ hN y hy ξ hξ w786090
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let L := (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F).mulVecLin
  have hrank : finrank F (LinearMap.range L) = m := by
    have h := Matrix.rank_eq_finrank_span_row (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F)
    unfold Matrix.rank at h
    rw [h]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin m)
  have w441061 : finrank F (LinearMap.ker L) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank, Module.finrank_fin_fun] at h
    omega
  have hmem : ∀ v : Fin (m + 1) → F, (∀ b, v ⬝ᵥ y b = 0) → v ∈ LinearMap.ker L := by
    intro v w573381
    rw [LinearMap.mem_ker]
    funext b
    change y b ⬝ᵥ v = 0
    rw [dotProduct_comm]
    exact w573381 b
  have w847929 := hmem ξ w786090
  have hxk := hmem (w267720 (N := m + 1) y) (w166189 y)
  have w713276 : (⟨ξ, w847929⟩ : LinearMap.ker L) ≠ 0 := fun h => hξ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ w713276).1 w441061 ⟨_, hxk⟩
  have hc' : c • ξ = w267720 (N := m + 1) y := congrArg Subtype.val hc
  refine ⟨c, ?_, fun j => ?_⟩
  · rintro rfl
    apply w656230 y hy
    rw [← hc', zero_smul]
  · rw [← hc']
    simp

end w439130.v447140.v804606
