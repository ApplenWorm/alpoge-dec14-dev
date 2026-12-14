import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w456184

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem v113546 {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : w101243 D' z)
    (E : Derivation L K K) (w : K) : E w = ∑ l, D' l w * E (z l) := by
  have := congrArg E.liftKaehlerDifferential (h.2 w)
  simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using this

theorem w414413 {n : ℕ} {D' : Fin n → Derivation L K K} {z : Fin n → K} (h : w101243 D' z)
    (D : Fin n → Derivation L K K) (v : Fin n → K) : v015178 D v = v015178 D z * v015178 D' v := by
  unfold v015178
  rw [← Matrix.det_mul]
  congr 1
  ext a i
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [v113546 h (D a) (v i)]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem w440242 {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (r : K) (y : Fin p → K) :
    v015178 D (Fin.cons r y) =
      ∑ k : Fin (p + 1), (-1) ^ (k : ℕ) * D k r * v015178 (D ∘ k.succAbove) y := by
  unfold v015178
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2

theorem w870120 {p t : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K)
    (y : Fin t → Fin p → K) (r : K) :
    w886219 D c y r = ∑ k : Fin (p + 1),
      (-1) ^ (k : ℕ) * D k r * ∑ a, c a * v015178 (D ∘ k.succAbove) (y a) := by
  unfold w886219
  simp_rw [w440242, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end w456184

theorem w456184 : w513016 := by
  intro w960514 L K _ _ _ _ p t D c y r
  refine ⟨fun t' c' y' hf => ?_, fun D' z hD => ⟨?_, ?_, ?_⟩⟩
  · rw [w439130.w691679.w456184.w870120, w439130.w691679.w456184.w870120]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [((w960514 L K p).2 t t' c y c' y').1 hf (D ∘ k.succAbove)]
  · have hz : ∀ l, w886219 D' c y (z l) =
        (-1) ^ (l : ℕ) * ∑ a, c a * v015178 (D' ∘ l.succAbove) (y a) := by
      intro l
      rw [w439130.w691679.w456184.w870120, Finset.sum_eq_single l]
      · simp [hD.1 l l]
      · intro k _ hk
        simp [hD.1 k l, hk]
      · intro h; exact absurd (Finset.mem_univ l) h
    rw [w439130.w691679.w456184.w870120]
    simp_rw [hz]
    exact Finset.sum_congr rfl fun l _ => by ring
  · unfold w886219
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w439130.w691679.w456184.w414413 hD D (Fin.cons r (y a))]
    ring
  · unfold v466245
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [w439130.w691679.w456184.w414413 hD D (Fin.cons (c a) (y a))]

end w439130.w691679
