import P.M09585

noncomputable section

namespace w439130.w902588.Pair.w111220

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}

def w076949 (r : ℕ) (w : Ω) : Matrix (Fin (r + r)) (Fin (r + r)) Ω :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 1 0 (w • 1))

theorem w726133 (w : Ω) : (w076949 r w).det = w ^ r := by
  simp [w076949, Matrix.det_fromBlocks_zero₂₁]

theorem w153575 (f : Fin r → V) (f' : Fin r → V') (w : Ω) (k : Fin (r + r)) :
    w446290 f f' w k = ∑ l, w076949 r w k l • w073602 f f' l := by
  rw [w497212]
  induction k using Fin.addCases with
  | left i =>
    simp only [w446290, w076949, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_left,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    simp [Matrix.one_apply]
  | right i =>
    simp only [w446290, w076949, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    simp [Matrix.one_apply]

theorem w737533 (hN : w241710 Ω (V × V') (V × V') b) {μ : V × V' → ℝ≥0}
    (w041700 : w430315 b μ (w446290 f f' w)) (hf : w430315 b ν f) (hf' : w430315 b ν' f') (hw0 : w ≠ 0) (n : ℕ)
    (u : Fin n → V × V') (hu : LinearIndependent Ω u)
    (hmem : ∀ i, u i ∈ Submodule.span Ω (Set.range (w446290 f f' w))) (hn : n = r + r) :
    w553964 (w907786 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u) - w553964 (w907786 Ω μ u) = r * w553964 (b w) := by
  subst hn
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (hmem i)
  have hu' : u = fun i => ∑ k, M i k • w446290 f f' w k := funext fun i => (hM i).symm
  have h1 : w907786 Ω μ u = b (Matrix.of M).det := by
    rw [hu', ← hN.w267048 μ (r + r) _ (Matrix.of M) w041700]
    rfl
  have h2 : w907786 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u = b (Matrix.of M * w076949 r w).det := by
    rw [← hN.w267048 _ (r + r) _ _ (w499101 hf hf')]
    congr 1
    rw [hu']
    funext i
    simp only [w153575, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul, Matrix.of_apply]
    exact Finset.sum_comm
  have w557112 : (Matrix.of M).det ≠ 0 := by
    intro h
    obtain ⟨v, w961853, w573381⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply w961853
    funext i
    refine Fintype.linearIndependent_iff.mp hu v ?_ i
    rw [hu']
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun w573381 k
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [this, zero_smul]
  rw [h1, h2, Matrix.det_mul, w726133, map_mul, map_pow,
    w309752 ((b.ne_zero_iff).mpr w557112) (pow_ne_zero _ ((b.ne_zero_iff).mpr hw0)), w814998]
  ring

theorem w196116 (hG : v100803) (hN : w241710 Ω (V × V') (V × V') b) (hf : w430315 b ν f)
    (hf' : w430315 b ν' f') (hw0 : w ≠ 0) (hw : b w ≤ 1) {A : Set (V × V')}
    (hA₁ : ∀ k, w446290 f f' w k ∈ A)
    (hA₂ : A ⊆ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')))
    (w122372 : ∀ p ∈ A, ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧
      ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ b w) :
    Submodule.span Ω A = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      v885827 b (v386819 b A) ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν p.1 ⊔ ν' p.2) (v386819 b A)
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * w553964 (b w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν p.1 ⊔ ν' p.2 ≤ v386819 b A p ∧ b w * v386819 b A p ≤ ν p.1 ⊔ ν' p.2 := by
  have w041700 := w680875 hG hf hf' hw0 hA₁ w122372
  have w477261 := w751086 f f' hw0
  rw [← w477261]
  refine ⟨le_antisymm ((Submodule.span_le.mpr hA₂).trans w477261.ge)
    (Submodule.span_mono (Set.range_subset_iff.mpr hA₁)), ⟨r + r, _, rfl, w041700⟩, ?_, ?_⟩
  · have : FiniteDimensional Ω (Submodule.span Ω (Set.range (w446290 f f' w))) :=
      FiniteDimensional.span_of_finite Ω (Set.finite_range _)
    unfold drop
    exact w737533 hN w041700 hf hf' hw0 _ _ (w621096 _).1 (w936693 _) (v885827.v596929 w041700 rfl)
  · intro p hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
    exact w650746 w041700 hf hf' hw c

end w439130.w902588.Pair.w111220
