module
public import P.M88690
public import P.M44924
public import P.M95559

@[expose] public section

noncomputable section
namespace w387988.w430892.w698835.v861911
open NumberField Height Module MvPolynomial w439130.V.w618655

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : v861911 r p γ K)

private theorem w268920 {ι : Type} (d : ι → Derivation ℚ K K) (s : Finset ι) (c : ι → K) (x : K) :
    (∑ a ∈ s, c a • d a) x = ∑ a ∈ s, c a * d a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem w953705 {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → K)
    (d : ι → Derivation ℚ K K) (h : (Matrix.of fun a i => d a (y i)).det ≠ 0) : AlgebraicIndependent ℚ y := by
  set A := Matrix.of fun a i => d a (y i)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 h
  have hd : ∀ c i, (∑ a, A⁻¹ c a • d a) (y i) = if c = i then 1 else 0 := by
    intro c i
    rw [w268920]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hu) c) i
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [A] using h1
  set e := Fintype.equivFin ι
  have hw := w439130.V.w874488.w309186 (y ∘ e.symm)
    (fun j => ∑ a, A⁻¹ (e.symm j) a • d a) fun i j => by
      rw [Function.comp_apply, hd]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg fun h => hij (e.symm.injective h).symm, if_neg hij]
  have := hw.comp e e.injective
  convert this using 1
  funext i
  simp

private theorem w683182 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Q : ι → κ → K) (E : κ → ι → K) :
    (Matrix.of fun t t' => ∑ l, Q t l * E l t').det =
      ∑ φ : ι → κ, (∏ t, Q t (φ t)) * (Matrix.of fun t t' => E (φ t) t').det := by
  calc (Matrix.of fun t t' => ∑ l, Q t l * E l t').det
      = Matrix.detRowAlternating (fun t => ∑ l, Q t l • E l) := by
        show Matrix.detRowAlternating _ = _
        congr 1
        ext t t'
        simp [Finset.sum_apply]
    _ = ∑ φ : ι → κ, Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) :=
        Matrix.detRowAlternating.toMultilinearMap.map_sum _
    _ = _ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [show Matrix.detRowAlternating (fun t => Q t (φ t) • E (φ t)) =
          Matrix.detRowAlternating.toMultilinearMap (fun t => Q t (φ t) • E (φ t)) from rfl,
          MultilinearMap.map_smul_univ, smul_eq_mul]
        rfl

private theorem w891994 (hX : X.v724991 g) (i : γ ⊕ Fin (r + 1)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range X.v)) (X.W i) := by
  obtain ⟨H, hH, -, w152520⟩ := hX.size i
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (X.U ⊕ X.T) => o.elim (X.W i) X.v := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact w152520
  rw [hX.indep.option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem w435380 (hX : X.v724991 g) : IsTranscendenceBasis ℚ X.v := by
  refine hX.indep.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range X.v)
  have hgen : IntermediateField.adjoin L (Set.range X.W) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : gen X.W ≤ (IntermediateField.adjoin L (Set.range X.W)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L _ hx
    rw [hX.w553629] at hle
    exact hle IntermediateField.mem_top
  have hA := IntermediateField.isAlgebraic_adjoin (K := L) (S := Set.range X.W) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (X.w891994 hX i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField L K).val⟩

private theorem w322859 (hX : X.v724991 g) (t : X.T) (a : X.U ⊕ X.T) :
    X.D t (X.v a) = if Sum.inr t = a then 1 else 0 := by
  cases a with
  | inl j => simp [v, (hX.dual t).1 j]
  | inr t' =>
    have h := (hX.dual t).2 t'
    simp only [v932159] at h
    simp [v, h]

theorem w875597 (hX : X.v724991 g) : ∃ w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K), X.w945519 w107538 := by
  classical
  have hT := X.w435380 hX
  obtain ⟨b, hb⟩ := w671996.w996701 (E := ℚ) (C := K) (K := K) hT
  refine ⟨b, fun j a => ?_, fun t => ?_⟩
  · rw [hb]
    by_cases h : a = .inl j
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (Ne.symm h), if_neg h]
  · have w579418 : X.D t - b (.inr t) = 0 := by
      ext x
      rw [Derivation.zero_apply]
      refine w671996.w715105 (E := ℚ) (C := K) (K := K) _ ?_
        (hT.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨a, rfl⟩
      rw [Derivation.sub_apply, hb, X.w322859 hX]
      split_ifs <;> simp_all
    exact (sub_eq_zero.1 w579418).symm

private theorem w658285 (hX : X.v724991 g) {w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (w197245 : X.w945519 w107538)
    (c a : X.U ⊕ X.T) : w107538 c (X.v a) = if a = c then 1 else 0 := by
  cases c with
  | inl j =>
    have h := w197245.1 j a
    split_ifs at h ⊢ <;> simp_all
  | inr t =>
    rw [w197245.2 t, X.w322859 hX]
    split_ifs <;> simp_all

private theorem w905853 (hX : X.v724991 g) {w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)}
    (w197245 : X.w945519 w107538) (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    w439130.V.w693344 (fun a => w107538 a) (X.v761929 b ε φ) * ∏ j : X.U, X.W (.inl j) =
      (Matrix.of fun t t' : X.T => X.D t' (X.w185648 b ε (φ t)) / X.w185648 b ε (φ t)).det := by
  have hW : ∀ j : X.U, X.W (.inl j) ≠ 0 := fun j => hX.indep.ne_zero (.inl j)
  unfold w439130.V.w693344
  set M := Matrix.of fun a i => w107538 a (X.v761929 b ε φ i) / X.v761929 b ε φ i
  have h21 : M.toBlocks₂₁ = 0 := by
    ext t j
    simp [M, Matrix.toBlocks₂₁, v761929, w197245.2 t, (hX.dual t).1 j]
  have w206190 : M.toBlocks₁₁ = Matrix.diagonal fun j : X.U => (X.W (.inl j))⁻¹ := by
    ext j j'
    have h := X.w658285 hX w197245 (.inl j) (.inl j')
    change w107538 (.inl j) (X.W (.inl j')) = _ at h
    simp only [M, Matrix.toBlocks₁₁, Matrix.of_apply, v761929, Sum.elim_inl, Matrix.diagonal_apply, h]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have w209487 : M.toBlocks₂₂ =
      Matrix.transpose (Matrix.of fun t t' : X.T => X.D t' (X.w185648 b ε (φ t)) / X.w185648 b ε (φ t)) := by
    ext t t'
    simp [M, Matrix.toBlocks₂₂, v761929, w197245.2 t]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁, w206190, w209487, Matrix.det_diagonal,
    Matrix.det_transpose, mul_comm, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [fun j => mul_inv_cancel₀ (hW j)]

private theorem w204495 (hX : X.v724991 g) (b : Fin (r + 1)) (hb : X.v932159 b ≠ 0) (ε : Fin (r + 1) → Bool)
    (i : Fin p) (t' : X.T) :
    X.v204373 i t' = ∑ l, (X.coeff b i l * X.v668546 b ε l) * (X.D t' (X.w185648 b ε l) / X.w185648 b ε l) := by
  rw [((hX.w667821 b hb).2 i t'), w252018]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hr : X.v932159 l / X.v932159 b = X.v455516 b l := rfl
  have w785565 : X.D t' (X.w185648 b ε l) = X.D t' (X.v455516 b l) := by
    unfold w185648
    split_ifs
    · rw [map_add, Derivation.map_one_eq_zero, zero_add]
    · rfl
  rw [hr, show aeval (Sum.elim (fun j => X.W (.inl j)) fun j => X.v932159 j / X.v932159 b) (X.q i b l) = X.coeff b i l from rfl]
  by_cases hl : l ∈ X.Λ b
  · have w984976 : X.w185648 b ε l = X.v455516 b l := by simp [w185648, hl]
    simp only [v668546, if_pos hl, w984976, mul_one]
  · simp only [v668546, if_neg hl]
    rcases eq_or_ne (X.w185648 b ε l) 0 with h0 | h0
    · have : X.D t' (X.v455516 b l) = 0 := by rw [← w785565, h0, map_zero]
      rw [this, h0]; simp
    · rw [mul_assoc, mul_div_cancel₀ _ h0, w785565]

theorem w701876 (hX : X.v724991 g) {w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (w197245 : X.w945519 w107538)
    (b : Fin (r + 1)) (hb : X.v932159 b ≠ 0) (ε : Fin (r + 1) → Bool) (s : Option X.T) :
    X.f s = ∑ φ : X.T → Fin (r + 1), (∏ t, X.coeff b (X.J s t) (φ t) * X.v668546 b ε (φ t)) *
      (∏ j : X.U, X.W (.inl j)) * w439130.V.w693344 (fun a => w107538 a) (X.v761929 b ε φ) := by
  have hf : X.f s = (Matrix.of fun t t' : X.T => ∑ l, (X.coeff b (X.J s t) l * X.v668546 b ε l) *
      (X.D t' (X.w185648 b ε l) / X.w185648 b ε l)).det := by
    simp only [f, X.w204495 hX b hb ε]
  rw [hf, w683182 (fun t l => X.coeff b (X.J s t) l * X.v668546 b ε l)
    (fun l (t' : X.T) => X.D t' (X.w185648 b ε l) / X.w185648 b ε l)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_assoc, mul_comm (∏ j : X.U, X.W (.inl j)), X.w905853 hX w197245 b ε φ]

theorem w556653 (hX : X.v724991 g) (w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    (X.v908891 hX w107538).w965591 (X.w446290 hX w107538 b ε φ) = w439130.V.w693344 (fun a => w107538 a) (X.v761929 b ε φ) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  set M := Matrix.of fun a i => w107538 a (X.v761929 b ε φ i) / X.v761929 b ε φ i
  change (Matrix.of fun i j => (w107538.reindex e) j (X.v761929 b ε φ (e.symm i)) / X.v761929 b ε φ (e.symm i)).det = M.det
  refine Eq.trans ?_ ((Matrix.det_submatrix_equiv_self e.symm M.transpose).trans (Matrix.det_transpose M))
  congr 1
  ext i j
  simp [M, Basis.reindex_apply]

private theorem w595514 (hX : X.v724991 g) (a : X.U ⊕ X.T) : X.v812463 (X.index a) = X.v a := by
  have hva : X.W (Sum.map Subtype.val Subtype.val a) = X.v a := by cases a <;> rfl
  have w713276 : X.v a ≠ 0 := hX.indep.ne_zero a
  simp [v812463, index, w870462.w335607, w870462.v958394, hva, w713276]

theorem w296222 (hX : X.v724991 g) {w107538 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (w197245 : X.w945519 w107538) :
    w798481.w360299 (X.v908891 hX w107538) (X.w037091 hX w107538) := by
  set e := Fintype.equivFin (X.U ⊕ X.T)
  have key : ∀ i j : Fin (Fintype.card (X.U ⊕ X.T)),
      (w107538.reindex e) j (X.v812463 (X.index (e.symm i))) = if i = j then 1 else 0 := by
    intro i j
    rw [Basis.reindex_apply, X.w595514 hX, X.w658285 hX w197245]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg fun h => hij (e.symm.injective h), if_neg hij]
  exact key

theorem w377041 (hX : X.v724991 g) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : X.U => X.W (.inl j)) fun s : X.T => X.f (some s) / X.f none) := by
  obtain ⟨w107538, w197245⟩ := X.w875597 hX
  refine w953705 _ (fun a => w107538 a) ?_
  set N := Matrix.of fun a i => w107538 a (Sum.elim (fun j : X.U => X.W (.inl j))
    (fun s : X.T => X.f (some s) / X.f none) i)
  have h21 : N.toBlocks₂₁ = 0 := by
    ext t j
    simp [N, Matrix.toBlocks₂₁, w197245.2 t, (hX.dual t).1 j]
  have w206190 : N.toBlocks₁₁ = 1 := by
    ext j j'
    have h := X.w658285 hX w197245 (.inl j) (.inl j')
    change w107538 (.inl j) (X.W (.inl j')) = _ at h
    simp only [N, Matrix.toBlocks₁₁, Matrix.of_apply, Sum.elim_inl, h, Matrix.one_apply]
    by_cases hj : j = j'
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  have w209487 : N.toBlocks₂₂ = Matrix.transpose (Matrix.of fun s t : X.T => X.D t (X.f (some s) / X.f none)) := by
    ext t s
    simp [N, Matrix.toBlocks₂₂, w197245.2 t]
  rw [← Matrix.fromBlocks_toBlocks N, h21, Matrix.det_fromBlocks_zero₂₁, w206190, w209487, Matrix.det_one, one_mul,
    Matrix.det_transpose]
  exact hX.jacobian

end w387988.w430892.w698835.v861911
