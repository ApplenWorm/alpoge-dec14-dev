import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Matrix

namespace X

variable {L : Type} [Field L]

noncomputable def v885041 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L)
    (i : ι) : ℝ :=
  ⨆ l, v (M i l)

noncomputable def v282432 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) : ℝ :=
  ∑ i, Real.log (v885041 v M i) - Real.log (v M.det)

noncomputable def w488808 (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (r.factorial : ℝ) * (r : ℝ) ^ r

noncomputable def w220534 (v : AbsoluteValue L ℝ) (n : ℕ) : ℝ := by
  classical
  exact if IsNonarchimedean ⇑v then 1 else (n : ℝ)

lemma w704836 {v : AbsoluteValue L ℝ} (w573381 : IsNonarchimedean ⇑v) (n : ℕ) :
    w220534 v n = 1 := by
  simp [w220534, w573381]

lemma w298924 {v : AbsoluteValue L ℝ} (w573381 : ¬ IsNonarchimedean ⇑v) (n : ℕ) :
    w220534 v n = n := by
  simp [w220534, w573381]

lemma w230006 (v : AbsoluteValue L ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ w220534 v n := by
  by_cases w573381 : IsNonarchimedean ⇑v
  · rw [w704836 w573381]
  · rw [w298924 w573381]
    exact_mod_cast hn

lemma w059686 (v : AbsoluteValue L ℝ) (r : ℕ) : w488808 v r = w220534 v r.factorial * w220534 v r ^ r := by
  by_cases w573381 : IsNonarchimedean ⇑v
  · simp [w488808, w220534, w573381]
  · simp [w488808, w220534, w573381]

lemma w659109 (v : AbsoluteValue L ℝ) {r : ℕ} (hr : 1 ≤ r) : 0 < w488808 v r := by
  rw [w059686]
  have h1 := w230006 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r))
  have h2 := w230006 v hr
  exact mul_pos (by linarith) (pow_pos (by linarith) _)

lemma w625462 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι) :
    0 ≤ v885041 v M i :=
  Real.iSup_nonneg_of_nonnegHomClass v (M i)

lemma w854173 {ι κ : Type} [Fintype κ] (v : AbsoluteValue L ℝ) (M : Matrix ι κ L) (i : ι)
    (l : κ) : v (M i l) ≤ v885041 v M i :=
  Finite.le_ciSup_of_le l le_rfl

lemma w525061 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) (i : ι) : 0 < v885041 v M i := by
  by_contra h
  apply hM
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro l
  by_contra hl
  exact h (lt_of_lt_of_le (v.pos hl) (w854173 v M i l))

lemma w825274 {β : Type} (v : AbsoluteValue L ℝ) (s : Finset β) (f : β → L) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ x ∈ s, v (f x) ≤ B) :
    v (∑ x ∈ s, f x) ≤ w220534 v s.card * B := by
  by_cases w573381 : IsNonarchimedean ⇑v
  · rw [w704836 w573381, one_mul]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    · exact (IsNonarchimedean.apply_sum_le_sup w573381 hs).trans (Finset.sup'_le hs _ h)
  · rw [w298924 w573381]
    calc v (∑ x ∈ s, f x) ≤ ∑ x ∈ s, v (f x) := v.sum_le s f
      _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma w083482 {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (N : Matrix ι ι L) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ σ : Equiv.Perm ι, ∏ i, v (N i (σ i)) ≤ B) :
    v N.det ≤ w220534 v (Fintype.card ι).factorial * B := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have key := w825274 v Finset.univ
    (fun σ : Equiv.Perm ι => Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) B hB (by
      intro σ _
      have hs : v (Equiv.Perm.sign σ • ∏ i, Nᵀ (σ i) i) = v (∏ i, Nᵀ (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      rw [hs, map_prod]
      simpa [Matrix.transpose_apply] using h σ)
  simpa [Finset.card_univ, Fintype.card_perm] using key

lemma w693691 {α κ : Type} [Fintype κ] [DecidableEq κ] (u : α → κ → L)
    (hu : ∀ c : κ → L, (∀ x, ∑ b, u x b * c b = 0) → c = 0) :
    ∃ g : κ → α, Function.Injective g ∧ (Matrix.of fun a b => u (g a) b).det ≠ 0 := by
  classical
  have w477261 : Submodule.span L (Set.range u) = ⊤ := by
    by_contra w713276
    obtain ⟨φ, hφ, w428092⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr w713276) inferInstance
    apply hφ
    have hc : (fun b : κ => φ (fun j => if b = j then 1 else 0)) = 0 := by
      apply hu
      intro x
      have hx : φ (u x) = 0 := by
        have hmem : φ (u x) ∈ (Submodule.span L (Set.range u)).map φ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
        rw [w428092] at hmem
        exact (Submodule.mem_bot L).mp hmem
      rw [LinearMap.pi_apply_eq_sum_univ φ (u x)] at hx
      simpa [smul_eq_mul] using hx
    apply LinearMap.ext
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ φ y]
    simp [fun b => congrFun hc b]
  obtain ⟨κ', a, ha, w217862, hli⟩ := exists_linearIndependent' L u
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, w217862, w477261, finrank_top, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ κ' := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have w382661 : LinearIndependent L (Matrix.of fun i b => u ((a ∘ e) i) b).row :=
    hli.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at w382661
  exact w382661.ne_zero

end X

variable {L : Type} [Field L]

theorem w778853 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (S : Matrix ι κ L)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a)) :
    ∃ g : κ → ι, Function.Injective g ∧ (S.submatrix g id).det ≠ 0 ∧
      ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1 := by
  classical
  obtain ⟨w586492, hg0, w090100⟩ := X.w693691 (fun l : ι => S l) (by
    intro c hc
    have h0 := (Fintype.linearIndependent_iff.mp hS) c (by
      funext l
      simpa [Finset.sum_apply, mul_comm] using hc l)
    funext b
    exact h0 b)
  let F : (κ ↪ ι) → ℝ := fun e => v (S.submatrix e id).det
  have : Nonempty (κ ↪ ι) := ⟨⟨w586492, hg0⟩⟩
  obtain ⟨e0, he0⟩ := Finite.exists_max F
  have hpos : 0 < F e0 := lt_of_lt_of_le (v.pos w090100) (he0 ⟨w586492, hg0⟩)
  have hA : (S.submatrix e0 id).det ≠ 0 := fun h => by simp [F, h] at hpos
  refine ⟨e0, e0.injective, hA, ?_⟩
  intro l a
  set A := S.submatrix e0 id with w948971
  set X := S * A⁻¹ with w836095
  have w493827 : X * A = S := by
    rw [w836095, Matrix.mul_assoc, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
      Matrix.mul_one]
  have w908846 : S l = ∑ b, X l b • A b := by
    funext k
    rw [← w493827]
    simp [Matrix.mul_apply, Finset.sum_apply]
  have w500772 : (A.updateRow a (S l)).det = X l a * A.det := by
    rw [w908846, Matrix.det_updateRow_sum, smul_eq_mul]
  have hsub : A.updateRow a (S l) = S.submatrix (Function.update (⇑e0) a l) id := by
    ext i k
    by_cases h : i = a
    · subst h
      simp
    · simp [w948971, Matrix.updateRow_apply, h]
  have hle : v (A.updateRow a (S l)).det ≤ v A.det := by
    rw [hsub]
    by_cases hinj : Function.Injective (Function.update (⇑e0) a l)
    · exact he0 ⟨_, hinj⟩
    · obtain ⟨i, i', hii, w713276⟩ := Function.not_injective_iff.mp hinj
      rw [Matrix.det_zero_of_row_eq w713276 (by funext k; simp [hii])]
      simp
  rw [w500772, map_mul] at hle
  have w057364 : 0 < v A.det := v.pos hA
  by_contra hgt
  have w602823 := lt_of_not_ge hgt
  nlinarith

namespace X

lemma w755921 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M' : Matrix ι ι L) (S T T1 : Matrix ι κ L) (A' : Matrix κ κ L)
    (la' : ι → L) (a' : ℝ) (g : κ → ι) (hg : Function.Injective g) (hι : 1 ≤ Fintype.card ι)
    (w857782 : ∀ l b, v (T1 l b) ≤ 1) (hT : T = T1 * A')
    (w626475 : M' * S = diagonal la' * M' * T)
    (w771293 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    v M'.det * v (S.submatrix g id).det ≤
      w488808 v (Fintype.card ι) * a' * (∏ i, v885041 v M' i) * v A'.det := by
  classical
  subst hT
  let C := {j : ι // j ∉ Set.range g}
  have hinj : Function.Injective (Sum.elim g (Subtype.val : C → ι)) :=
    Function.Injective.sumElim hg Subtype.val_injective (fun a j h => j.2 ⟨a, h⟩)
  have hsurj : Function.Surjective (Sum.elim g (Subtype.val : C → ι)) := by
    intro i
    by_cases h : i ∈ Set.range g
    · obtain ⟨a, rfl⟩ := h
      exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩
  let e : κ ⊕ C ≃ ι := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have w249669 : ∀ b, e (Sum.inl b) = g b := fun b => rfl
  have w144906 : ∀ j : C, e (Sum.inr j) = j.1 := fun j => rfl
  have w228909 : ∀ b, e.symm (g b) = Sum.inl b := fun b => by
    rw [Equiv.symm_apply_eq]; rfl
  have w197227 : ∀ j : C, e.symm j.1 = Sum.inr j := fun j => by
    rw [Equiv.symm_apply_eq]; rfl
  let E : Matrix ι C L := Matrix.of fun l j => if l = j.1 then 1 else 0
  let P : Matrix ι (κ ⊕ C) L := fromCols S E
  have hP : (P.submatrix id e.symm).det = (S.submatrix g id).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    have w465220 : (P.submatrix id e.symm).submatrix e e =
        fromBlocks (S.submatrix g id) 0 (S.submatrix Subtype.val id) (1 : Matrix C C L) := by
      ext (b | j) (b' | k)
      · simp [P, w249669, w228909]
      · have w713276 : g b ≠ k.1 := fun h => k.2 ⟨b, h⟩
        simp [P, E, w249669, w713276]
      · simp [P, w144906]
      · simp [P, E, w144906, w197227, Matrix.one_apply]
        exact if_congr Subtype.ext_iff.symm rfl rfl
    rw [w465220, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  let w314287 : Matrix ι (κ ⊕ C) L := fromCols (diagonal la' * M' * T1) (M' * E)
  let B : Matrix (κ ⊕ C) (κ ⊕ C) L := fromBlocks A' 0 0 1
  have w432594 : M' * P = w314287 * B := by
    simp only [P, w314287, B, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, w626475]
    simp [Matrix.mul_assoc]
  have w557112 : M'.det * (S.submatrix g id).det = (w314287.submatrix id e.symm).det * A'.det := by
    have h1 : M' * P.submatrix id e.symm = (M' * P).submatrix id e.symm := by
      ext i c
      simp [Matrix.mul_apply]
    have h2 : (w314287 * B).submatrix id e.symm =
        w314287.submatrix id e.symm * B.submatrix e.symm e.symm :=
      Matrix.submatrix_mul w314287 B id e.symm e.symm e.symm.bijective
    have h3 : (B.submatrix e.symm e.symm).det = A'.det := by
      rw [Matrix.det_submatrix_equiv_self e.symm B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
        mul_one]
    rw [← hP, ← Matrix.det_mul, h1, w432594, h2, Matrix.det_mul, h3]
  have hentry : ∀ i c, v (w314287.submatrix id e.symm i c) ≤
      (if c ∈ Set.range g then v (la' i) * w220534 v (Fintype.card ι) else 1) * v885041 v M' i := by
    intro i c
    by_cases hc : c ∈ Set.range g
    · rw [if_pos hc]
      obtain ⟨b, rfl⟩ := hc
      have w107972 : w314287.submatrix id e.symm i (g b) = la' i * (M' * T1) i b := by
        simp [w314287, w228909, Matrix.mul_assoc, Matrix.diagonal_mul]
      rw [w107972, map_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
      have hs := w825274 v Finset.univ (fun l => M' i l * T1 l b) (v885041 v M' i)
        (w625462 v M' i) (by
          intro l _
          rw [map_mul]
          calc v (M' i l) * v (T1 l b) ≤ v885041 v M' i * 1 :=
                mul_le_mul (w854173 v M' i l) (w857782 l b) (v.nonneg _) (w625462 v M' i)
            _ = v885041 v M' i := mul_one _)
      simpa [Matrix.mul_apply, Finset.card_univ] using hs
    · rw [if_neg hc, one_mul]
      have w107972 : w314287.submatrix id e.symm i c = M' i c := by
        have h' := w197227 ⟨c, hc⟩
        simp [w314287, E, h', Matrix.mul_apply]
      rw [w107972]
      exact w854173 v M' i c
  have w317442 : ∀ σ : Equiv.Perm ι,
      (Finset.univ.filter (fun i => σ i ∈ Set.range g)).card = Fintype.card κ := by
    intro σ
    have w428092 : Finset.univ.filter (fun i => σ i ∈ Set.range g) =
        (Finset.univ.map ⟨g, hg⟩).map σ.symm.toEmbedding := by
      ext i
      simp
    rw [w428092, Finset.card_map, Finset.card_map, Finset.card_univ]
  have w916769 : 0 ≤ a' :=
    le_trans (Finset.prod_nonneg fun i _ => v.nonneg _) (w771293 _ (w317442 1))
  have hc1 := w230006 v hι
  have w059498 : 0 ≤ ∏ i, v885041 v M' i := Finset.prod_nonneg fun i _ => w625462 v M' i
  have w415378 : 0 ≤ w220534 v (Fintype.card ι) ^ Fintype.card κ := pow_nonneg (by linarith) _
  have w728137 : ∀ σ : Equiv.Perm ι, ∏ i, v (w314287.submatrix id e.symm i (σ i)) ≤
      a' * w220534 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, v885041 v M' i := by
    intro σ
    calc ∏ i, v (w314287.submatrix id e.symm i (σ i))
        ≤ ∏ i, (if σ i ∈ Set.range g then v (la' i) * w220534 v (Fintype.card ι) else 1) *
            v885041 v M' i :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hentry i (σ i))
      _ = (∏ i ∈ Finset.univ.filter (fun i => σ i ∈ Set.range g), v (la' i)) *
            w220534 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, v885041 v M' i := by
          rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_mul_distrib,
            Finset.prod_const, w317442 σ]
      _ ≤ a' * w220534 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, v885041 v M' i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (w771293 _ (w317442 σ)) w415378) w059498
  have hB0 : 0 ≤ a' * w220534 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, v885041 v M' i :=
    mul_nonneg (mul_nonneg w916769 w415378) w059498
  have w284141 := w083482 v (w314287.submatrix id e.symm) _ hB0 w728137
  have hk : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have w462571 : w220534 v (Fintype.card ι) ^ Fintype.card κ ≤
      w220534 v (Fintype.card ι) ^ Fintype.card ι := pow_le_pow_right₀ hc1 hk
  have hf1 := w230006 v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero (Fintype.card ι)))
  have hbound : v (w314287.submatrix id e.symm).det ≤ w488808 v (Fintype.card ι) * a' * ∏ i, v885041 v M' i := by
    rw [w059686]
    calc v (w314287.submatrix id e.symm).det
        ≤ w220534 v (Fintype.card ι).factorial *
            (a' * w220534 v (Fintype.card ι) ^ Fintype.card κ * ∏ i, v885041 v M' i) := w284141
      _ ≤ w220534 v (Fintype.card ι).factorial *
            (a' * w220534 v (Fintype.card ι) ^ Fintype.card ι * ∏ i, v885041 v M' i) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w462571 w916769) w059498
      _ = _ := by ring
  calc v M'.det * v (S.submatrix g id).det = v (w314287.submatrix id e.symm).det * v A'.det := by
        rw [← map_mul, ← map_mul, w557112]
    _ ≤ w488808 v (Fintype.card ι) * a' * (∏ i, v885041 v M' i) * v A'.det :=
        mul_le_mul_of_nonneg_right hbound (v.nonneg _)

end X

theorem w468464 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : AbsoluteValue L ℝ) (M M' : Matrix ι ι L) (S T : Matrix ι κ L)
    (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (hS : LinearIndependent L (fun a : κ => fun l : ι => S l a))
    (hT : LinearIndependent L (fun a : κ => fun l : ι => T l a))
    (la la' : ι → L) (w247499 : M * S = diagonal la * M * T)
    (w626475 : M' * S = diagonal la' * M' * T) (a a' : ℝ) (ha : 0 < a)
    (hk : 1 ≤ Fintype.card κ)
    (hla : ∀ I : Finset ι, I.card = Fintype.card κ → a ≤ ∏ i ∈ I, v (la i))
    (w771293 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤
      X.v282432 v M + X.v282432 v M' + 2 * Real.log (X.w488808 v (Fintype.card ι)) := by
  classical
  obtain ⟨g, hg, hA, hS1⟩ := w778853 v S hS
  obtain ⟨g', hg', hA', w857782⟩ := w778853 v T hT
  have w249735 : Fintype.card κ ≤ Fintype.card ι := Fintype.card_le_of_injective g hg
  have hι : 1 ≤ Fintype.card ι := le_trans hk w249735
  have w478351 : S = (S * (S.submatrix g id)⁻¹) * S.submatrix g id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  have w971312 : T = (T * (T.submatrix g' id)⁻¹) * T.submatrix g' id := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA'), Matrix.mul_one]
  have w300052 : ∀ i, la i ≠ 0 := by
    intro i hi
    obtain ⟨J, w513829, w380577⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
      (n := Fintype.card κ - 1) (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega)
    have w028466 : i ∉ J := fun h => by simpa using w513829 h
    have hc : (insert i J).card = Fintype.card κ := by
      rw [Finset.card_insert_of_notMem w028466, w380577]; omega
    have h := hla _ hc
    rw [Finset.prod_insert w028466, hi, map_zero, zero_mul] at h
    linarith
  have H1 := X.w755921 v M' S T (T * (T.submatrix g' id)⁻¹) (T.submatrix g' id) la' a' g hg hι
    w857782 w971312 w626475 w771293
  have w463283 : M * T = diagonal la⁻¹ * M * S := by
    have hd : diagonal la⁻¹ * diagonal la = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp [w300052 i]
    rw [Matrix.mul_assoc, w247499, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  have w710446 : ∀ I : Finset ι, I.card = Fintype.card κ → ∏ i ∈ I, v (la⁻¹ i) ≤ a⁻¹ := by
    intro I hI
    have hinv : ∏ i ∈ I, v (la⁻¹ i) = (∏ i ∈ I, v (la i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      simp [map_inv₀]
    rw [hinv]
    exact inv_anti₀ ha (hla I hI)
  have H2 := X.w755921 v M T S (S * (S.submatrix g id)⁻¹) (S.submatrix g id) la⁻¹ a⁻¹ g' hg' hι
    hS1 w478351 w463283 w710446
  have w057364 := v.pos hA
  have w775638 := v.pos hA'
  have w230514 := v.pos hM
  have w115110 := v.pos hM'
  have hP : 0 < ∏ i, X.v885041 v M i := Finset.prod_pos fun i _ => X.w525061 v M hM i
  have hP' : 0 < ∏ i, X.v885041 v M' i :=
    Finset.prod_pos fun i _ => X.w525061 v M' hM' i
  have hka := X.w659109 v hι
  have hK2 : 0 < X.w488808 v (Fintype.card ι) ^ 2 := pow_pos hka 2
  have w146387 : 0 < X.w488808 v (Fintype.card ι) ^ 2 * a⁻¹ := mul_pos hK2 (inv_pos.mpr ha)
  have w376242 : 0 < X.w488808 v (Fintype.card ι) ^ 2 * a⁻¹ * ∏ i, X.v885041 v M i := mul_pos w146387 hP
  have hQ : 0 < X.w488808 v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.v885041 v M i) * ∏ i, X.v885041 v M' i :=
    mul_pos w376242 hP'
  have key : (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det) ≤
      (a' * (X.w488808 v (Fintype.card ι) ^ 2 * a⁻¹ * (∏ i, X.v885041 v M i) * ∏ i, X.v885041 v M' i)) *
        (v (S.submatrix g id).det * v (T.submatrix g' id).det) := by
    have h := mul_le_mul H1 H2 (mul_nonneg (v.nonneg _) (v.nonneg _))
      (le_trans (mul_nonneg (v.nonneg _) (v.nonneg _)) H1)
    calc (v M.det * v M'.det) * (v (S.submatrix g id).det * v (T.submatrix g' id).det)
        = (v M'.det * v (S.submatrix g id).det) * (v M.det * v (T.submatrix g' id).det) := by
          ring
      _ ≤ _ := h
      _ = _ := by ring
  have w362322 := le_of_mul_le_mul_right key (mul_pos w057364 w775638)
  have hlhs : 0 < v M.det * v M'.det := mul_pos w230514 w115110
  have ha' : 0 < a' := by
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hQ.le
    linarith
  have w463900 := Real.log_le_log hlhs w362322
  rw [Real.log_mul w230514.ne' w115110.ne', Real.log_mul ha'.ne' hQ.ne', Real.log_mul w376242.ne' hP'.ne',
    Real.log_mul w146387.ne' hP.ne', Real.log_mul hK2.ne' (inv_pos.mpr ha).ne', Real.log_pow,
    Real.log_inv, Real.log_prod (fun i _ => (X.w525061 v M hM i).ne'),
    Real.log_prod (fun i _ => (X.w525061 v M' hM' i).ne')] at w463900
  unfold X.v282432
  push_cast at w463900
  linarith

end w018216
