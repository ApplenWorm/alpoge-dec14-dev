import P.M12807
import P.M68069
import P.M43443
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w524132
open MvPolynomial Module w955610
noncomputable section
variable {L : Type} [Field L] (O : ValuationSubring L) {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem w455492 (A : Matrix ι ι L) (n : ι → O.ValueGroup) (h : ∀ i j, O.valuation (A i j) ≤ n j) :
    O.valuation A.det ≤ ∏ j, n j := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ (fun σ _ => ?_)
  rw [Units.smul_def]
  have hs : O.valuation (((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, A (σ i) i) ≤ ∏ j, n j := by
    rw [Valuation.map_mul]
    have h1 : O.valuation ((Equiv.Perm.sign σ : ℤ) : L) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (intCast_mem O _)
    calc O.valuation ((Equiv.Perm.sign σ : ℤ) : L) * O.valuation (∏ i, A (σ i) i)
        ≤ O.valuation (∏ i, A (σ i) i) := mul_le_of_le_one_left' h1
      _ = ∏ i, O.valuation (A (σ i) i) := map_prod _ _ _
      _ ≤ ∏ j, n j := Finset.prod_le_prod (fun i _ => h _ _)
  simpa [zsmul_eq_mul] using hs
theorem w625885 (C : Matrix ι' ι L) (h : LinearIndependent L C) :
    ∃ g : ι' ↪ ι, (C.submatrix id g).det ≠ 0 := by
  obtain ⟨κ, a, ha, w477261, hli⟩ := exists_linearIndependent'.{0, 0, 0} L C.col
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hk : Fintype.card κ = Fintype.card ι' := by
    rw [← finrank_span_eq_card hli, w477261, ← Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_row]
    exact finrank_span_eq_card h
  let e : ι' ≃ κ := Fintype.equivOfCardEq hk.symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  have hc : LinearIndependent L (C.submatrix id (a ∘ e)).col := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hc)).ne_zero


theorem w568732 (P : Matrix ι' ι' L) (C : Matrix ι' ι L) (i : ι') (j : ι) :
    (P⁻¹ * C) i j = (P.det)⁻¹ * (P.updateCol i (fun k => C k j)).det := by
  rw [Matrix.inv_def, Matrix.smul_mul, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl

theorem w985639 (C : Matrix ι' ι L) (f : ι' → ι) (hf : ¬ Function.Injective f) :
    (C.submatrix id f).det = 0 := by
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨a, b, hab, w713276⟩ := hf
  exact Matrix.det_zero_of_column_eq w713276 (fun k => by simp [hab])

theorem w897455 (C : Matrix ι' ι L) (h : LinearIndependent L C) : ∃ (g : ι' ↪ ι) (P : Matrix ι' ι' L) (C₁ : Matrix ι' ι L),
    P.det ≠ 0 ∧ C = P * C₁ ∧ (∀ i j, C₁ i j ∈ O) ∧ C₁.submatrix id g = 1 := by
  obtain ⟨w586492, hg0⟩ := w625885 C h
  obtain ⟨g, -, hg⟩ := Finset.exists_max_image Finset.univ
    (fun g : ι' ↪ ι => O.valuation (C.submatrix id g).det) ⟨w586492, Finset.mem_univ _⟩
  have hP : (C.submatrix id g).det ≠ 0 := by
    intro h0
    have h1 := hg w586492 (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h1
    exact hg0 h1
  have hU : IsUnit (C.submatrix id g).det := isUnit_iff_ne_zero.mpr hP
  have hle : ∀ f : ι' → ι, O.valuation (C.submatrix id f).det ≤ O.valuation (C.submatrix id g).det := by
    intro f
    by_cases hf : Function.Injective f
    · exact hg ⟨f, hf⟩ (Finset.mem_univ _)
    · rw [w985639 C f hf, map_zero]
      exact zero_le
  refine ⟨g, C.submatrix id g, (C.submatrix id g)⁻¹ * C, hP, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.one_mul]
  · intro i j
    rw [w568732, ← ValuationSubring.valuation_le_one_iff]
    have w974735 : (C.submatrix id g).updateCol i (fun k => C k j) = C.submatrix id (Function.update g i j) := by
      ext k l
      by_cases hl : l = i
      · subst hl; simp
      · simp [Matrix.updateCol_apply, hl, Function.update_of_ne hl]
    rw [w974735, map_mul, map_inv₀]
    have w573381 : O.valuation (C.submatrix id g).det ≠ 0 := by
      rwa [Ne, Valuation.zero_iff]
    calc (O.valuation (C.submatrix id g).det)⁻¹ * O.valuation (C.submatrix id (Function.update g i j)).det
        ≤ (O.valuation (C.submatrix id g).det)⁻¹ * O.valuation (C.submatrix id g).det :=
          by gcongr; exact hle _
      _ = 1 := inv_mul_cancel₀ w573381
  · rw [← Matrix.nonsing_inv_mul _ hU]
    ext i j
    simp [Matrix.mul_apply]
theorem w717650 {κ : Type} [Fintype κ] [DecidableEq κ] (Y : Matrix κ κ L) (n : κ → O.ValueGroup)
    (h : ∀ i j, O.valuation (Y i j) ≤ n i) : O.valuation Y.det ≤ ∏ i, n i := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Valuation.map_sum_le
  intro σ _
  rw [map_mul, map_prod]
  have h1 : O.valuation (((Equiv.Perm.sign σ : ℤ) : L)) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O _)
  calc _ ≤ 1 * ∏ i, n i := mul_le_mul' h1 (Finset.prod_le_prod fun i _ => h i (σ i))
    _ = ∏ i, n i := one_mul _

theorem w635750 (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (g : ι' ↪ ι) (P : Matrix ι' ι' L) (C₁ : Matrix ι' ι L)
    (h1 : C₁.submatrix id g = 1) (t : O.ValueGroup) (h : ∀ i j, O.valuation ((P * C₁ * A) i j) ≤ t) :
    O.valuation P.det * O.valuation A.det ≤ t ^ Fintype.card ι' := by
  classical
  let e : ι' ⊕ {i // i ∉ Set.range g} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective g g.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range g))
  let B : Matrix ι' {i // i ∉ Set.range g} L := C₁.submatrix id Subtype.val
  let A₁ : Matrix ι' ι L := A.submatrix g id
  let A₂ : Matrix {i // i ∉ Set.range g} ι L := A.submatrix Subtype.val id
  have hc : C₁.submatrix id e = Matrix.fromCols 1 B := by
    ext j x
    cases x with
    | inl j' => rw [← h1]; rfl
    | inr k => rfl
  have hr : A.submatrix e id = Matrix.fromRows A₁ A₂ := by
    ext x c
    cases x <;> rfl
  have hCA : C₁ * A = A₁ + B * A₂ := by
    have hm := Matrix.fromCols_mul_fromRows (1 : Matrix ι' ι' L) B A₁ A₂
    rw [← hc, ← hr, Matrix.submatrix_mul_equiv, Matrix.one_mul] at hm
    simpa using hm
  let N : Matrix (ι' ⊕ {i // i ∉ Set.range g}) (ι' ⊕ {i // i ∉ Set.range g}) L :=
    Matrix.fromBlocks P (P * B) 0 1
  have w190548 : A.submatrix e e = Matrix.fromRows (A₁.submatrix id e) (A₂.submatrix id e) := by
    ext x c
    cases x <;> rfl
  have hX : ∀ x c, (N * A.submatrix e e) x c =
      Sum.elim (fun j => (P * C₁ * A) j (e c)) (fun k => A k.1 (e c)) x := by
    intro x c
    rw [w190548, Matrix.fromBlocks_mul_fromRows]
    cases x with
    | inl j =>
      rw [Matrix.fromRows_apply_inl, Sum.elim_inl, Matrix.mul_assoc P C₁ A, hCA]
      simp only [Matrix.mul_add, Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply, id]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      congr 1
      exact Finset.sum_comm
    | inr k =>
      rw [Matrix.fromRows_apply_inr]
      simp [A₂]
  have w557112 : (N * A.submatrix e e).det = P.det * A.det := by
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_submatrix_equiv_self]
  rw [← map_mul, ← w557112]
  calc _ ≤ ∏ x, Sum.elim (fun _ => t) (fun _ => (1 : O.ValueGroup)) x := by
        apply w717650
        intro x c
        rw [hX]
        cases x with
        | inl j => exact h j (e c)
        | inr k => exact (O.valuation_le_one_iff _).2 (hA _ _)
    _ = t ^ Fintype.card ι' := by
        rw [Fintype.prod_sum_type]; simp
theorem w451419 (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (S : Submodule L (ι → L)) (t : O.ValueGroup)
    (h : ∀ c ∈ S, (∀ i, c i ∈ O) → ∀ j, O.valuation (Matrix.vecMul c A j) ≤ t) : O.valuation A.det ≤ t ^ finrank L S := by
  classical
  set b := Module.finBasis L S with hb
  let C : Matrix (Fin (finrank L S)) ι L := Matrix.of fun i => (b i : ι → L)
  have hC : LinearIndependent L C := by
    have := b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    exact this
  obtain ⟨g, P, C₁, hP, w095606, hC₁, h1⟩ := w897455 O C hC
  have w908846 : ∀ (M : Matrix (Fin (finrank L S)) (Fin (finrank L S)) L) i, (M * C) i ∈ S := by
    intro M i
    have : (M * C) i = ∑ k, M i k • C k := by
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (b k).2
  have w821773 : C₁ = P⁻¹ * C := by
    rw [w095606, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP), Matrix.one_mul]
  have key := w635750 O A hA g 1 C₁ h1 t (by
    intro i j
    rw [Matrix.one_mul]
    have hmem : C₁ i ∈ S := by rw [w821773]; exact w908846 _ i
    have := h (C₁ i) hmem (fun k => hC₁ i k) j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this)
  simpa using key
theorem w779582 (A : Matrix ι ι L) (hA : ∀ i j, A i j ∈ O) (C : Matrix ι' ι L) (B : Matrix ι ι' L) (t : O.ValueGroup)
    (n : ι' → O.ValueGroup) (h : ∀ i j, O.valuation ((C * A) i j) ≤ t) (hB : ∀ j i, O.valuation (B j i) ≤ n i) :
    O.valuation (C * B).det * O.valuation A.det ≤ t ^ Fintype.card ι' * ∏ i, n i := by
  classical
  by_cases hd : (C * B).det = 0
  · rw [hd, map_zero, zero_mul]; exact zero_le
  have hli : LinearIndependent L C := by
    have h1 := Matrix.linearIndependent_rows_of_det_ne_zero hd
    have h2 : (fun i => (C * B) i) = B.vecMulLinear ∘ C := by
      funext i j; rfl
    rw [h2] at h1
    exact LinearIndependent.of_comp _ h1
  obtain ⟨g, P, C₁, -, rfl, w821773, h1⟩ := w897455 O C hli
  have hs := w635750 O A hA g P C₁ h1 t h
  have w573381 : O.valuation (C₁ * B).det ≤ ∏ i, n i := by
    apply w455492
    intro i j
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    calc O.valuation (C₁ i k) * O.valuation (B k j) ≤ 1 * n j :=
          mul_le_mul' ((O.valuation_le_one_iff _).2 (w821773 i k)) (hB k j)
      _ = n j := one_mul _
  rw [Matrix.mul_assoc, Matrix.det_mul, map_mul, mul_right_comm]
  exact mul_le_mul' hs w573381
theorem w811533 [CharZero L] (χ : Matrix ι ι L →* L) (i j : ι) (hij : i ≠ j) (c : L) :
    χ (Matrix.transvection i j c) = 1 := by
  set D : Matrix ι ι L := Matrix.diagonal (Function.update 1 i 2) with hD
  set D' : Matrix ι ι L := Matrix.diagonal (Function.update 1 i (1 / 2)) with hD'
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  have w065424 : D * D' = 1 := by
    rw [hD, hD', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      simp [h2]
    · simp [Function.update_of_ne hk]
  have hconj : D * Matrix.transvection i j c * D' = Matrix.transvection i j (c + c) := by
    ext a b
    rw [hD, hD', Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      Function.update_apply, Pi.one_apply]
    simp only [@eq_comm _ i a, @eq_comm _ j b, @eq_comm _ i b]
    by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases hab : a = b <;> by_cases hbj : b = j <;>
      (simp_all; try ring)
  have hsq : χ (Matrix.transvection i j c) * χ (Matrix.transvection i j c) =
      χ (Matrix.transvection i j c) := by
    rw [← map_mul, Matrix.transvection_mul_transvection_same i j hij, ← hconj, map_mul, map_mul,
      mul_comm (χ D) (χ _), mul_assoc, ← map_mul, w065424, map_one, mul_one]
  have hu : χ (Matrix.transvection i j c) * χ (Matrix.transvection i j (-c)) = 1 := by
    rw [← map_mul, Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
      Matrix.transvection_zero, map_one]
  have w713276 : χ (Matrix.transvection i j c) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hu
    exact zero_ne_one hu
  exact mul_left_cancel₀ w713276 (hsq.trans (mul_one _).symm)

theorem w958896 (χ : Matrix ι ι L →* L) (d : ι → L) (i j : ι) :
    χ (Matrix.diagonal (d ∘ Equiv.swap i j)) = χ (Matrix.diagonal d) := by
  have h1 : Matrix.swap L i j * Matrix.diagonal d * Matrix.swap L i j =
      Matrix.diagonal (d ∘ Equiv.swap i j) := by
    simp [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_diagonal_equiv]
  rw [← h1, map_mul, map_mul, mul_comm (χ _) (χ (Matrix.diagonal d)), mul_assoc, ← map_mul,
    Matrix.swap_mul_self, map_one, mul_one]
theorem w581479 (χ : Matrix ι ι L →* L) (a : L) (i j : ι) :
    χ (Matrix.diagonal (Pi.mulSingle i a)) = χ (Matrix.diagonal (Pi.mulSingle j a)) := by
  have h : (Pi.mulSingle j a : ι → L) ∘ Equiv.swap i j = Pi.mulSingle i a := by
    funext k
    simp only [Function.comp_apply, Pi.mulSingle_apply, Equiv.swap_apply_def]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hij : i = j <;> simp_all
  rw [← h, w958896]

theorem w358496 (χ : Matrix ι ι L →* L) (d : ι → L) :
    χ (Matrix.diagonal d) ^ Fintype.card ι = χ (Matrix.diagonal fun _ => ∏ k, d k) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [Fintype.card_eq_zero, pow_zero, Subsingleton.elim (Matrix.diagonal _) (1 : Matrix ι ι L),
      map_one]
  let g : (ι → L) →* L := χ.comp (Matrix.diagonalRingHom ι L).toMonoidHom
  let f : L →* L := g.comp (MonoidHom.mulSingle (fun _ : ι => L) i₀)
  have hf : ∀ e : ι → L, χ (Matrix.diagonal e) = f (∏ k, e k) := by
    intro e
    have h1 : χ (Matrix.diagonal e) = g e := rfl
    have h2 : g e = g (∏ k, Pi.mulSingle k (e k)) := by rw [Finset.univ_prod_mulSingle]
    rw [h1, h2, map_prod, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    exact w581479 χ (e k) k i₀
  rw [hf, hf, ← map_pow, Finset.prod_const, Finset.card_univ]

theorem w833841 [CharZero L] (χ : Matrix ι ι L →* L) (M : Matrix ι ι L) (h : M.det ≠ 0) :
    χ M ^ Fintype.card ι = χ (M.det • (1 : Matrix ι ι L)) := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun A => χ A ^ Fintype.card ι = χ (A.det • (1 : Matrix ι ι L))) M h ?_ ?_ ?_
  · intro D _
    rw [Matrix.det_diagonal, Matrix.smul_one_eq_diagonal]
    exact w358496 χ D
  · intro t
    have ht : t.toMatrix = Matrix.transvection t.i t.j t.c := rfl
    rw [ht, Matrix.det_transvection_of_ne _ _ t.hij, one_smul, map_one,
      w811533 χ t.i t.j t.hij t.c, one_pow]
  · intro A B _ _ hA hB
    rw [map_mul, mul_pow, hA, hB, ← map_mul, Matrix.det_mul]
    simp only [Matrix.smul_one_eq_diagonal, Matrix.diagonal_mul_diagonal]
theorem w224125 {k κ : Type} [Field k] [CharZero k] [Fintype κ] (p : κ → Polynomial k)
    (hp : ∀ i, p i ≠ 0) : ∃ t : ℕ, ∀ i, (p i).eval (t : k) ≠ 0 := by
  by_contra h
  push Not at h
  have hq : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  apply hq
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := k)))
  rintro _ ⟨t, rfl⟩
  obtain ⟨i, hi⟩ := h t
  show Polynomial.eval (t : k) (∏ i, p i) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

theorem w082062 [CharZero L] (hO : ∀ q : ℚ, (q : L) ∈ O) : CharZero (IsLocalRing.ResidueField O) := by
  apply charZero_of_inj_zero
  intro n hn
  by_contra w143865
  have hu : IsUnit (n : O) := by
    refine IsUnit.of_mul_eq_one (⟨((1 / n : ℚ) : L), hO _⟩ : O) ?_
    apply Subtype.ext
    have : (n : L) ≠ 0 := by exact_mod_cast w143865
    simp [this]
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit] at hu
  exact hu (by simpa using hn)

theorem w235718 (e : ι → ℕ) (he : Function.Injective e) (y : ι → L) :
    ∃ p : Polynomial (IsLocalRing.ResidueField O), p ≠ 0 ∧ ∀ t : ℕ, p.eval (t : IsLocalRing.ResidueField O) ≠ 0 →
      O.valuation (∑ a, ((t ^ e a : ℕ) : L) * y a) = w874281 O y := by
  by_cases hy : ∀ a, y a = 0
  · refine ⟨1, one_ne_zero, fun t _ => ?_⟩
    simp only [hy, mul_zero, Finset.sum_const_zero, map_zero, w874281]
    exact le_antisymm zero_le (Finset.sup_le fun _ _ => le_rfl)
  push Not at hy
  obtain ⟨b, hb⟩ := hy
  obtain ⟨a0, -, ha0⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨b, Finset.mem_univ _⟩ (fun a => O.valuation (y a))
  have hM : w874281 O y = O.valuation (y a0) := ha0
  have hle : ∀ a, O.valuation (y a) ≤ O.valuation (y a0) := fun a => by
    rw [← hM]; exact Finset.le_sup (f := fun a => O.valuation (y a)) (Finset.mem_univ a)
  have hy0 : y a0 ≠ 0 := by
    intro h0
    have := hle b
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at this
    exact hb this
  have hz : ∀ a, y a / y a0 ∈ O := by
    intro a
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hle a) zero_le
  let z : ι → O := fun a => ⟨y a / y a0, hz a⟩
  have w922698 : z a0 = 1 := Subtype.ext (by simp [z, div_self hy0])
  refine ⟨∑ a, Polynomial.C (IsLocalRing.residue O (z a)) * Polynomial.X ^ (e a), ?_, ?_⟩
  · intro h0
    have := congrArg (fun q => q.coeff (e a0)) h0
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single a0 (fun a _ ha => by simp [show e a0 ≠ e a from fun h => ha (he h).symm]) (by simp)] at this
    simp [w922698] at this
  · intro t ht
    have w000881 : (∑ a, Polynomial.C (IsLocalRing.residue O (z a)) * Polynomial.X ^ (e a)).eval
        (t : IsLocalRing.ResidueField O) = IsLocalRing.residue O (∑ a, z a * (t : O) ^ e a) := by
      simp [Polynomial.eval_finsetSum, map_sum]
    rw [w000881, IsLocalRing.residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff] at ht
    have hsum : (∑ a, ((t ^ e a : ℕ) : L) * y a) = y a0 * ((∑ a, z a * (t : O) ^ e a : O) : L) := by
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [z]
      field_simp
    rw [hsum, map_mul, ht, mul_one, hM]

theorem w225766 [CharZero L] (hO : ∀ q : ℚ, (q : L) ∈ O) (y : ι' → ι → L) :
    ∃ c : ι → ℕ, ∀ i, O.valuation (∑ a, c a * y i a) = w874281 O (y i) := by
  have := w082062 O hO
  let e : ι → ℕ := fun a => (Fintype.equivFin ι a : ℕ)
  have he : Function.Injective e := fun a b h => (Fintype.equivFin ι).injective (Fin.ext h)
  choose p hp w167635 using fun i => w235718 O e he (y i)
  obtain ⟨t, ht⟩ := w224125 p hp
  exact ⟨fun a => t ^ e a, fun i => w167635 i t (ht i)⟩
def w712033 (E : Subfield L) (z : v954643 L 2) : Prop :=
  ∀ (G : v514832 L 2) (m : ℕ), G.IsHomogeneous m → (∀ α, G.coeff α ∈ E) → eval z G = 0 → G = 0
theorem w809886 {k : ℕ} (E : Subfield L) (M : Matrix (Fin k) (Fin k) L)
    (hM : ∀ i j, M i j ∈ E) : M.det ∈ E := by
  have hE : M = (E.subtype : E →+* L).mapMatrix (Matrix.of fun i j => (⟨M i j, hM i j⟩ : E)) := by
    ext i j; rfl
  rw [hE, ← RingHom.map_det]
  exact SetLike.coe_mem _
theorem w538285 {n m : ℕ} (g : Fin n → v514832 L 2) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → v954643 L 2) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, w712033 (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 := by
  revert g hg hm E z hc hz h
  induction n with
  | zero =>
    intro g hg hm E z hc hz h
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    intro g hg hm E z hc hz h w557112
    set M : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Matrix.of fun a i => eval (z i) (g a) with w357003
    rw [Matrix.det_succ_column _ (Fin.last n)] at w557112
    set c : Fin (n + 1) → L := fun a =>
      (-1) ^ (a + Fin.last n : ℕ) * (M.submatrix a.succAbove (Fin.last n).succAbove).det with w839225
    have w159613 : ∀ a, c a ∈ E (Fin.last n) := by
      intro a
      refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (w809886 _ _ ?_)
      intro b j
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply]
      refine MvPolynomial.eval_mem (fun α _ => hc _ _ α) (fun t => hz _ _ ?_ t)
      rw [Fin.succAbove_last]
      exact Fin.castSucc_lt_last j
    set G : v514832 L 2 := ∑ a, c a • g a with w281082
    have w736210 : G = 0 := by
      apply h (Fin.last n) G m
      · have hmem : G ∈ homogeneousSubmodule (Fin 3) L m :=
          Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (hm a))
        exact (mem_homogeneousSubmodule _ _).1 hmem
      · intro α
        simp only [G, coeff_sum, coeff_smul, smul_eq_mul]
        exact sum_mem fun a _ => mul_mem (w159613 a) (hc _ _ _)
      · rw [← w557112, w281082, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [c, M, smul_eval, Matrix.of_apply]
        ring
    have w579418 := (Fintype.linearIndependent_iff.1 hg) c w736210 (Fin.last n)
    have w713276 : c (Fin.last n) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      have w680186 := ih (g ∘ Fin.castSucc) (hg.comp _ (Fin.castSucc_injective n)) (fun a => hm _)
        (E ∘ Fin.castSucc) (z ∘ Fin.castSucc) (fun i a α => hc _ _ α)
        (fun i j hij a => hz _ _ (Fin.castSucc_lt_castSucc_iff.2 hij) a) (fun i => h _)
      convert w680186 using 2
      ext a i
      simp [M, Fin.succAbove_last]
    exact w713276 w579418
theorem w294166 (k : ℕ) : 2 * ∑ a ∈ Finset.range (k + 1), (k + 1 - a) = (k + 1) * (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have : ∀ a ∈ Finset.range (k + 1), k + 1 + 1 - (a + 1) = k + 1 - a := fun a _ => Nat.add_sub_add_right _ _ _
    rw [Finset.sum_congr rfl this, mul_add, ih]
    ring_nf
    omega

noncomputable def w727388 (k : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range (k + 1)).sigma fun a => Finset.range (k + 1 - a)

theorem w202424 (α : Fin 2 →₀ ℕ) : α.degree = α 0 + α 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

noncomputable def w328244 (k : ℕ) : w611616 2 k ≃ w727388 k where
  toFun α := ⟨⟨α.1 0, α.1 1⟩, by
    have h := α.2
    rw [w202424] at h
    simp only [w727388, Finset.mem_sigma, Finset.mem_range]
    omega⟩
  invFun p := ⟨Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2, by
    have h := p.2
    simp only [w727388, Finset.mem_sigma, Finset.mem_range] at h
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega⟩
  left_inv α := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv p := by
    obtain ⟨⟨a, b⟩, h⟩ := p
    simp

theorem w542278 (k : ℕ) : 2 * Fintype.card (w611616 2 k) = (k + 1) * (k + 2) := by
  rw [Fintype.card_congr (w328244 k), Fintype.card_coe, w727388, Finset.card_sigma]
  simp only [Finset.card_range]
  exact w294166 k
def w828954 (k : ℕ) : w611616 2 k ≃ {d : Fin 3 →₀ ℕ | d.degree = k} where
  toFun α := ⟨Finsupp.equivFunOnFinite.symm ![k - α.1.degree, α.1 0, α.1 1], by
    have h := α.2
    simp only [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    omega⟩
  invFun d := ⟨Finsupp.equivFunOnFinite.symm ![d.1 1, d.1 2], by
    have h := d.2
    simp only [Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
    omega⟩
  left_inv α := by
    apply Subtype.ext
    ext i
    fin_cases i
    all_goals simp
  right_inv d := by
    have h := d.2
    simp only [Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [Finsupp.degree_eq_sum, Fin.sum_univ_two] <;> omega

theorem w728703 (k : ℕ) (α : w611616 2 k) : (((w828954 k) α).1 : Fin 3 →₀ ℕ) =
    Finsupp.equivFunOnFinite.symm ![k - α.1.degree, α.1 0, α.1 1] := rfl

theorem w592546 (s : Set (Fin 3 →₀ ℕ)) (d : s) :
    ((basisRestrictSupport L s d : MvPolynomial (Fin 3) L)) = monomial d.1 1 := by
  ext m
  rw [coeff_monomial]
  by_cases hm : m ∈ s
  · have h1 : ((basisRestrictSupport L s d : MvPolynomial (Fin 3) L)).coeff m =
        (basisRestrictSupport L s).repr (basisRestrictSupport L s d) ⟨m, hm⟩ := rfl
    rw [h1, Basis.repr_self, Finsupp.single_apply]
    by_cases hdm : d.1 = m
    · rw [if_pos hdm, if_pos (Subtype.ext hdm)]
    · rw [if_neg hdm, if_neg (fun h => hdm (congrArg Subtype.val h))]
  · have h2 : (↑(basisRestrictSupport L s d : MvPolynomial (Fin 3) L).support : Set (Fin 3 →₀ ℕ)) ⊆ s :=
      (basisRestrictSupport L s d).2
    rw [if_neg (fun (h : d.1 = m) => hm (h ▸ d.2))]
    by_contra h3
    exact hm (h2 (mem_support_iff.mpr h3))

theorem w312055 (k : ℕ) : ∃ μ : Basis (w611616 2 k) L (homogeneousSubmodule (Fin 3) L k),
    ∀ α, (μ α : v514832 L 2) = X 0 ^ (k - α.1.degree) * (X 1 ^ α.1 0 * X 2 ^ α.1 1) := by
  have h : restrictSupport L {d : Fin 3 →₀ ℕ | d.degree = k} = homogeneousSubmodule (Fin 3) L k := by
    rw [homogeneousSubmodule_eq_finsupp_supported, restrictSupport]
  refine ⟨((basisRestrictSupport L _).map (LinearEquiv.ofEq _ _ h)).reindex (w828954 k).symm, fun α => ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
  simp only [LinearEquiv.coe_ofEq_apply]
  have e2 : (((w828954 k) α).1 : Fin 3 →₀ ℕ) = Finsupp.single 0 (k - α.1.degree) +
      (Finsupp.single 1 (α.1 0) + Finsupp.single 2 (α.1 1)) := by
    rw [w728703]
    ext i
    fin_cases i <;> simp [Finsupp.single_apply]
  rw [w592546, e2, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
    monomial_mul_monomial, mul_one, mul_one]
def w154657 (Φ : Fin 3 → v514832 L 2) (a b : ℕ) (g : v514832 L 2) : Prop :=
  ∃ (p : Fin a → Fin 3) (q : Fin b → Fin 3), g = (∏ i, Φ (p i)) * ∏ i, X (q i)
theorem w831142 (P Φ : v514832 L 2) (s : ℕ) (hΦ : Φ.IsHomogeneous s) (n : ℕ) :
    homogeneousComponent (n + s) (P * Φ) = homogeneousComponent n P * Φ := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  rw [Finset.sum_mul, map_sum]
  have key : ∀ i, homogeneousComponent (n + s) (homogeneousComponent i P * Φ) =
      if n = i then homogeneousComponent n P * Φ else 0 := by
    intro i
    rw [homogeneousComponent_of_mem (m := n + s) (n := i + s)
      ((mem_homogeneousSubmodule _ _).2 ((homogeneousComponent_isHomogeneous i P).mul hΦ))]
    by_cases hi : n = i
    · subst hi; simp
    · have h2 : n + s ≠ i + s := by omega
      simp [h2, hi]
  simp_rw [key]
  rw [Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [homogeneousComponent_eq_zero, zero_mul]
    simp only [Finset.mem_range, not_lt] at hn
    omega

theorem w612184 (T : Submodule L (v514832 L 2)) (n : ℕ)
    (hT : ∀ d : Fin 3 →₀ ℕ, d.degree = n → monomial d (1 : L) ∈ T) (G : v514832 L 2) (hG : G.IsHomogeneous n) :
    G ∈ T := by
  rw [G.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have w795580 : d.degree = n := by
    have := hG (mem_support_iff.1 hd)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  have : monomial d (G.coeff d) = G.coeff d • monomial d (1 : L) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (hT d w795580)

theorem w157223 (b : ℕ) : ∀ d : Fin 3 →₀ ℕ, d.degree = b →
    ∃ q : Fin b → Fin 3, (monomial d (1 : L) : v514832 L 2) = ∏ i, X (q i) := by
  induction b with
  | zero =>
    intro d hd
    refine ⟨Fin.elim0, ?_⟩
    have : d = 0 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
      ext i; fin_cases i <;> simp <;> omega
    subst this; simp
  | succ b ih =>
    intro d hd
    obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, hc 0, hc 1, hc 2] at hd
      omega
    have hle : Finsupp.single j 1 ≤ d := by
      intro i
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · exact Nat.zero_le _
    have hsplit : d = (d - Finsupp.single j 1) + Finsupp.single j 1 := (tsub_add_cancel_of_le hle).symm
    have w795580 : (d - Finsupp.single j 1).degree = b := by
      have := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single] at this
      omega
    obtain ⟨q, hq⟩ := ih _ w795580
    refine ⟨Fin.cons j q, ?_⟩
    have hX : (monomial (Finsupp.single j 1) (1 : L) : v514832 L 2) = X j := by
      rw [← X_pow_eq_monomial, pow_one]
    rw [Fin.prod_univ_succ, hsplit, ← mul_one (1 : L), ← monomial_mul_monomial, hq, hX]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

theorem w387413 (Φ : Fin 3 → v514832 L 2) (a b : ℕ) (i : Fin 3) (G : v514832 L 2)
    (hG : G ∈ Submodule.span L {g | w154657 Φ a b g}) : G * Φ i ∈ Submodule.span L {g | w154657 Φ (a + 1) b g} := by
  have h1 : G * Φ i ∈ Submodule.map (LinearMap.mulRight L (Φ i)) (Submodule.span L {g | w154657 Φ a b g}) :=
    ⟨G, hG, rfl⟩
  rw [← Submodule.span_image] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨g, ⟨p, q, rfl⟩, rfl⟩
  refine ⟨Fin.cons i p, q, ?_⟩
  rw [Fin.prod_univ_succ]
  simp only [LinearMap.mulRight_apply, Fin.cons_zero, Fin.cons_succ]
  ring

theorem w907915 {s b₀ : ℕ} (Φ : Fin 3 → v514832 L 2) (hΦ : ∀ i, (Φ i).IsHomogeneous s)
    (A : Fin 3 → Fin 3 → v514832 L 2) (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a : ℕ) :
    ∀ G : v514832 L 2, G.IsHomogeneous (a * s + 3 * b₀) → G ∈ Submodule.span L {g | w154657 Φ a (3 * b₀) g} := by
  induction a with
  | zero =>
    refine w612184 _ _ fun d hd => ?_
    obtain ⟨q, hq⟩ := w157223 (L := L) (0 * s + 3 * b₀) d hd
    refine Submodule.subset_span ⟨Fin.elim0, fun i => q (Fin.cast (by simp) i), ?_⟩
    rw [hq]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact (Fin.prod_congr' (fun i => X (q i)) (by simp)).symm
  | succ a ih =>
    refine w612184 _ _ fun d hd => ?_
    obtain ⟨j, hj⟩ : ∃ j, b₀ ≤ d j := by
      by_contra hc
      push Not at hc
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hd
      have := hc 0; have := hc 1; have := hc 2
      nlinarith
    have hle : Finsupp.single j b₀ ≤ d := by
      intro i
      rw [Finsupp.single_apply]
      split_ifs with hi
      · subst hi; exact hj
      · exact Nat.zero_le _
    have hsplit : d = (d - Finsupp.single j b₀) + Finsupp.single j b₀ := (tsub_add_cancel_of_le hle).symm
    have hm : (monomial d (1 : L) : v514832 L 2) = ∑ i, (monomial (d - Finsupp.single j b₀) (1 : L) * A j i) * Φ i := by
      conv_lhs => rw [hsplit, ← mul_one (1 : L), ← monomial_mul_monomial, ← X_pow_eq_monomial, h j]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hhom : (monomial d (1 : L) : v514832 L 2).IsHomogeneous ((a * s + 3 * b₀) + s) := by
      refine isHomogeneous_monomial _ ?_
      rw [hd]; ring
    rw [← homogeneousComponent_eq_self hhom, hm, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [w831142 _ _ s (hΦ i)]
    exact w387413 Φ a _ i _ (ih _ (homogeneousComponent_isHomogeneous _ _))

theorem w372156 {s b₀ : ℕ} (Φ : Fin 3 → v514832 L 2) (hΦ : ∀ i, (Φ i).IsHomogeneous s) (A : Fin 3 → Fin 3 → v514832 L 2)
    (h : ∀ j, X j ^ b₀ = ∑ i, A j i * Φ i) (a k : ℕ) (hk : k = a * s + 3 * b₀) :
    ∃ g : Basis (w611616 2 k) L (homogeneousSubmodule (Fin 3) L k), ∀ α, w154657 Φ a (3 * b₀) (g α) := by
  subst hk
  obtain ⟨μ, -⟩ := w312055 (L := L) (a * s + 3 * b₀)
  let S : Set (homogeneousSubmodule (Fin 3) L (a * s + 3 * b₀)) := {v | w154657 Φ a (3 * b₀) (v : v514832 L 2)}
  obtain ⟨B, hBS, w477261, hli⟩ := exists_linearIndependent L S
  have w102701 : (homogeneousSubmodule (Fin 3) L (a * s + 3 * b₀)).subtype '' S = {g | w154657 Φ a (3 * b₀) g} := by
    ext g
    constructor
    · rintro ⟨v, w573381, rfl⟩
      exact w573381
    · intro hg
      refine ⟨⟨g, ?_⟩, hg, rfl⟩
      obtain ⟨p, q, rfl⟩ := hg
      have h1 := IsHomogeneous.prod Finset.univ (fun i => Φ (p i)) (fun _ => s) (fun i _ => hΦ (p i))
      have h2 := IsHomogeneous.prod Finset.univ (fun i => (X (q i) : v514832 L 2)) (fun _ => 1)
        (fun i _ => isHomogeneous_X L (q i))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1 h2
      rw [mem_homogeneousSubmodule]
      exact h1.mul h2
  have htop : ⊤ ≤ Submodule.span L (Set.range ((↑) : B → homogeneousSubmodule (Fin 3) L (a * s + 3 * b₀))) := by
    rw [Subtype.range_coe, w477261]
    rintro v -
    have w573381 : (v : v514832 L 2) ∈ Submodule.span L {g | w154657 Φ a (3 * b₀) g} :=
      w907915 Φ hΦ A h a v ((mem_homogeneousSubmodule _ _).1 v.2)
    rw [← w102701, Submodule.span_image] at w573381
    obtain ⟨w, hw, hwv⟩ := w573381
    have w602327 : w = v := Subtype.ext hwv
    rwa [← w602327]
  let w128421 := Basis.mk hli htop
  refine ⟨w128421.reindex (w128421.indexEquiv μ), fun α => ?_⟩
  rw [Basis.reindex_apply, Basis.mk_apply]
  exact hBS (Subtype.property _)

end
end w901613.w524132
