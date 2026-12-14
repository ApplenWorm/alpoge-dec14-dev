module
public import P.M85490

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open Matrix Finset

variable {R : Type} [CommRing R] {n s : ℕ}

theorem w917865 (I : Fin (n.choose s)) : StrictMono (w988794 n s I) := by
  unfold w988794
  exact (Finset.orderEmbOfFin _ _).strictMono

theorem w034518 (I : Fin (n.choose s)) :
    Set.range (w988794 n s I) = (((w637225 n s).symm I).1 : Set (Fin n)) := by
  unfold w988794
  exact Finset.range_orderEmbOfFin _ _

theorem w242682 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
  rw [← det_transpose, transpose_mul, det_apply']
  simp only [mul_apply, transpose_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← det_transpose, det_apply', mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply, submatrix_apply, id, prod_mul_distrib]
  ring

theorem w324289 (B : Matrix (Fin n) (Fin s) R)
    {r : Fin s → Fin n} (h : ¬ Function.Injective r) : (B.submatrix r id).det = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, w713276⟩ := h
  exact det_zero_of_row_eq w713276 (by funext k; simp [hij])

theorem w996454 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R)
    (f : Fin s → Fin n) :
    ∑ σ : Equiv.Perm (Fin s), (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det =
      (A.submatrix id f).det * (B.submatrix f id).det := by
  have hs : ∀ σ : Equiv.Perm (Fin s), (B.submatrix (f ∘ σ) id).det =
      Equiv.Perm.sign σ * (B.submatrix f id).det := by
    intro σ
    rw [← det_permute σ (B.submatrix f id), submatrix_submatrix]
    rfl
  have hA : (A.submatrix id f).det =
      ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (f (σ i)) := by
    rw [← det_transpose, det_apply']
    rfl
  simp only [hs]
  rw [hA, sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem w733872 :
    Function.Injective (fun p : Fin (n.choose s) × Equiv.Perm (Fin s) => w988794 n s p.1 ∘ p.2) := by
  rintro ⟨I, σ⟩ ⟨J, τ⟩ h
  simp only at h
  have hr : Set.range (w988794 n s I) = Set.range (w988794 n s J) := by
    rw [← σ.surjective.range_comp (w988794 n s I), ← τ.surjective.range_comp (w988794 n s J), h]
  have hIJ : I = J := by
    apply (w637225 n s).symm.injective
    rw [w034518, w034518] at hr
    exact Subtype.ext (by exact_mod_cast hr)
  subst hIJ
  have hst : σ = τ := by
    ext i
    have hi := congrFun h i
    simp only [Function.comp] at hi
    exact congrArg Fin.val ((w917865 I).injective hi)
  subst hst
  rfl

theorem w004073 {r : Fin s → Fin n} (hr : Function.Injective r) :
    ∃ p : Fin (n.choose s) × Equiv.Perm (Fin s), w988794 n s p.1 ∘ p.2 = r := by
  classical
  have hc : (Finset.univ.image r).card = s := by
    rw [card_image_of_injective _ hr, card_univ, Fintype.card_fin]
  obtain ⟨I, hI⟩ : ∃ I, (w637225 n s).symm I = ⟨Finset.univ.image r, hc⟩ :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have hmem : ∀ i, ∃ j, w988794 n s I j = r i := by
    intro i
    have hri : r i ∈ Set.range (w988794 n s I) := by
      rw [w034518, hI]
      simp
    exact hri
  choose τ hτ using hmem
  have hτi : Function.Injective τ := by
    intro i j hij
    apply hr
    rw [← hτ i, ← hτ j, hij]
  exact ⟨(I, Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi)), funext fun i => hτ i⟩

theorem w118031 (A : Matrix (Fin s) (Fin n) R) (B : Matrix (Fin n) (Fin s) R) :
    (A * B).det = ∑ I : Fin (n.choose s),
      (A.submatrix id (w988794 n s I)).det * (B.submatrix (w988794 n s I) id).det := by
  rw [w242682]
  symm
  calc ∑ I : Fin (n.choose s),
        (A.submatrix id (w988794 n s I)).det * (B.submatrix (w988794 n s I) id).det
      = ∑ I : Fin (n.choose s), ∑ σ : Equiv.Perm (Fin s),
          (∏ i, A i ((w988794 n s I ∘ σ) i)) * (B.submatrix (w988794 n s I ∘ σ) id).det := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← w996454 A B (w988794 n s I)]
        rfl
    _ = ∑ p : Fin (n.choose s) × Equiv.Perm (Fin s),
          (∏ i, A i ((w988794 n s p.1 ∘ p.2) i)) * (B.submatrix (w988794 n s p.1 ∘ p.2) id).det := by
        rw [Fintype.sum_prod_type]
    _ = ∑ r : Fin s → Fin n, (∏ i, A i (r i)) * (B.submatrix r id).det := by
        refine Fintype.sum_of_injective _ w733872 _ _ (fun r hr => ?_) (fun p => rfl)
        by_cases hi : Function.Injective r
        · obtain ⟨p, hp⟩ := w004073 hi
          exact absurd ⟨p, hp⟩ hr
        · rw [w324289 B hi, mul_zero]

theorem w554445 (M N : Matrix (Fin n) (Fin n) R) :
    w976337 s (M * N) = w976337 s M * w976337 s N := by
  ext I J
  simp only [w976337, mul_apply]
  rw [submatrix_mul M N _ id _ Function.bijective_id, w118031]
  simp only [submatrix_submatrix, Function.comp_id, Function.id_comp]

theorem w342313 : w976337 s (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  classical
  ext I J
  simp only [w976337]
  by_cases h : I = J
  · subst h
    have h1 : (1 : Matrix (Fin n) (Fin n) R).submatrix (w988794 n s I) (w988794 n s I) = 1 := by
      ext a b
      simp [one_apply, (w917865 I).injective.eq_iff]
    rw [h1, det_one, one_apply_eq]
  · rw [one_apply_ne h]
    have hsub : ¬ Set.range (w988794 n s I) ⊆ Set.range (w988794 n s J) := by
      intro hs
      rw [w034518, w034518, Finset.coe_subset] at hs
      apply h
      apply (w637225 n s).symm.injective
      exact Subtype.ext (Finset.eq_of_subset_of_card_le hs
        (((w637225 n s).symm J).2.trans ((w637225 n s).symm I).2.symm).le)
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.not_subset.mp hsub
    apply det_eq_zero_of_row_eq_zero a
    intro b
    simp only [submatrix_apply]
    exact one_apply_ne fun hab => ha ⟨b, hab.symm⟩

theorem w176985 (M : Matrix (Fin n) (Fin n) R) (u : Fin s → Fin n → R) :
    v633096 (fun b => M *ᵥ u b) = w976337 s M *ᵥ v633096 u := by
  funext I
  have key : v633096 (fun b => M *ᵥ u b) I =
      (M.submatrix (w988794 n s I) id * Matrix.of fun i b => u b i).det := by
    simp only [v633096]
    congr 1
  rw [key, w118031]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [w976337, v633096, submatrix_submatrix, Function.comp_id, Function.id_comp]
  rfl

theorem w223864 : w924049 := fun _ _ _ _ M N =>
  ⟨w554445 M N, w342313, fun u => w176985 M u⟩

end w439130.v447140.v804606
