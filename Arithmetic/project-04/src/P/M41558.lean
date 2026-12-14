import P.M56032

noncomputable section

open MvPolynomial

namespace w439130.w772194.v782823

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def w637130 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₗ[k] K where
  toFun := w492717 ξ t
  map_add' S S' := by simp [w492717, Polynomial.eval₂_add]
  map_smul' a S := by
    rw [← algebraMap_smul (MvPolynomial (Fin n) k) a S]
    simp [w492717, Algebra.smul_def]

theorem w490723 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    w637130 ξ t S = w492717 ξ t S := rfl

variable [Algebra k ℂ]

omit [Field K] [Algebra k K] in
theorem w597175 (S S' : Polynomial (MvPolynomial (Fin n) k)) :
    w379750 (S + S') = w379750 S + w379750 S' := by
  simp [w379750]

omit [Field K] [Algebra k K] in
theorem w431881 (a : k) (S : Polynomial (MvPolynomial (Fin n) k)) :
    w379750 (a • S) = algebraMap k ℂ a • w379750 S := by
  ext q α
  simp [w379750, Polynomial.coeff_map, coeff_map, Algebra.smul_def]

omit [Field K] [Algebra k K] in
theorem w096877 (c : ℂ) (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Polynomial.C (MvPolynomial.C c) * Q = c • Q := by
  ext q α
  simp

theorem v918387 {r : ℕ} (ξ : Fin n → K) (t : K) (A : Set (Polynomial (MvPolynomial (Fin n) k)))
    (hA : A.Finite) (hinj : ∀ Q ∈ Submodule.span k A, w492717 ξ t Q = 0 → Q = 0)
    (S : Fin r → Polynomial (MvPolynomial (Fin n) ℂ))
    (hS : LinearIndependent ℂ S) (w477261 : ∀ i, S i ∈ Submodule.span ℂ (w379750 '' A)) :
    ∃ s : Fin r → K, LinearIndependent k s ∧ ∀ a, ∃ F ∈ A, s a = w492717 ξ t F := by
  classical
  obtain ⟨T, w146135, w286841, w634191⟩ := exists_linearIndependent k A
  have : Fintype T := (hA.subset w146135).fintype
  have hcx : ∀ F ∈ Submodule.span k T,
      w379750 F ∈ Submodule.span ℂ
        (Set.range fun x : T => w379750 (x : Polynomial (MvPolynomial (Fin n) k))) := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
    | zero => simp [w379750]
    | add x y _ _ hx hy => rw [w597175]; exact add_mem hx hy
    | smul a x _ hx => rw [w431881]; exact Submodule.smul_mem _ _ hx
  have hle : Submodule.span ℂ (Set.range S) ≤
      Submodule.span ℂ
        (Set.range fun x : T => w379750 (x : Polynomial (MvPolynomial (Fin n) k))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_le.2 ?_ (w477261 i)
    rintro _ ⟨F, hF, rfl⟩
    exact hcx F (w286841 ▸ Submodule.subset_span hF)
  have hr : r ≤ Fintype.card T := by
    have h1 := finrank_span_eq_card hS
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : T =>
        w379750 (x : Polynomial (MvPolynomial (Fin n) k)))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have h2 := Submodule.finrank_mono hle
    have h3 := finrank_range_le_card (R := ℂ)
      fun x : T => w379750 (x : Polynomial (MvPolynomial (Fin n) k))
    simp only [Fintype.card_fin] at h1
    rw [Set.finrank] at h3
    omega
  have hli : LinearIndependent k
      (w637130 ξ t ∘ (Subtype.val : T → Polynomial (MvPolynomial (Fin n) k))) := by
    refine w634191.map ?_
    rw [Submodule.disjoint_def]
    intro Q hQ w441061
    rw [Subtype.range_coe, w286841] at hQ
    exact hinj Q hQ w441061
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := T) (by simpa using hr)
  exact ⟨fun a => w492717 ξ t (e a : Polynomial (MvPolynomial (Fin n) k)), hli.comp e e.injective,
    fun a => ⟨e a, w146135 (e a).2, rfl⟩⟩

end w439130.w772194.v782823
