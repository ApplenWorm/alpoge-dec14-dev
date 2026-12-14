import P.M67927

namespace w439130.v518328

open MvPolynomial V.w618655

theorem w631774.w970688 {F : Type} [Field F] {M : ℕ} (y : Fin (M + 1) → F) (hy : y 0 = 1) :
    ∃ (d : ℕ) (z : Fin (d + 2) → F) (α : Fin (M + 1) → Fin (d + 2)), d ≤ M ∧ Function.Injective z ∧ z 0 = 0 ∧ z 1 = 1 ∧
      z ∘ α = y ∧ ∀ a ≠ 0, ∃ b, α b = a := by
  classical
  let S : Finset F := ((Finset.univ.image y).erase 1).erase 0
  have hS : ∀ a, a ∈ S ↔ a ≠ 0 ∧ a ≠ 1 ∧ ∃ b, y b = a := fun a => by simp [S]
  have hc : S.card ≤ M := by
    have h₁ : (Finset.univ.image y).card ≤ M + 1 := Finset.card_image_le.trans (by simp)
    have h₂ := Finset.card_erase_of_mem (show (1 : F) ∈ Finset.univ.image y from Finset.mem_image.2 ⟨0, by simp, hy⟩)
    have h₃ : S.card ≤ ((Finset.univ.image y).erase 1).card := Finset.card_erase_le
    omega
  let w : Fin S.card → F := fun i => S.equivFin.symm i
  have hw : ∀ i, w i ∈ S := fun i => (S.equivFin.symm i).2
  let z : Fin (S.card + 2) → F := Fin.cons 0 (Fin.cons 1 w)
  have hz : Function.Injective z := by
    refine Fin.cons_injective_iff.2 ⟨?_, Fin.cons_injective_iff.2 ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases (fun h => one_ne_zero h) (fun j h => ((hS _).1 (hw j)).1 h) i hi
    · rintro ⟨i, hi⟩
      exact ((hS _).1 (hw i)).2.1 hi
    · exact Subtype.val_injective.comp S.equivFin.symm.injective
  have mem : ∀ b, ∃ a, z a = y b := fun b => by
    by_cases h₀ : y b = 0
    · exact ⟨0, h₀.symm⟩
    by_cases h₁ : y b = 1
    · exact ⟨1, h₁.symm⟩
    exact ⟨(S.equivFin ⟨y b, (hS _).2 ⟨h₀, h₁, b, rfl⟩⟩).succ.succ, by simp [z, w]⟩
  choose α hα using mem
  refine ⟨_, z, α, hc, hz, rfl, rfl, funext hα, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 ha
  suffices ∃ b, y b = z a.succ from this.imp fun b hb => hz ((hα b).trans hb)
  exact Fin.cases ⟨0, hy⟩ (fun j => ((hS _).1 (hw j)).2.2) a

theorem w315120 : w631774 := by
  intro G G' h g M F _ _ y hM hy
  obtain ⟨d, z, α, hd, hz, h₀, h₁, rfl, w069986⟩ := w631774.w970688 y hy
  obtain ⟨s, X, a, b, c, sp, ne⟩ := h g d F z (by omega) hz h₀ h₁
  have idx : ∀ i, X.T i ≠ 0 := fun i e => X.basis.1.ne_zero i (by simp [e, X.zero])
  choose T hT using fun i => w069986 _ (idx i)
  have comp : ∀ (R : Type) (w : Fin (d + 2) → R), (w ∘ α) ∘ T = w ∘ X.T := fun R w => funext fun i => by simp [hT]
  refine ⟨s, ⟨X.K, X.n, X.y ∘ α, T, X.D, ?_, ?_, (comp _ X.y).symm ▸ X.basis, fun i j => ?_⟩, a, b, fun i => ?_,
    fun f hf => ?_, fun h => ne (comp F z ▸ (h : w536890 _ ((z ∘ α) ∘ T)))⟩
  · rw [Function.comp_apply, hz (hy.trans h₁.symm), X.one]
  · refine top_unique (X.top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))
    rintro _ ⟨a, rfl⟩
    by_cases e : a = 0
    · rw [e, X.zero]
      exact zero_mem _
    · obtain ⟨b, rfl⟩ := w069986 a e
      exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  · simpa [hT] using X.dual i j
  · change w854558 s ((X.y ∘ α) ∘ T) (X.y (α i))
    rw [comp]
    exact c.2 _
  · simpa [aeval_rename] using sp (rename α f) (by rwa [aeval_rename])

end w439130.v518328
