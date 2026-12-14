import P.M02518

set_option autoImplicit false
noncomputable section
namespace w228282.LT.w605654
open Matrix Complex w810138

variable {g₁ r₁ g r : ℕ}

def w950498 (g₁ r₁ g r : ℕ) : w613553 (g₁ + r₁) ⊕ w613553 (g + r) ≃ w613553 ((g₁ + g) + (r₁ + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((w573246 g₁ r₁ g r).sumCongr (w573246 g₁ r₁ g r))

theorem w780822 {R : Type} [Zero R] (A : v460876 (g₁ + r₁) R) (B : v460876 (g + r) R) :
    w496204 A B = reindex (w950498 g₁ r₁ g r) (w950498 g₁ r₁ g r) (fromBlocks A 0 0 B) := rfl

theorem w580255 {R : Type} [Zero R] (A : v460876 (g₁ + r₁) R) (B : v460876 (g + r) R) (u v) :
    w496204 A B (w950498 g₁ r₁ g r u) (w950498 g₁ r₁ g r v) = fromBlocks A 0 0 B u v := by
  simp [w780822, reindex_apply]

theorem w011139 (a : Fin (g₁ + r₁)) : w950498 g₁ r₁ g r (.inl (.inl a)) = .inl (w573246 g₁ r₁ g r (.inl a)) := by
  simp [w950498, Equiv.sumSumSumComm]
theorem w781089 (a : Fin (g₁ + r₁)) : w950498 g₁ r₁ g r (.inl (.inr a)) = .inr (w573246 g₁ r₁ g r (.inl a)) := by
  simp [w950498, Equiv.sumSumSumComm]
theorem w202190 (b : Fin (g + r)) : w950498 g₁ r₁ g r (.inr (.inl b)) = .inl (w573246 g₁ r₁ g r (.inr b)) := by
  simp [w950498, Equiv.sumSumSumComm]
theorem w180451 (b : Fin (g + r)) : w950498 g₁ r₁ g r (.inr (.inr b)) = .inr (w573246 g₁ r₁ g r (.inr b)) := by
  simp [w950498, Equiv.sumSumSumComm]

theorem w600590 {R : Type} [Semiring R] (A A' : v460876 (g₁ + r₁) R) (B B' : v460876 (g + r) R) :
    w496204 A B * w496204 A' B' = w496204 (A * A') (B * B') := by
  rw [w780822, w780822, w780822, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem w603542 {R : Type} [Zero R] (A : v460876 (g₁ + r₁) R) (B : v460876 (g + r) R) :
    (w496204 A B)ᵀ = w496204 Aᵀ Bᵀ := by
  rw [w780822, w780822, transpose_reindex, fromBlocks_transpose]
  simp

theorem w360105 {R S : Type} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (A : v460876 (g₁ + r₁) R) (B : v460876 (g + r) R) : (w496204 A B).map f = w496204 (A.map f) (B.map f) := by
  ext x y
  obtain ⟨u, rfl⟩ := (w950498 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (w950498 g₁ r₁ g r).surjective y
  simp only [map_apply, w580255]
  rcases u with u | u <;> rcases v with v | v <;> simp [hf]

theorem w992026 : (J (Fin ((g₁ + g) + (r₁ + r))) ℤ) = w496204 (J (Fin (g₁ + r₁)) ℤ) (J (Fin (g + r)) ℤ) := by
  ext x y
  obtain ⟨u, rfl⟩ := (w950498 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (w950498 g₁ r₁ g r).surjective y
  rw [w580255]
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [w011139, w781089, w202190, w180451, Matrix.J, one_apply, (w573246 g₁ r₁ g r).injective.eq_iff]

theorem w291595 (γ₁ : w467740 (g₁ + r₁)) (γ : w467740 (g + r)) :
    w496204 γ₁.1 γ.1 ∈ symplecticGroup (Fin ((g₁ + g) + (r₁ + r))) ℤ := by
  rw [SymplecticGroup.mem_iff, w992026 (g₁ := g₁) (r₁ := r₁) (g := g) (r := r), w603542, w600590,
    w600590, SymplecticGroup.mem_iff.1 γ₁.2, SymplecticGroup.mem_iff.1 γ.2]

theorem w621275 {g r : ℕ} (γ : v460876 (g + r) ℤ) (hγ : ∀ j, γ *ᵥ low ℤ g j = low ℤ g j) (j : Fin r) (y) :
    γ y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then 1 else 0 := by
  have := congrFun (hγ j) y
  simpa [mulVec, dotProduct, low, Pi.single_apply] using this

theorem w403431 (γ₁ : w467740 (g₁ + r₁)) (γ : w467740 (g + r)) (h₁ : w419489 γ₁) (h : w419489 γ) (j : Fin (r₁ + r)) :
    w496204 γ₁.1 γ.1 *ᵥ low ℤ (g₁ + g) j = low ℤ (g₁ + g) j := by
  ext x
  obtain ⟨u, rfl⟩ := (w950498 g₁ r₁ g r).surjective x
  have hc : ∀ k, (w496204 γ₁.1 γ.1 *ᵥ Pi.single k 1) (w950498 g₁ r₁ g r u) = w496204 γ₁.1 γ.1 (w950498 g₁ r₁ g r u) k := by
    intro k; simp [mulVec, dotProduct, Pi.single_apply]
  simp only [low]
  induction j using Fin.addCases with
  | left j₁ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.castAdd r j₁)) : w613553 ((g₁ + g) + (r₁ + r))) =
        w950498 g₁ r₁ g r (.inl (.inl (Fin.natAdd g₁ j₁))) := by rw [w011139, w713734]
    rw [hk, hc, w580255]; simp only [Pi.single_apply, (w950498 g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simpa using w621275 γ₁.1 h₁ j₁ y
    · simp
  | right j₂ =>
    have hk : (.inl (Fin.natAdd (g₁ + g) (Fin.natAdd r₁ j₂)) : w613553 ((g₁ + g) + (r₁ + r))) =
        w950498 g₁ r₁ g r (.inr (.inl (Fin.natAdd g j₂))) := by rw [w202190, w489493]
    rw [hk, hc, w580255]; simp only [Pi.single_apply, (w950498 g₁ r₁ g r).injective.eq_iff]
    rcases u with y | y
    · simp
    · simpa using w621275 γ.1 h j₂ y

theorem w034272 (M : v460876 (g₁ + r₁) ℂ) (N : v460876 (g + r) ℂ) :
    (w496204 M N).toBlocks₁₁ = w228578 M.toBlocks₁₁ N.toBlocks₁₁ ∧ (w496204 M N).toBlocks₁₂ = w228578 M.toBlocks₁₂ N.toBlocks₁₂ ∧
    (w496204 M N).toBlocks₂₁ = w228578 M.toBlocks₂₁ N.toBlocks₂₁ ∧ (w496204 M N).toBlocks₂₂ = w228578 M.toBlocks₂₂ N.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext x y
    obtain ⟨a, rfl⟩ := (w573246 g₁ r₁ g r).surjective x
    obtain ⟨b, rfl⟩ := (w573246 g₁ r₁ g r).surjective y
    rw [w059633]
    simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply]
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [← w011139, ← w781089, ← w202190, ← w180451, w580255] <;> simp

theorem w286410 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) :
    w228578 s T = reindex (w573246 g₁ r₁ g r) (w573246 g₁ r₁ g r) (fromBlocks s 0 0 T) := rfl

theorem w522822 (A A' : w300491 (g₁ + r₁)) (B B' : w300491 (g + r)) : w228578 A B * w228578 A' B' = w228578 (A * A') (B * B') := by
  rw [w286410, w286410, w286410, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem w544487 (A A' : w300491 (g₁ + r₁)) (B B' : w300491 (g + r)) : w228578 A B + w228578 A' B' = w228578 (A + A') (B + B') := by
  ext x y
  obtain ⟨a, rfl⟩ := (w573246 g₁ r₁ g r).surjective x
  obtain ⟨b, rfl⟩ := (w573246 g₁ r₁ g r).surjective y
  simp only [Matrix.add_apply, w059633]
  rcases a with a | a <;> rcases b with b | b <;> simp

theorem w363176 : w228578 (1 : w300491 (g₁ + r₁)) (1 : w300491 (g + r)) = 1 := by
  rw [w286410, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem w806793 (A : w300491 (g₁ + r₁)) (B : w300491 (g + r)) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (w228578 A B)⁻¹ = w228578 A⁻¹ B⁻¹ := by
  apply inv_eq_left_inv
  rw [w522822, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hB),
    w363176]

theorem w014593 (γ₁ : v460876 (g₁ + r₁) ℤ) (γ : v460876 (g + r) ℤ) (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) :
    den (w496204 γ₁ γ) (w228578 s T) = w228578 (den γ₁ s) (den γ T) := by
  simp only [den, w360105 _ Int.cast_zero, (w034272 _ _).2.2.1, (w034272 _ _).2.2.2, w522822, w544487]

theorem w590473 (γ₁ : v460876 (g₁ + r₁) ℤ) (γ : v460876 (g + r) ℤ) (s : w300491 (g₁ + r₁)) (T : w300491 (g + r))
    (hs : (den γ₁ s).det ≠ 0) (hT : (den γ T).det ≠ 0) :
    v089970 (w496204 γ₁ γ) (w228578 s T) = w228578 (v089970 γ₁ s) (v089970 γ T) := by
  have hd := w014593 γ₁ γ s T
  unfold v089970
  rw [hd, w806793 _ _ hs hT]
  simp only [w360105 _ Int.cast_zero, (w034272 _ _).1, (w034272 _ _).2.1, w522822, w544487]

theorem w775070 (hL2 : w810138.v972529) (h2 : w867821) (h3 : w907858) {g r : ℕ} (γ : w467740 (g + r)) (hγ : w419489 γ)
    (T : w300491 (g + r)) (hT : T ∈ w982834 g r) : (den γ.1 T).det ≠ 0 := by
  rw [(h3 g r).2.2.1 γ hγ T]
  obtain ⟨_, γ₀, b, c, h0, _⟩ := (h2 g r).2.2.1 γ hγ
  rw [← h0]
  exact (((hL2 g).2.1 γ₀).2 (v918804 T) hT.2).1

theorem w895781 (hL2 : w810138.v972529) (h2 : w867821) (h3 : w907858) (γ₁ : w467740 (g₁ + r₁)) (γ : w467740 (g + r)) (h₁ : w419489 γ₁) (h : w419489 γ) :
    ∃ δ : w467740 ((g₁ + g) + (r₁ + r)), w419489 δ ∧ δ.1 = w496204 γ₁.1 γ.1 ∧
      ∀ s ∈ w982834 g₁ r₁, ∀ T ∈ w982834 g r, v089970 δ.1 (w228578 s T) = w228578 (v089970 γ₁.1 s) (v089970 γ.1 T) := by
  refine ⟨⟨w496204 γ₁.1 γ.1, w291595 γ₁ γ⟩, fun j => w403431 γ₁ γ h₁ h j, rfl, ?_⟩
  intro s hs T hT
  exact w590473 _ _ _ _ (w775070 hL2 h2 h3 γ₁ h₁ s hs) (w775070 hL2 h2 h3 γ h T hT)

end w228282.LT.w605654
