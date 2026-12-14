import P.M99338
import P.M91153

namespace w630365

namespace w698173

open CategoryTheory AlgebraicGeometry MvPolynomial w864268

variable {K : w186652} {A : w864268 K} {r : ℕ}

theorem w861990 (c : A.w874488 (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ) (hq : q.IsHomogeneous m) :
    ∃ Z : Set A.X.left, IsClosed Z ∧ ∀ P y, c.w806029 P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0) := by
  classical
  let V : A.X.left.Opens := ⨆ j, A.X.left.basicOpen (c.w288685 j q)
  refine ⟨(V : Set A.X.left)ᶜ, V.isOpen.isClosed_compl, ?_⟩
  rintro P y ⟨j₀, h₀, w407711, hy⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of v864631)) := inferInstanceAs (Nonempty (PrimeSpectrum v864631))
  have hsub : Subsingleton (Spec (.of v864631)) := inferInstanceAs (Subsingleton (PrimeSpectrum v864631))
  have htop : ∀ W : A.X.left.Opens, ⊤ ≤ P.left ⁻¹ᵁ W ↔ P.left x₀ ∈ W := fun W =>
    ⟨fun H => H (Set.mem_univ x₀), fun H x _ => Subsingleton.elim x₀ x ▸ H⟩
  have hrange : Set.range P.left ⊆ (V : Set A.X.left)ᶜ ↔ P.left x₀ ∉ V :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨x, hx⟩ => hx ▸ Subsingleton.elim x₀ x ▸ H⟩
  have w107972 : ∀ j (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j),
      aeval y q = y j ^ m * v080867 P.left _ (c.w288685 j q) := by
    intro j h
    have hyw : y = fun i => y j * v080867 P.left _ (c.ratio j i) := funext fun i => by
      rw [hy i, hy j, c.ratio_mul v864631 P.left j j₀ i h h₀, _root_.mul_assoc]
    rw [c.w306261 P h]
    conv_lhs => rw [hyw]
    rw [aeval_def, w675249.w709611 _ hq]
  rw [hrange]
  simp only [V, TopologicalSpace.Opens.mem_iSup, not_exists]
  constructor
  · intro H
    have hn := H j₀
    rw [← htop, w991366 h₀, isUnit_iff_ne_zero, not_not] at hn
    rw [w107972 j₀ h₀, hn, mul_zero]
  · intro H j hj
    have hdj : ⊤ ≤ P.left ⁻¹ᵁ c.domain j := (htop _).2 (A.X.left.basicOpen_le _ hj)
    have hu := (w991366 hdj _).1 ((htop _).2 hj)
    have w931535 : y j ≠ 0 := by
      rw [hy j]
      exact mul_ne_zero w407711.ne_zero ((c.w230274 h₀ j).1 hdj).ne_zero
    rw [w107972 j hdj] at H
    exact hu.ne_zero ((mul_eq_zero.1 H).resolve_left (pow_ne_zero _ w931535))

end w698173

end w630365
