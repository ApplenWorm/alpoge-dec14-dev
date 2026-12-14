import P.M91512
import P.M88697

set_option autoImplicit false

theorem w675311.F.w175906 : w675311.F.w345249 → w675311.F.w573230 := by
  intro o N k k₀ k₁ _ _ _ _ φ₀ φ₁ I h
  obtain ⟨L, _, w652736, ψ₁, e⟩ := w927262.v927822 φ₀ φ₁
  have p := w927262.up w652736 h
  rw [w927262.v817012, e, ← w927262.v817012] at p
  let _ := ψ₁.toAlgebra
  rw [← (o.field N k₁ L (I.map (MvPolynomial.map φ₁))).1]
  exact @Ideal.comap_isPrime _ _ _ _ _ _ _ _ _ p
