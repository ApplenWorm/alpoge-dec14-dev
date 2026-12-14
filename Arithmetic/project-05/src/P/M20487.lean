import P.M74193
import P.M15162

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial w387988.w430892

namespace w827606

variable {K : w186652} {G : w167906 K} {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K}

theorem w012806 {ω : w473788 ρ} {c : G.w874488 (r + 1)} (h : ∀ o, ω.Λ o = ∅ ↔ c.w449565 o)
    {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ω.w166049 z = c.w743146 z := by
  simp only [w473788.w166049, w874488.w743146, h]

end w827606

open w827606 w630365.w827606 in
theorem w380397 : w827606 := by
  intro w667729 w517735 K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, w469651⟩ := w667729 K G
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, w845741, hσ⟩ := w469651 X hX
  obtain ⟨A₀, B₀, h⟩ := w517735 K r (Fin n) (Fin n') ρ hρ ω H span closed σ w845741
  refine ⟨A₀, B₀, fun F _ w345919 P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion w345919).toRingHom.toAlgebra
  haveI : IsScalarTower K F v864631 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F v864631 z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP) with ⟨H', hH, hb⟩ | hz'
  · refine .inl ⟨v576004 e H', ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H') (fun h => ⟨(e.symm h.1).toMul, by simp [w901920, h.2]⟩)
        fun h h' e' => Subtype.ext (e.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e'))
    · rw [hσ, ofMul_mul, map_add]
      exact hb _ ((w901920 e H' b).1 hb')
  · exact .inr (by rwa [w012806 hΛ] at hz')

end w630365.w167906
