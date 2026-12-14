import P.M35199
import P.M28137
import P.M44118

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem w911132 {b : Submodule K (w461399 p dep K N)} {F : v129527 K dep} {z : w300491 p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ w240864 p dep K 1 θ, F * Q ∈ w749805 p dep K N b) :
    (Module.finrank K (w240864 p dep K 1 θ) : ℝ) ≤
        w850890 (w181772 p dep K N (w084218 dep K z (w502878 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : w502878 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [w502878]
  have := w222513 (a := w181772 p dep K N (w084218 dep K z (w502878 Finset.univ) θ)) (b := b)
    (M := (w240864 p dep K 1 θ).map (LinearMap.mulLeft K F))
        (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [w073237, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : v159054 dep K z Q ∈ w518310 p dep K 1 θ := w397400 hF h2
      have h4 := w987774 (fun _ => zero_le_one) z hQ
      have h5 : v159054 dep K z Q = 0 := by
        by_contra w911673
        obtain ⟨a, ha⟩ := support_nonempty.2 w911673
        exact lt_asymm (w230301.1 h3 a ha) (w516864.1 h4 a ha)
      have h7 := w150186 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, w540329] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [w850890, le_sub_iff_add_le]
  exact_mod_cast this
end

end w439130.w949381
