module
public import P.M53349

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField IsDedekindDomain

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w473788.w616305 (ω : w473788 ρ) {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) {c : E}
    (hc : c ≠ 0) : ω.w733592 (c • z) ↔ ω.w733592 z := by
  have w713276 : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have w502249 : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold w473788.w733592
  simp_rw [w713276, w502249]

theorem w473788.w288797 (ω : w473788 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    {c : F} (hc : c ≠ 0) : ω.w166049 (c • z) = ω.w166049 z := by
  have hlt : ∀ (v : HeightOneSpectrum (𝓞 F)) (a b : F),
      v.valuation F (c * a) < v.valuation F (c * b) ↔ v.valuation F a < v.valuation F b := by
    intro v a b
    have w573381 : 0 < v.valuation F c := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc)
    rw [map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left w573381
  unfold w473788.w166049
  simp only [Pi.smul_apply, smul_eq_mul, hlt]

end w387988.w430892
