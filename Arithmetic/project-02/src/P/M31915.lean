module
public import P.M70993
public import P.M61376
import P.M19194

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace v963597
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : v963597 k r)

private theorem w969213 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    w439130.w408040.v732650 ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.w924029, fun i => ⟨hρ i, ?_⟩⟩
  rw [← w936188, hρ i, map_zero]

private theorem w402341 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (w795580 : ∀ i, (ρ i).IsHomogeneous (deg i)) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) :
    w439130.w408040.v732650 ρ Z.ξ Z.ξ := by
  refine ⟨Z.w924029, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (w795580 i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

theorem w687466 {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : w352902 ρ) (w512847 : ∀ i, aeval Z.ξ (ρ i) = 0)
    (a : Fin ω.g) (b : Fin (r + 1)) (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.v489398 ω a δ = ∑ l, aeval (fun l' => Z.ξ l' / Z.ξ b) (ω.c a b l) * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.w969213 w512847 δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.w611696 Z.K Z.ξ Z.ξ (Z.w402341 hρ w512847)).mpr ⟨1, by simp⟩ a b
  have hc : ∀ l, aeval (fun l' => Z.ξ l' / Z.ξ b) (ω.c a b l) =
      aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M := by
    intro l
    rw [eq_div_iff (pow_ne_zero _ hb), mul_comm,
      ← (ω.homogeneous a b l).v526583]
    rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
  have key : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  simp_rw [hc]
  rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end v963597

end w387988.w607049
