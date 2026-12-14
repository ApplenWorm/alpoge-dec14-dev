module
public import P.M96793

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField MvPolynomial

namespace w605312
variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w352902 ρ} (h : w605312 g θ ρ ω)
include h

theorem w477668 : IntermediateField.adjoin ℚ {θ} = ⊤ := h.1

theorem w426117 :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ w439130.V.w618655.v992012 g μ ∧ aeval (fun _ => θ) μ = 0 :=
  h.2.1

theorem w849612 : r + 1 ≤ g := h.2.2.2.1

theorem w073333 : ω.g ≤ g := h.2.2.2.2.2.1

theorem w358081 : ∀ i, ∃ q, w439130.V.w618655.v992012 g q ∧ w809924 θ q = ρ i :=
  h.2.2.2.2.2.2.1

theorem w735085 : ∀ a b l, ∃ q, w439130.V.w618655.v992012 g q ∧ w809924 θ q = ω.c a b l :=
  h.2.2.2.2.2.2.2

end w605312

theorem w560223 {r : ℕ} {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    (t : F) (e : ℕ) : 0 ≤ w166684 z t e :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem w441119 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end w387988.w607049
