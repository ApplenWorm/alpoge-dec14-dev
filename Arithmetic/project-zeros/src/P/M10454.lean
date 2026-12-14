import Mathlib
import P.M33870
import P.M96595
import P.M90195

namespace v648205

namespace w507089

namespace v900284

open NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w435617 (Q : Ideal (𝓞 M)) [Q.IsMaximal] :
    w988379 K M (Q.under (𝓞 K)) ↔ Q.inertia Gal(M/K) ≠ ⊥ := by
  constructor
  · rintro ⟨Q', w369679, w939995, w817692⟩
    have : Q'.IsPrime := w369679.isPrime
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 M) Gal(M/K) Q Q'
      w939995.symm
    intro hbot
    apply w817692
    rw [hg, Ideal.inertia_smul, hbot, Subgroup.map_bot]
  · intro h
    exact ⟨Q, inferInstance, rfl, h⟩

theorem w702693 (χ : Gal(M/K) →* ℂˣ) {Q : Ideal (𝓞 M)} [Q.IsMaximal] {τ : Gal(M/K)}
    (hQ : ¬ w988379 K M (Q.under (𝓞 K))) (hτ : IsArithFrobAt (𝓞 K) τ Q) :
    χ (v254319 K M (Q.under (𝓞 K))) = χ τ := by
  have hI : Q.inertia Gal(M/K) = ⊥ := by
    by_contra h
    exact hQ ((w435617 Q).2 h)
  have hex : ∃ σ : Gal(M/K), ∃ Q' : Ideal (𝓞 M), Q'.IsMaximal ∧
      Q'.under (𝓞 K) = Q.under (𝓞 K) ∧ IsArithFrobAt (𝓞 K) σ Q' :=
    ⟨τ, Q, inferInstance, rfl, hτ⟩
  unfold v254319
  rw [dite_cond_eq_true (eq_true hex)]
  obtain ⟨Q', w369679, w939995, hσ⟩ := hex.choose_spec
  have : Q'.IsPrime := w369679.isPrime
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 M) Gal(M/K) Q' Q w939995
  have h2 := hσ.conj g
  rw [← hg] at h2
  have hcj : g * hex.choose * g⁻¹ = τ := by
    have hm := h2.mul_inv_mem_inertia hτ
    rw [hI, Subgroup.mem_bot, mul_inv_eq_one] at hm
    exact hm
  rw [← hcj, map_mul, map_mul, map_inv, mul_comm (χ g) (χ _), mul_inv_cancel_right]

end

end v900284

end w507089

end v648205
