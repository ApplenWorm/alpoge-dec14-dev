import P.M13139
import P.M94583

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.all false
noncomputable section
namespace w175273.w205455
open Matrix Complex w581521 w581521.L w175273.S w175273.w129794
open w810138 (w613553 v460876 w300491 w238469 w499241 w040329 v804937 w805591 w073643)
open w810138.w468798 (w074208 sym)
open w228282 (v602622 w601501 w819929 w907858 w781981 v708981 v918804 w340883 w833695 w982834 w772616 w599178 w694113)
variable {n : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {χ χ' : w295602 n ℚ} {φ φ' : w295602 n ℂ → ℂ}
variable (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D)
include w109143 h₀
variable {g r : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲) (a : w481439) (x : w037870)
include a x
omit h₀ in
theorem _root_.w740358.w131841 {w568087 : ℕ} : w740358.w549248 w568087 := fun g M _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, w638097⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → w295602 n ℚ, (∀ i, w161820 D μ₀ (χ i) fun μ => w892357.w228768 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (w161820.v454453 (w435763 w109143 h₀ e a x M) (𝒟.α i.1) _).mul (w528608 w109143 h₀ e a x (b.w499379 i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.w057649 g r).2.2.1 𝔲 _).1 ((e.w419095.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => w173515 e v y
    simp only [w457702, w860369, q, w666724] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (w161820.v078602 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, w892357.w228768 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (w161820.c _).mul (w161820.v454453 G β β.support)).v144078 w109143 h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], w638097⟩
end w175273.w205455
end
