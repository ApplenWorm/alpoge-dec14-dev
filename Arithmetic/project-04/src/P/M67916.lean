module
public import P.M28577
public import P.M89552
public import P.M41724
public import P.M83915

@[expose] public section

noncomputable section
namespace w439130.w329409
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.w056610 w439130.w056610.w752253

namespace w461013

theorem w240345 (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = w531806 P l) (O : ValuationSubring P.K) (b : Fin (P.M + 1)) :
    ∃ I : Fin P.n → Fin t, P.w965591 (u ∘ I) ≠ 0 ∧
      ∀ J : Fin P.n → Fin t,
        O.valuation (P.w965591 (u ∘ J)) ≤ O.valuation (P.w965591 (u ∘ I)) := by
  obtain ⟨σ, hσ⟩ := w957623 P b
  have : Nonempty (Fin t) := ⟨ι 0⟩
  obtain ⟨I, hI⟩ := Finite.exists_max fun J : Fin P.n → Fin t => O.valuation (P.w965591 (u ∘ J))
  refine ⟨I, fun h => ?_, hI⟩
  have h₁ := hI fun i => ι (w180996 P.M (0, b, σ i))
  rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
  have hu : (u ∘ fun i => ι (w180996 P.M (0, b, σ i))) = fun i => P.x (σ i) / P.x b := by
    funext i
    simp [hι, w233027]
  rw [hu, Pair.w965591] at h₁
  have h₂ : (Matrix.of fun i j => P.w107538 j (P.x (σ i) / P.x b) / (P.x (σ i) / P.x b)) =
      Matrix.of fun i j => (P.x (σ i) / P.x b)⁻¹ * P.w107538 j (P.x (σ i) / P.x b) := by
    ext i j
    simp [div_eq_inv_mul]
  have h₃ := Matrix.det_mul_column (fun i => (P.x (σ i) / P.x b)⁻¹)
    (Matrix.of fun i j => P.w107538 j (P.x (σ i) / P.x b))
  simp only [Matrix.of_apply] at h₃
  rw [h₂, h₃] at h₁
  refine hσ ((mul_eq_zero.1 h₁).resolve_left ?_)
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (div_ne_zero (P.x_ne _) (P.x_ne _))

end w461013

theorem w916046 : w937647 := by
  intro _ _ G G' hL w727006 w810432 alg unit g P T m k N f hP hf
  obtain ⟨t, ht, u, hu, ⟨ι, hι⟩, hlist⟩ := w461013.w970688 hL w727006 w810432 hP
  refine ⟨t, ht, u, hu, fun O b hQ hx => ?_⟩
  by_cases hD : ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  · obtain ⟨j, hj⟩ := hD
    obtain ⟨I, h₀, hf', hunit⟩ := w461013.w029673 P u ι hι f hf O b hQ hx hj
    exact ⟨I, h₀, hf', fun _ => hunit⟩
  obtain ⟨I, h₀, hmax⟩ := w461013.w240345 P u ι hι O b
  obtain ⟨q, hq⟩ := w898610 P O b hQ hx
  refine ⟨I, h₀, fun i => ?_, fun h => absurd h hD⟩
  have hbound : ∀ i a, w854558 (G (G (G g))) (P.x ∘ T) a →
      w461013.w586702 P (u ∘ I) i a / a ∈ O := by
    intro i a ha
    obtain ⟨l, rfl⟩ := hlist a ha
    have h := w461013.w687154 P (u ∘ I) h₀ i (u l)
    rw [← Function.comp_update] at h
    rw [← O.valuation_le_one_iff, eq_div_of_mul_eq h₀ h.symm, map_div₀]
    exact div_le_one_of_le₀ (hmax _) zero_le
  obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
  rw [← div_div, heq, w461013.w756771]
  refine sum_mem fun a _ =>
    mul_mem (w475739 P O b hQ hx q hq (hc a)) (prod_mem fun e _ => ?_)
  exact w461013.w405140 hL.1 w727006 alg unit hP O b hQ hx q hq _ h₀ hbound
    (w a e) (hw a e)

end w439130.w329409
