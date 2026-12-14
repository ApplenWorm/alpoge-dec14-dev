import P.M94490
import P.M20396
import P.M10030

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

private theorem w430539 {c c' : ℂ} {P Q : ℂ[X]} (hc : c ≠ 0) (hP : P.Monic) (hQ : Q.Monic)
    (h : C c * P = C c' * Q) : P = Q := by
  obtain rfl : c = c' := by simpa [hP.leadingCoeff, hQ.leadingCoeff] using congrArg leadingCoeff h
  exact mul_left_cancel₀ (C_ne_zero.2 hc) h

theorem w663630 : w769037 := by
  intro cl w733344 fl dl lt ld g k d hk hd
  obtain ⟨c, hc, hL⟩ := ld k (2 * g) hk
  refine ⟨c, hc, fun R _ C φ f hC hφ hf w584886 hfm => ?_⟩
  obtain ⟨χ, hχ, hq, hχ'⟩ := lt g k R C φ hC hk hφ w584886
  obtain ⟨e, he⟩ := w042432 w584886 hfm
  obtain ⟨G, hG⟩ := w876085 hk (fun a : Fin k => w084280 C (2 * g + a)) hq
  refine ⟨e, G /ₘ χ ^ (k + 2), fun ρ φ' f' h₁ h₂ => ?_⟩
  have hV := ((cl g R C hC).2.2.2.2 ℂ ρ).1
  have hA := w733344.1 g _ hV
  have hφ' : w371391 k φ'.1 := h₁ ▸ w584886.map ρ
  have hf' : w371391 (k + 1) f'.1 := h₂ ▸ hfm.map ρ
  let h : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), w084280 _ _⟩
  obtain ⟨⟨b, hb⟩, ⟨c₀, hc₀, -⟩, -⟩ := fl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨⟨D, ⟨w866059, hD⟩, -⟩, w118699, w156420, -⟩ := dl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨M, hM⟩ := hb.w227578 h
  obtain ⟨w795580, c₁, -, w557112⟩ := hχ' ρ φ' b M h₁ hb fun a => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, w219833] using congrArg Subtype.val (hM a)
  obtain ⟨c₂, -, hb'⟩ := w156420 D b hD hb
  obtain ⟨E, w132949, hE, w745764⟩ := hL _ g φ' f' h hA hφ' hf' fun a => w887295 cl hV (Nat.le_add_right _ _)
  have w491845 := w058383 fl hA hk hφ' hf'
  have w903800 := (hχ.map ρ).pow 2
  have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.2 hc
  have w193190 : E = χ.map ρ ^ 2 * D := w430539 (c' := c₁ ^ 2 * c₂) hc' w132949 (w903800.mul w866059) <|
    w640262 <| w491845.mono fun T hT => by
      rw [eval_mul, eval_C, ← w745764 T hT, w118699 b h M T hM, w557112, hb' T hT]
      simp only [eval_mul, eval_C, eval_pow]
      ring
  have w296089 : D.natDegree = d := by
    rw [w193190, w903800.natDegree_mul w866059, (hχ.map ρ).natDegree_pow, w795580] at hE
    omega
  have w378007 : G.map ρ = χ.map ρ ^ (k + 2) * (Polynomial.C (c : ℂ) * D) := w640262 <| by
    filter_upwards [w491845, (E.finite_setOfPred_isRoot w132949.ne_zero).compl_mem_cofinite] with T hT hT'
    rw [hG ρ _ φ' h h₁ (fun _ => rfl) T hT (by rw [w745764 T hT]; exact mul_ne_zero hc' hT'), w745764 T hT, w193190]
    simp only [eval_mul, eval_C, eval_pow]
    ring
  obtain rfl := he ρ _ φ' f' c₀ h₁ h₂ hc₀
  refine ⟨(ρ ∘ e, fun i => D.coeff i), ⟨hφ', hf', hc₀, ?_⟩, rfl, ?_⟩
  · rwa [w796373 w866059 w296089]
  · rw [w796373 w866059 w296089, map_divByMonic _ (hχ.pow _), w378007, Polynomial.map_pow,
      mul_divByMonic_cancel_left _ ((hχ.map ρ).pow _)]

end w439130.w705092.w742786
