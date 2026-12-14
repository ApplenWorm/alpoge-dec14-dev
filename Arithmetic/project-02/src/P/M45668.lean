module
public import P.M68380
public import P.M48685
public import P.M30234
public import P.M55886
public import P.M65147

@[expose] public section

noncomputable section
namespace w439130.w056610
open w351061 w439130.w056610.w752253

private theorem w756771 {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K)
    (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_div_assoc]

private theorem w431521 (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
    (hi : P.x i / P.x b ∈ O) :
    ∃ e : Fin 2, O.valuation (w531806 P (w180996 P.M (e, b, i))) = 1 ∧
      ∀ j, P.w107538 j (w531806 P (w180996 P.M (e, b, i))) = P.w107538 j (P.x i / P.x b) := by
  by_cases h : O.valuation (P.x i / P.x b) = 1
  · exact ⟨0, by rw [w233027]; exact ⟨h, fun _ => rfl⟩⟩
  · refine ⟨1, ?_⟩
    rw [w474958]
    refine ⟨Valuation.map_one_add_of_lt _
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hi) h), fun j => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem w962329 : w752253 := by
  intro P m k N f hf
  obtain ⟨⟨j, hj⟩, w463900⟩ := hf
  refine ⟨2 * (P.M + 1) ^ 2, le_rfl, w531806 P, w823826 P, ?_⟩
  intro O b hQ hx
  obtain ⟨q, hq⟩ := w898610 P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := w957623 P b
  obtain ⟨σ₀, w645331⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.w107538 j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.w107538 j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := w645331 σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => w431521 P O b (σ₀ i) (hx _)
  let I : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => w180996 P.M (e i, b, σ₀ i)
  have hu : ∀ i, O.valuation ((w531806 P ∘ I) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.w107538 j ((w531806 P ∘ I) i) = P.w107538 j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨I, w631068 P O b σ₀ h₀ _ hu hdu, fun i => ?_, fun _ => hu⟩
  obtain ⟨t, c, w, hc, hw, heq⟩ := w463900 i b q
  rw [← div_div, heq, w756771]
  refine sum_mem fun a _ =>
    mul_mem (w475739 P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
  have hw' := fun i => w646186 P O b hQ hx q hq hj (hw a l i)
  exact w968333 P O b hQ hx σ₀ w645331 h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
    fun i => (hw' i).2

end w439130.w056610
