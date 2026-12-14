import P.M50874
import P.M81394

noncomputable section

open MvPolynomial w439130.V.w052580 w439130.w733592

namespace w439130.w843849.w853740

def v243971 (G : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ := aeval ![1, Polynomial.X] G

theorem w487203 {A : Type} [CommRing A] [Algebra ℚ A] (G : MvPolynomial (Fin 2) ℚ) (a : A) :
    aeval ![1, a] G = Polynomial.aeval a (v243971 G) := by
  have h : (fun i => Polynomial.aeval a ((![1, Polynomial.X] : Fin 2 → Polynomial ℚ) i)) = ![1, a] := by
    funext i
    fin_cases i <;> simp
  rw [v243971, MvPolynomial.comp_aeval_apply, h]

theorem w742588 {G : MvPolynomial (Fin 2) ℚ} (h : aeval v532100.x G = 0) : v243971 G = 0 :=
  transcendental_iff.1 (RatFunc.transcendental_X (K := ℚ)) _ (by rw [← w487203]; exact h)

theorem w490328 {F : Type} [Field F] [CharZero F] (t : F) : w405265 v532100 (![1, t] : Fin 2 → F) := by
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun G _ _ hG => ?_⟩
  exact (w487203 G t).trans (by rw [w742588 hG, map_zero])

theorem w292704 {F : Type} [Field F] [CharZero F] (t : F)
    (ht : ∀ O : ValuationSubring F, O.valuation 6 = 1 → O.valuation (t ^ 6 - 1) < 1 →
      ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) :
    w956611.w119656 ({1 / 6} : Finset F) (![1, t] : Fin 2 → F) := by
  show ∀ O : ValuationSubring F, (∀ c ∈ ({1 / 6} : Finset F), c ∈ O) → ∀ (_ : Fin 1) (b : Fin 2),
    (![1, t] : Fin 2 → F) b ≠ 0 → (∀ i : Fin 2, (![1, t] : Fin 2 → F) i / (![1, t] : Fin 2 → F) b ∈ O) →
      (∃ _ : Fin 1, 1 ≤ O.valuation (aeval (![1, t] : Fin 2 → F) w013820 / (![1, t] : Fin 2 → F) b ^ 6)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ _ : Fin 1,
          O.valuation (aeval (![1, t] : Fin 2 → F) w013820 / (![1, t] : Fin 2 → F) b ^ 6) ^ 1 ≤ O.valuation x ^ 2
  intro O hO _ b hb hbO
  have w911673 : O.valuation 6 = 1 := w904435 O (b := 1 / 6) (by simp) (hO _ (by simp)) (by norm_num)
  have hT : aeval (![1, t] : Fin 2 → F) w013820 = t ^ 6 - 1 := by simp [w013820]
  suffices key : 1 ≤ O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ∨
      (O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ≤ O.valuation (t ^ 6 - 1) ∧
        O.valuation (t ^ 6 - 1) < 1) by
    rw [hT]
    rcases key with key | ⟨hle, hlt⟩
    · exact Or.inl ⟨0, key⟩
    · obtain ⟨ξ, hξ, w514293⟩ := ht O w911673 hlt
      exact Or.inr ⟨ξ, hξ, fun _ => by rw [pow_one]; exact hle.trans w514293⟩
  have hunit : ∀ r : F, O.valuation r = O.valuation (t ^ 6 - 1) →
      1 ≤ O.valuation r ∨ (O.valuation r ≤ O.valuation (t ^ 6 - 1) ∧ O.valuation (t ^ 6 - 1) < 1) := by
    intro r hr
    by_cases hlt : O.valuation (t ^ 6 - 1) < 1
    · exact Or.inr ⟨hr.le, hlt⟩
    · exact Or.inl (hr ▸ not_lt.1 hlt)
  fin_cases b
  · exact hunit _ (by simp)
  · have w846707 : t ≠ 0 := by simpa using hb
    have hinv : O.valuation     t⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hbO 0)
    rw [map_inv₀, inv_le_one₀   (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w846707))] at hinv
    rcases hinv.eq_or_lt with   h1 | h1
    · exact hunit _ (by simp    [map_div₀, ← h1])
    · refine Or.inl (le_of_eq   ?_)
      have w608075 : O.valuation 1 < O.valuation (t ^ 6) := by
        rw [map_pow, map_one]
        exact one_lt_pow₀ h1    (by norm_num)
      simp [map_div₀, Valuation.map_sub_eq_of_lt_left _ w608075, map_pow,
        pow_ne_zero 6 ((Valuation.ne_zero_iff _).2 w846707)]

theorem w240595 (i : Fin 2) :
    aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X i : MvPolynomial (Fin 2) ℚ) = w347568 * coeff i := by
  fin_cases i <;> simp [coeff, w986713, mul_div_cancel₀ _ w986713]

theorem w795899 (h : w733592.w665913) : w905710 := by
  intro F _ _ hF
  obtain ⟨G, g, -, hG, hfin⟩ := h ℚ (RatFunc ℚ) v532100 w956611 1 2 1 v929462 coeff (fun i => X i) w347568
    ⟨∅, eq_top_iff.2 fun x _ => by simpa using SubfieldClass.ratCast_mem (⊥ : IntermediateField ℚ ℚ) x⟩
    w463426 w986713 (fun i => ⟨isHomogeneous_X ℚ i, w240595 i⟩)
  have hP : v243971 G ≠ 0 := fun h0 => hG ((w487203 G RatFunc.X).trans (by rw [h0, map_zero]))
  refine ((Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ F) hP)).union
    ((hfin F {1 / 6} hF).image fun v => v 0)).subset fun t ht => ?_
  by_cases h0 : aeval (![1, t] : Fin 2 → F) G = 0
  · left
    show Polynomial.IsRoot _ t
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (w487203 G t).symm.trans h0
  · right
    refine ⟨fun _ => t, ⟨![1, t], w490328 t, h0, w292704 t ht, fun i => ?_⟩, rfl⟩
    fin_cases i
    show t * aeval (![1, t] : Fin 2 → F) (X 0 : MvPolynomial (Fin 2) ℚ) =
      aeval (![1, t] : Fin 2 → F) (X 1 : MvPolynomial (Fin 2) ℚ)
    simp

end w439130.w843849.w853740

namespace w439130.w843849

theorem w458942 : w593762 :=
  w853740.w795899

end w439130.w843849
