import P.M03914

namespace w823596

open Complex ComplexConjugate

variable [Primcodable w340002] [w686899.w064767] {A : Type} [Primcodable A] {e : w340002 →+* ℂ}

theorem w513030 : ∃ e : w340002 →+* ℂ, w632472 e :=
  w881160

theorem w632472.v784864 (he : w632472 e) {f : A → ℂ} (h : w632472 f) {b : A → ℕ} (hb : Computable b)
    (k : ∀ a, ∃ z ∈ w199237 (b a), e z = f a) : ∃ x : A → w340002, Computable x ∧ ∀ a, e (x a) = f a := by
  obtain ⟨R, r1, r2⟩ := w046291.w402655
  obtain ⟨x, x1, w838305⟩ := w454763.w658861 (r := fun y : A × w340002 =>
      ∀ z ∈ R (b y.1), z = y.2 ∨ e z ≠ f y.1)
    (w454763.w998919 (p := fun y : (A × w340002) × w340002 => y.2 = y.1.2 ∨ e y.2 ≠ f y.1.1)
      (w454763.w535605 (w686899.w432057 (by fun_prop) (by fun_prop)).to_re
        ((he.comp Computable.snd).v164908 (h.comp (by fun_prop)))) (by fun_prop)) fun a => by
      obtain ⟨z, -, hz⟩ := k a
      exact ⟨z, fun y _ => or_iff_not_imp_left.2 fun hy h0 => hy (e.injective (h0.trans hz.symm))⟩
  refine ⟨x, x1, fun a => ?_⟩
  obtain ⟨z, w617143, w020316⟩ := k a
  rw [← w020316, (w838305 a z ((r2 _ _).2 w617143)).resolve_right (not_not.2 w020316)]

theorem w855205 (he : w632472 e) : ∃ c : w340002 → w340002, Computable c ∧ ∀ z, e (c z) = conj (e z) := by
  obtain ⟨S, s1, s2⟩ := w046291.w604295
  refine he.v784864 he.conj (b := fun z => (S [z]).2) (by fun_prop) fun z => ?_
  obtain ⟨σ, hσ⟩ := w424419 e ((starRingEnd ℂ).comp e)
  exact ⟨σ z, w686899.w645472 σ (((s2 [z]).2 z).1 ((s2 [z]).1 z (by simp))), (hσ z).symm⟩

variable {x y : A → w340002}

theorem w799450 (he : w632472 e) (hx : Computable x) : ComputablePred fun a => (e (x a)).im = 0 := by
  obtain ⟨c, c1, c2⟩ := w855205 he
  exact (w686899.w432057 (c1.comp hx) hx).of_eq fun a => by
    rw [← e.injective.eq_iff, c2, conj_eq_iff_im]

theorem w189921 (he : w632472 e) (hx : Computable x) : ComputablePred fun a => 0 < (e (x a)).re := by
  obtain ⟨c, c1, c2⟩ := w855205 he
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨w304331 (he.comp hx), (w454763.w535605
    (w686899.w432057 (w686899.w873618 hx (c1.comp hx)) (.const 0)).to_re (w304331 (he.comp hx).v480196)).of_eq fun a => ?_⟩
  rw [← e.injective.eq_iff, map_add, c2, add_conj, map_zero, ofReal_eq_zero, neg_re, not_lt]
  constructor
  · rintro (h | h) <;> linarith
  · exact fun h => h.eq_or_lt.imp (fun h => by linarith) fun h => by linarith

theorem w207788 (he : w632472 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re < (e (y a)).re :=
  (w189921 he (w686899.w477626 hy hx)).of_eq fun a => by rw [map_sub, sub_re, sub_pos]

theorem w973493 (he : w632472 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re ≤ (e (y a)).re :=
  (w207788 he hy hx).not.of_eq fun _ => not_lt

theorem w035307 (he : w632472 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ < ‖e (y a)‖ := by
  obtain ⟨c, c1, c2⟩ := w855205 he
  refine (w207788 he (w686899.w307261 hx (c1.comp hx)) (w686899.w307261 hy (c1.comp hy))).of_eq fun a => ?_
  rw [map_mul, map_mul, c2, c2, mul_conj, mul_conj, ofReal_re, ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem w486748 (he : w632472 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ ≤ ‖e (y a)‖ :=
  (w035307 he hy hx).not.of_eq fun _ => not_lt

theorem w546830 (e : w340002 →+* ℂ) : ∃ I : List w340002 → List (List w340002), Computable I ∧
    ∀ xs (P : List ℂ → Prop), (∀ w660904 ∈ I xs, P (w660904.map e)) ↔ ∀ e' : w340002 →+* ℂ, P (xs.map e') := by
  obtain ⟨J, w630743, w367541⟩ := w046291.w252069 w779189
  refine ⟨fun xs => J ([], xs), by fun_prop, fun xs P => ⟨fun h e' => ?_, fun h w660904 hy => ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := w424419 e e'
    have := h _ ((w367541 _ _ _).2 ⟨σ, by simp, rfl⟩)
    rwa [List.map_map, show (e ∘ σ : w340002 → ℂ) = e' from funext fun z => (hσ z).symm] at this
  · obtain ⟨σ, -, rfl⟩ := (w367541 _ _ _).1 hy
    rw [List.map_map]
    exact h (e.comp (σ : w340002 →+* w340002))

end w823596
