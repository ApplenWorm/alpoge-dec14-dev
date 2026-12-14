import P.M69322

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem v478784 (m0 : v132643) (w894543 : w654583) (w258653 : w882884) (w605206 : w849695) (w475316 : w839687) (f1 : w459039) {de : ℕ} (hde : 2 ≤ de)
    {K : Type} [Field K] [NumberField K] (f : w247009 K de) {σ σ' : K →+* w340002} (hσ : σ ≠ σ') {a b c e : w340002}
    (w713276 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) {X' : Finset K}
    (rel : ∀ x ∈ X', a * σ x * σ' x + b * σ x + c * σ' x + e = 0) {T₀ : Finset (Option K)} (hc : 2 * de < T₀.card)
    (h₀ : ∀ x ∈ T₀, x ∈ X'.image some ∧ w373349 f x ∈ X'.image some) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : w247009 K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T'.card = T₀.card ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T₀, w633609 f x ≤ η * size f) → ∀ x ∈ T', w633609 f' x ≤ η * size f' := by
  obtain ⟨C₃, -, w894543⟩ := w894543 de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have ne : ∀ (g : w247009 K de) v, v ≠ 0 → g.v089970 v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  obtain ⟨u, hu⟩ := f1 K w340002 σ σ' a b c e X' (by
    have := (card_le_card fun x (hx : x ∈ T₀) => (h₀ x hx).1).trans card_image_le
    omega) w713276 rel
  obtain ⟨g, -, g₂, g₃⟩ := w258653 de hde K f u
  let K' := σ.eqLocusField σ'
  have lift : ∀ y ∈ X'.image some, ∃ y' : Option K', y'.map K'.subtype = w300491.v481252 u y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    cases h : w300491.v481252 u (some x) with
    | none => exact ⟨none, rfl⟩
    | some t => exact ⟨some ⟨t, hu x hx t h⟩, rfl⟩
  choose! l hl using lift
  have w634107 : (T₀.image l).card = T₀.card := card_image_of_injOn fun x hx y hy h =>
    w300491.w333156 u (by rw [← hl x (h₀ x hx).1, ← hl y (h₀ y hy).1, h])
  have comm : ∀ x, w373349 g (w300491.v481252 u x) = w300491.v481252 u (w373349 f x) := fun x => by
    obtain ⟨c, hc, h⟩ := w300491.w317189 (w300491.w469265 u (w300491.w937067 x))
    rw [w373349, w373349, w300491.w246961 u (ne f _ (w300491.w937067 x)), w300491.v481252, h, (m0 K de g).2.2.2.2.2.2.2.2,
      w300491.w194553 (pow_ne_zero _ hc), (g₃ _).1]
  obtain ⟨f', hf'⟩ := w475316 K' K K'.subtype de g (T₀.image l) (by omega) fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    exact ⟨l (w373349 f x), by rw [hl x (h₀ x hx).1, hl _ (h₀ x hx).2, comm]⟩
  obtain ⟨-, k₂, k₃⟩ := w605206 de hde K' K K'.subtype f' g hf'
  refine ⟨K', inferInstance, inferInstance, f', T₀.image l, ?_, w634107, fun η hη h x' hx' => ?_⟩
  · have a₁ := finrank_mul_finrank ℚ K' K
    have a₂ : finrank K' K ≠ 1 := fun h => hσ (RingHom.ext fun x => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 h x
      have : x = c := by rw [← hc, Subfield.smul_def, smul_eq_mul, mul_one]
      rw [this]; exact c.2)
    have a₃ : finrank K' K ≠ 0 := fun h => by rw [h] at a₁; omega
    rw [← a₁, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hx'
    have a₁ := (k₃ _ (w300491.w937067 (l x))).1
    have a₂ : (fun j => K'.subtype (w752720 (l x) j)) = w752720 ((l x).map K'.subtype) := by
      cases l x <;> funext j <;> fin_cases j <;> simp [w752720]
    rw [a₂, hl x (h₀ x hx).1, w300491.v481252, (w894543 K g _ (w300491.w469265 u (w300491.w937067 x))).2.2.2.2.2,
      (g₃ _).2 (w300491.w937067 x)] at a₁
    have a₃ : w573381 f (w752720 x) ≤ η * size f := h x hx
    rw [g₂] at k₂
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < finrank ℚ K)
    rw [w484841, ← a₁]
    nlinarith [mul_le_mul_of_nonneg_left a₃ (Nat.cast_nonneg (finrank ℚ K') : (0 : ℝ) ≤ _),
      mul_le_mul_of_nonneg_left k₂ hη]

private theorem v578396 {w s h C : ℝ} (w247127 : 1 ≤ w) (hs : 0 ≤ s) (hC : 1 ≤ C) (a : h ≤ w * (s / w ^ 1000)) :
    w ^ 413 * w ^ 9 * h ≤ 2 * C * s := by
  have w579066 : 0 < w := by linarith
  have a' : s / w ^ 1000 ≤ s / w ^ 423 := div_le_div_of_nonneg_left hs (pow_pos w579066 _) (pow_le_pow_right₀ w247127 (by norm_num))
  have a'' := (le_div_iff₀' (pow_pos w579066 _)).1 a'
  rw [← pow_add]
  refine (mul_le_mul_of_nonneg_left a (pow_pos w579066 _).le).trans ?_
  rw [← mul_assoc, ← pow_succ]
  exact a''.trans (le_mul_of_one_le_left hs (by linarith))

private theorem w992543 {W : ℕ} (h : 1024 ≤ W) : W ^ 413 ≤ W ^ 670 ∧ 1 ≤ W ^ 670 ∧ W ^ 670 * W * 6 ≤ W ^ 672 ∧
    W ≤ W ^ 672 ∧ W ^ 672 * 3 ≤ W ^ 673 :=
  ⟨Nat.pow_le_pow_right (by omega) (by norm_num), Nat.one_le_pow _ _ (by omega),
    by rw [pow_succ W 671, pow_succ W 670]; exact Nat.mul_le_mul_left _ (by omega), Nat.le_self_pow (by norm_num) _,
    by rw [pow_succ W 672]; exact Nat.mul_le_mul_left _ (by omega)⟩

private theorem v655071 (w745251 : w471836) {de E A W B : ℕ} {K : Type} [Field K] (f : w247009 K de) (w494796 : w247009 K E)
    (hde : 1 ≤ de) (hE : 1 ≤ E) (w371869 : de ≤ W) (w849025 : E ≤ A) (AB : A * W * 6 ≤ B) (T : Finset (Option K)) {X' : Finset K}
    (hX' : X' ⊆ ((T ∪ T.image (w373349 f)).filter fun y => w373349 w494796 y ≠ none).eraseNone)
    (w766565 : ((T ∪ T.image (w373349 f)).filter fun y => w373349 w494796 y ≠ none).eraseNone.card ≤ X'.card + A) :
    T.card ≤ (T.filter fun x => x ∈ X'.image some ∧ w373349 f x ∈ X'.image some).card + B := by
  set T₁ := T ∪ T.image (w373349 f) with hT₁
  set w488775 := T₁ \ X'.image some with w259668
  have w010438 : w488775.card ≤ 3 * A := by
    have a₁ : X'.image some ⊆ T₁ := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 (mem_eraseNone.1 (hX' hx))).1
    have a₂ := card_sdiff_add_card_eq_card a₁
    rw [card_image_of_injective _ (Option.some_injective K), ← w259668] at a₂
    have a₃ := card_filter_add_card_filter_not (s := T₁) fun y => w373349 w494796 y ≠ none
    have a₄ := w745251 K _ w494796 none (T₁.filter fun y => ¬ w373349 w494796 y ≠ none) hE fun y hy => not_not.1 (mem_filter.1 hy).2
    have a₅ := pred_card_le_card_erase (s := T₁.filter fun y => w373349 w494796 y ≠ none) (a := none)
    rw [← card_eraseNone_eq_card_erase] at a₅
    omega
  have a₁ : T ⊆ (T.filter fun x => x ∈ X'.image some ∧ w373349 f x ∈ X'.image some) ∪
      (w488775 ∪ w488775.biUnion fun y => T.filter fun x => w373349 f x = y) := fun x hx => by
    by_cases h₁ : x ∈ X'.image some
    · by_cases h₂ : w373349 f x ∈ X'.image some
      · exact mem_union_left _ (mem_filter.2 ⟨hx, h₁, h₂⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨_, mem_sdiff.2
          ⟨mem_union_right _ (mem_image_of_mem _ hx), h₂⟩, mem_filter.2 ⟨hx, rfl⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨mem_union_left _ hx, h₁⟩))
  refine (card_le_card a₁).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans ?_) _))
  have a₂ := (card_biUnion_le_card_mul w488775 _ W fun y _ => (w745251 K de f y (T.filter fun x => w373349 f x = y) hde
    fun x hx => (mem_filter.1 hx).2).trans w371869).trans (Nat.mul_le_mul_right _ w010438)
  have a₃ : A ≤ A * W := Nat.le_mul_of_pos_right _ (by omega)
  rw [mul_assoc] at a₂
  omega

private theorem v761359 {t t₀ de W B B' : ℕ} (h₁ : t ≤ t₀ + B) (h₂ : t₀ ≤ 2 * de) (h₃ : de ≤ W) (h₄ : W ≤ B)
    (h₅ : B * 3 ≤ B') : t ≤ B' := by omega

theorem w896826 : v870906 → v132643 → w654583 → w882884 → w030224 → w849695 → w839687 → w471836 → w459039 → w367924 → w967217 → w155643 := by
  intro key m0 w894543 w258653 w743280 w605206 w475316 w745251 f1 f2 w493812 de C hde hC sup K _ _ f T i W σ σ' hW h₀ w240261
  have desc := @v478784 m0 w894543 w258653 w605206 w475316 f1 de hde K _ _ f σ σ'
  obtain ⟨C₃, -, w894543⟩ := w894543 de hde
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (w493812 de hde K f ∅).1
  have i0 : i ≠ 0 := fun h => by rw [h, pow_zero] at hW; omega
  have w371869 : de ≤ W := by rw [hW]; exact Nat.le_self_pow i0 de
  have w352017 : 1024 ≤ W := by omega
  have w926680 : finrank ℚ K ≤ W := by omega
  have w255967 : 1 ≤ de := by omega
  have w247127 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have s0 : 0 ≤ size f := by linarith
  have s1 : size f ≤ 2 * C * size f := le_mul_of_one_le_left s0 (by linarith)
  have w094317 : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have s2 : C * v115716 f ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := by
    rw [w094317]; exact (mul_le_mul_of_nonneg_left w240261 (by linarith)).trans (le_of_eq (by ring))
  have w383021 : 1 ≤ 2 * C * size f / finrank ℚ K := by rw [le_div_iff₀ (by linarith)]; linarith
  have ne : ∀ (g : w247009 K de) v, v ≠ 0 → g.v089970 v ≠ 0 := fun g => (m0 K de g).2.2.2.2.2.2.2.1
  have w857491 : ∀ n, ∃ j, de ^ j = W ^ n := fun n => ⟨i * n, by rw [pow_mul, ← hW]⟩
  intro w942729 hσ w456816
  obtain ⟨i₀, p₀⟩ := w857491 9
  obtain ⟨i₁, p₁⟩ := w857491 247
  obtain ⟨J, w692714⟩ := w857491 413
  obtain ⟨P, w121947, w137746, e₀, e₁, w038366, f670928, w240417⟩ := f2 W w352017
  obtain ⟨n₁, -, n₃, n₄, w337845⟩ := w992543 w352017
  obtain ⟨w494796, w513829⟩ := w743280 K de J f
  have small : ∀ y ∈ T ∪ T.image (w373349 f), w633609 f y ≤ W * (size f / W ^ 1000) := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact (w942729 y hy).trans (le_mul_of_one_le_left (div_nonneg s0 (pow_nonneg (Nat.cast_nonneg _) _)) w247127)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      rw [w484841, w373349, (w894543 K f _ (ne f _ (w300491.w937067 x))).2.2.2.2.2, (w894543 K f _ (w300491.w937067 x)).2.2.2.1]
      exact mul_le_mul (Nat.cast_le.2 w371869) (w942729 x hx) (w894543 K f _ (w300491.w937067 x)).2.1 (Nat.cast_nonneg _)
  have w104601 : ∀ x ∈ ((T ∪ T.image (w373349 f)).filter fun y => w373349 w494796 y ≠ none).eraseNone, f.v089970^[J] ![x, 1] 1 ≠ 0 ∧
      P.E * P.s₀ * w573381 f ![x, 1] ≤ 2 * C * size f / finrank ℚ K * finrank ℚ K := fun x hx => by
    obtain ⟨h₁, h₂⟩ := mem_filter.1 (mem_eraseNone.1 hx)
    refine ⟨fun h => h₂ (by rw [w373349, w513829, w752720, w231031, if_pos h]), ?_⟩
    rw [w094317, w038366, e₀, Nat.cast_pow, Nat.cast_pow]
    have a := small (some x) h₁
    rw [w484841, w752720] at a
    exact v578396 w247127 s0 hC a
  obtain ⟨a, b, c, e, w713276, X', hX', w766565, rel⟩ := key K σ σ' P _ _ _ (w121947.symm ▸ Nat.pow_le_pow_left w926680 2) w383021
    (by rw [f670928, w137746, Nat.cast_pow]; exact w456816)
    ((sup K f _ s2).2 P i₀ i₁ J _ (e₀.trans p₀.symm) (e₁.trans p₁.symm) (w038366.trans w692714.symm) w104601)
  have w908345 := v655071 w745251 f w494796 w255967 (Nat.one_le_pow _ _ w255967) w371869 (w692714.le.trans n₁) n₃ T hX'
    (w766565.trans (Nat.add_le_add_left w240417 _))
  by_cases hc : (T.filter fun x => x ∈ X'.image some ∧ w373349 f x ∈ X'.image some).card ≤ 2 * de
  · exact .inl (v761359 w908345 hc w371869 n₄ w337845)
  obtain ⟨K', _, _, f', T', k₁, k₂, k₃⟩ := desc hσ w713276 rel (not_le.1 hc) fun x hx => (mem_filter.1 hx).2
  exact .inr ⟨K', inferInstance, inferInstance, f', T', k₁, by rw [k₂]; exact w908345,
    fun η hη h => k₃ η hη fun x hx => h x (mem_filter.1 hx).1⟩

end w018216.v568754
