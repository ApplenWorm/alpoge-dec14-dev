import P.M11009

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem Sub.lift (C : Sub Ω x) (T : w911996 K) (h : ∀ a ∈ T.1, ∃ a', algebraMap C.F K a' = a) :
    ∃ s : T.1 → C.F, (∀ e, algebraMap C.F K (s e) = e) ∧ Finset.univ.image (algebraMap C.F K ∘ s) = T.1 ∧ s ≠ 0 ∧
      v500975 (algebraMap C.F K ∘ s) = Finsupp.single T 1 := by
  choose s hs using h
  obtain ⟨a, ha, h0⟩ := T.2
  have h1 : Finset.univ.image (algebraMap C.F K ∘ fun e : T.1 => s e.1 e.2) = T.1 := by
    ext a
    simp [hs]
  have h2 : (fun e : T.1 => s e.1 e.2) ≠ 0 := Function.ne_iff.2 ⟨⟨a, ha⟩, fun h => h0 (by
    rw [← hs a ha, h]; simp)⟩
  obtain ⟨T', e1, e2⟩ := w890947 (w182019 (algebraMap C.F K) h2)
  exact ⟨_, fun e => hs e.1 e.2, h1, h2, by rw [e2, Subtype.ext (e1.trans h1)]⟩

theorem Sub.v384154 {C C₁ C₂ : Sub Ω x} {j₁ : C₁.F →ₐ[Ω] C.F} {j₂ : C₂.F →ₐ[Ω] C.F}
    (h₁ : ∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) (h₂ : ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s₁ : ι → C₁.F} {s₂ : κ → C₂.F}
    (h : Finset.univ.image (algebraMap C₁.F K ∘ s₁) = Finset.univ.image (algebraMap C₂.F K ∘ s₂)) :
    Set.range (j₁ ∘ s₁) = Set.range (j₂ ∘ s₂) := by
  ext a
  have := Finset.ext_iff.1 h (algebraMap C.F K a)
  simpa [← h₁, ← h₂] using this

theorem v010040.up (hP : w147839) (hG : w206673) (hI : Indep) (hE : v651840) (ht : v696127 L t) {C C' : Sub Ω x}
    (hy : Transcendental Ω C.y) {j : C.F →ₐ[Ω] C'.F} (hj : ∀ a, algebraMap C'.F K (j a) = algebraMap C.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → C.F} {s' : κ → C.F} {Φ Φ' σ τ} (h1 : v665085 Φ s) (h2 : v665085 Φ s')
    (h3 : v665085 Φ' (j ∘ s)) (h4 : v665085 Φ' (j ∘ s')) (hσ : w767388 L t Φ s σ) (hτ : w767388 L t Φ' (j ∘ s) τ) :
    finrank Ω⟮C.y⟯ C.F * v952775 L t (j ∘ s') (j ∘ s) τ = finrank Ω⟮C'.y⟯ C'.F * v952775 L t s' s σ := by
  have := ht.v951725
  obtain ⟨Z, w617143, w020316⟩ := hG L Ω _ t ht ι s h1.1 Φ ∅ h1
  obtain ⟨Z', w906651, w030476⟩ := hG L Ω _ t ht ι _ h3.1 Φ' ∅ h3
  obtain ⟨l, hl⟩ := hP L ι (Z ∪ Z') (by simp [w617143, w906651])
  have a := (w020316 l fun z hz => hl z (Finset.mem_union_left _ hz)).1
  have a' := (w030476 l fun z hz => hl z (Finset.mem_union_right _ hz)).1
  obtain ⟨d, -, d1, d2⟩ := hE L Ω _ t ht _ j C.y hy
  rw [show j C.y = C'.y from (algebraMap C'.F K).injective (by rw [hj, C.hy, C'.hy])] at d1
  rw [(hI L Ω _ t ht ι s h1.1 κ s' Φ Φ σ _ h1 h2 h1 h2 hσ).2 a,
    (hI L Ω _ t ht ι _ h3.1 κ _ Φ' Φ' τ _ h3 h4 h3 h4 hτ).2 a',
    show w493449 Ω (j ∘ s) l = j (w493449 Ω s l) by simp [w493449], (d2 ι s h1.1).2 κ s' _ h2.1 a.1, d1]
  push_cast
  ring

theorem w673573 : w717297 := by
  intro hF hP hG hI hE w513829 L Ω K _ _ _ _ _ t x ht hx T' T
  obtain ⟨⟨C₁⟩, w367541, w030712⟩ := w513829 Ω K x hx
  obtain ⟨C₀, -, -, hT, -⟩ := w030712 C₁ C₁ (T.1 ∪ T'.1)
  obtain ⟨s₀, -, a1, a2, -⟩ := C₀.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
  obtain ⟨s₀', -, w747348, w583709, -⟩ := C₀.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
  obtain ⟨Φ₀, c1, c2⟩ := w014566 a2 w583709
  obtain ⟨σ₀, w645331, -⟩ := w284972 hP hG ht c1 ∅
  refine ⟨v952775 L t s₀' s₀ σ₀ / finrank Ω⟮C₀.y⟯ C₀.F, fun C ι κ _ _ s s' Φ σ e e' h1 h2 hσ => ?_⟩
  obtain ⟨C', j₀, j, -, w095346, hj⟩ := w030712 C₀ C ∅
  obtain ⟨Φ', h3, h4⟩ := w014566 (w182019 (j : C.F →+* C'.F) h1.1) (w182019 (j : C.F →+* C'.F) h2.1)
  obtain ⟨τ, hτ, -⟩ := w284972 hP hG ht h3 ∅
  obtain ⟨p1, -, w042049, w182631⟩ := (hF L Ω _ t ht ι _ h3.1).2.2.2.2 _ (j₀ ∘ s₀) (Sub.v384154 w095346 hj (a1.trans e.symm))
  obtain ⟨w087246, w105579, -, w862949⟩ := (hF L Ω _ t ht κ _ h4.1).2.2.2.2 _ (j₀ ∘ s₀') (Sub.v384154 w095346 hj (w747348.trans e'.symm))
  have u := v010040.up hP hG hI hE ht (w367541 C).1 hj h1 h2 h3 h4 hσ hτ
  have u₀ := v010040.up hP hG hI hE ht (w367541 C₀).1 w095346 c1 c2 ((w182631 _).1 h3) ((w862949 _).1 h4) w645331 ((w182631 _).2 _ hτ)
  have e : v952775 L t (j₀ ∘ s₀') (j₀ ∘ s₀) τ = v952775 L t (j ∘ s') (j ∘ s) τ := by
    simp only [v952775, w095070, p1, w042049, w087246, w105579]
    rfl
  have n₀ : (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (w367541 C₀).2.ne'
  have n' : (finrank Ω⟮C'.y⟯ C'.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (w367541 C').2.ne'
  rw [e] at u₀
  rw [← mul_div_assoc, div_eq_iff n₀]
  apply mul_left_cancel₀ n'
  linear_combination (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) * u - (finrank Ω⟮C.y⟯ C.F : ℝ) * u₀

theorem w124284 : w287995 := by
  intro hP hG hI w513829 L Ω K _ _ _ _ _ t x ht hx B hB D D'
  obtain ⟨⟨C₁⟩, w367541, w030712⟩ := w513829 Ω K x hx
  have key : B = B.flip := by
    ext T' T
    obtain ⟨C, -, -, hT, -⟩ := w030712 C₁ C₁ (T.1 ∪ T'.1)
    obtain ⟨s, -, a1, a2, -⟩ := C.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
    obtain ⟨s', -, w747348, w583709, -⟩ := C.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
    obtain ⟨Φ, c1, c2⟩ := w014566 a2 w583709
    obtain ⟨σ, hσ, -⟩ := w284972 hP hG ht c1 ∅
    obtain ⟨σ', hσ', -⟩ := w284972 hP hG ht c2 ∅
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (w367541 C).2.ne') ((hB T' T C _ _ s s' Φ σ a1 w747348 c1 c2 hσ).trans
      (((hI L Ω _ t ht _ s a2 _ s' Φ Φ σ σ' c1 c2 c1 c2 hσ).1 hσ').trans
        (hB T T' C _ _ s' s Φ σ' w747348 a1 c2 c1 hσ').symm))
  exact LinearMap.congr_fun (LinearMap.congr_fun key D) D'

theorem w860920 : w041510 := by
  intro k l hF hP hG L Ω K _ _ _ _ _ t x ht hx B hB C ι _ s hs
  have hC := k.w482450
  have h0 : (![1, algebraMap Ω C.F t] : Fin 2 → C.F) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  obtain ⟨Φ, c1, c2⟩ := w014566 hs h0
  obtain ⟨σ, hσ, -⟩ := w284972 hP hG ht c1 ∅
  have e := hB.v952775 C c1 c2 hσ
  rw [show algebraMap C.F K ∘ ![1, algebraMap Ω C.F t] = ![1, algebraMap Ω K t] by
    ext i; fin_cases i <;> simp [← IsScalarTower.algebraMap_apply]] at e
  have f1 := (hF L Ω _ t ht _ _ h0).1
  have hl : ∀ P : w877358 Ω C.F, low ![1, algebraMap Ω C.F t] P = 0 := fun P => by
    obtain ⟨i, hi, h⟩ := (f1 P).2.2.1
    fin_cases i
    · exact h.symm.trans (P.v976526 hC.w633397)
    · exact h.symm.trans (hC.w041664 Ω _ P t (by simpa using hi))
  have hh : ∀ P : w877358 Ω C.F, v818239 L ![1, algebraMap Ω C.F t] t P = 1 := fun P => by
    have : ∀ b : w267866 L t, v807956 ![1, algebraMap Ω C.F t] P b.1 = max 1 (b.1 t) := fun b => by
      simp [v807956, hl, Finset.univ_fin2, P.v511997 hC, P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
    simp only [v818239, this, (l.w607319 L Ω t ht).2.1, neg_neg]
  have hz : w574403 Ω ![1, algebraMap Ω C.F t] = 0 := Finsupp.ext fun P => by simp [(f1 P).1, hl]
  rw [v892529, e, ← ((hF L Ω _ t ht ι s hs).2.2.2.1 σ hσ.1).1]
  simp [v952775, hh, hz, v211053.v957260, Finsupp.sum]

end w439130.w893729.Inter
