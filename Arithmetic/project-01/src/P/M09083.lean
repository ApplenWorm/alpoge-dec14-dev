module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace v311877

section Group
variable {E H : Type} [Field E] [Algebra w687479 E] [AddCommGroup H] (Θ : w510663 E H)

theorem w635194 (x : E) : Θ.t 0 x = x := by
  have h := Θ.w476676 0 0 x
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem w690072 : ∃ c : w687479, algebraMap w687479 E c = Θ.r 0 :=
  Θ.const 0 (zero_mem _)

theorem w099417 {G₀ G₁ G₀' w315772 : AddSubgroup H} (h₀ : Θ.w353623 G₀ G₀') (h₁ : Θ.w353623 G₁ w315772)
    (hle : G₀ ≤ G₁) : w315772 ≤ G₀' := fun m hm =>
  (h₀.2 m).2 fun l hl => (h₁.2 m).1 hm l (hle hl)

end Group

section Restrict
variable {Φ A : Type} [Field Φ] [Algebra w687479 Φ] [Field A] [Algebra w687479 A]

def v529411 (F : IntermediateField w687479 Φ) (f : A →ₐ[w687479] Φ) (h : ∀ x, f x ∈ F) : A →ₐ[w687479] F where
  toFun x := ⟨f x, h x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

end Restrict

theorem w169281 {K A : Type} [Field K] [Field A] (f : K →+* A) {n : ℕ}
    (x : Fin n → A) :
    (letI := f.toAlgebra; LinearIndependent K x) ↔ ∀ g : Fin n → K, ∑ i, f (g i) * x i = 0 → ∀ i, g i = 0 := by
  letI := f.toAlgebra
  rw [Fintype.linearIndependent_iff]
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

theorem w974952 {E Φ F₁ F₂ : Type} [Field E] [Algebra w687479 E] [Field Φ] [Algebra w687479 Φ] [Field F₁]
    [Algebra w687479 F₁] [Field F₂] [Algebra w687479 F₂] (i₁ i₂ : E →ₐ[w687479] Φ) (j₁ : F₁ →ₐ[w687479] E)
    (j₂ : F₂ →ₐ[w687479] E) (w728137 : w919700 i₁ i₂) (F : IntermediateField w687479 Φ)
    (hF : F = IntermediateField.adjoin w687479 (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)))
    (h₁ : ∀ x, i₁.comp j₁ x ∈ F) (h₂ : ∀ x, i₂.comp j₂ x ∈ F) :
    w919700 (v529411 F (i₁.comp j₁) h₁) (v529411 F (i₂.comp j₂) h₂) := by
  subst hF
  obtain ⟨-, hind, -⟩ := w728137
  refine ⟨RingHom.ext fun c => by
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, AlgHom.commutes,
      AlgHom.commutes], ?_, ?_⟩
  · intro n x hx
    have hx₁ := (w169281 _ x).1 hx
    have hE : ∀ g : Fin n → w687479, ∑ i, algebraMap w687479 E (g i) * j₁ (x i) = 0 → ∀ i, g i = 0 := by
      intro g hg
      refine hx₁ g (j₁.toRingHom.injective ?_)
      simpa [map_sum] using hg
    have h := (w169281 _ _).1
      (hind n (j₁ ∘ x) ((w169281 _ _).2 hE))
    refine (w169281 _ _).2 fun g hg i => ?_
    have hg' := congrArg Subtype.val hg
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at hg'
    have := h (j₂ ∘ g) hg'
    simpa using this i
  · rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Subfield.subset_closure (Or.inr ⟨w, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨w, rfl⟩)
    | algebraMap c =>
      exact Subfield.subset_closure (Or.inr ⟨algebraMap w687479 F₁ c, Subtype.ext ((i₁.comp j₁).commutes c)⟩)
    | add x y hx hy ihx ihy => exact Subfield.add_mem _ ihx ihy
    | inv x hx ih => exact Subfield.inv_mem _ ih
    | mul x y hx hy ihx ihy => exact Subfield.mul_mem _ ihx ihy

end v311877

open v311877 in
public theorem w019336 : w691113 := by
  intro w551916 w887421 w572634 E H _ _ _ _ Θ w451795 F₁ F₂ _ _ _ _ j₁ j₂ G₀ G₁ G₀' w315772 a b ζ σ₁ σ₂ hp₀ hp₁ hle ha hb hab
    hj₁ hj₂ w249129 w873795
  obtain ⟨Φ, _, _, i₁, i₂, μ, w451795⟩ := w451795
  have w728137 : w919700 i₁ i₂ := w451795.1
  have hle' : w315772 ≤ G₀' := w099417 Θ hp₀ hp₁ hle
  obtain ⟨β₀, hβ₀, w382523⟩ := w572634 E H Θ Φ i₁ i₂ μ G₀ G₀' w451795 hp₀
  obtain ⟨β₁, hβ₁, w538152⟩ := w572634 E H Θ Φ i₁ i₂ μ G₁ w315772 w451795 hp₁
  have w592289 : ∀ m, μ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.w316633 m
  have w396861 : ∀ m, i₂ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.w316633 m
  set y : Φ := β₁ / β₀ with hy
  have hy0 : y ≠ 0 := div_ne_zero hβ₁ hβ₀
  have hfix : ∀ (τ : Φ ≃ₐ[w687479] Φ), ∀ a ∈ G₀, ∀ b ∈ w315772, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) →
      (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y := by
    intro τ a' ha' b' hb' h₁ h₂
    have e₀ := w382523 τ a' ha' b' (hle' hb') h₁ h₂
    have e₁ := w538152 τ a' (hle ha') b' hb' h₁ h₂
    have w288543 : τ β₀ ≠ 0 := by simpa using hβ₀
    rw [hy, map_div₀, div_eq_div_iff w288543 hβ₀]
    apply mul_right_cancel₀ (w592289 b')
    linear_combination β₀ * e₁ - β₁ * e₀
  have hyS := w887421 E H Θ Φ i₁ i₂ G₀ w315772 y w728137 hfix
  set F : IntermediateField w687479 Φ :=
    IntermediateField.adjoin w687479 (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)) with hF
  have hS : i₁ '' {x | ∀ a ∈ G₀, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ w315772, Θ.t b x = x} =
      Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂) := by
    have e₁ : {x | ∀ a ∈ G₀, Θ.t a x = x} = Set.range j₁ := Set.ext fun x => (hj₁ x).symm
    have e₂ : {x | ∀ b ∈ w315772, Θ.t b x = x} = Set.range j₂ := Set.ext fun x => (hj₂ x).symm
    rw [e₁, e₂, AlgHom.coe_comp, AlgHom.coe_comp, Set.range_comp, Set.range_comp]
  rw [hS] at hyS
  have h₁ : ∀ x, i₁.comp j₁ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  have h₂ : ∀ x, i₂.comp j₂ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  set k₁ := v529411 F (i₁.comp j₁) h₁
  set k₂ := v529411 F (i₂.comp j₂) h₂
  have w028406 : w919700 k₁ k₂ := w974952 i₁ i₂ j₁ j₂ w728137 F hF h₁ h₂
  obtain ⟨σ', ⟨hσ'₁, w292951⟩, -⟩ := w551916 E E Φ i₁ i₂ w728137 (Θ.t a) (AlgEquiv.refl)
  obtain ⟨τ', ⟨w574067, w578727⟩, -⟩ := w551916 E E Φ i₁ i₂ w728137 (AlgEquiv.refl) (Θ.t b)
  obtain ⟨ρ, -, hρ⟩ := w551916 E E Φ i₁ i₂ w728137 (Θ.t a) (Θ.t b)
  have hcomm : ∀ z, σ' (τ' z) = τ' (σ' z) := by
    have e₁ := hρ (τ'.trans σ') ⟨fun x => by simp [w574067, hσ'₁], fun x => by simp [w578727, w292951]⟩
    have e₂ := hρ (σ'.trans τ') ⟨fun x => by simp [w574067, hσ'₁], fun x => by simp [w578727, w292951]⟩
    intro z
    have := congrArg (fun e : Φ ≃ₐ[w687479] Φ => e z) (e₁.trans e₂.symm)
    simpa using this
  obtain ⟨σ, ⟨w486033, w218861⟩, -⟩ := w551916 F₁ F₂ F k₁ k₂ w028406 σ₁ AlgEquiv.refl
  obtain ⟨τ, ⟨w636994, w454639⟩, -⟩ := w551916 F₁ F₂ F k₁ k₂ w028406 AlgEquiv.refl σ₂
  have hk₁ : ∀ w, ((k₁ w : F) : Φ) = i₁ (j₁ w) := fun w => rfl
  have hk₂ : ∀ w, ((k₂ w : F) : Φ) = i₂ (j₂ w) := fun w => rfl
  have hσσ' : ∀ z : F, (σ z : Φ) = σ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin w687479 hF (φ₁ := F.val.comp σ.toAlgHom)
      (φ₂ := σ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((σ (k₁ w) : F) : Φ) = σ' (i₁ (j₁ w))
          rw [w486033, hk₁, w249129, hσ'₁]
        · change ((σ (k₂ w) : F) : Φ) = σ' (i₂ (j₂ w))
          rw [w218861, hk₂, w292951]
          simp only [AlgEquiv.coe_refl, id_eq])
    exact fun z => congrArg (fun f => f z) e
  have hττ' : ∀ z : F, (τ z : Φ) = τ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin w687479 hF (φ₁ := F.val.comp τ.toAlgHom)
      (φ₂ := τ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((τ (k₁ w) : F) : Φ) = τ' (i₁ (j₁ w))
          rw [w636994, hk₁, w574067]
          simp only [AlgEquiv.coe_refl, id_eq]
        · change ((τ (k₂ w) : F) : Φ) = τ' (i₂ (j₂ w))
          rw [w454639, hk₂, w873795, w578727])
    exact fun z => congrArg (fun f => f z) e
  obtain ⟨c, hc⟩ := w690072 Θ
  have hr₀ : μ (Θ.r 0) = i₂ (Θ.r 0) := by rw [← hc, AlgHom.commutes, AlgHom.commutes]
  have w584456 : σ' β₁ = β₁ := by
    have e := w538152 σ' a ha 0 (zero_mem _) hσ'₁ (fun x => by rw [w292951, AlgEquiv.coe_refl, id_eq, w635194])
    rw [hr₀] at e
    exact mul_right_cancel₀ (w396861 0) e
  have w288543 : τ' β₀ * μ (Θ.r b) = β₀ * i₂ (Θ.r b) :=
    w382523 τ' 0 (zero_mem _) b hb (fun x => by rw [w574067, AlgEquiv.coe_refl, id_eq, w635194]) w578727
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hab
    exact Θ.w316633 b ((Θ.t a).injective (hab.trans (map_zero _).symm))
  have hζ' : algebraMap w687479 Φ ζ ≠ 0 := (map_ne_zero _).mpr hζ
  have w751958 : σ' (μ (Θ.r b)) = algebraMap w687479 Φ ζ * μ (Θ.r b) := by
    rw [w451795.2 σ' a 0 hσ'₁ (fun x => by rw [w292951, AlgEquiv.coe_refl, id_eq, w635194]), add_zero, hab,
      map_smul, Algebra.smul_def]
  have hσi : σ' (i₂ (Θ.r b)) = i₂ (Θ.r b) := by rw [w292951, AlgEquiv.coe_refl, id_eq]
  have hQ : σ' (τ' β₀) * (algebraMap w687479 Φ ζ * μ (Θ.r b)) = σ' β₀ * i₂ (Θ.r b) := by
    rw [← w751958, ← hσi, ← map_mul, ← map_mul, w288543]
  have hT : τ' β₀ = β₀ * i₂ (Θ.r b) / μ (Θ.r b) := eq_div_of_mul_eq (w592289 b) w288543
  have hQ' : σ' (τ' β₀) = σ' β₀ * i₂ (Θ.r b) / (algebraMap w687479 Φ ζ * μ (Θ.r b)) :=
    eq_div_of_mul_eq (mul_ne_zero hζ' (w592289 b)) hQ
  have hP : σ' β₀ ≠ 0 := (map_ne_zero _).mpr hβ₀
  have hX : τ' β₁ ≠ 0 := (map_ne_zero _).mpr hβ₁
  have key : σ' (τ' y) * y = algebraMap w687479 Φ ζ * (σ' y * τ' y) := by
    rw [hy, map_div₀, map_div₀, map_div₀, hcomm β₁, w584456, hQ', hT]
    have := w396861 b
    have := w592289 b
    field_simp
  refine ⟨F, inferInstance, inferInstance, k₁, k₂, σ, τ, ⟨y, hyS⟩, w028406, w486033,
    fun x => by rw [w218861, AlgEquiv.coe_refl, id_eq], fun x => by rw [w636994, AlgEquiv.coe_refl, id_eq], w454639, ?_, ?_⟩
  · intro h
    exact hy0 (congrArg Subtype.val h)
  · apply Subtype.ext
    have hA : ((algebraMap w687479 F ζ : F) : Φ) = algebraMap w687479 Φ ζ := rfl
    have hM : ∀ u v : F, ((u * v : F) : Φ) = (u : Φ) * v := fun _ _ => rfl
    rw [hM, hM, hM, hA, hσσ', hσσ', hττ']
    exact key

end w439130.w611278.Dual
