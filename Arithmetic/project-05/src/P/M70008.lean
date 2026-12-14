module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField w596018

variable {k : Type} [Field k] [NumberField k] (V : w596018 k)

private theorem w827195 (θ : 𝓞 k) :
    V.w335257 θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [w335257, w741981, div_self (V.w979042 0)]

private theorem w509922 (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.w335257 θ ⟨2 * i.val, by have := i.isLt; omega⟩ = V.coord i / V.coord 0 := by
  have h₁ : (⟨2 * i.val / 2, by have := i.isLt; omega⟩ : Fin (V.M + 1)) = i :=
    Fin.ext (by simp)
  have h₂ : 2 * i.val % 2 = 0 := by omega
  simp only [w335257, w741981, h₁, h₂, pow_zero, mul_one]

private theorem w020447 (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (c : k) :
    algebraMap k V.K c ∈ IntermediateField.adjoin ℚ (Set.range (V.w335257 θ)) := by
  let f : k →ₐ[ℚ] V.K := (algebraMap k V.K).toRatAlgHom
  have hθ : f (θ : k) ∈ IntermediateField.adjoin ℚ (Set.range (V.w335257 θ)) := by
    have : f (θ : k) = V.w335257 θ ⟨1, by omega⟩ := (w827195 V θ).symm
    rw [this]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hc : f c ∈ (IntermediateField.adjoin ℚ {(θ : k)}).map f := by
    refine ⟨c, ?_, rfl⟩
    rw [hgen]
    exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
  exact IntermediateField.adjoin_simple_le_iff.mpr hθ hc

private theorem w510886 (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (b : Fin (V.M + 1)) {z : V.K}
    (hz : z ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) :
    z ∈ IntermediateField.adjoin ℚ (Set.range (V.w335257 θ)) := by
  set L := IntermediateField.adjoin ℚ (Set.range (V.w335257 θ))
  have hmem : ∀ i : Fin (V.M + 1), V.coord i / V.coord 0 ∈ L := fun i => by
    rw [← w509922 V θ i]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    beta_reduce
    have h : V.coord i / V.coord b = (V.coord i / V.coord 0) / (V.coord b / V.coord 0) := by
      rw [div_div_div_cancel_right₀ (V.w979042 0)]
    rw [h]
    exact L.div_mem (hmem i) (hmem b)
  | algebraMap c => exact w020447 V θ hgen c
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | mul x y _ _ hx hy => exact L.mul_mem hx hy

omit [NumberField k] in
private theorem w120319 (b : Fin (V.M + 1))
    [Nonempty (V.w667821 b).1] (s : Γ(V.X, (V.w667821 b).1)) :
    V.X.germToFunctionField (V.w667821 b).1 s ∈
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b) := by
  rw [← V.w663707 b]
  intro x hx
  exact ⟨V.X.presheaf.germ (V.w667821 b).1 x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField V.X hx s⟩

theorem w387224 : w777174 := by
  intro k _ _ V θ _ hgen
  obtain ⟨b, hb⟩ := V.w531633 (Nonempty.some inferInstance)
  have : Nonempty (V.w667821 b).1 := ⟨⟨_, hb⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V.X (V.w667821 b).1 (V.w667821 b).2
  have w114966 : ∀ s : Γ(V.X, (V.w667821 b).1),
      algebraMap Γ(V.X, (V.w667821 b).1) V.K s ∈
        IntermediateField.adjoin ℚ (Set.range (V.w335257 θ)) := fun s =>
    w510886 V θ hgen b (w120319 V b s)
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors Γ(V.X, (V.w667821 b).1)) y
  show IsLocalization.mk' V.K a s ∈ _
  rw [IsFractionRing.mk'_eq_div]
  exact IntermediateField.div_mem _ (w114966 a) (w114966 s)

end w439130.V.w052580
