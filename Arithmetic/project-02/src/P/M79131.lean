import P.M26794

noncomputable section

namespace w439130.w893729.v010040

open NumberField IsDedekindDomain w848704

namespace w224429

def w305625 (σ : w687479 →+* ℂ) : AbsoluteValue w687479 ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

lemma w898719 {E : Type} [Field E] [NumberField E] [Algebra E w687479] (w : InfinitePlace E) :
    ∃ σ : w687479 →+* ℂ, ∀ a : E, σ (up a) = w.embedding a := by
  let _ : Algebra E ℂ := w.embedding.toAlgebra
  have : Algebra.IsAlgebraic E w687479 := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := w687479)
  refine ⟨(IsAlgClosed.lift : w687479 →ₐ[E] ℂ).toRingHom, fun a => ?_⟩
  exact (IsAlgClosed.lift : w687479 →ₐ[E] ℂ).commutes a

lemma w881033 {E : Type} [Field E] [NumberField E] [Algebra E w687479] (w : FinitePlace E) :
    ∃ f : AbsoluteValue w687479 ℝ, (∀ a : E, f (up a) = w a) ∧ IsNonarchimedean f := by
  classical
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
  let _ : NontriviallyNormedField (w.maximalIdeal.adicCompletion E) :=
    NontriviallyNormedField.ofNormNeOne ⟨FinitePlace.embedding w.maximalIdeal (algebraMap _ E x), by
      simpa using hx0, ((FinitePlace.norm_lt_one_iff_mem E (v := w.maximalIdeal) x).2 hx).ne⟩
  let L := AlgebraicClosure (w.maximalIdeal.adicCompletion E)
  let _ : Algebra E L := ((algebraMap (w.maximalIdeal.adicCompletion E) L).comp
    (FinitePlace.embedding w.maximalIdeal)).toAlgebra
  have : Algebra.IsAlgebraic E w687479 := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := E) (A := w687479)
  let ψ : w687479 →ₐ[E] L := IsAlgClosed.lift
  let N := spectralMulAlgNorm (w.maximalIdeal.adicCompletion E) L
  let f : AbsoluteValue w687479 ℝ :=
    { toFun := fun y => N (ψ y)
      map_mul' := fun y z => by simp [map_mul]
      nonneg' := fun y => apply_nonneg N _
      eq_zero' := fun y => by simp
      add_le' := fun y z => by simpa [map_add] using map_add_le_add N (ψ y) (ψ z) }
  refine ⟨f, fun a => ?_, fun y z => ?_⟩
  · change N (ψ (algebraMap E w687479 a)) = w a
    rw [ψ.commutes a, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, spectralMulAlgNorm_def,
      spectralNorm_extends, FinitePlace.norm_embedding_eq]
  · change N (ψ (y + z)) ≤ max (N (ψ y)) (N (ψ z))
    rw [map_add]
    exact isNonarchimedean_spectralNorm (ψ y) (ψ z)

end w224429

open w224429 in
theorem w050806 : w224429 := by
  intro E _ _ _
  choose σ hσ using fun w : InfinitePlace E => w898719 w
  choose f hf hn using fun w : FinitePlace E => w881033 w
  refine ⟨⟨fun w => w305625 (σ w), f, fun w a => ?_, hf⟩, ⟨fun w => ⟨σ w, fun a => rfl⟩, hn⟩⟩
  change ‖σ w (up a)‖ = w a
  rw [hσ, InfinitePlace.norm_embedding_eq]

end w439130.w893729.v010040
