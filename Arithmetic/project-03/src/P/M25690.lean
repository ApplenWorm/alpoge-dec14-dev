module
public import P.M27442

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω : Type} {V : w084521 hT s d Ω} {pivot : Fin (w406514 s.σ.g 4)} {A : ℕ} {c δ : ℝ}
  {Λ : Set (w559672 s)}

private theorem w281507 {F : Type} [Field F] [NumberField F] (v : InfinitePlace F) {q : ℕ}
    (hq : 0 < q) : v ((q : F)⁻¹) ≤ 1 := by
  have w573381 : v (q : F) = q := by
    rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  rw [map_inv₀, w573381]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hq)

theorem w785510.w012522.w867625 {o : Ω} {h : w785510 V pivot A c δ o} {D : w189896 s Λ (V.X o).F}
    (hD : h.w012522 D) {l : HeightOneSpectrum (𝓞 (V.X o).F)} (hl : h.w931462 l ∈ Λ) :
    (∀ z ∈ D.v135461 (w559672.v022429 Λ A pivot) ⟨_, hl⟩, FinitePlace.mk l z ≤ 1) ∧
      D.v490912 (w559672.v022429 Λ A pivot) ⟨_, hl⟩ = (h.U : (V.X o).F)⁻¹ := by
  have hfin := h.w409131 l
  have he : (h.w931462 l).v495401 = 0 := by simp [w559672.v495401, hfin.finite]
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show FinitePlace.mk l (D.base.w389306 ^ (h.w931462 l).v495401) ≤ 1
        rw [he, pow_zero, map_one]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        exact (hD.table _ η).v815630 (fun c => hfin.mem η hη c) z hz
    · rw [hD.θ]
      show FinitePlace.mk l (if (h.w931462 l).infinite then _ else 1) ≤ 1
      rw [hfin.finite]
      exact (map_one _).le
    · obtain ⟨N, hN, w347197⟩ := hfin.inverse
      rw [hD.M ⟨_, hl⟩ N hN j, w564607]
      show l.valuation _ (h.U * (h.q : (V.X o).F) ^ (8 * (h.w931462 l).v495401) * _ * N pivot j) ≤ 1
      rw [he, mul_zero, pow_zero, mul_one]
      exact w347197 j
  · show D.base.w622650 * D.base.w389306 ^ (h.w931462 l).v495401 = _
    rw [he, pow_zero, mul_one, hD.w622650]

theorem w785510.w286295 (s : w119141) (c : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ {hT : w177396} {d : ℕ} {Ω : Type} {V : w084521 hT s d Ω} {pivot : Fin (w406514 s.σ.g 4)} {A : ℕ}
      {δ : ℝ} {Λ : Set (w559672 s)} {o : Ω} {h : w785510 V pivot A c δ o} {D : w189896 s Λ (V.X o).F},
      h.w012522 D → ∀ {v : InfinitePlace (V.X o).F} (w573381 : h.w404215 v ∈ Λ),
        (∀ z ∈ D.v135461 (w559672.v022429 Λ A pivot) ⟨_, w573381⟩, v z ≤ Real.exp (c' * (V.X o).size)) ∧
          D.v490912 (w559672.v022429 Λ A pivot) ⟨_, w573381⟩ = ((((h.U * h.q : ℕ) : ℚ)⁻¹ : ℚ) : (V.X o).F) := by
  obtain ⟨K, hK, w411344⟩ : ∃ K : ℝ, 2 ≤ K ∧ w283597 s.w387067 * 2 ^ (s.σ.w095456 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.w095456 * s.β.d + Fintype.card (w852238 s.σ.g) * s.w252263) ≤ K :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(s.β.r.cast_nonneg : (0 : ℝ) ≤ s.β.r)])
  refine ⟨max c 0 + K + 2, by linarith [le_max_right c 0], ?_⟩
  intro hT d Ω V pivot A δ Λ o h D hD v w573381
  have hinf := h.w517418 v
  have he : (h.w404215 v).v495401 = 1 := by simp [w559672.v495401, hinf.infinite]
  have w240261 := (V.X o).w985024
  have w675054 : K ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    have h1 : max c 0 + K + 2 ≤ (max c 0 + K + 2) * (V.X o).size :=
      le_mul_of_one_le_right (by linarith [le_max_right c 0]) w240261
    have h2 := Real.add_one_le_exp ((max c 0 + K + 2) * (V.X o).size)
    linarith [le_max_right c 0]
  have w908073 : Real.exp (c * (V.X o).size) ≤ Real.exp ((max c 0 + K + 2) * (V.X o).size) := by
    gcongr
    linarith [le_max_left c 0, le_max_right c 0]
  have hf : ∀ i, V.f o i ∈ (V.X o).w404988 i.1.1 := fun i =>
    (V.reduced o i.1).span_eq ▸ Submodule.subset_span ⟨i.2, rfl⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · rcases hz with ((hz | ⟨a, rfl⟩) | ⟨j, rfl⟩)
    · rcases Set.mem_insert_iff.1 hz with rfl | hz
      · show v (D.base.w389306 ^ (h.w404215 v).v495401) ≤ _
        rw [he, pow_one, hD.w389306]
        linarith [w281507 v h.q_pos]
      · obtain ⟨η, hη, hz⟩ := Set.mem_iUnion₂.1 hz
        have hz' := (hD.table ⟨_, w573381⟩ η).w214607 (B := s.w387067)
          (D := (8 * s.σ.w095456 + 2) * s.w682452)
          (fun c => ((V.C o).w214601 hf η c).smul _) ((V.C o).w947196 η)
          s.w168852.2.2 le_rfl hM (fun c => hinf.norm_le η hη c) z hz
        linarith
    · rw [hD.θ]
      show v (if (h.w404215 v).infinite then _ else 1) ≤ _
      simp only [hinf.infinite, ↓reduceIte]
      linarith [h.w431075 v a]
    · obtain ⟨N, hN, w347197⟩ := hinf.inverse
      rw [hD.M ⟨_, w573381⟩ N hN j]
      show v (h.U * (h.q : (V.X o).F) ^ (8 * (h.w404215 v).v495401) * _ * N pivot j) ≤ _
      rw [he, mul_one]
      exact (w347197 j).trans w908073
  · show D.base.w622650 * D.base.w389306 ^ (h.w404215 v).v495401 = _
    rw [he, pow_one, hD.w622650, hD.w389306]
    push_cast
    rw [mul_inv]

end w439130.w250134
