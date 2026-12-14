import P.M29799
import P.M10249

set_option autoImplicit false
noncomputable section
namespace w299695
open w810138 Matrix Complex MvPolynomial w434710
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem w836453 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (hN : F.w937705 X (F.w357546 θ)) {V : Set A}
    (hV : F.v556251 X (F.w357546 θ) V) : ∃ δ D K, v715206 D K ∧ w981314 X θ K δ V := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  obtain ⟨_, ⟨s, hs, rfl⟩, w159613⟩ := hN.wf {Y | ∃ s : Finset (A → ℂ), ↑s ⊆ T ∧ Y = {τ ∈ X | ∀ f ∈ s, f τ = 0}}
    ⟨_, ∅, by simp, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hs.trans hT, rfl⟩)
  choose k P h1 _ h3 using fun f : s => hT (hs f.2)
  obtain ⟨r, e, b, hb, H⟩ := v141761.w543797 (Finset.univ.biUnion fun f => (P f).coeffs)
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  refine ⟨Finset.univ.sup k, _, _, ⟨r, b, _, hb, a1, a2, rfl⟩, Set.range P, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    refine ⟨⟨k f, Finset.le_sup (Finset.mem_univ f), h1 f⟩, fun m => ?_⟩
    by_cases h0 : (P f).coeff m = 0
    · rw [h0]
      exact IntermediateField.zero_mem _
    · exact IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, coeff_mem_coeffs m h0⟩)
  · ext τ
    refine and_congr_right fun hτ => ⟨?_, fun h f hf => ?_⟩
    · rintro h _ ⟨f, rfl⟩
      exact (congrFun (h3 f) τ).symm.trans (h f (hs f.2))
    · exact (w159613 ⟨insert f s, by simpa [Set.insert_subset_iff, hf] using hs, rfl⟩
        (fun x hx => ⟨hx.1, fun f' hf' => hx.2 f' (Finset.mem_insert_of_mem hf')⟩)
        ⟨hτ, fun f' hf' => (congrFun (h3 ⟨f', hf'⟩) τ).trans (h _ ⟨_, rfl⟩)⟩).2 f (Finset.mem_insert_self f s)

theorem w819085 (f : w409063) {M N : ℕ} {𝒯} {c C ω : ℝ} (hl : w816164 g M 𝒯) {Γ : Subgroup (w467740 g)} (hΓ : Over Γ M)
    (w418967 : ∀ τ ∈ w499241 g, ∃ γ : w467740 g, v354052 c (v089970 γ.1 τ)) (hS : w509102 g c C) {S : Set (w300491 g)} (h : w146679 M S N)
    (hω : C * N ^ 2 ≤ ω) : w571007 Γ ω (w059429 Γ S) := by
  obtain ⟨𝔥, τ, hA, hD, rfl⟩ := h
  obtain ⟨γ, hγ⟩ := w418967 τ hA.1
  obtain ⟨hcj, -, w220781⟩ := f.w888149 g _ ((f.w586532 g).2.1 γ).1
  obtain ⟨w643958, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := w220781 𝔥 w643958 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hτ τ hA.1
  rw [← funext ((f.w586532 g).1 γ.1)] at hadm hws
  obtain ⟨w504272, hdom, -⟩ := (f.w978231 g _).2.1 w643958 (hadm hA)
  have hD' := hden γ rfl N hD
  obtain ⟨v, hb, w573381⟩ := hS w643958 _ N hγ w504272 hD'
  have hs : ∀ (q : w613553 g × w613553 g) i j, v987712 v (single q.1 q.2 1) i j = v (i, j) q := fun q i j => by
    rw [v987712, Matrix.of_apply, Finset.sum_eq_single q (fun q' _ h => by
      rw [single_apply_of_ne _ _ _ _ _ fun h' => h (Prod.ext h'.1.symm h'.2.symm), mul_zero]) (by simp)]
    simp
  refine ⟨γ⁻¹, w643958, ?_, fun A hA' => ?_⟩
  · rw [w999924 f.w586532 hl hΓ fun _ h => h.1, hdom, ← hws, ← ((f.w978231 g τ).2.1 𝔥 hA).2.1, Set.image_image,
      Set.image_congr fun x hx => w674475 f.w586532 γ hx.1, Set.image_id']
  · have h1 := ((f.w173102 g w643958 _ w504272).2.2.2.2.2 N v ⟨hD'.1, w573381⟩).2.1 (toR A) (Submodule.subset_span ⟨A, hA', rfl⟩)
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hD'.1.ne'
    have e : A = ∑ q : w613553 g × w613553 g, (A q.1 q.2 / N) • v886128 (v987712 v (single q.1 q.2 1)) := by
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [v987712, toR, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h2
      have h3 : ∑ q : w613553 g × w613553 g, (v (i, j) q : ℚ) * A q.1 q.2 = N * A i j := by exact_mod_cast h2
      simp only [Matrix.sum_apply, Matrix.smul_apply, v886128, Matrix.map_apply, hs, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div,
        mul_comm (A _ _), h3]
      rw [mul_div_cancel_left₀ _ hN]
    rw [e]
    refine sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(w573381 _).1, _, rfl, fun i j => ?_⟩)
    rw [hs]
    exact (hb _ _).trans hω

end w299695
