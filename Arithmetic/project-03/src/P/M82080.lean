module
public import P.M15141

@[expose] public section

noncomputable section
namespace w387988.w897473.w861345
open Polynomial IntermediateField Module Finset

theorem w165410 : w387988.w897473.w861408 := by
  intro k K _ _ _ _ hK t ht
  have := w242127 hK ht
  have w846707 := w950542 ht
  obtain ⟨m, hm⟩ : ∃ m, finrank k⟮t⟯ K = m + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
  have hcard : Fintype.card (Fin (m + 1)) = finrank k⟮t⟯ K := by rw [Fintype.card_fin, hm]
  obtain ⟨w644953, w504095, w669670⟩ := w861533 ht
  have hb₀ : w600341 k t (w644953 ∘ finCongr hm.symm) :=
    { integral := fun l => w504095 _
      w223354 := fun f hf => by
        obtain ⟨c, hc⟩ := w669670 f hf
        refine ⟨c ∘ finCongr hm.symm, ?_⟩
        rw [hc]
        exact (Equiv.sum_comp (finCongr hm.symm) fun l => aeval t (c l) * w644953 l).symm }
  obtain ⟨ω₁, w700141⟩ := w691442 ⟨_, hb₀⟩
  obtain ⟨ω₂, w366877, w650169⟩ := w971381 hK.2 ht hcard w700141 0
  obtain ⟨ω, w159613, h1, w592256⟩ := w062081 ht w366877 0 w650169
  have hli := w159613.1.v548843 hcard
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑b = ω := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have w434411 : ∀ l l', ∃ c : Fin (m + 1) → k[X], ω l * ω l' = ∑ a, aeval t (c a) * ω a :=
    fun l l' => w159613.1.w223354 _ ((w159613.1.integral l).mul (w159613.1.integral l'))
  choose table htable using w434411
  obtain ⟨D, hD⟩ := w635454 ht
  let 𝓑 : v354052 k K :=
    { t := t
      transcendental := ht
      m := m
      ω := b
      d := fun l => w725331 k t (ω l)
      w692732 := by rw [hb]; exact h1
      d_zero := by simp only [h1, w447290]
      d_pos := fun l hl => w159613.w231293 hK.2 ht hcard h1 hl
      w412264 := fun l hl => by rw [hb]; exact w592256 l hl
      table := table
      mul_eq := fun l l' => by rw [hb]; exact htable l l'
      w495396 := fun l l' a ha => by
        refine w159613.v119009 hK.2 ht hcard (table l l')
          (D := w725331 k t (ω l) + w725331 k t (ω l')) ?_ a ha
        rw [← htable, pow_add]
        convert (w875798 w846707 (w159613.1.integral l)).mul
          (w875798 w846707 (w159613.1.integral l')) using 1
        ring
      dual := (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) b
      w075722 := fun l l' => by
        have h := LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate k⟮t⟯ K)
          (Algebra.traceForm_isSymm k⟮t⟯) b l l'
        rwa [Algebra.traceForm_apply] at h
      D := D
      w308399 := hD }
  refine ⟨𝓑, rfl, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨c, hc⟩ := w159613.1.w223354 f hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩
  · obtain ⟨c, hc⟩ := w159613.w406232 hK.2 ht hcard hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩

end w387988.w897473.w861345
