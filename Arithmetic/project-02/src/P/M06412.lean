import P.M28362
import P.M25763

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field.w084354
open w541206 w541206.v476208
open w738162 (w060579)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem w187447 (c : v174840) (h : w060579 g A) (hn : IsIntegrallyClosed A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) (f : K) : w096939 j f ↔ f ∈ ι.range := by
  have inj : Function.Injective ι := fun a b e => Subtype.ext (by rw [← hι, ← hι, e])
  have := v011826 c h hn
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := w914300 c h (e := 2 * g + 1) (by omega)
    obtain ⟨z, -, hz⟩ := w935789 (ι := ι) (I := ⊤) (y := f) fun p hp => by
      obtain ⟨P, hP⟩ := w401615 hK inj p
      have hA : ∀ a, ι a ∈ P := fun a => (hP _).2 ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, a, by simp⟩
      obtain ⟨x, hx, z, hz⟩ := (hP f).1 (hf P (fun a => ι.commutes a ▸ hA _) ⟨ι y, hA y, by rw [hι, hy]; omega⟩)
      exact ⟨x, hx, z, trivial, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨a, rfl⟩ P hk ⟨y, hy, ho⟩
    by_contra ha
    exact ho.not_ge ((w987523 c h hι hK P hk ha y).1 hy)

theorem w578068 : w302292 := by
  intro c _ _ s i k K _ _ _ _ g j A h hn ⟨hA, hj⟩
  let ι : A →ₐ[k] K := ((AlgEquiv.ofInjectiveField j).symm : j.range →ₐ[k] K).comp (Subalgebra.inclusion hA)
  have hι : ∀ a, j (ι a) = a := fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (Subalgebra.inclusion hA a))
  have h0 : ∀ a ≠ 0, ι a ≠ 0 := fun a a0 e => a0 (Subtype.ext (by rw [← hι, e, map_zero]; rfl))
  have hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a := fun f => by
    obtain ⟨b, hb, w277002, ha⟩ := hj f
    exact ⟨⟨_, ha⟩, ⟨b, hb⟩, fun e => w277002 (congrArg Subtype.val e), j.injective (by simp [hι, mul_comm])⟩
  obtain ⟨x, x0, hx⟩ := w914300 c h (e := 2 * g) le_rfl
  obtain ⟨y, w253539, hy⟩ := w914300 c h (e := 2 * g + 1) (by omega)
  refine ⟨⟨⟨ι y, ?_⟩, fun φ hφ => ?_⟩, ⟨ι x * (ι y)⁻¹, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    have := w233286 j a
    rw [ha, hι, hy] at this
    omega
  · have ht := w546359 j hφ
    have := w084198 c h hι hK ht
    exact ⟨ht, this, w032778 c s i h hn hι hK ht⟩
  · rw [w962864 j (h0 x x0) (inv_ne_zero (h0 y w253539)), w205033, hι, hι, hx, hy]
    omega
  · refine (congrArg (Algebra.adjoin k) (Set.ext fun z => ⟨?_, fun hz => ?_⟩)).trans (Algebra.adjoin_eq A)
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨a, rfl⟩ := (w187447 c h hn hι hK f).1 hf
      exact (hι a).symm ▸ a.2
    · exact ⟨ι ⟨z, hz⟩, (w187447 c h hn hι hK _).2 ⟨_, rfl⟩, hι _⟩

end w439130.w705092.Field.w084354
