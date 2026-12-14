import P.M26430
import P.M44677

noncomputable section

namespace w439130.w902588

open IntermediateField Module
open scoped NNReal

namespace w472691

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w821394 {N : v752461 L t} {b b' : w267866 L t} (h : w267866.w694117 N b b') :
    b.v791575 N = b'.v791575 N := by
  unfold w267866.v791575
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def w117889 (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : v752461 L t) : v752461 L t :=
  ⟨N.1.map (γ : Ω →ₐ[L⟮t⟯] Ω), by
    have := N.2
    exact LinearEquiv.finiteDimensional (N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv⟩

theorem w111531 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : v752461 L t} {a : Ω} :
    a ∈ (w117889 γ N).1 ↔ ∃ x ∈ N.1, γ x = a := by
  simp [w117889, IntermediateField.mem_map]

theorem w045335 (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : v752461 L t) :
    finrank L⟮t⟯ (w117889 γ N).1 = finrank L⟮t⟯ N.1 :=
  ((N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv.finrank_eq).symm

theorem w578066 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : v752461 L t} {c c' b b' : w267866 L t}
    (hc : c.w492574 γ b) (hc' : c'.w492574 γ b') :
    w267866.w694117 (w117889 γ N) c c' ↔ w267866.w694117 N b b' := by
  constructor
  · intro h x hx
    rw [hc x, hc' x]
    exact h _ (w111531.mpr ⟨x, hx, rfl⟩)
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := w111531.mp ha
    rw [← hc x, ← hc' x]
    exact h x hx

theorem w508414 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : v752461 L t} {c b : w267866 L t} (hc : c.w492574 γ b) :
    c.v791575 (w117889 γ N) = b.v791575 N := by
  unfold w267866.v791575
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    obtain ⟨x, hx, rfl⟩ := w111531.mp hw
    exact ⟨hs, x, hx, by rw [hc x]; exact hl⟩
  · rintro ⟨hs, x, hx, hl⟩
    exact ⟨hs, γ x, w111531.mpr ⟨x, hx, rfl⟩, by rw [← hc x]; exact hl⟩

theorem v153612 {N : v752461 L t} {π : w267866 L t → w877358 L N.1} (hπ : w298568 N π)
    (hpos : ∀ b : w267866 L t, 0 < b.v791575 N)
    (hfin : ∀ p : w267866 L t → Prop, w181039 p →
      ∃ s : Finset (w267866 L t), ∀ b, p b ∨ ∃ b' ∈ s, w267866.w694117 N b b')
    {φ : w267866 L t → ℝ} (hN : ∀ b b', w267866.w694117 N b b' → φ b = φ b')
    (h0 : w181039 fun b => φ b = 0) :
    ∃ Φ : w877358 L N.1 →₀ ℝ, ∀ b, φ b = Φ (π b) * b.v791575 N := by
  classical
  obtain ⟨hsurj, w789555, -⟩ := hπ
  have hσ : ∀ P, π (Function.surjInv hsurj P) = P := Function.surjInv_eq hsurj
  obtain ⟨s, hs⟩ := hfin _ h0
  let f : w877358 L N.1 → ℝ := fun P =>
    φ (Function.surjInv hsurj P) / (Function.surjInv hsurj P).v791575 N
  have hf : (Function.support f).Finite := by
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    rcases hs (Function.surjInv hsurj P) with h | ⟨b', hb', hS⟩
    · exact (Function.mem_support.mp hP (by simp [f, h])).elim
    · rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨b', hb', ((hσ P).symm.trans ((w789555 _ _).mpr hS)).symm⟩
  refine ⟨Finsupp.ofSupportFinite f hf, fun b => ?_⟩
  have hS : w267866.w694117 N (Function.surjInv hsurj (π b)) b := (w789555 _ _).mp (hσ _)
  rw [Finsupp.ofSupportFinite_coe]
  simp only [f]
  rw [hN _ _ hS, w821394 hS, div_mul_cancel₀ _ (hpos b).ne']

end w472691

theorem v183875 : w199814 := by
  intro _ _ hR hU w389050 _ w674138 _ w105017 L Ω _ _ _ t hb γ φ ψ hφ hψ
  classical
  obtain ⟨⟨N, hN⟩, h0⟩ := hφ
  obtain ⟨-, π, hπ⟩ := hR L Ω t hb N
  obtain ⟨-, π', hπ'⟩ := hR L Ω t hb (w472691.w117889 γ N)
  obtain ⟨Φ, hΦ⟩ := w472691.v153612 hπ (fun b => (hU L Ω t hb N b).1) (w674138 L Ω t hb N) hN h0
  have hsurj := hπ.1
  have w789555 := hπ.2.1
  have w266882 : ∀ b : w267866 L t, ∃ c : w267866 L t, c.w492574 γ b := by
    intro b
    obtain ⟨c, hc⟩ := w389050 L Ω t hb γ.symm b
    exact ⟨c, fun a => by rw [hc (γ a), AlgEquiv.symm_apply_apply]⟩
  choose back w051119 using w266882
  let τ : w877358 L N.1 → w877358 L (w472691.w117889 γ N).1 := fun P =>
    π' (back (Function.surjInv hsurj P))
  have hτ : ∀ c b, c.w492574 γ b → π' c = τ (π b) := by
    intro c b hc
    apply (hπ'.2.1 _ _).mpr
    rw [w472691.w578066 hc (w051119 _)]
    exact (w789555 _ _).mp (Function.surjInv_eq hsurj _).symm
  have hτi : Function.Injective τ := by
    intro P Q h
    have h' := (w472691.w578066 (N := N) (w051119 _) (w051119 _)).mp ((hπ'.2.1 _ _).mp h)
    calc P = π (Function.surjInv hsurj P) := (Function.surjInv_eq hsurj P).symm
      _ = π (Function.surjInv hsurj Q) := (w789555 _ _).mpr h'
      _ = Q := Function.surjInv_eq hsurj Q
  have w478432 : ψ = fun c => (Φ.mapDomain τ) (π' c) * c.v791575 (w472691.w117889 γ N) := by
    funext c
    obtain ⟨b, hc⟩ := w389050 L Ω t hb γ c
    rw [hψ c b hc, hΦ b, hτ c b hc, Finsupp.mapDomain_apply_of_injective hτi, w472691.w508414 hc]
  have w525225 : φ = fun b => Φ (π b) * b.v791575 N := funext hΦ
  obtain ⟨hs1, hm1⟩ := w105017 L Ω t hb _ π' hπ' (Φ.mapDomain τ)
  obtain ⟨-, w304552⟩ := w105017 L Ω t hb N π hπ Φ
  refine ⟨by rw [w478432]; exact hs1, ?_⟩
  rw [w478432, hm1, w525225, w304552, w472691.w045335,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

end w439130.w902588
