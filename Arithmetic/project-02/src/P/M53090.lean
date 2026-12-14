import P.M86133
import P.M32220

namespace w439130.w893729.v234420.w958991

open w902588 Filter

theorem w552631 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (hC : w325526)
    (Q : w877358 k F) {a : F} (ha : a ≠ 0) (h1 : a ∈ Q.R) (h2 : a⁻¹ ∈ Q.R) : Q.v121985 a = 0 := by
  rw [hC.w130204 k F, Q.w428718 ha] at h1
  rw [hC.w130204 k F, Q.w428718 (inv_ne_zero ha), Q.w926864 hC.w633397 ha] at h2
  omega

theorem w779215 {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [∀ i, w030724 k (F i)]
    {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hC : w325526) (hL : w977758 U φ Φ) {Q : ∀ i, w877358 k (F i)}
    (hF : v810589 U Φ Q) (f : F₀) : ∀ᶠ i in U, (Q i).v121985 (Φ i f) = 0 := by
  by_cases hf : f = 0
  · filter_upwards [hL.hom.v665726] with i hi
    rw [hf, hi, w877358.v511322]
  · filter_upwards [hF f, hF f⁻¹, hL.hom.v308409 f, hL.hom.v915263 hf] with i h1 h2 h3 h4
    rw [h3] at h2
    exact w552631 hC (Q i) h4 h1 h2

end w439130.w893729.v234420.w958991

namespace w439130.w893729.v234420

open w902588 Filter

theorem w229823 : w696108 := by
  intro hC w733108 w724807 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL
  have w553929 := w733108 I U k₀ F₀ k F φ Φ hL
  have w935674 := w724807 I U k₀ F₀ k F φ Φ hL
  choose Q hT hP huniq using w935674
  have w472461 : ∀ P f, ∀ᶠ i in U, (Q P i).v121985 (Φ i f) = P.v121985 f := fun P f => by
    filter_upwards [(w553929 (Q P)).2 P (hT P) f, hP P] with i h h'
    rw [h.2.1, h', mul_one]
  have w264725 : ∀ Q' : ∀ i, w877358 k (F i), v810589 U Φ Q' ∨ ∃ P, ∀ᶠ i in U, Q' i = Q P i := fun Q' => by
    rcases (w553929 Q').1 with hF | ⟨P, hQ⟩
    · exact Or.inl hF
    · exact Or.inr ⟨P, huniq P Q' hQ⟩
  have : ∀ i, Nonempty (w877358 k (F i)) := fun i => by
    have := hC.w807625 k (F i)
    infer_instance
  refine ⟨fun i P => Q P i, ⟨w472461, ?_, ?_, ?_, w264725, ?_⟩⟩
  · intro P n f
    filter_upwards [w472461 P f, hL.hom.v217028 f] with i ho hz
    simp only [w877358.v494659, ho, hz]
  · intro P f
    filter_upwards [(w553929 (Q P)).2 P (hT P) f] with i h
    exact h.2.2
  · intro P P' w713276
    by_contra hc
    have he : ∀ᶠ i in U, Q P i = Q P' i := by
      filter_upwards [Ultrafilter.eventually_not.mpr hc] with i hi
      exact not_not.mp hi
    apply w713276
    apply w877358.w906786
    ext f
    rw [hT P f, hT P' f]
    constructor
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [← h2]
    · intro h
      filter_upwards [h, he] with i h1 h2
      rwa [h2]
  · intro f
    refine w027198 U (fun i (Q' : w877358 k (F i)) => Q'.v121985 (Φ i f) ≠ 0 → ∃ P, P.v121985 f ≠ 0 ∧ Q' = Q P i) ?_
    intro Q'
    rcases w264725 Q' with hF | ⟨P, hQ⟩
    · filter_upwards [w958991.w779215 hC hL hF f] with i hi h
      exact absurd hi h
    · by_cases hf : P.v121985 f = 0
      · filter_upwards [w472461 P f, hQ] with i h1 h2 h3
        rw [h2, h1] at h3
        exact absurd hf h3
      · filter_upwards [hQ] with i hi _
        exact ⟨P, hf, hi⟩

end w439130.w893729.v234420
