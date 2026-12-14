import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w693309
open CategoryTheory AlgebraicGeometry

def v779970 (w862524 : w795906) (Φ : w919280) (P : Φ.w558414) {K : Type} [Field K]
    (φ : P.A →+* K) :
    Spec (.of K) ⟶ Φ.T :=
  ((w862524 Φ.T P.V K).2 P.w250295 φ).exists.choose

theorem w717151 (w862524 : w795906) (Φ : w919280) (P : Φ.w558414) {K : Type} [Field K]
    (φ : P.A →+* K) (a : P.A) : w868817 (v779970 w862524 Φ P φ) (V := P.V) a (φ a) :=
  ((w862524 Φ.T P.V K).2 P.w250295 φ).exists.choose_spec a

theorem w335411 (w862524 : w795906) (Φ : w919280) (P : Φ.w558414) (K : Type) [Field K] :
    Function.Injective (v779970 w862524 Φ P (K := K)) := by
  intro φ ψ h
  have h1 := w717151 w862524 Φ P φ
  have h2 := w717151 w862524 Φ P ψ
  rw [h] at h1
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((w862524 Φ.T P.V K).1 (v779970 w862524 Φ P ψ)).1 hV
  ext a
  exact (((hχ a).1 _).1 (h1 a)).symm.trans (((hχ a).1 _).1 (h2 a))

theorem w029229 (w862524 : w795906) (Φ : w919280) (P : Φ.w558414) {K : Type} [Field K]
    (φ : P.A →+* K) (g : P.A) (hg : φ g ≠ 0) :
    v586620 (v779970 w862524 Φ P φ) ∈ Φ.T.basicOpen (U := P.V) g := by
  have h1 := w717151 w862524 Φ P φ
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((w862524 Φ.T P.V K).1 (v779970 w862524 Φ P φ)).1 hV
  rw [← (hχ g).2, ((hχ g).1 _).1 (h1 g)]
  exact hg

end w693309

theorem w002737 : w110959 := by
  intro G w862524 w786050 w653367 Φ P g hMod w898539 K L _ _ _ _ w351038
  have fib : ∀ φ ∈ {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, v129616 t ρ},
      ∃ F : Φ.w233111 K, F.t = w693309.v779970 w862524 Φ P φ ∧
        Nonempty (F.C.field ≃ₐ[K] L) := by
    rintro φ ⟨hg, ρ, hρ⟩
    obtain ⟨F, hF⟩ := w786050 Φ K _ (w898539 _ (w693309.w029229 w862524 Φ P φ g hg))
    refine ⟨F, hF, w653367 Φ K F P L φ ρ ?_ hρ w351038⟩
    intro a
    rw [hF]
    exact w693309.w717151 w862524 Φ P φ a
  rcases Set.eq_empty_or_nonempty
      {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, v129616 t ρ} with h | ⟨φ₀, h₀⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨F₀, -, ⟨e₀⟩⟩ := fib φ₀ h₀
  refine (Set.Finite.preimage (w693309.w335411 w862524 Φ P K).injOn
    (hMod K F₀.C)).subset ?_
  intro φ hφ
  obtain ⟨F, hF, ⟨e⟩⟩ := fib φ hφ
  obtain ⟨i, hi⟩ := (G.w258737 K F.C F₀.C).2 ⟨e.trans e₀.symm⟩
  refine ⟨CategoryTheory.CategoryStruct.comp i.inv F.i, ?_⟩
  show CategoryTheory.IsPullback _ _ _ (w693309.v779970 w862524 Φ P φ)
  rw [← hF]
  exact F.isPullback.of_iso i (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
    (CategoryTheory.Iso.refl _) (by simp) (by simp [hi]) (by simp) (by simp)

end w439130.w285463.v861911
