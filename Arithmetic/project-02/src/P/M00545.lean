import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

theorem w759266 {L E : Type} [Field L] [Field E] [Algebra L E] {p p' : ℕ}
    (h : w502629 L E p) (h' : w502629 L E p') : p = p' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  have := hs.cardinalMk_eq hs'
  simpa using this

theorem w964636 {L K : Type} [Field L] [Field K] [Algebra L K]
    {E : IntermediateField L K} {p : ℕ} {τ : Fin p → E}
    (h : AlgebraicIndependent L fun a => (τ a : K)) : AlgebraicIndependent L τ :=
  (AlgHom.algebraicIndependent_iff E.val Subtype.val_injective).mp h

theorem w062111 (hD : v329938) (w544230 : w965553) (w472270 : w447817)
    (w890316 : w077118) (w703352 : w984868) (w842139 : w542570) (w806241 : w953299)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (Δ : w546665 X)
    (n : ℕ) (hΔ : w466639 Δ n) (E : IntermediateField L K) (p : ℕ) (hE : Nonempty (v827334 L E))
    (hp : w502629 L E p) : w454433 Δ E ↔ ∃ (m : ℕ) (τ : Fin p → E)
      (f : Fin (p + 1) → E), w981548 Δ n m (fun i => (τ i : K)) fun i => (f i : K) := by
  constructor
  · rintro ⟨-, p', w543900, hp', w619423⟩
    obtain rfl := w759266 hp hp'
    obtain ⟨Y, hY, w489460⟩ := w472270 L K X E hΔ.2.1 hE
    obtain ⟨m, ω, hω, w618899⟩ := w619423 Y hY
    obtain ⟨τ, hτ⟩ := hp
    have w462571 := ((hD L E p).2.1 τ hτ).2 m
    choose f hf using fun i => w462571 (ω i)
    have w906309 : (fun i => v440608 L m τ (f i)) = ω := funext fun i => (hf i).symm
    refine ⟨m, τ, f, w543900, (w890316 L K E p m τ f hτ.1).1 (w906309 ▸ hω), fun i b q hq => ?_⟩
    obtain ⟨z, ι, hz⟩ := hΔ.2.2.2 b q hq
    have hi : w014810 Y (w260606 X (v700469 Δ) E) (v440608 L m τ (f i)) := by
      rw [← hf i]; exact w618899 i
    exact ⟨z, ι, hz, w703352 L K X Δ n p m E Y τ (f i) b q z ι hΔ w489460 hτ hi hq hz⟩
  · rintro ⟨m, τ, f, hf⟩
    have w423081 := (w806241 L K X Δ n p m _ _ hΔ).1 hf
    have hind : AlgebraicIndependent L τ :=
      w964636 (w544230 L K X Δ p m _ _ w423081).1
    exact ⟨hE, p, hf.1, hp, fun Y _ => ⟨m, fun i => v440608 L m τ (f i),
      (w890316 L K E p m τ f hind).2 hf.2.1, w842139 L K X Δ p m E Y τ f hp w423081⟩⟩

theorem w553141 : w592751 := by
  intro hD w544230 w472270 w890316 w703352 w842139 w986559 w806241 L K _ _ _ _ X Δ n hΔ
  have two := w062111 hD w544230 w472270 w890316 w703352 w842139 w806241 X Δ n hΔ
  refine ⟨⟨fun hs => ?_, fun hno => ?_⟩, two⟩
  · rintro ⟨p, m, τ, f, hf⟩
    have w423081 := (w806241 L K X Δ n p m τ f hΔ).1 hf
    obtain ⟨E, τ₀, f₀, hE, hc, w242663, hτ, hf₀⟩ := w986559 L K X Δ p m τ f w423081
    have e1 : (fun i => (τ₀ i : K)) = τ := funext hτ
    have e2 : (fun i => (f₀ i : K)) = f := funext hf₀
    refine hs E hc ((two E p hE ⟨τ₀, w242663⟩).2 ⟨m, τ₀, f₀, ?_⟩)
    rw [e1, e2]
    exact hf
  · intro E _ hE
    obtain ⟨w745764, p, -, hp, -⟩ := id hE
    obtain ⟨m, τ, f, h⟩ := (two E p w745764 hp).1 hE
    exact hno ⟨p, m, _, _, h⟩

end w439130.w633140
