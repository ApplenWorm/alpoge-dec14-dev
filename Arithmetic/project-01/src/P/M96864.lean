import P.M83250
import P.M66766
set_option autoImplicit false

namespace w249175.P.w197264
open NumberField w439130.w611278 w439130.w611278.w681870

theorem v957260 {L K L' : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} {m : w219925 L K g} {𝔞 : Set L'} {H H' : ℝ}
    (h : H ≤ H') : w249072 m 𝔞 H → w249072 m 𝔞 H' := fun ⟨I, a, b, c⟩ => ⟨I, a, b, c.trans h⟩

theorem w938558 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {m : w219925 L K g} {H H' : ℝ}
    (h : H ≤ H') : w002538 m H → w002538 m H' := fun ⟨L₁, i, j, a, k⟩ => ⟨L₁, i, j, a, fun L' K' _ _ _ _ _ b hb => v957260 h (k L' K' b hb)⟩

theorem w894370 (lb : w817392) (w833695 : w561494.w419251) (w910061 : w142945) : w416029 := by
  intro K _ A H H'
  have main : ∀ {H H' : ℝ} (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))), 1 ≤ H → (∀ w ∉ S, A.w428201 w) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
      (∀ ω : w219925 K A.v777681 A.dim, ω.v703907 → w002538 ω H') → w098372 A H := fun S h1 h2 h3 h4 h5 =>
    ⟨h1, ⟨S, h2, h3⟩, fun ω hω => ⟨w938558 h4 (h5 ω hω), lb _ _ _ ω _ (fun x hx => by
      obtain ⟨L, _, _, _, y, hy⟩ := w265198 hx
      obtain ⟨A', ψ, c⟩ := w910061 K L (algebraMap K L) A
      exact v417229 ψ hx hy c.1 c.2.1) hω (w938558 h4 (h5 ω hω)), fun 𝒩 h => (w833695 K A ω 𝒩 hω h _).2 (w938558 h4 (h5 ω hω))⟩⟩
  exact ⟨fun h ⟨h1, ⟨S, h2, h3⟩, h5⟩ => main S (h1.trans h) h2 (h3.trans h) h fun ω hω => (h5 ω hω).1, main⟩

end w249175.P.w197264
