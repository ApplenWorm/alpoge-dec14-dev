module

public import P.M77135

@[expose] public section

noncomputable section
namespace w439130.V.w972680
open MvPolynomial
open w439130.w966260.Core (v827334)

variable {A R : Type} [CommRing A] [CommRing R]

private theorem w377777 (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    g (w021680 c x f) = w021680 (g ∘ c) (g ∘ x) f := by
  unfold w021680
  rw [MvPolynomial.map_eval₂Hom, show g.comp (Int.castRingHom A) = Int.castRingHom R from RingHom.ext_int _ _]
  exact congrArg (fun y => eval₂Hom (Int.castRingHom R) y f) (funext fun i => by cases i <;> rfl)

private theorem w417466 (g : A →+* R) {γ ι : Type} (c : γ → A) (x : ι → A) (Θ : A)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : g (w930919 c x Θ a) = w930919 (g ∘ c) (g ∘ x) (g Θ) a := by
  unfold w930919
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (w377777 g c x)

private theorem w914350 {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (g : A → R) (v : Φ → A) (β : B) :
    𝓜.arg (g ∘ v) β = g ∘ 𝓜.arg v β := by
  funext o
  cases o <;> rfl

private theorem w850464 {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (e : Φ) (g : A →+* R) {c : γ → A}
    {T : Fin s → A} {Θ : A} {v : Φ → A} (h : v359278 𝓜 e c T Θ v) :
    v359278 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨?_, fun f => ?_, fun i => ?_, ?_, fun β hβ => ?_⟩
  · simpa [w417466] using congrArg g h₁
  · simpa using congrArg g (h₂ f)
  · simpa using congrArg g (h₃ i)
  · simpa using congrArg g h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [w914350, w377777] using congrArg g k₁
    · simpa [w914350, w377777] using congrArg g k₂
    · simpa [w914350, w377777] using congrArg g k₃
    · simpa using congrArg g k₄

private theorem w688622 {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (e : Φ) (g : A →+* R)
    (hg : Function.Injective g) {c : γ → A} {T : Fin s → A} {Θ : A} {v : Φ → A}
    (h : v359278 𝓜 e (g ∘ c) (g ∘ T) (g Θ) (g ∘ v)) : v359278 𝓜 e c T Θ v := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨hg ?_, fun f => hg ?_, fun i => hg ?_, hg ?_, fun β hβ => ?_⟩
  · simpa [w417466] using h₁
  · simpa using h₂ f
  · simpa using h₃ i
  · simpa [map_prod] using h₄
  · obtain ⟨k₁, k₂, k₃, k₄⟩ := h₅ β hβ
    refine ⟨hg ?_, hg ?_, hg ?_, hg ?_⟩
    · simpa [w914350, w377777] using k₁
    · simpa [w914350, w377777] using k₂
    · simpa [w914350, w377777] using k₃
    · simpa using k₄

theorem w148485 : w427214 := by
  intro K S γ Φ B _ _ s 𝓜 e c T ϑ v c' T' Θ v' w577065 w759487
  let φ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* K := (aeval (w159130 c T ϑ v)).toRingHom
  let ψ : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ →+* S := (aeval (w159130 c' T' Θ v')).toRingHom
  let φ' := RingHom.kerLift φ
  let ψ' := Ideal.Quotient.lift (RingHom.ker φ) ψ fun p hp => w577065 p hp
  let q := Ideal.Quotient.mk (RingHom.ker φ)
  let w430135 : γ → _ := fun g => q (X (.inl (.inl g)))
  let w794137 : Fin s → _ := fun i => q (X (.inl (.inr i)))
  let w449281 := q (X (.inr none))
  let w082472 : Φ → _ := fun f => q (X (.inr (some f)))
  have w125346 : ∀ p, φ' (q p) = φ p := fun p => RingHom.kerLift_mk φ p
  have w216979 : ∀ p, ψ' (q p) = ψ p := fun p => Ideal.Quotient.lift_mk _ _ _
  have hQ : v359278 𝓜 e w430135 w794137 w449281 w082472 := by
    refine w688622 𝓜 e φ' (RingHom.kerLift_injective φ) ?_
    have hc : φ' ∘ w430135 = c := funext fun g => by
      show φ' (q (X (.inl (.inl g)))) = c g
      rw [w125346]
      exact aeval_X _ _
    have hT : φ' ∘ w794137 = T := funext fun i => by
      show φ' (q (X (.inl (.inr i)))) = T i
      rw [w125346]
      exact aeval_X _ _
    have hΘ : φ' w449281 = ϑ := by
      show φ' (q (X (.inr none))) = ϑ
      rw [w125346]
      exact aeval_X _ _
    have w573381 : φ' ∘ w082472 = v := funext fun f => by
      show φ' (q (X (.inr (some f)))) = v f
      rw [w125346]
      exact aeval_X _ _
    rw [hc, hT, hΘ, w573381]
    exact w759487
  have hc : ψ' ∘ w430135 = c' := funext fun g => by
    show ψ' (q (X (.inl (.inl g)))) = c' g
    rw [w216979]
    exact aeval_X _ _
  have hT : ψ' ∘ w794137 = T' := funext fun i => by
    show ψ' (q (X (.inl (.inr i)))) = T' i
    rw [w216979]
    exact aeval_X _ _
  have hΘ : ψ' w449281 = Θ := by
    show ψ' (q (X (.inr none))) = Θ
    rw [w216979]
    exact aeval_X _ _
  have w573381 : ψ' ∘ w082472 = v' := funext fun f => by
    show ψ' (q (X (.inr (some f)))) = v' f
    rw [w216979]
    exact aeval_X _ _
  have := w850464 𝓜 e ψ' hQ
  rwa [hc, hT, hΘ, w573381] at this

end w439130.V.w972680
