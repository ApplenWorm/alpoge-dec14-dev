module
public import P.M84706

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain

variable {g : ℕ}

private lemma w589795 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : w219925 K E g)
    (m' : w219925 L E' g) (hm : m.v703907)
    (w075085 : ∀ s : L →+* ℂ, m'.w484065 s = m.w484065 (s.comp (algebraMap K L))) :
    m'.v703907 := fun s => by
  rw [w075085]
  exact hm _

private lemma w234417 {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, w662433⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun h => w.ne_bot ?_⟩, w662433⟩
  rw [← w662433, h]
  simp [← RingHom.ker_eq_comap_bot]

private lemma w788445 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    0 < w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) :=
  Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

theorem w398547 : w856870 := by
  intro w285542 w740395 w849866 w552858 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := w285542 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hρ m hm w => ?_⟩
  have d₁ : M₁ ∣ M := (dvd_mul_right _ _).trans hdvd
  have d₂ : M₂ ∣ M := (dvd_mul_left _ _).trans hdvd
  obtain ⟨N, N₁, -, w877461, hloc⟩ := h₁ M hM d₁
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, w264725⟩ := w877461 τ hτ L i y hy hζ w799057
  have hclosed := h₂ M hM d₂ τ hτ L i y hy w799057 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, w784983, w077858, hcomp⟩ :=
    w740395 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ w799057 hclosed
  obtain ⟨m', w721131, hcoeff, w075085⟩ := w849866 g L L₁ _ _ φ hcomp m
  have hm' := w589795 m m' hm w075085
  have hy₁ : w046480 i₁ (w667951 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, -, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ w077858 F₁ ρ₁ w784983 (w264725 F₁ ρ₁ w784983) m' hm'
  obtain ⟨w', hw'⟩ := w234417 (L := L₁) w
  have heq := w552858 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    w721131 hcoeff w w' hw'
  have hpos : (0 : ℝ) <
      ((w'.asIdeal.ramificationIdx (𝓞 L) * w'.asIdeal.inertiaDeg (𝓞 L) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (w788445 w')
  intro hbot
  rw [hbot, EReal.coe_mul_bot_of_pos hpos] at heq
  have hle := hbound w'
  rw [heq, le_bot_iff] at hle
  exact EReal.coe_ne_bot _ hle

end w439130.w611278
