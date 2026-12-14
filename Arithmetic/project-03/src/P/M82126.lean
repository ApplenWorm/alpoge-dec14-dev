module
public import P.M84706

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain

private lemma w569445 {L : Type} [Field L] [NumberField L] {x : L}
    (hx : x ≠ 0) : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite, FinitePlace.mk w x = 1 := by
  rw [Filter.eventually_cofinite]
  exact (FinitePlace.hasFiniteMulSupport hx).preimage
    (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h)

private lemma w695892 {L ι : Type} [Field L] [NumberField L]
    [Finite ι] (y : ι → L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ c, y c ≠ 0 → FinitePlace.mk w (y c) = 1 := by
  refine Filter.eventually_all.2 fun c => ?_
  by_cases h : y c = 0
  · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
  · exact (w569445 h).mono fun _ hw _ => hw

private lemma w213766 {ι : Type} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) : Real.log (⨆ i, f i) = 0 := by
  by_cases h : ∃ i, f i = 1
  · obtain ⟨i, hi⟩ := h
    have : Nonempty ι := ⟨i⟩
    have hsup : ⨆ j, f j = 1 := le_antisymm
      (ciSup_le fun j => by rcases hf j with h | h <;> simp [h])
      (hi ▸ le_ciSup (Set.finite_range f).bddAbove i)
    simp [hsup]
  · push Not at h
    have w579418 : f = fun _ => 0 := funext fun i => (hf i).resolve_right (h i)
    simp [w579418]

private lemma w662617 {g : ℕ} {K L E E' : Type} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : w219925 K E g)
    (m' : w219925 L E' g) (hm : m.v703907)
    (w075085 : ∀ s : L →+* ℂ, m'.w484065 s = m.w484065 (s.comp (algebraMap K L))) :
    m'.v703907 := fun s => by
  rw [w075085]
  exact hm _

private lemma w861826 {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, w662433⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun hbot => w.ne_bot ?_⟩, w662433⟩
  rw [← w662433, hbot]
  simp [← RingHom.ker_eq_comap_bot]

private lemma w788445 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    (0 : ℝ) < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := w'.isPrime
  exact_mod_cast Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

private lemma w605864 {r : ℝ} (hr : 0 < r) {x : EReal} (hx : x < 0) :
    (r : EReal) * x < 0 :=
  EReal.mul_neg_iff.2 (Or.inl ⟨EReal.coe_pos.2 hr, hx⟩)

theorem w236092 : w256312 := by
  intro w285542 w740395 hBC w552858 hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := w285542 g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ w799057 F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨N, N₁, hN, w877461, hloc⟩ := h₁ M hM ((dvd_mul_right _ _).trans hdvd)
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, w264725⟩ := w877461 τ hτ L i y hy hζ w799057
  have hclosed : ∀ k : w508860 hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (w508860 hM ρ)) :=
    h₂ M hM ((dvd_mul_left _ _).trans hdvd) τ hτ L i y hy w799057 hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, w784983, w077858, hcomp⟩ :=
    w740395 g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ w799057 hclosed
  obtain ⟨m', w721131, hcoeff, w075085⟩ := hBC g L L₁ _ _ φ hcomp m
  have hm' : m'.v703907 := w662617 m m' hm w075085
  have hy₁ : w046480 i₁ (w667951 M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, ha, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ w077858 F₁ ρ₁ w784983 (w264725 F₁ ρ₁ w784983) m' hm'
  have w595136 : (N : L₁) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have w473490 : ∀ᶠ w' in Filter.cofinite, 0 ≤ m'.w229363 w' := by
    filter_upwards [w569445 ha, w569445 w595136,
      w695892 (algebraMap L L₁ ∘ y)] with w' hwa w627839 hwy
    have hsup : Real.log (⨆ c, FinitePlace.mk w' ((algebraMap L L₁ ∘ y) c)) = 0 := by
      refine w213766 _ fun c => ?_
      by_cases hc : (algebraMap L L₁ ∘ y) c = 0
      · left
        rw [hc, map_zero]
      · exact Or.inr (hwy c hc)
    have := hbound w'
    rw [hwa, w627839, hsup] at this
    simpa using this
  have hfac := w552858 g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    w721131 hcoeff
  choose p hp using fun w : HeightOneSpectrum (𝓞 L) => w861826 (L := L₁) w
  have hinj : Function.Injective p := fun w v h =>
    HeightOneSpectrum.ext (by rw [← hp w, ← hp v, h])
  rw [Filter.eventually_cofinite] at w473490 ⊢
  refine (w473490.preimage hinj.injOn).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_le] at hw ⊢
  rw [hfac w (p w) (hp w)]
  exact w605864 (w788445 (p w)) hw

end w439130.w611278
