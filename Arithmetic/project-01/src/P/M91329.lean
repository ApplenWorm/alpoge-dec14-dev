module
public import P.M36851

@[expose] public section

noncomputable section

namespace w439130.w611278

theorem w588038 (w828552 : w987201)
    (hdesc : ∀ g M : ℕ, w904008 g M)
    (w421934 : ∀ (g M : ℕ) (hM : 0 < M), w343788 g M hM)
    (w069456 : w970501) (w651907 : w503219)
    (hB : w031885) (hχ : w446931) (hT : w545736)
    (w573381 : w343133) (w789555 : w566916) (w890153 : w518047)
    (w392376 : w101890) (hhom : w816635)
    (hprime : w036464) (w450238 : w821816) (w166875 : w738471)
    (w227517 : w429076) (w579418 : w091166) : w975776 := by
  intro g
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun M hM _ => w579418 M hM⟩
  obtain ⟨M₁, hM₁, h₁⟩ := w651907 hB hχ hT w573381 w789555 w890153 g
  refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
  have w682118 : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM w682118
  exact w392376 hhom hprime w450238 w166875 w227517 g M hM hg h2 w682118
    (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
      (w069456 w828552 g M hM (hdesc g M) (w421934 g M hM)))

theorem w673001 (w552858 : w317068)
    (hcyc : w521969) (hbij : w702072) (w890153 : w518047)
    (hrefl : w854238) (w316529 : w336986) (w855606 : w006846)
    (hconj : w975776)
    (hN : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → w762149 g M hM)
    (hB : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ w100302 g M hM N₁) : w785406 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hconj g
  obtain ⟨M₂, hM₂, h₂⟩ := hN g
  obtain ⟨M₃, w188905, h₃⟩ := hB g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨N₁, hN₁, hb⟩ := h₃ M hM d₃
  exact ⟨N₁, hN₁, w552858 hcyc hbij w890153 hrefl g M hM N₁ (w316529 hcyc w855606 g M hM (h₁ M hM d₁))
    (h₂ M hM d₂) hb⟩

end w439130.w611278
