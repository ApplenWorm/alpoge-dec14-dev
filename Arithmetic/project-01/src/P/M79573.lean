module
public import P.M91329
public import P.M74252
public import P.M38560

@[expose] public section

noncomputable section

namespace w439130.w611278

theorem w834397 (w257697 : w917423) (w743544 : w358371)
    (w548499 : w411929) (w145720 : w549395)
    (w374524 : w562561) (hcomp : ∀ g M : ℕ, w866161 g M)
    (hfin : ∀ g M : ℕ, w933141 g M) (w354342 : ∀ g M : ℕ, w308816 g M)
    (w796801 : w744976) (w119982 : ∀ g M : ℕ, w804849 g M)
    (w441061 : w175462) (hmt : ∀ (g M : ℕ) (hM : 0 < M), w350998 g M hM)
    (hbt : ∀ g M : ℕ, w710161 g M) :
    (∀ g M : ℕ, w904008 g M) ∧
      ∀ (g M : ℕ) (hM : 0 < M), w343788 g M hM := by
  have hE : ∀ g M : ℕ, w840056 g M := fun g M => w548499 g M (hfin g M) (w354342 g M)
  have hU := w145720 w796801
  refine ⟨fun g M => w257697 g M (hcomp g M) (hfin g M) (hE g M) (hU g) (w119982 g M) w441061,
    fun g M hM => w743544 g M hM (hcomp g M) (hfin g M) (hE g M) (hU g) (w119982 g M)
      (w374524 g M hM (hfin g M) (hmt g M hM)) (hbt g M)⟩

theorem w631066 (w613273 : w406968)
    (h₁ : w512048) (h₂ : w946212) (h₃ : w616132)
    (h₄ : w243226) (h₅ : w858099) (h₆ : w169920)
    (h₇ : w432419) (hχ : w446931)
    (hU : w659225) :
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ w100302 g M hM N₁ := by
  intro g
  obtain ⟨M₁, hM₁, hU'⟩ := hU g
  refine ⟨4 * M₁, by positivity, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, hN₁, hu⟩ := hU' M hM (Dvd.dvd.trans ⟨4, by ring⟩ hdvd)
  exact ⟨N₁, hN₁, w613273 h₁ h₂ h₃ h₄ h₅ h₆ h₇ hχ g M hM N₁ (Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd) hu⟩

theorem w654239 (w613273 : w809375)
    (w855367 : w217353)
    (hF : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → w610492 g M)
    (h₁ : w882390) (h₂ : w536449)
    (h₃ : w197130) (h₄ : w628100) (h₅ : w473748)
    (h₆ : w454185) (h₇ : w493425) (h₈ : w944295)
    (h₉ : w280551) (h₁₀ : w446931)
    (hdesc : ∀ g M : ℕ, w257018 g M) : w603430 :=
  w613273 (w855367 hF h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀) hdesc

end w439130.w611278
