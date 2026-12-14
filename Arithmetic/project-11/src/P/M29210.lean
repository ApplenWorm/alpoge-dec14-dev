import P.M40789

section

noncomputable section
namespace w403962.w820376.v477383
open w439130 MvPolynomial w439130.V.w618655 w820376.w552837

def w482214 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, v992012 g h → aeval y h = 0 → aeval w h = 0

abbrev v115311 (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def w238639 {ι S : Type} {s s' r' : ℕ} (z : w636955 ι s s' r' S) : v115311 ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def w107888 (ι : Type) (s s' r' : ℕ) : w636955 ι s s' r' (MvPolynomial (v115311 ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def w410924 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def w988167 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def w023100 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def w326601 (N g W D l' : ℕ) : ℕ := 4 * (w988167 N W D l' + w023100 N g + N * N + 4)

end w403962.w820376.v477383
