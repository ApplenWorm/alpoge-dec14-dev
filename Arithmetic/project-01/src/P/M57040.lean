module
public import P.M92482
public import P.M78228
public import P.M13119

@[expose] public section

namespace w439130.w611278.v281166

open MvPolynomial

def v992012 (s : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ s ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ s

variable {g M : ℕ}

def w371575 (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ v992012 s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def w681483 (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  w371575 s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | w137641 d.2} fun (o : Option (Option (w574215 g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * w667951 M d.2 (f i)

def w031002 (g M s : ℕ) : Prop := (∀ a : w935068 g M, w681483 s M 1 fun τ => w667951 M τ a) ∧
  (∀ f : Frame g M, w681483 s M (w277345 g) fun τ => w593078 M τ f) ∧
  (∀ E : Fin g → w935068 g M, w681483 s M (g + 2) fun τ => w652013 M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → w935068 g M),
    w371575 s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | w137641 d.2.1}
      (Sum.elim (fun i d => d.1.1 * w667951 M d.2.1 (f i)) fun j d => d.1.2 * w304546 M d.2.1 d.2.2 (c j))

def w475963 (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → w031002 g M (G (g + M))

def w764859 (g M C : ℕ) : Prop :=
  ∀ (d : ℕ) (F : w034115 g), F ∈ w104117 g M d →
    (∀ (Γ : w398124 g M) (G : w034115 g), G ∈ w104117 g M d → Γ.v576004 G = F →
      ∀ m, w474517 m ≤ (C : ℤ) * (d + 1) → w852991 M d m G = 0) → F = 0

def w439002 (level : ℕ → ℕ) (slope : ℕ → ℕ → ℕ) : Prop :=
  ∀ g, 0 < level g ∧ 4 ∣ level g ∧ ∀ M, 0 < M → level g ∣ M → w764859 g M (slope g M)

abbrev w985452 (g M : ℕ) : Type :=
  Equiv.Perm (w935068 g M) × (w935068 g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2)

def w957111 (g : ℕ) : ℕ := g * (g + 1) / 2

def w948146 (g M : ℕ) : ℕ := (M ^ (2 * g)).factorial * (8 * M ^ 2) ^ (M ^ (2 * g)) * (8 * M ^ 2) ^ 2

def w394733 (g M r k C : ℕ) : ℕ := 2 * w948146 g M * (8 * M ^ 2) * (3 * C * k * r) ^ w957111 g

def w196472 (g M r k C : ℕ) : ℕ := r * k * (w394733 g M r k C - 1)

def w901838 (g M r k H E C : ℕ) : ℕ :=
  2 ^ (w957111 g * r) * (2 ^ w957111 g * H) ^ w196472 g M r k C *
    (C * (w196472 g M r k C + 1) + 1) ^ ((E + w957111 g) * w196472 g M r k C + w957111 g * r)

def w709602 (g M r k H E C : ℕ) : ℕ :=
  w394733 g M r k C ^ (r - 1) * w394733 g M r k C ^ (r - 1) * (w901838 g M r k H E C + 1)

def w131092 (g M k H E C δ : ℕ) : ℕ :=
  w196472 g M (w957111 g + 2) k C +
    w709602 g M (w957111 g + 2) k H E C * δ ^ w196472 g M (w957111 g + 2) k C

def w511739 (g : ℕ) : ℕ := g.factorial * 2 ^ ((w957111 g + g + 1) * (2 * g + 4))

def w632552 (g : ℕ) : ℕ := (w957111 g + 1) * (2 * g + 4)

def w111681 (g : ℕ) : ℕ := w957111 g + 1 + 2 * (g + 1)

def w448245 (g : ℕ) : ℕ := (w957111 g + 1).factorial * 2 ^ ((w957111 g + g + 1) * (2 * w111681 g + 2 * w957111 g + 4))

def w316664 (g : ℕ) : ℕ := (w957111 g + 1) * (2 * w111681 g + 2 * w957111 g + 4)

def w442725 (slope : ℕ → ℕ → ℕ) (g M : ℕ) : ℕ :=
  w131092 g M 1 (2 ^ g) 0 (max 1 (slope g M)) 1 +
    w131092 g M (w111681 g) (w448245 g) (w316664 g) (max 1 (slope g M)) (M ^ (2 * w957111 g)) +
    w131092 g M (g + 2) (w511739 g) (w632552 g) (max 1 (slope g M)) (M ^ g) +
    w131092 (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (slope (g + 1) M)) 1

def w109464 (level : ℕ → ℕ) (g : ℕ) : ℕ := level g * level (g + 1)

def w575119 (slope : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (t + 2), ∑ M ∈ Finset.range (t + 1), w442725 slope g M

end w439130.w611278.v281166
