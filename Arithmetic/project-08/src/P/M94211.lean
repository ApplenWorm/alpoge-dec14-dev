module
public import P.M48012

@[expose] public section

noncomputable section
namespace w439130.w843312
open w387988.w897473 Finset

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι))

def w512715 (p : 𝓑.v185394 ⊕ ι) (f : K) (a : ℕ) : P.L := ((a.factorial : ℚ)⁻¹) • P.x p ((⇑𝓑.D)^[a] f)

def w941002 (δ : P.L) (N b : ℕ) : P.L := (-1) ^ b * ((N + b - 1).choose b : P.L) * δ⁻¹ ^ (N + b)

def w079359 (l : ι) (n : ℕ) (j : 𝓑.v185394) : P.L :=
  ((n.factorial : ℚ)⁻¹) • (P.pd (.inr l))^[n] (v688224 P l j)

def w989807 (i : ι) (j : 𝓑.v185394) : P.L :=
  (∑ l, P.x (.inl j) (𝓑.dual l) * P.x (.inr i) (𝓑.ω l)) / (P.x (.inr i) 𝓑.t - P.x (.inl j) 𝓑.t)

def w037222 (l : ι) (n : ℕ) (i : ι) (j : ℕ) : P.L :=
  (if l = i then
    ∑ l', ∑ r ∈ range (n + 1), w512715 P (.inr l) (𝓑.dual l') r * w512715 P (.inr i) (𝓑.ω l') (j + n + 1 - r)
  else
    ∑ l', ∑ r ∈ range (n + 1), w512715 P (.inr l) (𝓑.dual l') r * ∑ a ∈ range (j + 1),
      w512715 P (.inr i) (𝓑.ω l') a *
        w941002 P (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) (n - r + 1) (j - a)) -
  ∑ j', w079359 P l n j' * ((j.factorial : ℚ)⁻¹) • (P.pd (.inr i))^[j] (w989807 P i j')

end Defs

def w349289 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (ι : Type) [DecidableEq ι] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P) (𝒪 : w262670 Y) (l : ι) (n : ℕ) (i : ι)
    (j : ℕ), 𝒪.coeff (.inr i) j (Y.w178487 l n i) = w037222 P l n i j

def w137448 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (ι : Type) [DecidableEq ι] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P) (e : ℕ) (Φ : w233111 Y e) (l : ι) (n : ℕ),
    Φ.v915987 (Y.v798554 l n) = ((n.factorial : ℚ)⁻¹) • ((Φ.v915987 (Y.kernel (.inr l))).map (P.pd (.inr l))^[n] -
      ∑ j, (P.pd (.inr l))^[n] (v688224 P l j) • Φ.v915987 (Y.kernel (.inl j)))

def w707328 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (𝓑 : v354052 k K) (ι M : Type)
  [DecidableEq ι] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (p : M → ι) (Γ : Finset P.L)
  (S : w645814 P.L M), w561820 P p Γ S → ∀ (i : M) (f : P.L),
    f ∈ P.v121055 (insert (.inr (p i)) (Set.range Sum.inl)) → ∀ α ρ, f ∈ S.V α ρ → ∀ r : ℕ,
      (P.pd (.inr (p i)))^[r] f ∈ S.V (α + (r : ℤ) • Pi.single i 1) ρ

def w423684 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (p : M ↪ ι),
    ∃ Γ : Finset P.L, ∀ S, w561820 P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      w037222 P (p l) n (p i) j ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3

def w047647 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P)
  (p : M ↪ ι) (e : ℕ) (Φ : w233111 Y e), ∃ Γ : Finset P.L, ∀ S, w561820 P p Γ S → ∀ (l : M) (n : ℕ) a b,
    Φ.v915987 (Y.v798554 (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def w654855 : Prop := w707328 → w423684
def w462622 : Prop := w137448 → w707328 → w047647
def w088359 : Prop := w349289 → w423684 → w047647 → w864007

end w439130.w843312
