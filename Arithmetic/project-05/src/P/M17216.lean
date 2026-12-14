module
public import P.M92795

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace w436414

abbrev v185394 (r t : ℕ) : Type := Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool)

def w364015 (r t : ℕ) : ℕ := Fintype.card (v185394 r t) - 1

theorem w115753 (r t : ℕ) : Fintype.card (v185394 r t) = w364015 r t + 1 :=
  (Nat.sub_add_cancel Fintype.card_pos).symm

def index (r t : ℕ) : Fin (w364015 r t + 1) ≃ v185394 r t :=
  (Fintype.equivFinOfCardEq (w115753 r t)).symm

def w989286 {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : Option (Fin t × Bool) → R
  | none => 1
  | some (j, true) => (u j : R)
  | some (j, false) => ((u j)⁻¹ : Rˣ)

@[simp] theorem w723857 {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : w989286 u none = 1 := rfl

theorem w445042 {t : ℕ} {R : Type} [CommRing R] (u s : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    w989286 (u * s) ε = w989286 u ε * w989286 s ε := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [w989286, mul_comm]

theorem w594591 {t : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin t → Rˣ)
    (ε : Option (Fin t × Bool)) : w989286 (fun j => Units.map (f : R →* S) (u j)) ε = f (w989286 u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [w989286]

theorem w983244 {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    IsUnit (w989286 u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [w989286]

variable {T : w424533 ρ} {t : ℕ}

structure v601116 (E : w436414 T t) where
  sec : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R],
    {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} → E.w300491 R
  w807773 : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] x, T.w588642 (E.proj (sec b R x)) b x.1
  w807209 : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) x y, (∀ l, y.1 l = f (x.1 l)) → E.map f (sec b R x) = sec b S y
  N : ℕ
  H : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k
  w678778 : ∀ b b', H b b' none = MvPolynomial.X b' ^ N
  w034093 : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.w300491 R) x, T.w588642 Q b x →
    ∀ ε, aeval x (H b b ε) = 1
  w056556 : ∀ (b b' : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.w300491 R) (x x' : Fin (r + 1) → R)
    (hx : T.w588642 Q b x) (hx' : T.w588642 Q b' x') (s : Fin t → Rˣ),
    sec b R ⟨x, T.w400288 hx⟩ - sec b' R ⟨x', T.w400288 hx'⟩ = E.w208618 (.ofMul s) →
    ∀ b'' ε, aeval x (H b b'' ε) = x b' ^ N * aeval x' (H b' b'' ε) * w989286 s ε
  w622270 : ∀ (b b' : Fin (r + 1)) (L : Type) [Field L] [Algebra k L] (Q : T.w300491 L) x, T.w588642 Q b x → x b' = 0 →
    ∀ ε, aeval x (H b b' ε) = 0

variable {E : w436414 T t}

def v601116.v812463 (D : E.v601116) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) : Fin (w364015 r t + 1) → R :=
  fun c => x (index r t c).2.1 * aeval x (D.H b (index r t c).1 (index r t c).2.2) * w989286 u (index r t c).2.2

end w436414
end w387988.w430892
