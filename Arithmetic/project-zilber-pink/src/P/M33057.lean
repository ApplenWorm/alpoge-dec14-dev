module
public import P.M90161
public import P.M45971
public import P.M25131

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

structure w178017 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends v166225 L where
  w809109 : ℝ
  m0 : ℕ
  w949725 : v602443 tov166225 w809109 m0
  w012600 : w356041
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, v873289 (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → w357961.w560388.w911996 (digits P)
  w467740 : Set Nat.Primes
  w564355 : ∀ P ∈ w467740, w767388 L P
  ι : ∀ P : Nat.Primes, P ∈ w467740 → 𝓞 L →+* w637941 P
  w834790 : ∀ P : Nat.Primes, P ∈ w467740 → ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n)
  w088361 : ∀ (P : Nat.Primes) (hP : P ∈ w467740) (n : ℕ) (a : 𝓞 L),
    (((w834790 P hP (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = w834790 P hP n a
  w850014 : ∀ (P : Nat.Primes) (hP : P ∈ w467740) (a : 𝓞 L), ι P hP a = (((w834790 P hP 1 a).val : ℕ) : w637941 P)


namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

def v886128 : w883580.w178017 := ⟨w.A, w.deg, w.w727006, w.exact, w.w012600, w.core, w.digits, w.sys⟩

open Classical in
def w293067 (P : Nat.Primes) (n : ℕ) : 𝓞 L →+ ZMod ((P : ℕ) ^ n) :=
  if hP : P ∈ w.w467740 then (w.w834790 P hP n).toAddMonoidHom else 0

open Classical in
def v040221 (P : Nat.Primes) (y : w.W.M.F) : (w.A.res P).M.F :=
  if hP : P ∈ w.w467740 then w.w420401 ⟨⟨P, w.ι P hP⟩, w.w564355 P hP⟩ y else 0

def w526876 (P : Nat.Primes) (hP : P ∈ w.w467740) : v921748 L := ⟨⟨P, w.ι P hP⟩, w.w564355 P hP⟩

abbrev w623945 (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : w131897 → w778835 w.D q) : w131897 → 𝓞 L := fun o => w136914 (w.v072991 β) (X o)

abbrev w425505 (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : w131897 → w778835 w.D q) (t : w131897 → 𝓞 L) : w131897 → w778835 w.D q :=
  fun o => w251105 (w.v072991 β) (X o) (t o)



def w231743 (ω : v052466) : Prop := ↑ω.S ⊆ w.w467740

def w625872 (P : Nat.Primes) (n : ℕ) [NeZero ((P : ℕ) ^ n)] (τ : ℝ) (E : w131897 → ZMod ((P : ℕ) ^ n))
    (V : w131897 → 𝓞 L) : Prop :=
  w369767 E ∧ v780494 (fun o => E o ≠ w.w293067 P n (V o)) ≤ τ

def w851305 (ω : v052466) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) {q : ℕ}
    (X : w131897 → w778835 w.D q) (x : w.W.M.F) (e τ ε : ℝ) : Prop :=
  ω.w953472 ε fun P => ∀ E : w131897 → ZMod ((P : ℕ) ^ n), w.w625872 P n τ E (fun o => w136914 (w.v072991 β) (X o)) →
    dist (w.v040221 P x) (w.v886128.v439092 P n a E) ≤ e

structure w223076 (ω : v052466) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (w131897 → w778835 w.D q) → w.W.M.F
  eqv : Eqv Y
  w252960 : ∀ X, w369767 X → w521195 (Y X)
  fix : ∀ X, w369767 X → v050344 X (Y X)
  approx : ∀ X, w369767 X → w.v090508 (Y X) R B e
  names : ∀ X, w369767 X → w.w851305 ω n a β X (Y X) e τ ε

end w178017

end w883580.Field.v690086
