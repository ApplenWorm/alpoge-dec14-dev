import P.M83515

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 v896959
open w439130.w906888 w439130.v274497
open w439130.One (lead v015178)
open w351061 (ht)
open Fintype (card)

structure w329416 (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  w568087 : InfinitePlace F → v088177 (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → v088177 (Fin s ⊕ Fin r)

structure w486665 (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → v088177 (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : v088177 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace w329416
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : w329416 F s r)

def v563462 : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def w220600 : ℝ := Real.log d.v563462

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.w220600⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.w220600⌉₊

def w316019 (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    w316019 (j + 1) + (2 * w316019 (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def w250392 (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def w894474 (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def v440608 (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.w316019 j + 3) * d.w250392 j -
      d.T * d.w250392 j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.w316019 j * d.w894474 j -
      d.w316019 (j - 1) * d.w894474 j

end w329416

namespace w329416
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : w329416 F s r) {φ : Type}

def v761929 (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def w885375 (b : Bool) : F := if b then ((d.v563462 : ℕ) : F)⁻¹ else 1

def w326119 (ch : w486665 s r φ) (κ : v088177 (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  w633279 κ (d.u κ.real) * d.v761929 (ch.π j) j *
    Matrix.diagonal fun k => d.w885375 κ.real ^ d.size j k
end w329416

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def v409455 (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, w913216 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, w913216 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.v015178 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def v259879 (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => v409455 M τ p.1 p.2 else (M, 1)

def w399883 {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.v015178 M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace w329416
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : w329416 F s r) {φ : Type}

def w748518 (ch : w486665 s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  v259879 (d.w326119 ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def w758493 (ch : w486665 s r φ) : w308973 s r φ :=
  ⟨d.first, ch.π, d.size, d.w316019, d.v440608, ch.shape, ch.l₁⟩

def v157218 (ch : w486665 s r φ) (e : ℕ) : v295377 s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.w885375
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.w748518 ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.w748518 ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.w748518 ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.w748518 ch f j).2 i i) ^
          (d.T - 2 * d.w316019 j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).v798554 d.D d.W *
          d.w885375 (ch.shape f).real ^ d.v440608 j)

def w546580 (ch : w486665 s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.w568087 w) fun j => w399883 w.1 (d.w326119 ch (d.w568087 w) j)

def w074855 (ch : w486665 s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => w399883 w.1 (d.w326119 ch (d.κ₁ w) j)
end w329416
end w439130.w078010
