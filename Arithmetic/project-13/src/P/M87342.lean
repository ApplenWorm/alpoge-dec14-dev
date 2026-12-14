import P.M30886
import P.M63391

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V
open w439130.V.v801307 (specialize)
open w439130.V.w618655 (v992012)
open w439130.V.w618655.v477383.w454415 (w721313 w815197)
open w439130.V.w618655.v074912.w466299 (w996726 w248387 w586498)
open w439130.V.w618655.w798481.w134627 (w903527)
open w439130.V.v801307.w739217 (w380003)
open w439130.w906888.w487073.w451509.w855599 (w002415)

variable {γ α β κ : Type}

def w736453 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) : Option (β ⊕ κ) → MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ
  | some (.inl l) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | some (.inr i) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) (ρ i)
  | none => X (.inr (.inr true)) - (1 + X (.inr (.inr false)) * rename
              (Sum.map id (Sum.inl ∘ Sum.inl)) den)

theorem w777049 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (c : γ → R)
    (i : Option (β ⊕ κ)) :
    specialize c (w736453 den num ρ i) =
      w902689 (specialize c den) (fun l => specialize c (num l))
          (fun i => specialize c (ρ i)) i := by
  have hX : ∀ v : (α ⊕ β) ⊕ Bool, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have w081924 : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have w313712 : specialize c (1 : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = 1 := map_one _
  rcases i with _ | l | i
  · simp only [w736453, w902689, hsub, w081924, hmul, w313712, hX, w380003]
  · simp only [w736453, w902689, hsub, hmul, hX, w380003]
  · simp only [w736453, w902689, w380003]

theorem w619021 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) {g : ℕ} (hden : v992012 g den) (hnum : ∀ l, v992012 g (num l))
    (hρ : ∀ i, v992012 g (ρ i)) (i : Option (β ⊕ κ)) :
        v992012 (2 * g + 4) (w736453 den num ρ i) := by
  rcases i with _ | l | i
  · simp only [w736453]
    have h1 := w248387 (w721313 (Sum.inr (Sum.inr false) : γ ⊕ ((α ⊕ β) ⊕ Bool)))
      (w903527 (Sum.map id (Sum.inl ∘ Sum.inl)) hden)
    have h2 := w996726 (w586498 (Nat.zero_le (1 + g)) w002415) h1
    exact w586498 (by omega) (w815197
        (w586498 (by omega : 1 ≤ 1 + g + 1) (w721313 _)) h2)
  · simp only [w736453]
    exact w586498 (by omega) (w815197 (w248387 (w903527 _ hden) (w721313 _))
      (w586498 (by omega) (w903527 _ (hnum l))))
  · simp only [w736453]
    exact w586498 (by omega) (w903527 _ (hρ i))

theorem w128558 {R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) (x : (α ⊕ β) ⊕ Bool → R)
    (hw : ∀ l, eval (fun a => x (.inl (.inl a))) den * x (.inl (.inr l)) =
        eval (fun a => x (.inl (.inl a))) (num l))
    (hρ : ∀ i, eval (fun a => x (.inl (.inl a))) (ρ i) = 0)
    (hU : x (.inr true) = 1 + x (.inr false) * eval (fun a => x (.inl (.inl a))) den)
    (i : Option (β ⊕ κ)) :
    eval x (w902689 den num ρ i) = 0 := by
  have hr : ∀ P : MvPolynomial α R, eval x (rename (Sum.inl ∘ Sum.inl) P) =
      eval (fun a => x (.inl (.inl a))) P :=
    fun P => by rw [eval_rename]; rfl
  rcases i with _ | l | i
  · simp only [w902689, map_sub, map_add, map_mul, map_one, eval_X, hr, hU, sub_self]
  · simp only [w902689, map_sub, map_mul, eval_X, hr, hw, sub_self]
  · simp only [w902689, hr, hρ]

end w439130.w078010
