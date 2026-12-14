module

public import P.M85748
public import P.M88508

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev w433119 (x w : ℕ) := Fin x × Fin w
def w055375 (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

def w376492 {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w → F) → w654877)
    (G : Bool → (Fin 4 × w433119 x w → F) → w654877) (X : Fin 4 × w433119 x w → F) (s : w599270) : w654877 :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → w433119 (x + 1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (w055375 v p.1) p.2))) fun b => G b X

def w483981 [Val] (D i : ℕ) (p : w049791) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ w433119 x w ⊕ Bool × w433119 (x + 1) w → F) → w654877)
    (G : Bool → (Fin 4 × w433119 x w → F) → w654877), (∀ c v, w516496 s (A c v)) ∧ (∀ b, w516496 s (G b)) ∧
    (∀ c v y, w988864 i (i + 1) (A c v y) ∧ w225675 D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, w225675 D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, w279396 D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (w376492 A G X)

def w471669 (K x C C' β w : ℕ) : w049791 := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * w553964 w⟩

def w448583 (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.v753664 i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → w483981 D i (w471669 K x C C' β w) x' w (K * w * w553964 w)

end
end w357961.v810778
