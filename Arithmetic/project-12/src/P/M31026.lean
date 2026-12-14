import P.M29179

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789

def w367251 : Prop := w608355 fun {_ _} _ _ _ {D} u {_} C => (∃ x, ¬ w381277 D (C.S x).w579066 u) →
  (∀ x d m i, (C.S x).w d (u m) < n746359 ((C.S x).w d) u → i ≠ m → (C.S x).w d (u i) = n746359 ((C.S x).w d) u) ∧
  ∃ L, L ≠ 0 ∧ w875373 L = 0 ∧ ∀ x, (∀ i, (C.S x).w579066 (u i) = n746359 (C.S x).w579066 u) →
    (∀ i j, i ≠ j → (C.S x).w579066 (v407895 D (u i / u j)) = L) ∧ (C.S x).w579066 (w868153 D u) ≤ (C.S x).w579066 2 * L ∧
    ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
      (C.S x).w579066 (v489398 D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2
def w315993 : Prop := w775528 fun {K F} _ _ _ D u => w030724 K F → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ k : K,
  ∃ T₀ : Set F, T₀.Finite ∧
  ∀ B T (C : w280684 D B T) L Θ, w257818 D u ⊆ B → (∀ δ q, v013067 D δ u ⊆ T δ q ∧ T₀ ⊆ T δ q) →
    (∀ x, w582286 u (C.S x) L Θ ∧ w594461 u (C.S x) L Θ) →
    (∃ x d v, w222322 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v ∧ v (u 0) < n746359 v u ∧
      (v (u 2) = v (u 3) → v (v407895 D (u 2 / u 3) - algebraMap K F k) < 1)) →
    (∀ x d v, w222322 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v → ∀ i, v121985 v u i = 0 ∨ v121985 v u i = 8) ∨
      ∀ x, w526652 u (C.S x) Θ ∧ ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ w026054 u (C.S x) Θ d
def w081144 : Prop := w176095 → w200138 → w367251
def w631531 : Prop := w938812 → w315993

end w439130.w165290
