import P.M54904
import P.M32608

set_option autoImplicit false
noncomputable section
namespace w232442
open IntermediateField GT w955610 Submodule Set Filter w803620 Classical Pointwise
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)
def w475136 : Prop := w309057 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M (x : Fin M → R) θ e N U a j, w009260 Ω y (D <| .inr ·) x θ e N U → a = Fintype.card κ + 2 →
  p = (e * a + 1) * j + 1 → N ≤ e * a * j + 1 → w813283 p y C (w467740 Ω (D <| .inr ·) x θ a 1 ^ (e * a * j + 1) * U ^ (a * j)) (w467740 Ω (D <| .inr ·) x θ a 1)
def w283504 : Prop := w309057 fun p k Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ C => ∀ Θ E : Submodule Ω R, w813283 p y C Θ E → ∀ (L I : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
  [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) C', w033648 p (Z t y ι) C' → ∀ G : Submodule k L, ∏ i, Θ.map (ι i).toLinearMap ≤ span Ω G →
    ∏ i, E.map (ι i).toLinearMap ≤ span Ω (C' '' (span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :))
def w775531 : Prop := w830746 → w956105 → w588841 → w709148 → w475136 → w283504 → w559587
def w123404 : Prop := w309057 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => (∀ η ≠ (0 : R), ∃ (c : Ω) (α : κ → Fin p), C (c • (η * ∏ i, y i ^ (α i).1)) ≠ 0) ∧
  ∀ (W V : Submodule Ω R) K n J, V.FG → Module.finrank Ω V < n → n ≤ J → v887503 (D <| .inl ·) W K n → (∀ i ≤ n, ∀ g ∈ W ^ (J - i) * K i, C g ∈ V) →
    ∃ i ≤ n, ∃ F ≤ V, w446596 p y C (W ^ (J - i) * K i) F
def w771450 : Prop := w817750 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, w654877 Ω y D s w a b V → ∀ W : w696482 w687479, v035323 W → ∃ m > 1, ∃ (b₀ : Finset Ω) (F : ℕ → Set R),
  (∀ p, ∀ g ∈ F p, g ∈ V ∧ g ∈ W R p) ∧ (∀ᶠ p in w727035, p % m = 1 → ∃ h ∈ F p, w398963 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, w398963 (W R p) g = w398963 _ h * w398963 _ (y i)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 w687479 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule w687479 L, M.FG ∧
    (∀ g ∈ M, w309457 w687479 t y ι s b₀ w a b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in w727035, p % m = 1 → ∀ [w878349 (W Ω p) (W L p)] (T : Submodule (w452652 (W Ω p)) (w452652 (W L p))),
      T = span _ {a | ∃ g : I → R, (∀ i, g i ∈ F p) ∧ a = w398963 _ (∏ i, ι i (g i))} → T ≤ span _ {a | a ∈ T ∧ a ∈ w398963 (W L p) '' M}
def w794788 : Prop := w956105 → w852311 → w842233 → w123404 → w771450
def w958210 : Prop := w771450 → w722414
end w232442
