import P.M29818
import P.M67406

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)
def w121741 : Prop := w309057 fun p _ Ω R _ κ _ _ _ _ _ _ _ _ _ _ _ y D C => ∀ M n b l N (x : Fin M → R) (s : Fin n → R) (X : Fin b → R) (e : Fin b → Fin l → R) h (θ d : R) (m c a q j J : ℕ),
  w098625 (k := Ω) y (D <| .inr ·) x m s X e h N → (∀ i, θ * x i ∈ v657442 Ω s ^ c) → d ≠ 0 → 0 < m → a = l + 2 + N → p = m * (c * a + 1) * j + 1 →
  J + m * c * q = (m * (c * a + 1) - 1) * j + 1 → m * q ≤ a * j → (∀ i, ∃ (P : MvPolynomial κ Ω) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧ P.totalDegree < p ∧ B ≤ j ∧
    A + m * (c * a + 1) * q ≤ p ∧ X i ^ A * (∏ j, e i j) ^ B * (X i ^ (m * (c * a + 1) * q) * MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ v657442 Ω x ^ A) →
  w813283 p y C ((span Ω {θ ^ a} * v657442 Ω s * v657442 Ω x ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d}) (span Ω {θ ^ a} * v657442 Ω s * v657442 Ω x ^ a)
def w145044 : Prop := w944105 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D _ => ∀ W, v035323 W → ∀ m > 0, ∀ n (s : Fin n → R), s ≠ 0 → (∀ i, w345036 D m (s i)) → w194778 Ω (range s) →
  ∃ (M a c : ℕ) (x : Fin M → R) (θ : R), insert 1 (range y) ⊆ range x ∧ adjoin Ω (range x) = ⊤ ∧ θ ≠ 0 ∧ 0 < a ∧ 0 < c ∧ (∀ i, θ * x i ∈ v657442 Ω s ^ c) ∧
    ∀ q, ∀ d ≠ (0 : R), ∀ K : Submodule Ω R, θ ^ (m * (c * a + 1) * q) * d ∈ K → w449706 W t y (m * (c * a + 1)) (m * c * q) (span Ω {θ ^ a} * v657442 Ω s * v657442 Ω x ^ a) K
def w169621 : Prop := w944105 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W, v035323 W → ∀ m > 1, ∀ N ρ (V : Submodule Ω R) (K : ℕ → Submodule Ω R), V.FG → (∀ g, g ∈ V ↔ w141995 D μ.v122109 m (fun _ => 1) g) →
  (∀ i ≤ ρ, (K i).FG ∧ ∀ g ∈ K i, w141995 D μ.v122109 (m * (N + i)) (fun _ => 1) g) → w366016 W t y m N ρ V K
def w084010 : Prop := w944105 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ _ => ∀ W, v035323 W → ∀ m > 1, ∀ N ρ (E V : Submodule Ω R) K D', w387038 (k := w687479) (Sum.elim (algebraMap Ω R ∘ t) y) D' →
  V.FG → Module.finrank Ω V < ρ → E ≤ V → v887503 (D' <| .inl ·) V K ρ → w366016 W t y m N ρ V K → w449706 W t y m N E (K 0) →
  w820043 W t y m N fun p _ C J => ∃ (F : ℕ → Submodule (w452652 (W Ω p)) (w452652 (W R p))) (n : ℕ → ℕ), F 0 = w199037 _ _ E ∧ ∀ a, n a ≤ ρ ∧ w199037 _ _ E ≤ F a ∧ F a ≤ w199037 _ _ V ∧
    w446596 p (w398963 _ ∘ y) C (F a ^ (J - n a) * w199037 _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def w463188 : Prop := w944105 w687479 fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ μ => ∀ W, v035323 W → ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 w687479 Ω R I fun L _ _ _ _ ι =>
  ∀ (V : Submodule Ω R) (M : Submodule w687479 L), V.FG → M.FG → (∀ E ≤ V, span Ω M = ∏ i, E.map (ι i).toLinearMap →
    ∀ᶠ p in w727035, ∀ [w878349 (W Ω p) (W R p)], w591806 W ι p (v379560 W V p (w199037 (W Ω p) (W R p) E)) M) ∧
  ∀ m > 1, ∀ N ρ c l (b : Fin l → Ω) K (𝒦 : ℕ → Submodule w687479 L), range t ⊆ range b → w366016 W t y m N ρ V K →
    (∀ i ≤ ρ, (K i).FG ∧ (𝒦 i).FG ∧ span Ω (𝒦 i) = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ 𝒦 i, w122644 w687479 μ t y ι (m * (N + i)) c' b g) →
    (∀ g ∈ M, w122644 w687479 μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) → ∃ M' : Submodule w687479 L, M'.FG ∧
      (∀ g ∈ M', w122644 w687479 μ t y ι m (max (c - 1) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      w820043 W t y m N fun p _ C J => ∀ i ≤ ρ, ∀ F ≤ w199037 (W Ω p) (W R p) V, ∀ F' ≤ w199037 (W Ω p) (W R p) V, w446596 p (w398963 _ ∘ y) C (F ^ (J - i) * w199037 _ _ (K i)) F' →
        w591806 W ι p (v379560 W V p F) M → w591806 W ι p (v379560 W V p F') M'
def w568173 : Prop := w944105 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∀ W : w696482 w687479, v035323 W → ∃ m > 1, ∃ (c l : ℕ) (b : Fin l → Ω) (E V : Submodule Ω R) (F : ℕ → Set R),
  V.FG ∧ E ≠ ⊥ ∧ E ≤ V ∧ w194778 Ω (E : Set R) ∧ (∀ g ∈ V, w141995 D μ.v122109 m (fun _ => 1) g) ∧ (∀ p g, (g ∈ E → g ∈ W R p → g ∈ F p) ∧ (g ∈ F p → g ∈ V ∧ g ∈ W R p)) ∧
  ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 w687479 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule w687479 L, M.FG ∧
    (∀ g ∈ M, w122644 w687479 μ t y ι m c b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧ ∀ᶠ p in w727035, p % m = 1 → w591806 W ι p (F p) M
def w341982 : Prop := w846000 → w931621 → w383877 → w015025 → w442062 → w145044 → w169621 → w084010 → w463188 → w568173
def w767296 : Prop := w846000 → w931621 → w896348 → w015025 → w868753 → w568173 → w700156 ∧ w909973
end w803620
