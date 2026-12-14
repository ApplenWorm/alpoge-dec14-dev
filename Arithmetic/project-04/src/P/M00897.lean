import P.M33989
import P.M45545
import P.M78811
import P.M67406

set_option autoImplicit false
noncomputable section
namespace w258468.V
open IntermediateField GT w955610 Submodule Set Filter Module
open w803620 hiding w820043
open w258468.W (w806956 w199358)
open w740347.w196953 (w727035 w452652 w398963 w878349)
open w740347.w821864 (w696482 v035323)
open Fintype (card)
open w848704 (w687479)
def w850611 (d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ w199358 6 (100 ^ d) s) ∧ ∀ s, p s (C s)
abbrev v688623 {τ α : Type} [Fintype τ] (t : τ → α) : Fin (card τ) → α := t ∘ (Fintype.equivFin τ).symm
section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra w687479 Ω] [Algebra Ω R] [Algebra w687479 R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (W : w696482 w687479) (t : τ → Ω) (y : κ → R) (D : κ → Derivation Ω R R)
def w413139 (s m : ℕ) (F : ℕ → Set R) : Prop := (∀ p, ∀ g ∈ F p, g ∈ w392597 D m ∧ g ∈ W R p) ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], w225957 w687479 Ω R I fun L _ _ _ _ ι => ∃ M : Submodule w687479 L, M.FG ∧
  (∀ g ∈ M, w767388 w687479 t y ι m ((card τ + 1) * m) (v688623 t) g ∧ g ∈ ∏ i, (w392597 D m).map (ι i).toLinearMap) ∧ ∀ᶠ p in w727035, p % s = 1 → w591806 W ι p (F p) M
end
def w862192 : Prop := w558847 fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (z : ι → R), ∀ l > 0, ∀ g ≠ (0 : R), w909576 Ω R → (∀ a ∈ insert 1 (range z), g * a ∈ w392597 D l) → ∃ e, ∀ J, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ),
  w558391 Ω y (D ·) x θ (e + l * J) N ∧ span Ω (insert 1 (range z)) ^ J ≤ v657442 Ω x
def w775030 : Prop := w803620.w671555 w687479 fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, v035323 W → ∀ M (x : Fin M → R) θ e N, w558391 Ω y (D ·) x θ e N → let m := e * (card κ + 2) + 1
  ∃ F, w413139 W t y D m m F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * v657442 Ω x, g ∈ W R p → g ∈ F p
def w264206 : Prop := w803620.w671555 w687479 fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ W, v035323 W → ∀ (z : Option κ → R), ∀ l > 0, ∀ g ≠ (0 : R), IsTranscendenceBasis w687479 (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) →
  (∀ a ∈ insert 1 (range z), g * a ∈ w392597 D l) → ∃ s > 1, ∃ F, w413139 W t y D s ((card κ + 2) ^ 2 * (l + 1) + 1) F ∧
    ∀ᶠ p in w727035, p % s = 1 → ∃ h ∈ F p, w398963 (W R p) h ≠ 0 ∧ ∀ i, ∃ g ∈ F p, w398963 (W R p) g = w398963 _ h * w398963 _ (z i)
def w931005 (k : Type) [Field k] (Q : ℕ) : Prop := w803620.w671555 k fun Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, m ≤ 2 ^ 2 ^ (card κ + 14) ∧ ∃ (r : ℕ) (ψ : Fin r → R), w450223 Ω ψ ∧ (∀ i, ψ i ∈ w392597 D m) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), w225957 k Ω R (Λ × Fin r) fun _ _ _ _ _ ι => w767388 k t y ι m ((Q + card τ + 1) * m) (v688623 t) (g • w059037 ψ ι)
def w259702 : Prop := w872511.w380666 → w931005 w687479 0
def w290664 : Prop := w931005 w687479 0 → ∀ (k : Type) [Field k] [Algebra w687479 k] (Q : ℕ), v021549 w687479 k → Algebra.trdeg w687479 k ≤ Q → w931005 k Q
def w117227 (k : Type) {K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] (s : ℕ) (z : σ → K) : Prop := card σ ≤ s ∧ IsTranscendenceBasis k z ∧ finrank (adjoin k (range z)) K ≤ s ∧
  ∃ θ : K, adjoin k (insert θ (range z)) = ⊤ ∧ w806956 k z s ![θ]
def w811198 : Prop := w850611 1 fun s C => w558847 fun k K _ _ _ _ _ _ z D => w117227 k s z → ∀ m ≤ s, finrank k (w392597 D m) ≤ C ∧ ∀ g g', w161820 D m (fun O => ht z O ^ s) g → w161820 D m (fun O => ht z O ^ s) g' → w806956 k z C ![g / g']
def w359334 : Prop := w850611 1 fun s C => w046856 fun k K _ _ _ => ∀ (σ : Type) [Fintype σ] (z u : σ → K), w117227 k s z → IsTranscendenceBasis k u → w806956 k z s u → ∃ (p : MvPolynomial σ k) (θ : K) (χ : Polynomial (adjoin k (range u))),
  p ≠ 0 ∧ p.totalDegree ≤ C ∧ adjoin (adjoin k (range u)) {θ} = ⊤ ∧ w806956 k u C z ∧ ∀ O : ValuationSubring K, Over k O → (∀ i, u i ∈ O) → O.valuation (MvPolynomial.aeval u p) = 1 → w862183 O θ χ
def w177101 : Prop := w850611 1 fun s C => w133799 fun k _ => w803620.w671555 k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y _ => w117227 k s (Sum.elim (algebraMap Ω R ∘ t) y) → w117227 Ω s y ∧ ∀ (I : Type) [Fintype I] [Nonempty I], card I ≤ s →
  ∀ (A : Set τ) [Fintype ↥Aᶜ], w225957 (adjoin k (t '' A)) Ω R I fun _ _ _ _ _ ι => w117227 (adjoin k (t '' A)) C (Z (fun i : ↥Aᶜ => t i) y ι)
def w539019 (k : Type) [Field k] (s : ℕ) : Prop := w803620.w671555 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => w117227 k s (Sum.elim (algebraMap Ω R ∘ t) y) → ∃ n > 0, n ≤ w199358 6 (100 ^ 3 * (s + 1)) s ∧
  w225957 k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, w909576 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def w793860 : Prop := w133799 fun k _ => ∀ s, w931005 k s → w539019 k s
def w205635 : Prop := w872511.w380666 → w259702 → w290664 → w793860 → w069932
end w258468.V
