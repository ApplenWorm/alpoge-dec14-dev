import P.M72626

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 v896959
open w439130.w906888 w439130.v274497
open w439130.One (w255620)
open w351061 (ht)
open Fintype (card)

def w199031 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → w282082 x V X

def w982268 : Prop := w575420 → w053831 → w332159 (v538031 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → w588642 𝓛 c x V A →
    (∀ a l, w913216 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (v538031 0 2 g : ℝ) * (v319926 c + w697787 F) ≤ J → ¬ w282082 x V (J / k) →
    ∃ l, J ≤ v538031 0 2 g * ht (x l)

def w014904 : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (w568087 : InfinitePlace F → v088177 ι)
  (κ₁ : FinitePlace F → v088177 ι) (S : Finset (FinitePlace F)) (sh : φ → v088177 ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  w620987 K D W x J u w568087 κ₁ S → (∀ w, sh (a w) = w568087 w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    w136331 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def w361406 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (w568087 : InfinitePlace F → v088177 ι)
  (κ₁ : FinitePlace F → v088177 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  w620987 K D W x J u w568087 κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def w057685 : Prop := w575420 → w450958 → w053831 →
  w332159 (v538031 0 1) → w255620 → v628191 → w790334 → w460806 (v538031 0 2)

end w439130.w078010
