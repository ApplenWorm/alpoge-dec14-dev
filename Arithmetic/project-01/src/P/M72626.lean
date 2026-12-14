import P.M26280

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.w618655 v896959 w439130.w906888 w439130.w906888.w487073 w439130.v274497
open w439130.One (lead w255620)
open w439130.V.w214750.v126221 (subst)
open w351061 (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def w587613 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def w633279 (κ : v088177 ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def w311890 (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → w868657 w x v

def w846055 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = w587613 x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (w587613 x V l b) + 2 * w697787 F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * w697787 F)

def w620987 (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (w568087 : InfinitePlace F → v088177 ι)
    (κ₁ : FinitePlace F → v088177 ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (w568087 w).w225876 W ∧ (w568087 w).real = true ∧ (w568087 w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(w568087 w).e l)) ≤ 1 ∧ w (u true ^ ((w568087 w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).w225876 W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (w568087 w).v798554 D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).v798554 D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def w319058 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.v074912 g → s + r ≤ g →
  w588642 𝓛 c x V A → ∀ a l, w913216 ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def w735159 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (w568087 : InfinitePlace F → v088177 ι)
  (κ₁ : FinitePlace F → v088177 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  w620987 K D W x J u w568087 κ₁ S → w311890 x (fun w => w633279 (κ₁ w) (u false)) S

def w738231 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  w311890 x Φ S → ¬ w282082 x V (J / k) →
  ∃ ν L, w846055 x V Φ ν L ∧ ∀ a, J / k < L a

def w790334 : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → v088177 (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).w225876 W) ∧
      ∀ κ' : v088177 (Fin s ⊕ Fin r), κ'.w225876 W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def w897478 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (v538031 0 2 g : ℝ) * (v319926 c + w697787 F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * w697787 F ≤ J

def w460806 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (w568087 : InfinitePlace F → v088177 (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → v088177 (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.v074912 g → w588642 𝓛 c x V A → G g * (v319926 c + w697787 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ w282082 x V (J / k) → (∀ a l, w913216 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  w620987 K D W x J u w568087 κ₁ S → w846055 x V (fun w => w633279 (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : w308973 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.w626514 W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : v295377 s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.w077896 z D W T e (G g) ∧ P.v502187 z (· ≠ 0) ∧
      P.v960255 z (ht · ≤ G g * J) ∧ (∀ i, v064536 (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.v493246 z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.v493246 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ w136331 (z.β j) a b

def w067652 : Prop := w705294 → w738231
def w511836 : Prop := w575420 → w897478
def w324050 : Prop := w575420 → w450958 → w332159 (v538031 0 1) → w255620 →
  v628191 → w790334 → w460806 (v538031 0 2)

end w439130.w078010
