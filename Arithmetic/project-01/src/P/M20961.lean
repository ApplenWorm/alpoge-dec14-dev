import P.M94522

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 v896959
open w439130.w906888 w439130.v274497
open w439130.One (lead w255620)
open w439130.V.w214750.v126221 (subst)
open w351061 (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def w120622 (d : w329416 F s r) (k θ g : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.v074912 g ∧ w588642 𝓛 c d.x V A ∧ (v538031 0 2 g : ℝ) * (v319926 c + w697787 F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ w282082 d.x V (d.J / k) ∧
  (∀ a l, w913216 ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  w620987 d.K d.D d.W d.x d.J d.u d.w568087 d.κ₁ S ∧
  w846055 d.x V (fun w => w633279 (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = v538031 0 2 g

def w364175 (d : w329416 F s r) (g : ℕ) (ch : w486665 s r φ) : Prop :=
  (∀ f, (ch.shape f).w225876 d.W) ∧
  (∀ κ, κ.w225876 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.v761929 (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ v538031 0 2 g * ht (d.x ch.l₁)

def v115335 (d : w329416 F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def w329416.w464261 (d : w329416 F s r) [Fintype φ] (ch : w486665 s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.w748518 ch (d.w546580 ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)))
end Hyp

def w221259 (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    w329416 F s r → ℕ → ℕ → ℕ → w486665 s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : w329416 F s r)
    (k θ g : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : w486665 s r φ), w120622 d k θ g 𝓛 c V A S → w364175 d g ch → P F s r φ d k θ g ch S

def w660634 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : w329416 F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = w587613 d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.v761929 (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def w331427 : Prop := w575420 → w332159 (v538031 0 1) → w221259
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.w758493 ch).w626514 d.W d.T θ (v538031 0 2 g)

def w933053 : Prop := v628191 → w221259
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.w758493 ch).w077896 (d.v157218 ch e) d.D d.W d.T e d.t

def w780491 : Prop := v628191 → w221259
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.w758493 ch).v502187 (d.v157218 ch e) (· ≠ 0)

def w595611 : Prop := w575420 → w332159 (v538031 0 1) → v628191 → w221259
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.w758493 ch).v960255 (d.v157218 ch e) (ht · ≤ v538031 0 2 g * d.J)

def w315998 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : w329416 F s r) (k θ g : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : w486665 s r φ), w120622 d k θ g 𝓛 c V A S →
  w364175 d g ch → ∀ e i, v064536 (fun i => subst c (𝓛.ρ i)) (d.v157218 ch e) i = 0

def w874957 : Prop := w255620 → v628191 → w221259
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.w758493 ch).v493246 (d.v157218 ch e) j (d.w546580 ch w) i) ≤ 1

def w220652 : Prop := w255620 → v628191 → w221259
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.w758493 ch).v493246 (d.v157218 ch e) j (d.w074855 ch w) i) ≤ 1

def w055978 : Prop := w255620 → v628191 → w221259
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), v115335 d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.w220600 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * w697787 F)) ≤ d.w464261 ch j

def w515276 : Prop := w221259 fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.w220600 -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * w697787 F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.w316019 j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.v440608 j * d.w220600

def w483049 : Prop := w255620 → v628191 → w055978 → w515276 → w361406 →
  w221259 fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ w136331 ((d.v157218 ch e).β (some j)) (d.w546580 ch) (d.w074855 ch)

def w860843 : Prop := w014904 → w221259 fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ w136331 ((d.v157218 ch e).β none) (d.w546580 ch) (d.w074855 ch)

def w075433 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (v538031 0 2 g : ℝ) * (v319926 c + w697787 F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end w439130.w078010
