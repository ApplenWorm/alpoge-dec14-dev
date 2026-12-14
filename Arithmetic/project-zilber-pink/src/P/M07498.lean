module

public import P.M53389
public import P.M69870
public import P.M42384
import P.M57054
import P.M28541
import P.M99552

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

variable (w : w178017) {ω : v052466} {n : ℕ} {T w139207 lo hi w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (c : Fin k → ℤ) (D : w904492.v999155 w.A.M k)

def w522369 (w139207 T τ e₁ : ℝ) (card k : ℕ) : ℝ :=
  w400455 w139207 T τ card k + 100 * k ^ 2 * (e₁ + 3) * w139207 * T + 10 * w139207 ^ 2 * T + 1

def w280600 (w139207 T : ℝ) : ℕ := ⌈w139207 ^ 2 * T ^ 2⌉₊

theorem w992414 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, w849085 n (b α))
    (w342570 : 100 ≤ w139207) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207) (he₁ : e₁ ≤ w139207)
    (w065041 : w139207 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < w838590)
    (w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) (hV : ∀ α, Loc (V α))
    (w058702 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V)
    (hτ : 0 ≤ τ) (w727537 : τ ≤ w453407) (w052836 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * w453407 ≤ 1 / 2)
    (hc : Function.Injective c) (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (w968356 : ω.w953472 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = w320320 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.w152852 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    0 ≤ w808611 n b ∧ √(w808611 n b) ≤ w139207 * T ∧ (∀ v, w225675 (D.z v) ≤ √(w808611 n b) + e₁) ∧
    (k : ℝ) ^ 2 * w808611 n b - 2 * k * w217650 n (b none) (b (some (.inr j))) -
        w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤ w225675 (D.v565840.v892529 (0, 1)) ^ 2 ∧
    ∀ w760178 : w036615, w225675 (w760178.top w.A.tow058570) ^ 2 ≤ 3 * T → ∀ v,
      -(w501510 n (fun b' : σ₁ => b (some (.inr b'))) + (w604244 n (b none) +
        w501510 n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        w530770 (D.z v) (w760178.v480196 w.A.tow058570) := by
  have h1 := w691244.w901505 w j b V c D hT hn hcard hb w342570 w536209 he₁ w065041 hsupp w884369 hint hk w328243 hlo hlh hhi hV w058702 hτ w727537 w052836 hc w463900 w968356 hg hR hfin hD w833458 hε hΛ
  exact ⟨h1.1, h1.2.1, h1.2.2, w691244.w182832 w j b V c D hT hn hcard hb w342570 w536209 he₁ w065041 hsupp w884369 hint hk w328243 hlo hlh hhi hV w058702 hτ w727537 w052836 hc w463900 w968356 hg hR hfin hD w833458 hε hΛ,
    w691244.w313434 w j b V c D hT hn hcard hb w342570 w536209 he₁ w065041 hsupp w884369 hint hk w328243 hlo hlh hhi hV w058702 hτ w727537 w052836 hc w463900 w968356 hg hR hfin hD w833458 hε hΛ⟩

end w883580
