module
public import P.M49419

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 w439130.V.v801307
open w439130.v896959 (w168457 w627752)
open w439130.V (w021680)

def w015149 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (k d a E : ℕ)
  (μ : Type) [Fintype μ] [DecidableEq μ] (mon : μ → σ →₀ ℕ) (r : ℝ), 0 < r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ), 0 < ρ → ρ ≤ 1 →
  w980936 den num k ρ J c z τ M →
  (∀ b : μ → 𝓞 F, (∀ i, w168457 (b i) ≤ r * J) → ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0) →
  ∃ (x : v409706 α β μ → 𝓞 F) (w : ℕ), (∀ l, x (.inl l) = z l) ∧
    (∀ q, eval x (w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0) ∧
    x (.inr (.inl 1)) = x (.inr (.inl 0)) * w021680 c (z ∘ .inl) den ∧
    x (.inr (.inl 2)) = z (.inl u) ^ a * x (.inr (.inl 1)) ^ E ∧ x (.inr (.inl 3)) = w ∧ 0 < w ∧
    x (.inr (.inl 0)) ≠ 0 ∧ (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det ≠ 0 ∧
    (∀ l, w168457 (x l) ≤ C * J) ∧ Real.log w ≤ (r + C) * J ∧
    (∀ b j, w168457 (x (.inr (.inr (.inr (b, j, true))))) ≤ Real.log w - r * J / 2 + C * w627752 F) ∧
    d * w168457 (x (.inr (.inl 1))) ≤ v023688 (Algebra.norm ℤ (x (.inr (.inl 1)))) + C * w627752 F ∧
    w168457 (x (.inr (.inl 1)) * w021680 c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det) ≤ C * J ∧
    ∀ q, ((w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤ C ∧
      ∀ m, w168457 ((w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ C * ρ * J

def w491469 : Prop :=
  w291650 → w650853 → w798085 → w589692 → w014311 → w015149

def w187337 : Prop := w291650 → w244667 → w527525 → w798085 →
  w015149 → w906762 → w177875 → w086682 → w014311 → w836271

theorem w787367 (form : w906762) (coeff : w086682) (w345233 : w362138)
    (w331937 : w511563) (w127820 : w014311) (w445050 : w177875)
    (w039296 : w789996) (point : w491469) (parts : w187337) : w627530 :=
  fun w727006 wide algebra short bound w392772 =>
    parts w727006 wide (w039296 algebra coeff w345233 w127820) bound
      (point w727006 short bound (w331937 w727006 w392772) w127820) form w445050 coeff w127820

end w439130.v262029.w487073.w836271
