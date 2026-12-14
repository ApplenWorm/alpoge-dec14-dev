import P.M33457
import P.M80413
import P.M23627

set_option autoImplicit false
noncomputable section
namespace w581521.Z
open Matrix Complex MvPolynomial Filter Topology Metric w581521.w063846 w581521.H
open w810138.F (w340002 w071643 v343061)
open w581521.w964983 (w379299 v376252)
open w581521.v783488 (w122178)

def w665555 (P : ∀ (D : w063846) (κ : Type) [Fintype κ], (w295602 D.n ℝ → κ → ℂ) → Finset (Finset κ) → ℕ → Prop) : Prop :=
  ∀ (D : w063846) (κ : Type) [Fintype κ] θ 𝒯 k, D.Base 3 θ 𝒯 → (∀ i, D.w387038 3 k fun y => θ y i) → P D κ θ 𝒯 k
def w777587 : Prop := ∀ (D : w063846) (a : D.w498032), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, w323984 D.L D.y₀ γ → v089970 γ y ∈ a.set →
  ‖v089970 γ y‖ ≤ C * (1 + ‖y‖)
def w687506 : Prop := ∀ (D : w063846) (M : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (f : ι → w295602 D.n ℝ → ℂ) (a : D.w498032), 0 < M →
  (∀ i, D.w387038 M (k i) (f i)) → (∀ y ∈ D.X, ∃ i, f i y ≠ 0) → ∃ C : ℝ, ∀ y ∈ a.set, Real.exp (-(C * (1 + ‖y‖))) ≤ ∑ i, ‖f i y‖
def w850591 : Prop := w687506 → w777587 → w790329
def w134852 : Prop := F.w249175 → w571805 → w777587 → w790329 → w355539
def w795207 : Prop := ∀ D : w063846, ∃ (e : ℕ) (u : D.w499190 3 → ℝ), Summable u ∧
  ∀ y ∈ D.X, ∀ γ : D.w499190 3, v376252 D (v089970 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def w670544 : Prop := ∀ (D : w063846) U y₁, D.w496948 U y₁ → ∀ y ∈ D.v460018 U y₁, ∃ t, w379299 D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧
  ∀ x ∈ D.v460018 U y₁, t *ᵥ x ∈ D.v460018 U y₁
def w538051 : Prop := ∀ (D : w063846) (c : w122178 D) t, w379299 D t → ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v ∧
  (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).det * D.w825404 (t.map ofReal) (c.pt v) = 1
def w581994 {D : w063846} (c : w122178 D) {s i ρ ρ' : ℕ} (g : Fin ρ → w427199 D.n ℂ) (P : Fin ρ' → MvPolynomial (Fin c.N) ℂ)
    (σ : v327689 s i ≃ Fin ρ ⊕ Fin ρ') (z : w779472 s → w779472 c.N) (μ : v327689 s i) : w779472 s → ℂ :=
  Sum.elim (fun a w => D.w825404 (g a) (c.pt (z w))) (fun b w => eval (z w) (P b)) (σ μ)
def w442759 : Prop := ∀ (D : w063846) (c : w122178 D) U y₁, D.w496948 U y₁ → ∃ (ρ : ℕ) (g : Fin ρ → w427199 D.n ℂ),
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.v460018 U y₁, ∑ a, b a * D.w825404 (g a) x = 0) → b = 0) ∧ ∀ s i ρ' (σ : v327689 s i ≃ Fin ρ ⊕ Fin ρ') P,
    ∃ (C : ℝ) (e : ℕ), ∀ y ∈ D.v460018 U y₁, ∃ t, w379299 D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧ ∀ z w A (x : ℝ), AnalyticAt ℂ z w →
      AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.v460018 U y₁) → 1 ≤ x →
      (∀ j, v579169 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₁ j) w x) →
        ‖v778588 A (w581994 c g P σ z) w‖ ^ 2 ≤ C * v376252 D y * x ^ e
def w066017 : Prop := w665555 fun D _ _ θ 𝒯 k => ∀ c : ℕ, ∃ C : ℝ, ∀ y ∈ D.X, ∃ γ ∈ D.w499190 3,
  w987572 D θ 𝒯 y * ((1 + ‖v089970 γ y‖) * (1 + ‖θ y‖ ^ 2 * v376252 D y ^ k)) ^ c ≤ C
def w633148 : Prop := w665555 fun D κ _ θ 𝒯 _ => ∀ (c : w122178 D), ∀ v₁ ∈ c.Ω, ∃ (ε : ℝ) (e : ℕ), 0 < ε ∧ ∀ t r, w379299 D t →
  r = ε * w987572 D θ 𝒯 (t *ᵥ c.pt v₁) ^ e → ∃ (i₀ : κ) (I : Fin c.N → κ), r ≤ 1 ∧ (∀ i, ‖v343061 θ i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => v343061 θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖v343061 θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => v343061 θ i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
def w718683 : Prop := w665555 fun D κ _ θ 𝒯 _ => ∀ (c : w122178 D), ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (C : ℝ), 0 < q ∧ ∀ t, w379299 D t →
  ∃ (α : w427199 D.n ℚ) (i₀ : κ), w802580 D q α ∧ (∀ j, ‖v343061 θ i₀ (v481252 D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : w779472 s → Fin s → w779472 s) (v : w779472 s → w779472 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, v579169 A i (fun w' => v343061 θ i₀ (v481252 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, v579169 A i (fun w' => v w' j - v₁ j) w x') ∧ w987572 D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ C * x ^ e
def w496632 : Prop := w911354 fun D _ κ _ θ => ∀ (c : w122178 D) c₀, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → ∃ ψ : (κ → ℂ) → Fin c.N → ℂ,
  AnalyticAt ℂ ψ (v343061 θ c₀ (c.pt v)) ∧ (∀ᶠ v' in 𝓝 v, ψ (v343061 θ c₀ (c.pt v')) = v') ∧
    ∀ᶠ u in 𝓝 (v343061 θ c₀ (c.pt v)), (∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ v343061 θ c₀ x = u) → v343061 θ c₀ (c.pt (ψ u)) = u
def w186690 : Prop := w911354 fun D _ κ _ θ => ∀ (c : w122178 D) s (η : κ → ℂ) (I : Fin s → κ) (z : w779472 s → w779472 c.N) c₁, ∀ p ∈ D.X, w328365 η I →
  AnalyticAt ℂ z (η ∘ I) → z (η ∘ I) = c.cd p → θ p c₁ ≠ 0 → w380327 η I (fun w => v343061 θ c₁ (c.pt (z w))) (η ∘ I) →
  ∃ U, D.w496948 U p ∧ (∀ᶠ w in 𝓝 (η ∘ I), c.pt (z w) ∈ D.v460018 U p) ∧ ∀ (ρ : ℕ) (g : Fin ρ → w427199 D.n ℂ) (b : Fin ρ → ℂ),
    (∀ᶠ w in 𝓝 (η ∘ I), ∑ a, b a * D.w825404 (g a) (c.pt (z w)) = 0) → ∀ x ∈ D.v460018 U p, ∑ a, b a * D.w825404 (g a) x = 0
section
variable {D : w063846} (C : D.v410370) (M : ℕ) {a : ℕ} (𝒜 : Fin a → w427199 D.n ℚ)
def v066965 (c₀ : Fin (C.r M)) (x : w295602 D.n ℝ) : Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ :=
  Sum.elim (v343061 (C.θ M) c₀ x) fun j => v343061 (C.θ 3) j.2.1 (v481252 D (𝒜 j.1) x) j.2.2
def w816164 : Prop := 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, w802580 D q (𝒜 i) ∧ w802580 D q (𝒜 i)⁻¹) ∧
  ∀ i, ∀ γ ∈ D.w499190 M, ∃ δ ∈ D.w499190 3, 𝒜 i * w430843 γ = w430843 δ * 𝒜 i
end
def w240745 : Prop := ∀ (D : w063846) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → w427199 D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → w816164 M 𝒜) ∧ ∀ α, w802580 D q α → ∃ i, ∃ δ ∈ D.w499190 3, α = w430843 δ * 𝒜 i
def w994896 : Prop := ∀ (D : w063846) (C : D.v410370) M a (𝒜 : Fin a → w427199 D.n ℚ) (σ : ℂ ≃+* ℂ) x x' u, w816164 M 𝒜 → σ (C.ζ 3) = C.ζ 3 →
  σ (C.ζ M) = C.ζ M → C.w180751 σ x x' u → w217210 M (u M) 1 → ∀ c₀ j, σ (v066965 C M 𝒜 c₀ x j) = v066965 C M 𝒜 c₀ x' j
def w681056 : Prop := ∀ (D : w063846) (C : D.v410370) M a (𝒜 : Fin a → w427199 D.n ℚ) c₀, w816164 M 𝒜 → ∀ p ∈ D.X, C.θ M p c₀ ≠ 0 →
  (∀ y ∈ w249891 (v066965 C M 𝒜 c₀ p), (∃ T ∈ C.𝒯 M, ∏ i ∈ T, y (.inl i) ≠ 0) → ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ v066965 C M 𝒜 c₀ x = y) ∧
    ∀ c₁ j, C.θ 3 p c₁ ≠ 0 → IsAlgebraic (Algebra.adjoin ℚ (Set.range (v343061 (C.θ 3) c₁ p))) (v066965 C M 𝒜 c₀ p j)
def w098449 : Prop := ∀ (D : w063846) (C : D.v410370) M, 0 < M → 3 ∣ M → ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ γ ∈ D.w499190 3,
  ∀ (O : ValuationSubring ℂ) c₀, O.valuation (N : ℂ) = 1 → ¬ w839332 C x O → C.θ M x c₀ ≠ 0 → C.θ M (v089970 γ x) c₀ ≠ 0 →
    (∀ b, v343061 (C.θ M) c₀ x b ∈ O ∧ O.valuation (v343061 (C.θ M) c₀ (v089970 γ x) b - v343061 (C.θ M) c₀ x b) < 1) → γ ∈ D.w499190 M
def w494866 : Prop := ∀ (D : w063846) (C : D.v410370) M a (𝒜 : Fin a → w427199 D.n ℚ), w816164 M 𝒜 → ∃ c : ℕ,
  ∀ y (k : w870640) [NumberField k] (R : ℝ), C.w231743 k y → w022940 C k y R → ∀ x ∈ D.X, w810138.w478944 (C.θ 3 y) (C.θ 3 x) → ∀ c₀,
    ∃ (k' : w870640) (_ : NumberField k'), (∀ j, v066965 C M 𝒜 c₀ x j ∈ k') ∧
      w228282.w642562.w909225 k' + Module.finrank ℚ k' ≤ (Module.finrank ℚ k + 2) ^ c * (R + 1)
def w449556 : Prop := ∀ (D : w063846) (C : D.v410370), ∀ p ∈ D.X, ∀ c₁, C.θ 3 p c₁ ≠ 0 →
  ∃ (M a s : ℕ) (𝒜 : Fin (a + 1) → w427199 D.n ℚ) (c₀ : Fin (C.r M)) (I : Fin s → Fin (C.r 3)), 𝒜 0 = 1 ∧ w816164 M 𝒜 ∧
    C.θ M p c₀ ≠ 0 ∧ w328365 (v066965 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧
    w242878 (v066965 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def w061503 : Prop := w229598 → w023450 → w283504 → v783488.w832119 → v783488.v824674 → w964983.w731612 → w964983.w388141 → F.w249175 → w228282.w468798.w005369 → w795207 → w538051 → w442759 → w066017 → w718683 →
  w496632 → w186690 → w240745 → w681056 → w449556
def w016588 : Prop := w228282.w719631 → w228282.w642562.v019152 → w810138.w527224.w721935 → w230523.w931733 → w993617 → w449556 → w681056 → w494866 → ∀ S, w621237 S

end w581521.Z
