import P.M71291
import P.M89826
import P.M17741

set_option autoImplicit false
noncomputable section
namespace w581521.w701186
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w933418
open w810138.w527224 (w521768)

def w063370 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) →
    ‖MvPolynomial.eval y a / MvPolynomial.eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 →
    Q.eval₂ (MvPolynomial.eval fun j : R => y j) (MvPolynomial.eval y a / MvPolynomial.eval y b) = 0
def w240745 : Prop := ∀ (D : w063846) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → w427199 D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, H.w802580 D q (𝒜 i) ∧ H.w802580 D q (𝒜 i)⁻¹) ∧
    ∀ i, ∀ γ ∈ D.w499190 M, ∃ δ ∈ D.w499190 3, 𝒜 i * w430843 γ = w430843 δ * 𝒜 i) ∧ ∀ α, H.w802580 D q α → ∃ i, ∃ δ ∈ D.w499190 3, α = w430843 δ * 𝒜 i
def w021657 : Prop := w714109 fun T m V _ => ∀ A, (A ∈ T.Op → A ≤ m.Γ → m.w862183 V A → ∀ g ∈ m.Γ, ∀ x, m.w217210 V A (g • x) x → g ∈ A) ∧
  (m.v080436 A → ∀ x x', m.w217210 V m.Γ x x' → ∃ g ∈ m.Γ, m.w217210 V A (g • x) x')
def w193571 : Prop := w714109 fun _ m V p => ∀ A, m.v080436 A → ¬ p ∣ A.relIndex m.Γ → m.w862183 V A
def w907405 : Prop := w714109 fun T m V _ => ∀ A σ Φ c, m.v080436 A → m.w862183 V A → T.w926396 σ Φ → w521768 V σ → (∀ i, Φ (m.z i) = m.z i) →
  (∀ f ∈ T.v062926 A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) → m.w300491 V c → m.v542217 w340002 c → T.w737117 σ Φ A c c → ∀ f ∈ m.B V A, Φ f ∈ m.B V A ∧
    (∀ w, m.v878938 V w → w.valuation (T.ι (Φ f - f)) < 1) ∧ ∀ x, m.w300491 V x → V.valuation (T.ev x (Φ f - f)) < 1
def w150369 : Prop := ∀ (T : w534253) (m m' : T.w558391) V p (g : T.G), w161820 m V p → (∀ x, m.v542217 w340002 x → m.w300491 V x → ∃ s : ℂˣ, m'.w300491 V (s • g • x)) →
  (∀ x, m.w300491 V x → ∃ s : ℂˣ, m'.w300491 V (s • g • x)) ∧ ∀ w, m.v878938 V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
    w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))
def w785010 : Prop := ∀ (T : w534253) (m m' : T.w558391) V p (g : T.G) A A', T.w878729 → w161820 m V p → w161820 m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.w862183 V A →
  m'.w862183 V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.w300491 V (s • x)) ↔ ∃ s : ℂˣ, m'.w300491 V (s • g • x)) → m.v463352 V m' g
def w830746 : Prop := ∀ (T : w534253) (m m' : T.w558391), (∀ g, w274932 fun _ V => m.v463352 V m' g) ∧ ∀ x, m.v542217 w340002 x → w274932 fun _ V => m.w300491 V x
def w675701 : Prop := ∀ (T : w534253) (_ : T.w558391) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) (f : T.R) (u : ι → T.R) (C : ℝ), 0 < j → T.v593690 j f →
  (∀ i, T.v593690 j (u i)) → (∀ x, ‖T.ev x f‖ ≤ C * ‖fun i => T.ev x (u i)‖) →
    w274932 fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))

section
variable {T : w534253} {D D' : w063846} (o : w057085 T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ)
def w816164 (N : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ D'.w499190 N, α * o.mat g = w277309 γ.1 * α
def v749107 (x : T.X) : w295602 D'.n ℝ := v159054 α (o.pr x)
end
def w243905 (P : ∀ (T : w534253) (D D' : w063846) (_ : w057085 T D) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : D'.v410370), T.w558391 → Prop) : Prop :=
  ∀ T D D' o α C m, (∃ d, w940399 D D' d α) → Is o α C 3 m → P T D D' o α C m
def w851393 {D : w063846} (C : D.v410370) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (C.θ 3 y i / C.θ 3 y j)
def w992922 : Prop := w243905 fun T _ D' o α C m => (∀ y ∈ D'.X, ∃ x, v749107 o α x = y ∧ (w851393 C y → m.v542217 w340002 x)) ∧ (∀ x, v749107 o α x ∈ D'.X ∧
    (m.v542217 w340002 x → w851393 C (v749107 o α x)) ∧ (∀ x', v749107 o α x = v749107 o α x' ↔ ∃ s : ℂˣ, x' = s • x) ∧
    ∀ p (v : v921748 p), (∃ s : ℂˣ, m.w300491 v.V (s • x)) ↔ w605271 v C (v749107 o α x)) ∧
  (∀ d δ, w940399 D' D' d δ → ∃ g, α * o.mat g = δ * α) ∧ (∀ g δ x, α * o.mat g = δ * α → v749107 o α (g • x) = v159054 δ (v749107 o α x)) ∧
  ∀ N, 0 < N → 3 ∣ N → ∃ A, w816164 o α N A ∧ m.v080436 A ∧ ∀ p, p.Prime → N ∈ w015331 D'.n p → ¬ p ∣ A.relIndex m.Γ
def w188027 : Prop := w243905 fun _ _ _ o α C m => ∀ p (v : v921748 p) N A, w161820 m v.V p → 0 < N → 3 ∣ N → w816164 o α N A → m.w862183 v.V A →
  ∀ x x', w467740 v C N 0 (v749107 o α x) (v749107 o α x') ↔ ∃ s s' : ℂˣ, m.w217210 v.V A (s • x) (s' • x')
def w270291 : Prop := w243905 fun T _ _ o α C m => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u N A, σ ζ = ζ → C.w180751 σ y y' u → 0 < N → w816164 o α N A →
  m.v080436 A → w217210 (3 * N) (u (3 * N)) 1 → ∃ Φ, T.w926396 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧ (∀ f ∈ T.v062926 A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧
    ∀ x x' v, C.w180751 σ (v749107 o α x) (v749107 o α x') v → w217210 (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.w737117 σ Φ A x x'
def w042696 : Prop := ∀ (D D' : w063846) (C : D.v410370) (C' : D'.v410370) σ d α y y' u, w940399 D D' d α → σ (C'.ζ 3) = C'.ζ 3 → C.w180751 σ y y' u →
  w217210 (3 * d ^ 2) (u (3 * d ^ 2)) 1 → ∃ v, C'.w180751 σ (v159054 α y) (v159054 α y') v ∧ w502244 u v α α ∧
    ∀ Q : ℕ, 0 < Q → (∀ j, w217210 (Q ^ j) (u (Q ^ j)) 1) → ∀ j, w217210 (Q ^ j) (v (Q ^ j)) 1
def w028416 : Prop := ∀ (D : w063846) y, D.w296332 y → ∀ A B : w427199 D.n ℚ, (∀ a, w234091.w776185 D y a → A *ᵥ a = 0 ∧ B *ᵥ a = 0 ∧
  Commute A (ad D.L ℚ a) ∧ Commute B (ad D.L ℚ a)) → Commute A B
def w265173 (V : ValuationSubring ℂ) {D : w063846} (C : D.v410370) (Q : ℕ) (s : Finset ℂ) (y : w295602 D.n ℝ) : Prop := w851393 C y ∧
  ∀ σ, w521768 V σ → (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → ∃ u, C.w180751 σ y y u ∧ ∀ j, w217210 (Q ^ j) (u (Q ^ j)) 1
def w193179 : Prop := ∀ (D : w063846) (C : D.v410370) y p (v : v921748 p), D.w296332 y → p.Prime → ∃ s, ∀ Q ∈ w015331 D.n p, w265173 v.V C Q s y
def w824585 : Prop := ∀ (D : w063846) (C : D.v410370), w274932 fun p V => ∀ h y, w851393 C y → w605271 (p := p) ⟨V, h⟩ C y →
  ∃ s, ∀ Q ∈ w015331 D.n p, w265173 V C Q s y
def w675108 {p : ℕ} (v : v921748 p) {D : w063846} (C : D.v410370) (y : w295602 D.n ℝ) (a : ℂ) : Prop := ∃ i, C.θ 3 y i ≠ 0 ∧
  (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧ ∃ A ∈ C.𝒯 3, a = ∏ j ∈ A, C.θ 3 y j / C.θ 3 y i
def w726542 : Prop := ∀ (D : w063846) (C : D.v410370), ∃ q, 0 < q ∧ w274932 fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, w675108 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, w940399 D D q α ∧ w675108 ⟨V, h⟩ C (v159054 α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (w605271 ⟨V, h⟩ C (v159054 α y) → w605271 ⟨V, h⟩ C y)
def w368567 : Prop := ∀ (D : w063846) (C : D.v410370), ∃ Q, 0 < Q ∧ w274932 fun p V => ∀ h s y, w265173 V C Q s y → w605271 (p := p) ⟨V, h⟩ C y
def w337583 : Prop := ∀ (T : w534253) (m : T.w558391), T.w878729 → w274932 fun p V => w161820 m V p
def w978799 : Prop := ∀ (D : w063846), ∀ γ ∈ D.w499190 3, ∀ y ∈ D.X, v089970 γ y = y → γ = 1
def w929824 : Prop := w810138.F.w410957 → F.w406020 → F.w600746 → w978799 → w700457 → w028416 → w193179
def w260795 : Prop := w810138.F.w410957 → F.w600746 → F.w406020 → w930257 → w337583 → w021657 → w193571 → w907405 → w830746 → w992922 → w270291 → w193179 → w824585
def w740424 : Prop := H.w355539 → w240745 → w930257 → w830746 → w675701 → w992922 → w726542
def w294251 : Prop := w810138.F.w410957 → w042696 → w726542 → w368567
def w931785 : Prop := w810138.F.w410957 → F.w406020 → w978799 → w930257 → w337583 → w021657 → w193571 → w150369 → w785010 → w992922 → w188027 → w042696 → w193179 → w824585 → w368567 → ∀ S, w588762 S

end w581521.w701186
