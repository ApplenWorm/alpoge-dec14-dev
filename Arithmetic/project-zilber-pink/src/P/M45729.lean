import P.M24435
import P.M52665
import P.M56061
import P.M93332

set_option autoImplicit false
noncomputable section
namespace w399838.Z
open w581521 w581521.Z w581521.H Matrix MvPolynomial Filter Topology Metric
open w810138.F (w340002 w071643 v343061)
open w810138.w250134 (w418758 Indep)
open w581521.w964983 (w379299 v376252)
open w581521.v783488 (w122178)
open w228282.w642562 (w958879 w909225)
open Module (finrank)
section
variable {s : ℕ} {κ K : Type} [Field K] (R : ℕ)
def w647678 (w : Fin s → K) (z : K) : Prop := ∃ Q : MvPolynomial (Option (Fin s)) ℤ, w418758 Q R (2 ^ R) ∧
  aeval (fun o : Option _ => o.elim z w) Q = 0 ∧ aeval (fun o : Option _ => o.elim z w) (pderiv none Q) ≠ 0
variable (η : κ → ℂ) (I : Fin s → κ)
def v930451 : Prop := AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, w647678 R (η ∘ I) (η j)
def w387077 (a b : MvPolynomial κ ℂ) (S : Set κ) (Q : Polynomial (MvPolynomial S ℂ)) : Prop := Q.Monic ∧
  ∀ y ∈ w249891 η, eval y b ≠ 0 → Q.eval₂ (eval fun j : S => y j) (eval y a / eval y b) = 0
def w013483 [Fintype κ] {ι : Type} (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (w779472 s → κ → ℂ) → w779472 s → ℂ) (m i e : ℕ) (C : ℝ), m + i + e ≤ R ∧ eval η h ≠ 0 ∧
    (∀ β w, w380327 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → v579169 A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, w380327 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0
end
def w335149 (P : ∀ {s : ℕ} {κ : Type} [Fintype κ], (κ → ℂ) → (Fin s → κ) → ℕ → Prop) : Prop :=
  ∀ (s : ℕ) (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ) (R : ℕ), w524132 R → Fintype.card κ ≤ R → v930451 R η I → P η I R

def w937554 : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (f : ℕ → ℕ) (R : ℕ), w524132 R → (∀ j, IsAlgebraic ℚ (x j)) → (∀ n, A 1 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card κ, ∃ (s : ℕ) (I : Fin s → κ) (η : κ → ℂ), v930451 (A 1 (f^[i] R)) η I ∧ x ∈ w249891 η ∧ Indep (x ∘ I) (f^[i + 1] R)
def w135584 : Prop := w335149 fun η I R => ∀ z : ℂ, w816339 ℂ R η z → w647678 (A 5 R) (η ∘ I) z
def w422527 : Prop := w335149 fun {s κ} _ η I R => ∀ (ι : Type) [Fintype ι] (π : ι → κ) (I' : Fin s → ι), π ∘ I' = I →
  ∀ x ∈ w249891 (η ∘ π), Indep (x ∘ I') (A 1 R) → ∃ y ∈ w249891 η, y ∘ π = x
def w512857 : Prop := w335149 fun η I R => ∀ x ∈ w249891 η, Indep (x ∘ I) (A 9 R) → Eqv w864701 R () x () η
def w675701 : Prop := w335149 fun η _ R => ∃ τ : ℂ ≃+* ℂ, (∀ a ∈ w340002, τ a = a) ∧ ∀ j, ‖τ (η j)‖ ≤ A 1 R
def w627434 : Prop := w335149 fun η _ R => w071643 w340002 η = Ideal.span {f ∈ w071643 w340002 η | v071449 (A 11 R) f}

def w430536 : Prop := w335149 fun η _ R => ∀ a b (C : ℝ), b ∉ w071643 w340002 η →
  (∀ y ∈ w249891 η, eval y b ≠ 0 → ‖eval y a / eval y b‖ ≤ C * (1 + ‖y‖) ^ R) →
  ∃ a' b', a'.totalDegree ≤ A 2 R ∧ b'.totalDegree ≤ A 2 R ∧ b' ∉ w071643 w340002 η ∧ a * b' - a' * b ∈ w071643 w340002 η
def w092298 : Prop := w335149 fun η _ R => ∀ a b S Q, a.totalDegree ≤ R → b.totalDegree ≤ R → w387077 η a b S Q →
  ∃ Q', w387077 η a b S Q' ∧ Q'.natDegree ≤ A 20 R ∧ ∀ i, (Q'.coeff i).totalDegree ≤ A 20 R
def w441755 : Prop := w335149 fun {_ κ} _ η _ R => ∀ (τ : Type) [Fintype τ] a b (g : τ → MvPolynomial κ ℂ) (S : τ → Set κ),
  Fintype.card τ ≤ R → a.totalDegree ≤ R → b.totalDegree ≤ R → a * b ∉ w071643 w340002 η →
  (∀ t, v071449 R (g t) ∧ ∃ Q, w387077 η (a * g t) b (S t) Q) → ∃ a' b', v071449 (A 40 R) a' ∧ v071449 (A 40 R) b' ∧ a' * b' ∉ w071643 w340002 η ∧
    ∀ t, ∃ Q, w387077 η (a' * g t) b' (S t) Q ∧ Q.natDegree ≤ A 40 R ∧ ∀ i, v071449 (A 40 R) (Q.coeff i)
def w064892 : Prop := ∀ (k : w870640) (σ : Type) [Fintype σ] (R : ℕ) (Q : Polynomial (MvPolynomial σ ℂ)) (v : AbsoluteValue k ℝ) (s : ℝ)
  (y : σ → k) (ω : k), w524132 R → Fintype.card σ ≤ R → (∀ z : ℂ, w123946 R z → z ∈ k) → Q.Monic → Q.natDegree ≤ R → (∀ i, v071449 R (Q.coeff i)) →
  0 ≤ s → (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → (∀ j, v (y j) ≤ 1) → Q.eval₂ (eval fun j => (y j : ℂ)) ω = 0 →
    v (R.factorial * ω) ≤ Real.exp (A 1 R * s)
def w819712 : Prop := ∀ (K κ : Type) [Field K] [CharZero K] [Fintype κ] (s R : ℕ) (δ : Fin s → Derivation ℚ K K) (e : κ → K) (I : Fin s → κ),
  w524132 R → Fintype.card κ ≤ R → w328453.v568754 δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) → (∀ j, w647678 R (e ∘ I) (e j)) → ∀ n ≤ R,
  let L := w328453.w046264 δ (Set.range e ∪ Set.range e⁻¹) n
  L.ncard ≤ A 1 R ∧ ∀ q ∈ L, ∃ a b : MvPolynomial κ ℤ, v071449 (A 1 R) a ∧ v071449 (A 1 R) b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
def w993617 : Prop := w335149 fun {_ κ} _ η I R => ∀ (ι : Type) [Fintype ι] (J : ι → κ) (k : w870640) [NumberField k] (y : κ → k),
  Fintype.card ι ≤ R → (∀ a, I a ∈ Set.range J) → (∃ c, η (J c) = 1) → w013483 R η I J → (fun j => (y j : ℂ)) ∈ w249891 η →
  Indep (y ∘ I) (A 70 R) → (∀ z : ℂ, w123946 (A 60 R) z → z ∈ k) → w958879 (fun c => (y (J c) : ℂ)) ≤ A 70 R * (w909225 k + finrank ℚ k)
def w346418 : Prop := w056784.H.w776904 (w299695.w731930 20) → w056784.H.w462379 → w135584 → w422527 → w430536 → w441755 → w064892 → w819712 → w993617

def w896348 : Prop := ∀ (ι : Type) (b : ι → ℂ) (i₀ : ι) (S : ℕ), Summable b → b i₀ ≠ 0 → ∑' i, ‖b i‖ ≤ S * ‖b i₀‖ →
  ∃ j, 0 < j ∧ j ≤ 8 * S ^ 2 ∧ ∑' i, b i ^ j ≠ 0
def w476390 : Prop := ∀ s N ρ (e : Fin ρ → w779472 s → ℂ) (z : w779472 s → w779472 N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ᶠ q in 𝓝 p, ∃ (ρ' : ℕ) (σ : v327689 s ρ ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    v778588 (w739279 s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) q ≠ 0
def w733540 : Prop := ∀ s i, ∃ m ≤ A 1 (s + i), ∀ (A : w779472 s → Fin s → w779472 s) (h : w779472 s → ℂ) (f : v327689 s i → w779472 s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    v778588 A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (v327689 s i) * v778588 (w739279 s) f p
def w216079 : Prop := ∀ (D : w063846) (c : w122178 D) U y₁, D.w496948 U y₁ → ∃ ρ ≤ A 1 D.n, ∃ g : Fin ρ → w427199 D.n ℂ,
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.v460018 U y₁, ∑ a, b a * D.w825404 (g a) x = 0) → b = 0) ∧ ∀ y₂ ∈ D.v460018 U y₁,
    ∀ s i ρ' (σ : v327689 s i ≃ Fin ρ ⊕ Fin ρ') P, ∃ C : ℝ, ∃ e ≤ A 2 (s + i + D.n), ∀ y ∈ D.v460018 U y₁, ∃ t, w379299 D t ∧ t * t = 1 ∧ t *ᵥ y₂ = y ∧
      ∀ z w A (x : ℝ), AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.v460018 U y₁) → 1 ≤ x →
        (∀ j, v579169 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₂ j) w x) → ‖v778588 A (w581994 c g P σ z) w‖ ^ 2 ≤ C * v376252 D y * x ^ e
section
variable {D : w063846} (C : D.v410370)
def w249888 (M M' : ℕ) (α : w427199 D.n ℚ) (u : (Fin (C.r M) → ℂ) × (Fin (C.r M') → ℂ)) : Prop :=
  ∃ x ∈ D.X, w810138.w478944 (C.θ M x) u.1 ∧ w810138.w478944 (C.θ M' (v481252 D α x)) u.2
structure w016176 (b M : ℕ) {a : ℕ} (𝒜 : Fin (a + 1) → w427199 D.n ℚ) : Prop where
  lv : w816164 M 𝒜 ∧ 𝒜 0 = 1
  sz : M + a + C.r M + C.r 3 + D.n ≤ b ∧ w123946 b (C.ζ M) ∧ w123946 b (C.ζ 3)
  w309973 : (∀ i, w671894 b (w249888 C M 3 (𝒜 i))) ∧ ∀ γ ∈ D.w499190 3, w671894 b (w249888 C M M (w430843 γ))
structure w328335 (c : w122178 D) (F : ℕ → ℕ) (R : ℕ) : Prop where
  sz : w524132 R ∧ D.n + C.r 3 ≤ R ∧ ∃ k ≤ R, ∀ i, D.w387038 3 k fun y => C.θ 3 y i
  con : ∀ y ∈ D.X, 1 ≤ R * (1 + ‖y‖) ^ R * v376252 D y ∧ ∃ γ ∈ D.w499190 3, w987572 D (C.θ 3) (C.𝒯 3) y * ‖v089970 γ y‖ ≤ R
  mul : ∃ e ≤ R, ∃ u : D.w499190 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ R ∧ ∀ y ∈ D.X, ∀ γ : D.w499190 3, v376252 D (v089970 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
  w467719 : ∃ v₁ ∈ c.Ω, ∃ ε > (0 : ℝ), ∃ e ≤ R, ∀ t r, w379299 D t → r = ε * w987572 D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) ^ e →
    ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖v343061 (C.θ 3) i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => v343061 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖v343061 (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => v343061 (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
  dep : ∀ m, ∃ q ≤ F (R + m), ∃ a > (0 : ℝ), 0 < q ∧ ∀ y ∈ D.X, ∃ α, w802580 D q α ∧
    a * w987572 D (C.θ 3) (C.𝒯 3) y ≤ w987572 D (C.θ 3) (C.𝒯 3) (v481252 D α y) ^ m
  fin : ∀ q, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → w427199 D.n ℚ), w016176 C (F (R + q)) M 𝒜 ∧
    ∀ α, w802580 D q α → ∃ i, ∃ δ ∈ D.w499190 3, α = w430843 δ * 𝒜 i
end
def w243905 (P : ∀ {D : w063846}, D.v410370 → w122178 D → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ (D : w063846) (C : D.v410370) c F R, w265480 F → w328335 C c F R → P C c F R
def w759934 : Prop := w243905 fun {D} C c F R => ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (B : ℝ), 0 < q ∧ q + e ≤ F^[3] (R + i + m) ∧ ∀ t, w379299 D t →
  ∃ (α : w427199 D.n ℚ) (i₀ : _), w802580 D q α ∧ (∀ j, ‖v343061 (C.θ 3) i₀ (v481252 D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : w779472 s → Fin s → w779472 s) (v : w779472 s → w779472 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, v579169 A i (fun w' => v343061 (C.θ 3) i₀ (v481252 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, v579169 A i (fun w' => v w' j - v₁ j) w x') ∧ w987572 D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ e
def w449556 : Prop := w243905 fun {D} C _ F R => ∀ p₁ ∈ D.X, ∀ (c₁ : _) (s X : ℕ) (I : Fin s → _), C.θ 3 p₁ c₁ ≠ 0 → ‖p₁‖ ≤ X →
  w328365 (v343061 (C.θ 3) c₁ p₁) I → ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ w071643 w340002 (v343061 (C.θ 3) c₁ p) = w071643 w340002 (v343061 (C.θ 3) c₁ p₁) ∧
    ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → w427199 D.n ℚ) (c₀ : _), w016176 C (F^[9] R) M 𝒜 ∧ C.θ M p c₀ ≠ 0 ∧
      w013483 (F^[9] (R + X)) (v066965 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def w061503 : Prop := w896348 → w476390 → w733540 → w216079 → w759934 → w449556

def w095298 (P : ∀ {D : w063846} (_ : D.v410370) (_ _ : ℕ) {a : ℕ}, (Fin (a + 1) → w427199 D.n ℚ) → Prop) : Prop :=
  ∀ (D : w063846) (C : D.v410370) b M a (𝒜 : Fin (a + 1) → w427199 D.n ℚ), w524132 b → w016176 C b M 𝒜 → P C b M 𝒜
def w788443 : Prop := w095298 fun {D} C b M _ 𝒜 => ∀ c₁, (w671894 (A 3 b) fun u => ∃ x ∈ D.X, C.θ 3 x c₁ ≠ 0 ∧ v343061 (C.θ 3) c₁ x = u) ∧
  ∀ p ∈ D.X, C.θ 3 p c₁ ≠ 0 → ∀ c₀ j, w816339 ℂ (A 7 b) (v343061 (C.θ 3) c₁ p) (v066965 C M 𝒜 c₀ p j)
def w670279 : Prop := w095298 fun {D} C b M _ _ => Ab (A 30 b) fun _ O => ∀ x ∈ D.X, ∀ γ ∈ D.w499190 3, ∀ c₀, ¬ w839332 C x O → C.θ M x c₀ ≠ 0 →
  C.θ M (v089970 γ x) c₀ ≠ 0 → (∀ i, v343061 (C.θ M) c₀ x i ∈ O ∧ O.valuation (v343061 (C.θ M) c₀ (v089970 γ x) i - v343061 (C.θ M) c₀ x i) < 1) → γ ∈ D.w499190 M
def w551620 : Prop := w095298 fun {D} C b M _ 𝒜 => ∀ y (k : w870640) [NumberField k] (r : ℝ), C.w231743 k y → w022940 C k y r → ∀ x ∈ D.X,
  w810138.w478944 (C.θ 3 y) (C.θ 3 x) → ∀ c₀, ∃ (k' : w870640) (_ : NumberField k'), (∀ j, v066965 C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, w123946 b z → z ∈ k') ∧
    w909225 k' + finrank ℚ k' ≤ (finrank ℚ k + 2) ^ A 33 b * (r + 1)
def w621237 : Prop := w243905 fun C _ F R => ∃ c ≤ v023688 (w733626 F) R, ∀ y (k : w870640) [NumberField k] (r : ℝ), C.w231743 k y → w022940 C k y r →
  C.v489348 k y ((finrank ℚ k + 2) ^ c * (r + 1))
def w395385 : Prop := w937554 → w135584 → w422527 → w512857 → w675701 → w993617 → w449556 → w788443 → w551620 → w621237
end w399838.Z
