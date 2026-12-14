import P.M55917
import P.M43593

set_option autoImplicit false
noncomputable section
namespace w581521.w306800
open Matrix Complex w063846
open w692049 (w793557 w277309 w962158 Eqv v080436 v558972 v155653 w137743 w269440 w555103)

variable {D : w063846} (C : D.v410370) {p n : ℕ} (v : w793557 p)
def w767388 (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = v558972 C v y ^ T.card) ∧
  ∀ i j (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (C.θ 3 y i / C.θ 3 y j - q) < ε
structure w528174 (r₀ : ℕ) (y : w295602 D.n ℝ) (γ : ℕ → w427199 D.n ℤ) (c E e : ℕ) (x : w295602 D.n ℝ) (w : ℕ → w473129 D.n) (𝔱 : w508236 D.n)
    (δ₀ δ : w427199 D.n ℚ) : Prop where
  tor : D.w668408 𝔱 x ∧ (∀ b, b ∈ 𝔱 ↔ ∀ a ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, w962158 N δ₀
  sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱
  w555095 : ∀ M, v080436 p M → w M ∈ D.w499190 3 ∧ ∀ M', v080436 p M' → M ∣ M' → w217210 M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, w962158 N δ) ∧ w962158 (p ^ E) (δ ^ e) ∧
    IsIntegral ℤ ((p : ℚ) ^ c • δ) ∧ ∀ M, v080436 p M → Eqv p M (w277309 (w M).1 * δ ^ e) (w277309 (γ M ^ (c * e) * (w M).1))
  one : ∀ j : ℕ, ∃ (d : ℕ) (A : w427199 D.n ℤ), d.Coprime (3 * r₀) ∧ let M := (3 * r₀) ^ (j + 1)
    (d : ℚ) • (w277309 (w M).1 * δ - w277309 (γ M ^ c * (w M).1)) = (M : ℚ) • w277309 A
  step : ∀ M, v080436 p M → v155653 C v E M y (v089970 (w M) x) ∧ v155653 C v E M (v089970 (w M) x) y
  fix : ∀ M, v080436 p M → ∀ a, w684624 a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
section
variable (D : w063846) (r₀ : ℕ) [Fact r₀.Prime]
def w873665 (h : w295602 D.n ℚ_[r₀]) : Prop :=
  ∃ s : Finset ℤ, Polynomial.aeval (ad D.L ℚ_[r₀] h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0
def w524132 (U₀ : w508236 D.n) : Prop := ∀ a : w295602 D.n ℚ_[r₀], (minpoly ℚ_[r₀] (ad D.L ℚ_[r₀] a)).Separable →
  (∀ x ∈ U₀, ad D.L ℚ_[r₀] a *ᵥ (fun i => (x i : ℚ_[r₀])) ∈
    Submodule.span ℚ_[r₀] ((fun (x : w295602 D.n ℚ) i => (x i : ℚ_[r₀])) '' (U₀ : Set (w295602 D.n ℚ)))) →
  ∃ h h', w873665 D r₀ h ∧ w873665 D r₀ h' ∧ ad D.L ℚ_[r₀] h *ᵥ a = 0 ∧
    (∀ b b', ad D.L ℚ_[r₀] h *ᵥ b = 0 → ad D.L ℚ_[r₀] h *ᵥ b' = 0 → ad D.L ℚ_[r₀] b *ᵥ b' = 0) ∧
    ∀ b, ad D.L ℚ_[r₀] a *ᵥ b = 0 ↔ ad D.L ℚ_[r₀] h' *ᵥ b = 0
def w943200 (y : w295602 D.n ℝ) : Prop := ∃ U₀, D.w668408 U₀ y ∧ w524132 D r₀ U₀
end
def w659548 : Prop := ∀ D U₀, Top.w488272 D U₀ → ∃ (r₀ : ℕ) (_ : Fact r₀.Prime), 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ w398963 U₀ → w943200 D r₀ y
def w799124 (r₀ : ℕ) (γ : ℕ → w427199 D.n ℤ) (t : w295602 D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : w295602 D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ a - a) i ∧
    (r₀ : ℤ) ^ (j + m) ∣ (γ (r₀ ^ (j + m)) *ᵥ b - b) i) → ∀ i, (r₀ : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def w804866 (S : w911996) : Prop := ∀ (D : w063846) σ y u U, (S.C D).w180751 σ y y u → D.w668408 U y → v743419 u U U
def w021439 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ (c c' : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : w793557 p) y γ, w943200 D r₀ y → w217210 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → w767388 (S.C D) v y → (S.C D).w180751 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ w137743 p (p ^ c') γ w δ
def w870567 (S : w911996) : Prop := w280036 → ∀ D, Top.w976102 D → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → ∃ c c' : ℕ, 0 < c ∧
  ∀ y k η U (t : w295602 D.n ℤ) (B : ℕ), w943200 D r₀ y → (S.C D).w231743 k y → (S.C D).v489348 k y η → D.w668408 U y → D.v699124 U B →
  (∀ i, |t i| ≤ B) → w684624 t ∈ U → (∀ a ∈ U, ad D.L ℚ (w684624 t) *ᵥ a = 0) →
  (∀ a ∈ U, (∀ a' ∈ U, ad D.L ℚ a *ᵥ a' = 0) → ∀ b, ad D.L ℚ (w684624 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ k₁ ≤ c' * Module.finrank ℚ k ∧ Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : w793557 p) γ, ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).w180751 v.σ y y γ → w217210 r₀ (γ r₀) 1 → w799124 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        w692049.Sub p E U t y x γ w 𝔱
def w917669 (S : w911996) : Prop := ∀ D y k, (S.C D).w231743 k y → ∀ l (v : w793557 l), ∃ (s : ℕ) (Z : Fin s → w295602 D.n ℂ) (g : w427199 D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (v337716 '' (w398963 (D.v804134 y) : Set (w295602 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ (A : w427199 D.n ℚ) (Q : MvPolynomial (Fin D.n × Fin D.n) ℂ),
    (∀ a, A *ᵥ a ∈ Submodule.span ℚ {b | ∃ x ∈ D.v804134 y, ∃ x' ∈ D.v804134 y, b = ad D.L ℚ x *ᵥ x'}) →
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).w180751 σ y y u → Filter.Tendsto (fun j => v.ν (MvPolynomial.eval
      (fun i => ((w277309 (u (l ^ j)) * A) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (fun i =>
      (g * (1 + (z - 1) • D.v132842 y + (z⁻¹ - 1) • D.pm y) * g⁻¹ * A.map (Rat.cast : ℚ → ℂ)) i.1 i.2) Q = 0

variable {l : ℕ} (H : w555103 n l) (Ψ : Set (Fin l → ℤ)) {R : Type} [CommRing R]
def w216463 (A : Subring R) : Submonoid (w427199 n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧
  u⁻¹.1 ∈ A ∧ g = H.w857491 lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def w875043 (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : w427199 n R) : Prop :=
  ∃ k ∈ w216463 H Ψ A, ∃ k' ∈ w216463 H Ψ A, b = k * H.w857491 μ ϖ * k'
def w564480 (A : Subring R) (ϖ : Rˣ) (lam : Fin l → ℤ) (k : w427199 n R) : Prop :=
  k ∈ w216463 H Ψ A ∧ H.w857491 (-lam) ϖ * k * H.w857491 lam ϖ ∈ w216463 H Ψ A
def Loc (Q : ∀ {n l : ℕ} (_ : w555103 n l) (_ : Set (Fin l → ℤ)) (_ : ℕ) (F : Type) [Field F], ValuationSubring F → Fˣ → Prop) :
    Prop := ∀ n l (H : w555103 n l) (Ψ : AddSubgroup (Fin l → ℤ)),
  (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨ H.wt i = 0) → (w825663 H.L ℚ).det ≠ 0 →
  (∀ f : Fin n → ℤ, (∀ i j k, H.L.c i k j ≠ 0 → f k = f i + f j) → ∃ lam, ∀ i, f i = H.wt i ⬝ᵥ lam) →
  ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
    IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
    Q H Ψ c F O ϖ
def w195121 : Prop := Loc fun H Ψ _ _ _ O ϖ => ∀ μ lam b, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → w875043 H Ψ O.toSubring μ ϖ b →
  w875043 H Ψ O.toSubring μ ϖ (H.w857491 (-lam) ϖ * b * H.w857491 lam ϖ) → ∃ μ' k₀ k k',
    (∃ w ∈ w216463 H Ψ O.toSubring, ∀ u, w * H.w857491 μ u = H.w857491 μ' u * w) ∧ w564480 H Ψ O.toSubring ϖ lam k₀ ∧
    w564480 H Ψ O.toSubring ϖ (lam + μ') k ∧ w564480 H Ψ O.toSubring ϖ lam k' ∧ b = k₀ * k * H.w857491 μ' ϖ * k'
def w810433 : Prop := Loc fun H Ψ c F _ O ϖ => ∀ lam k, w564480 H Ψ O.toSubring ϖ lam k → ∃ B : w427199 _ (Polynomial F),
  (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = k ∧ (B.map (Polynomial.eval 1)).IsDiag ∧
    w564480 H Ψ (Polynomial.mapRingHom O.subtype).range (Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ) lam B
def w035720 : Prop := ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → ∀ G : Subgroup (GL (Fin 2) (ZMod p)),
  (∀ g : GL (Fin 2) (ZMod p), g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : ZMod p, (h.1 - a • (1 : w427199 2 (ZMod p))).det ≠ 0) → G = ⊤

end w581521.w306800
