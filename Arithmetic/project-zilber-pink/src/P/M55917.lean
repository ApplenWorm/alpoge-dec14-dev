import P.M75164

set_option autoImplicit false
noncomputable section
namespace w581521.w692049
open Matrix Complex w063846

structure w793557 (p : ℕ) where
  ν : AbsoluteValue ℂ ℝ
  σ : ℂ ≃+* ℂ
  w173738 : IsNonarchimedean ν
  hp : p.Prime ∧ ν p = (p : ℝ)⁻¹
  fr : ∀ a, ν (σ a) = ν a ∧ (ν a ≤ 1 → ν (σ a - a ^ p) < 1)
variable {D : w063846} (C : D.v410370) {p n : ℕ} (v : w793557 p)
def w343542 (α : w427199 n ℚ) : w427199 n ℝ := α.map Rat.cast
def w277309 (A : w427199 n ℤ) : w427199 n ℚ := A.map Int.cast
def w962158 (N : ℕ) (α : w427199 n ℚ) : Prop := 0 < N ∧ α.det ≠ 0 ∧ ∃ A B, w277309 A = (N : ℚ) • α ∧ w277309 B = (N : ℚ) • α⁻¹
def Eqv (p M : ℕ) (α β : w427199 n ℚ) : Prop := ∃ (j : ℕ) (A : w427199 n ℤ), (p : ℚ) ^ j • (α - β) = (M : ℚ) • w277309 A
def v080436 (p M : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M.Coprime p
def v558972 (y : w295602 D.n ℝ) : ℝ := ⨆ i, v.ν (C.θ 3 y i)
def w767388 (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ (∃ T ∈ C.𝒯 3, v.ν (∏ i ∈ T, C.θ 3 y i) = v558972 C v y ^ T.card) ∧
  ∀ τ : ℂ ≃+* ℂ, (∀ a, v.ν (τ a) = v.ν a) → ∀ i j, τ (C.θ 3 y i / C.θ 3 y j) = C.θ 3 y i / C.θ 3 y j
def w042895 (M κ : ℕ) (f : w295602 D.n ℝ → ℂ) : Prop := f ∈ D.w414667 ∧ (∀ y ∈ D.X, v.ν (f y) ≤ v558972 C v y ^ κ) ∧
  ∀ γ ∈ D.w499190 M, ∀ y ∈ D.X, ∀ s : ℂ, C.θ 3 (v089970 γ y) = s • C.θ 3 y → f (v089970 γ y) = s ^ κ * f y
def v166931 (D : w063846) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) (m : ℕ) : Prop :=
  Asymptotics.IsBigO (nhdsWithin y D.X) f fun x => ‖x - y‖ ^ m
def v155653 (E M : ℕ) (y₀ y₁ : w295602 D.n ℝ) : Prop := ∀ κ m f, w042895 C v M κ f → v166931 D f y₀ m → ∃ (α : w427199 D.n ℚ) (j : ℕ),
  D.Hom D α ∧ p ^ j ≤ E ∧ w962158 (p ^ j) α ∧ Eqv p M α 1 ∧
    v.ν (f (w343542 α *ᵥ y₁)) ≤ v558972 C v (w343542 α *ᵥ y₁) ^ κ * (p : ℝ) ^ ((E * κ : ℝ) - m / E)
structure w528174 (y : w295602 D.n ℝ) (γ : ℕ → w427199 D.n ℤ) (c E e : ℕ) (x : w295602 D.n ℝ) (w : ℕ → w473129 D.n) (𝔱 : w508236 D.n)
    (δ₀ δ : w427199 D.n ℚ) : Prop where
  tor : D.w668408 𝔱 x ∧ (∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧ ∀ a, a ∈ 𝔱 ↔ δ₀ *ᵥ a = a
  reg : D.Hom D δ₀ ∧ ∃ N ≤ E, w962158 N δ₀
  w555095 : ∀ M, v080436 p M → w M ∈ D.w499190 3 ∧ ∀ M', v080436 p M' → M ∣ M' → w217210 M (w M).1 (w M').1
  frob : 0 < e ∧ e ≤ E ∧ D.Hom D δ ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧ (∃ N ≤ E, w962158 N δ) ∧ w962158 (p ^ E) (δ ^ e) ∧
    ∀ M, v080436 p M → Eqv p M (w277309 (w M).1 * δ ^ e) (w277309 (γ M ^ (c * e) * (w M).1))
  step : ∀ M, v080436 p M → v155653 C v E M y (v089970 (w M) x) ∧ v155653 C v E M (v089970 (w M) x) y
  fix : ∀ M, v080436 p M → ∀ a, w684624 a ∈ 𝔱 → ∀ i, (M : ℤ) ∣ (γ M *ᵥ (w M).1 *ᵥ a - (w M).1 *ᵥ a) i
def Sub (p E : ℕ) (U : w508236 D.n) (t : w295602 D.n ℤ) (y x : w295602 D.n ℝ) (γ : ℕ → w427199 D.n ℤ) (w : ℕ → w473129 D.n) (𝔱 : w508236 D.n) : Prop :=
  x ∈ D.v460018 U y ∧ 𝔱 ≤ U ∧ (∀ M, v080436 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, w277309 (w M).1 *ᵥ a ∈ U) ∧
  ∀ (N : ℕ) (g : w427199 D.n ℚ), v080436 p N → D.Hom D g → g *ᵥ w684624 t = w684624 t → w962158 N g → (∃ A, w277309 (γ (N ^ 2)) * g = g * w277309 A) →
    Set.encard {Λ : Set (w427199 D.n ℚ) | ∃ (s : w427199 D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ w962158 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : w427199 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * w277309 (w (N ^ 2))⁻¹.1 * g * w277309 A}} ≤ E
def w799124 (γ : ℕ → w427199 D.n ℤ) (t : w295602 D.n ℤ) : Prop := ∃ m : ℕ, ∀ a b : w295602 D.n ℤ, ∀ j : ℕ, ad D.L ℤ t *ᵥ a = 0 →
  ad D.L ℤ t *ᵥ b = 0 → (∀ i, (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ a - a) i ∧ (3 : ℤ) ^ (j + m) ∣ (γ (3 ^ (j + m)) *ᵥ b - b) i) →
    ∀ i, (3 : ℤ) ^ j ∣ (ad D.L ℤ a *ᵥ b) i
def w137743 (p E : ℕ) (γ : ℕ → w427199 D.n ℤ) (w : ℕ → w473129 D.n) (δ : w427199 D.n ℚ) : Prop :=
  (w280036 → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, w962158 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧
  ∀ (N : ℕ) (g : w427199 D.n ℚ), v080436 p N → D.Hom D g → w962158 N g → (∃ A, w277309 (γ (N ^ 2)) * g = g * w277309 A) →
    Set.encard {Λ : Set (w427199 D.n ℚ) | ∃ s ∈ Algebra.adjoin ℚ {δ}, ∃ d : ℕ, D.Hom D s ∧ d.Coprime N ∧ w962158 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : w427199 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * w277309 (w (N ^ 2))⁻¹.1 * g * w277309 A}} ≤ E
def w269440 (c p : ℕ) : ℕ := c * p ^ c * ∏ i ∈ Finset.Icc 1 c, (p ^ i - 1) ^ c
def w021439 (P : w063846 → Prop) (S : w911996) : Prop := ∀ D, P D → ∃ (c : ℕ) (ζ : ℂ), 0 < c ∧ IsAlgebraic ℚ ζ ∧
  ∀ p (v : w793557 p) y γ, c < p → v.σ ζ = ζ → w767388 (S.C D) v y → (S.C D).w180751 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ w137743 p (p ^ c) γ w δ
def w870567 (P : w063846 → Prop) (S : w911996) : Prop := w280036 → ∀ D, P D → ∃ c : ℕ, 0 < c ∧ ∀ y k η U (t : w295602 D.n ℤ) (B : ℕ), (S.C D).w231743 k y →
  (S.C D).v489348 k y η → D.w668408 U y → D.v699124 U B → (∀ i, |t i| ≤ B) → w684624 t ∈ U → (∀ a ∈ U, ad D.L ℚ (w684624 t) *ᵥ a = 0) →
  (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c ∧ Module.finrank ℚ k₁ ≤ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr k₁ → q ∣ r) ∧
    ∀ p (v : w793557 p) γ, ¬ p ∣ r → (∀ a ∈ k ⊔ k₁, v.σ a = a) → (S.C D).w180751 v.σ y y γ → w799124 γ t →
      ∃ E e x w 𝔱 δ₀ δ, w528174 (S.C D) v y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ w269440 c p ∧ (E : ℝ) ≤ (X + p) ^ c ∧ Sub p E U t y x γ w 𝔱
def w917669 (S : w911996) : Prop := ∀ D y k, (S.C D).w231743 k y → ∀ l (v : w793557 l), ∃ (s : ℕ) (Z : Fin s → w295602 D.n ℂ) (g : w427199 D.n ℂ),
  (∀ i, Z i ∈ Submodule.span ℂ (v337716 '' (w398963 (D.v804134 y) : Set (w295602 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
  g = (List.ofFn fun i => D.e2 (Z i)).prod ∧ ∀ Q : MvPolynomial (Fin D.n × Fin D.n) ℂ,
    (∀ σ u, (∀ a ∈ k, σ a = a) → (S.C D).w180751 σ y y u → Filter.Tendsto
      (fun j => v.ν (MvPolynomial.eval (fun i => (u (l ^ j) i.1 i.2 : ℂ)) Q)) Filter.atTop (nhds 0)) →
    ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval
      (fun i => (g * (1 + (z - 1) • D.v132842 y + (z⁻¹ - 1) • D.pm y) * g⁻¹) i.1 i.2) Q = 0

structure w555103 (n l : ℕ) where
  L : w148367 n
  wt : Fin n → Fin l → ℤ
  w779923 : ∀ i j k, L.c i k j ≠ 0 → wt k = wt i + wt j
  one : ∀ i j, wt i = wt j → wt i ≠ 0 → i = j
  w506135 : ∀ i j, wt i = 0 → ad L ℤ (Pi.single i 1) *ᵥ Pi.single j 1 ∈ Submodule.span ℤ {Pi.single j (1 : ℤ)}
variable {l : ℕ} (H : w555103 n l) {R : Type} [CommRing R]
def w555103.w857491 (lam : Fin l → ℤ) (ϖ : Rˣ) : w427199 n R := diagonal fun i => ((ϖ ^ (H.wt i ⬝ᵥ lam) : Rˣ) : R)
def w555103.K (A : Subring R) : Submonoid (w427199 n R) := Submonoid.closure {g | (∃ (lam : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧
  g = H.w857491 lam u) ∨ ∃ i, H.wt i ≠ 0 ∧ ∃ a ∈ A, ∃ h, 2 * h = 1 ∧
    g = 1 + a • ad H.L R (Pi.single i 1) + (h * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2}
def w555103.w875043 (A : Subring R) (μ : Fin l → ℤ) (ϖ : Rˣ) (b : w427199 n R) : Prop :=
  ∃ k ∈ H.K A, ∃ k' ∈ H.K A, b = k * H.w857491 μ ϖ * k'
def w188776 : Prop := ∀ n l (H : w555103 n l) (μ : Fin l → ℤ), (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → (∀ i, ad H.L ℤ (Pi.single i 1) ^ 3 = 0 ∨
    H.wt i = 0) → (w825663 H.L ℚ).det ≠ 0 → ∃ c : ℕ, ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ) (hϖ : ϖ.1 ∈ O),
  IsLocalRing.maximalIdeal O = Ideal.span {⟨ϖ.1, hϖ⟩} → IsNoetherianRing O → IsUnit (c.factorial : O) →
  ∀ lam b, H.w875043 O.toSubring μ ϖ b → H.w875043 O.toSubring μ ϖ (H.w857491 (-lam) ϖ * b * H.w857491 lam ϖ) →
    ∃ B : w427199 n (Polynomial F), (∀ i j, (B i j).natDegree ≤ c) ∧ B.map (Polynomial.eval 0) = b ∧
      (B.map (Polynomial.eval 1)).IsDiag ∧ let A := (Polynomial.mapRingHom O.subtype).range
      let π := Units.map (Polynomial.C : F →+* Polynomial F).toMonoidHom ϖ
      H.w875043 A μ π B ∧ H.w875043 A μ π (H.w857491 (-lam) π * B * H.w857491 lam π)

end w581521.w692049
