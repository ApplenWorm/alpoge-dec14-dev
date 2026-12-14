import P.M28496
import P.M61201
import P.M83859
import P.M13913

set_option autoImplicit false
noncomputable section
namespace w581521.w441269
open Matrix Complex
open W (w039537 w093127 w137743 v699051 w997872)
open w926680 (w871141 w373212 w697109 w651324 w524132 w472791)
open LT.A (w509195 v921748)
open LT.M (w032377)
abbrev w559729 := IntermediateField ℚ ℂ

def w251936 : Prop := ∀ r (A : Matrix (Fin r) (Fin r) ℤ) (𝓜 : Set (w719592 r)), Lie.w661643 A → Aᵀ = A → 2 ≤ r → (∀ μ ∈ 𝓜, Lie.w301072 A μ) →
  (∃ μ ∈ 𝓜, μ ≠ 0) → ∃ (e : Fin r ≃ Fin r) (f : w719592 r → w719592 r), (∀ μ ∈ 𝓜, Lie.w464435 (A.submatrix e e) (μ ∘ e) (f μ)) ∧
    w189047 (A.submatrix e e) (f '' 𝓜)

section
variable (D : w063846) (J : w295602 D.n ℝ) (E : w559729) {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → ℂ) (ν : w509195 → ι → ℤ)
  (𝔪 : Submodule ℂ (w892880 ι)) (ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι)
structure w254209 : Prop where
  mem : J ∈ D.X ∧ Lie.w296332 E ∧ w943200 𝔪 ∧ ∀ p, h p ∈ E ∧ star (h p) = h p ∧ h p ≠ 0
  lie : ∀ x y, ρ (ad D.L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  w536605 : ∀ k, w853093 E (ρ (Pi.single k 1))
  w313531 : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x, (∀ σ : w509195, ρ (σ ∘ x) = 0) → x = 0
  ran : ∀ x, ρ x ∈ 𝔪
  lift : ∀ X ∈ 𝔪, ∃ x, ρ x = X ∧ ∀ σ : w509195, v921748 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0
  w375690 : ∀ (σ : w509195) x, ρ (ad D.L ℂ (σ.symm ∘ v337716 J) *ᵥ x) = σ.symm I • (ρ x * v201174 (ν σ) - v201174 (ν σ) * ρ x)
variable {D}
def w691908 (T : w892880 ι) (t : w427199 D.n ℚ) : Prop := ∀ x, ρ (w871141 t *ᵥ x) * T = T * ρ x
def w391106 (K K' : w892880 ι) : w295602 D.n ℂ →ₗ[ℂ] w892880 ι := LinearMap.mulLeft ℂ K' ∘ₗ LinearMap.mulRight ℂ K ∘ₗ ρ
variable {m : ℕ} (β : Matrix ι (Fin m) ℂ) (ϱ : Fin D.n → w427199 m ℚ) (ψ a : w427199 m ℚ) (z : w427199 m ℝ) (n : w509195 → ℤ)
def w987681 (X : w892880 ι) (c : w427199 m ℚ) : Prop := β * w871141 c = X * β
def w399938 (y : w295602 D.n ℝ) : w427199 m ℝ := (2 : ℝ) • ∑ k, y k • w093127 (ϱ k) + z
structure w558391 : Prop where
  w744206 : w254209 D J E h ν 𝔪 ρ ∧ ∀ C, w145145 𝔪 C → ∃ c : ℂ, C = c • 1
  fr : ∃ (K : w032377 E) (γ : Matrix (Fin m) ι ℂ) (α δ : ℂ), w853093 E β ∧ w853093 E γ ∧
    (∀ t u, β.map (K.s t) * γ.map (K.s u) = if t = u then 1 else 0) ∧ ∑ t, (γ * β).map (K.s t) = 1 ∧
    w871141 ψ = ∑ t, (βᴴ * diagonal (δ • h) * β).map (K.s t) ∧ w987681 β (α • 1) a ∧ α ∈ E ∧ δ ∈ E ∧ star α = -α ∧ star δ = -δ ∧
    (∀ σ τ : w509195, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧ ∀ (σ : w509195) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
  w687699 : ∀ k, w987681 β (ρ (Pi.single k 1)) (ϱ k)
  w847820 : ∀ σ : w509195, (∃ c : ℝ, β.map σ * z.map ofReal = (I * c) • β.map σ) ∧
    β.map σ * (w399938 ϱ z J).map ofReal = I • v201174 (fun p => 2 * n σ + 1 - 2 * ν σ p) * β.map σ
  w825663 : ∃ q : ℚ, 0 < q ∧ ∀ x, (w373212 ϱ x * w373212 ϱ x).trace = q * (x ⬝ᵥ w825663 D.L ℂ *ᵥ x)
end
def w317678 (P : ∀ (D : w063846) (_ : w295602 D.n ℝ) (_ : w559729) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (w509195 → ι → ℤ) →
    Submodule ℂ (w892880 ι) → (w295602 D.n ℂ →ₗ[ℂ] w892880 ι) → Prop) : Prop :=
  ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ, w254209 D J E h ν 𝔪 ρ → P D J E h ν 𝔪 ρ
def w309057 (P : ∀ (D : w063846) (_ : w295602 D.n ℝ) (_ : w559729) {ι : Type} [Fintype ι] [DecidableEq ι], (ι → ℂ) → (w509195 → ι → ℤ) →
    Submodule ℂ (w892880 ι) → (w295602 D.n ℂ →ₗ[ℂ] w892880 ι) → ∀ {m : ℕ}, Matrix ι (Fin m) ℂ → (Fin D.n → w427199 m ℚ) → w427199 m ℚ → w427199 m ℚ →
      w427199 m ℝ → (w509195 → ℤ) → Prop) : Prop := ∀ D J E (ι : Type) [Fintype ι] [DecidableEq ι] (h : ι → ℂ) ν 𝔪 ρ m
  (β : Matrix ι (Fin m) ℂ) ϱ ψ a z n, w558391 J E h ν 𝔪 ρ β ϱ ψ a z n → P D J E h ν 𝔪 ρ β ϱ ψ a z n

def w167015 : Prop := ∀ (D : w063846) J E r A (P : Lie.w290982 D.L J E (r := r) A ⊤) ϖ s col (n : w509195 → ℤ), J ∈ D.X → Lie.w296332 E → P.v359527 →
  w977970 A ϖ s col → (∀ σ τ : w509195, ((∀ x ∈ E, τ x = σ x) → n τ = n σ) ∧ ((∀ x ∈ E, τ x = star (σ x)) → n τ = -n σ - 1)) →
  ∃ η : Fin r → ℝ, (∀ i, (η i : ℂ) ∈ E ∧ 0 < η i * (-1) ^ P.μ (.refl ℂ) i) ∧ ∃ ρ m β ϱ ψ a z,
    w558391 (m := m) J E (fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) (fun σ p => p.1 ⬝ᵥ P.μ σ) (v817012 A ϖ s col Finset.univ) ρ β ϱ ψ a z n
def w258227 : Prop := w317678 fun D _ E _ _ _ h _ 𝔪 ρ => (∀ X ∈ 𝔪, w853093 E X → (∃ x, ρ x = X ∧ (∀ k, x k ∈ E) ∧
      ∀ σ : w509195, v921748 E σ (.refl ℂ) ∨ ρ (σ ∘ x) = 0) ∧ (Xᴴ * diagonal h + diagonal h * X = 0 → ∃ x, ρ (v337716 (w729349 x)) = X)) ∧
  (∀ ω ∈ w137743 D, ∃ f ∈ E, star f = f ∧ ∀ x, ρ (w871141 ω *ᵥ x) = f • ρ x) ∧
  ∀ f ∈ E, star f = f → ∃ ω ∈ w137743 D, ∀ x, ρ (w871141 ω *ᵥ x) = f • ρ x
def w602770 : Prop := w317678 fun D J E _ _ _ h ν 𝔪 ρ => (∀ K K', w022185 E h ν 𝔪 K K' → w254209 D J E h ν 𝔪 (w391106 ρ K K')) ∧
  ∀ (w123794 : Fin 2 → _) (U : Fin 2 → _) K K', (∀ i, v080436 E h ν 𝔪 (w123794 i) (U i)) → w022185 E h ν 𝔪 K K' → w934137 ν 𝔪 U K K' → v699051 D → w524132 D → w472791 D →
    ∃ t, w926680.v468098 D J t ∧ w691908 ρ (w514042 (U 0)) (t 0) ∧ w691908 (w391106 ρ K K') (w514042 (U 1)) (t 1)
def w456900 : Prop := w317678 fun D J E _ _ _ h ν 𝔪 ρ => ∀ w123794 U t, v080436 E h ν 𝔪 w123794 U → w691908 ρ (w514042 U) t → D.v463352 D t → w039537 t J = J → w524132 D →
  ∃ H φ c J', w651324 D t H φ c ∧ w039537 φ J' + c = J ∧ w524132 H ∧ w472791 H ∧ w254209 H J' E h ν w123794 (ρ ∘ₗ (w871141 φ).mulVecLin)
def w316329 : Prop := w309057 fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n =>
  (∀ K K', w022185 E h ν 𝔪 K K' → w558391 J E h ν 𝔪 (w391106 ρ K K') (K' * β) ϱ ψ a z n) ∧ (∀ X, w853093 E X → ∃ c, w987681 β X c) ∧
  (∀ i j, ϱ i * ϱ j - ϱ j * ϱ i = ∑ k, (D.L.c i k j : ℚ) • ϱ k ∧ (ϱ i)ᵀ * ψ + ψ * ϱ i = 0 ∧ a * ϱ i = ϱ i * a) ∧
  (ψᵀ = -ψ ∧ ψ.det ≠ 0 ∧ aᵀ * ψ + ψ * a = 0 ∧ Irreducible (minpoly ℚ a) ∧ zᵀ * w093127 ψ + w093127 ψ * z = 0 ∧
    z ∈ Algebra.adjoin ℝ {w093127 a} ∧ ∃ ω ∈ w137743 D, (∀ i, ∑ k, ω k i • ϱ k = a * a * ϱ i) ∧ w137743 D ⊆ Algebra.adjoin ℚ {ω}) ∧ a ≠ 0 ∧
  (∀ c : w427199 m ℚ, c * a = a * c → (∀ i, c * ϱ i = ϱ i * c) → c ∈ Algebra.adjoin ℚ {a}) ∧
  (w093127 ψ * NormedSpace.exp ((Real.pi / 2) • w399938 ϱ z J)).PosDef
def w395064 : Prop := w309057 fun D J E _ _ _ h ν 𝔪 ρ m β ϱ ψ a z n => ∀ w123794 U t e (N N' : ℕ), v080436 E h ν 𝔪 w123794 U → w691908 ρ (w514042 U) t →
  D.v463352 D t → w039537 t J = J → w987681 β (v424999 U) e → (∀ C, (∀ X ∈ 𝔪, X * v424999 U = v424999 U * X → C * X = X * C) → C * v424999 U = v424999 U * C) →
  (∀ σ, ∀ p ∈ U, ν σ p = n σ ∨ ν σ p = n σ + 1) → (∀ X ∈ w123794, (X * X * v424999 U).trace * N' = (X * X).trace * N) →
  (e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a ∧ ∀ x, t *ᵥ x = x ↔ (∑ k, x k • ϱ k) * e = e * ∑ k, x k • ϱ k) ∧
  (∀ c : w427199 m ℚ, c * a = a * c → (∀ x, t *ᵥ x = x → c * ∑ k, x k • ϱ k = (∑ k, x k • ϱ k) * c) → c * e = e * c) ∧
  ∀ y ∈ D.X, w039537 t y = y → (w399938 ϱ z y ^ 2 * w093127 e = -w093127 e ∧ ∀ v, w093127 e *ᵥ v = v → v ≠ 0 → 0 < v ⬝ᵥ (w093127 ψ * w399938 ϱ z y) *ᵥ v) ∧
    ∀ v ∈ D.pp y, w039537 t v = v → ((∑ k, v k • w093127 (ϱ k)) ^ 2 * w093127 e).trace * N' = ((∑ k, v k • w093127 (ϱ k)) ^ 2).trace * N
def w802107 : Prop := w309057 fun D _ E _ _ _ h ν 𝔪 ρ m β ϱ _ a _ _ => ∀ U K K' (t : Fin 2 → w427199 D.n ℚ) (e : Fin 2 → w427199 m ℚ),
  w022185 E h ν 𝔪 K K' → w230289 U K' → w691908 ρ (w514042 (U 0)) (t 0) → w691908 (w391106 ρ K K') (w514042 (U 1)) (t 1) → w987681 β (v424999 (U 0)) (e 0) →
  w987681 (K' * β) (v424999 (U 1)) (e 1) → ((e 0).rank = (e 1).rank ∧ (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree) ∧
  ∃ p ∈ Algebra.adjoin ℝ {w093127 a}, p ≠ 0 ∧ p * p = p ∧ ∀ (g : Fin 2 → w427199 D.n ℝ) (A : Fin 2 → w427199 m ℝ),
    (∀ i, g i ∈ w997872 D ∧ g i * w093127 (t i) = w093127 (t i) * g i ∧ IsUnit (A i) ∧ A i * w093127 a = w093127 a * A i ∧
      ∀ j, A i * w093127 (ϱ j) = (∑ l, g i l j • w093127 (ϱ l)) * A i) →
    (w093127 (e 0) * p).rank ≤ (w093127 (e 1) * (A 1)⁻¹ * A 0 * w093127 (e 0) * p).rank + 2
def w460411 : Prop := w309057 fun D J E _ _ _ h ν _ ρ _ β ϱ ψ a _ _ => ∀ (H H' : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ)
  (φ' : Matrix (Fin D.n) (Fin H'.n) ℚ) J' w196975 w123794 w389179 U U' e, w254209 H J' E h ν w123794 (ρ ∘ₗ (w871141 φ).mulVecLin) →
  w254209 H' w196975 E h ν w389179 (ρ ∘ₗ (w871141 φ').mulVecLin) → w265173 h ν w123794 w389179 U U' → w987681 β (v424999 U) e →
  ∃ e', e' * e = e' ∧ (∀ b ∈ w697109 ϱ a φ, b * w871141 e' = w871141 e' * b) ∧ w926680.w055914 ϱ ψ a J φ' e'
def w832092 : Prop := ∀ D, v699051 D → w524132 D → w472791 D → ∃ y t m ϱ ψ a z e, w926680.w704127 (D := D) (m := m) ϱ ψ a y z t e ∧
  (w093127 ψ * NormedSpace.exp ((Real.pi / 2) • w399938 ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ y ∈ D.X, w039537 (t i) y = y →
    ∀ v ∈ D.pp y, w039537 (t i) v = v → ((∑ k, v k • w093127 (ϱ k)) ^ 2 * w093127 (e i)).trace = q * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v)
def w672438 : Prop := Lie.w042696 → w251936 → w249175 → w825550 → w600981 → w167015 → w602770 → w456900 → w316329 → w395064 → w802107 → w460411 → w832092
theorem v117186 (h : w832092) : w926680.w356848 := fun D a b c =>
  let ⟨y, t, m, ϱ, ψ, a, z, e, d, _⟩ := h D a b c
  ⟨y, t, m, ϱ, ψ, a, z, e, d⟩

end w581521.w441269
