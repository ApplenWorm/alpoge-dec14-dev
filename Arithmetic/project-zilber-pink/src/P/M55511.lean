import P.M61624
import P.M21020

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix NumberField
open L (w954675)
open w692049 (w962158)
open E (w870640 w767836)
open w209888 (w914793 w997872 w107230 v261831 v033979 w420888 v657442 w525304)
open w926680 (w871141)
open W (v699051)

section
variable {n n' : ℕ} (L : w148367 n) (L' : w148367 n') {K : Type} [Field K]
structure w288919 (T : Submodule K (w295602 n K)) where
  m : ℕ
  z : Fin m → w295602 n K
  π : Fin m → w427199 n K
  α : Fin m → w295602 n K →ₗ[K] K
  w571971 : Fin m → Fin m
  A : Fin m → Fin m → ℤ
  dec : ∀ y, y - ∑ i, π i *ᵥ y ∈ T ∧ ∀ i, π i *ᵥ y ∈ Submodule.span K {z i}
  w314679 : ∀ i, z i ≠ 0 ∧ π i *ᵥ z i = z i ∧ (∀ j, j ≠ i → π j *ᵥ z i = 0) ∧ ∀ s ∈ T, π i *ᵥ s = 0
  w648953 : ∀ s ∈ T, (∀ s' ∈ T, ad L K s *ᵥ s' = 0) ∧ ∀ i, ad L K s *ᵥ z i = α i s • z i ∧ α (w571971 i) s = -α i s
  inj : ∀ i j, (∀ s ∈ T, α i s = α j s) → i = j
  co : ∀ i, ad L K (z i) *ᵥ z (w571971 i) ∈ T ∧ A i i = 2 ∧ ∀ j, α j (ad L K (z i) *ᵥ z (w571971 i)) = A i j ∧ |A i j| ≤ n
def w943200 (e : w427199 n K) : Prop := e * e = e ∧ eᵀ * w825663 L K = w825663 L K * e ∧ (∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) ∧
  (∃ a, ad L K (e *ᵥ a) * e ≠ 0) ∧ ∀ V ≤ LinearMap.range e.mulVecLin, (∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V) →
    V = ⊥ ∨ V = LinearMap.range e.mulVecLin
def v071449 (e : w427199 n K) (e' : w427199 n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop := w943200 L e ∧ w943200 L' e' ∧ ψ * e = ψ ∧
  LinearMap.range ψ.mulVecLin = LinearMap.range e'.mulVecLin ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
variable {L} {T T' : Submodule K (w295602 n K)} (R : w288919 L T) (v : Val K)
def w288919.c (i : Fin R.m) : w295602 n K := ad L K (R.z i) *ᵥ R.z (R.w571971 i)
def w288919.w812906 (e : w427199 n K) : Prop := (∀ s ∈ T, ad L K s * e = e * ad L K s) ∧ (∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.w571971 i →
  ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0) ∧ 2 ≤ Module.finrank K ↥(LinearMap.range e.mulVecLin ⊓ T)
def w288919.w161820 (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := ∀ i y s, 0 ≤ s → v080436 v s (φ *ᵥ y) → v080436 v (b * s) (φ *ᵥ R.π i *ᵥ y)
def w288919.w892023 (e : w427199 n K) (φ : Matrix (Fin n') (Fin n) K) (b : ℝ) : Prop := (∀ i, e *ᵥ R.z i = R.z i → ∀ j k,
  v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.w571971 i)) k) ≤ b) ∧
  ∀ s ∈ T, ∀ r, 0 ≤ r → (∀ i, e *ᵥ R.z i = R.z i → v.ν (R.α i s) ≤ r) → v080436 v (b * r) (φ *ᵥ e *ᵥ s)
variable (L)
def Is (e : w427199 n K) (ψ : Matrix (Fin n') (Fin n) K) (𝒜 : Subgroup (GL (Fin n) K)) : Prop := 𝒜 ≤ w943703 L v 1 ⊓ v888293 {e} ∧
  ∀ g ∈ 𝒜, ∀ y s, v080436 v s (ψ *ᵥ y) → v080436 v s (ψ *ᵥ g.1 *ᵥ y)
def w565168 (c : ℕ) (e : w427199 n K) (ψ : Matrix (Fin n') (Fin n) K) (T : Submodule K (w295602 n K)) (a : w295602 n K) : Prop :=
  a ∈ T ∧ a ≠ 0 ∧ e *ᵥ a = a ∧ w873665 L c a ∧ ∀ σ : K ≃+* K, (∀ x, v.ν (σ x) = v.ν x) → e.map σ = e → ψ.map σ = ψ →
    (∀ s, σ ∘ s ∈ T ↔ s ∈ T) → σ ∘ a = a
variable {L} [CharZero K] (R' : w288919 L T')
structure w544874 (c : ℕ) (b : ℝ) (e : w427199 n K) (e' : w427199 n' K) (ψ : Matrix (Fin n') (Fin n) K) : Prop where
  ok : v364617 L v c b ∧ v364617 L' v c b
  w603763 : v071449 L L' e e' ψ ∧ R.w812906 e ∧ R'.w812906 e
  w236842 : w779333 v b e ∧ w779333 v b e' ∧ (∀ i, w779333 v b (R.π i)) ∧ (∀ i, w779333 v b (R'.π i)) ∧ R.w161820 v ψ b ∧ R'.w161820 v ψ b
structure w418446 (T' : Submodule K (w295602 n K)) (c : ℕ) (e : w427199 n K) (μ h x E F hw : w295602 n K) (B : Prop) : Prop where
  ty : w568236 L c e h x E F B
  mem : h ∈ T ∧ x ∈ T ∧ E ∈ Set.range R.z ∧ F ∈ Set.range R.z ∧ (x - e *ᵥ x = μ - e *ᵥ μ ∨ e *ᵥ x = x)
  w : hw ∈ T' ∧ e *ᵥ hw = hw ∧ hw ≠ 0 ∧ w873665 L c hw
variable (L) in
def w588642 (T : Submodule K (w295602 n K)) (c : ℕ) (e : w427199 n K) (ψ : Matrix (Fin n') (Fin n) K) (h hw : w295602 n K) (r : ℝ) : Prop :=
  (∀ i, w623087 v r (lo L hw i) (lo L h i) ∧ w623087 v r (lo L h i) (lo L hw i)) ∧ (∃ a, w565168 L v c e ψ T a) ∧
  ∀ 𝒜, Is L v e ψ 𝒜 → (w646443 L v h r).relIndex 𝒜 ≠ 0 ∧ (w646443 L v h r).relIndex 𝒜 ≤ (2 * c + 1) ^ n
end

def w374916 : Prop := ∀ n n' (L : w148367 n) (L' : w148367 n') (K : Type) [Field K] [CharZero K] T (R : w288919 L T) (e : w427199 n K) e' ψ,
  (w825663 L K).det ≠ 0 → (w825663 L' K).det ≠ 0 → v071449 L L' e e' ψ → R.w812906 e → (∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0) ∧
  (∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ w825663 L' K *ᵥ ψ *ᵥ b =
    q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace) ∧ (∀ s ∈ T, e *ᵥ s ∈ T) ∧ ∀ i, (e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0) ∧
    ((∀ s ∈ T, R.α i (e *ᵥ s) = 0) → ad L K (R.z i) * e = 0) ∧ (e *ᵥ R.z i = R.z i → e *ᵥ R.z (R.w571971 i) = R.z (R.w571971 i) ∧
      w873665 L 2 (R.c i) ∧ ∀ j, j ≠ i → j ≠ R.w571971 i → |R.A i j| ≤ 1)
def w335149 (P : ℕ → ℕ → ∀ {n n' : ℕ} {L : w148367 n} (_ : w148367 n') {K : Type} [Field K] [CharZero K] {T T' : Submodule K (w295602 n K)},
    w288919 L T → w288919 L T' → Val K → ℝ → w427199 n K → Matrix (Fin n') (Fin n) K → Prop) : Prop := ∀ n n', ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (L : w148367 n) (L' : w148367 n') (K : Type) [Field K] [CharZero K] T T' (R : w288919 L T) (R' : w288919 L T') (v : Val K) b e e' ψ,
    w544874 L' R v R' c b e e' ψ → P c C L' R R' v b e ψ
def w641763 : Prop := w335149 fun c C _ _ L _ _ _ _ T _ R _ v b e ψ => R.w892023 v e ψ (b ^ C) ∧ R.w892023 v e e (b ^ C) ∧
  ∀ a ∈ T, w873665 L c a → v080436 v (b ^ C) a
def w703898 : Prop := w335149 fun c C _ _ L _ _ _ _ T T' _ _ v b e ψ => ∀ i j, b ^ C < v.ν (ψ i j) → ∃ a r, w565168 L v c e ψ T a ∧ 0 < r ∧
  r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ let V := LinearMap.range e.mulVecLin
  let Q := fun a' => ∃ u u', w265173 L v c V a r u ∧ w265173 L v c V (-a) (b ^ C) u' ∧ a' = (u * u').1 *ᵥ a
  (∃ a' ∈ T', Q a') ∧ ∀ 𝒜, Is L v e ψ 𝒜 → ∀ g ∈ 𝒜, Q (g.1 *ᵥ a)
def w390190 : Prop := ∀ n, ∃ c₀, ∀ c, c₀ ≤ c → ∀ (L : w148367 n) (K : Type) [Field K] [CharZero K] T (R : w288919 L T) (e : w427199 n K) μ a,
  (w825663 L K).det ≠ 0 → w943200 L e → R.w812906 e → μ ∈ T → w873665 L 1 μ → e *ᵥ μ ≠ 0 → a ∈ T → a ≠ 0 → e *ᵥ a = a → w873665 L c a →
  ∃ h x E F B, w418446 R T c e μ h x E F h B ∧ ∀ i, ∀ y ∈ wt L a i, e *ᵥ y = y → (i = 0 → y ∈ wt L h 0) ∧ (i ≤ 0 → y ∈ lo L h 0)
def w316072 : Prop := w335149 fun c C _ _ L _ _ _ _ T T' R _ v b e ψ => ∀ μ ∈ T, w873665 L 1 μ → e *ᵥ μ ≠ 0 → ∀ i j, b ^ C < v.ν (ψ i j) →
  ∃ h x E F hw B r, w418446 R T' c e μ h x E F hw B ∧ 0 < r ∧ r ^ c * v.ν (ψ i j) ≤ b ^ C ∧ w588642 L v T c e ψ h hw r

structure v921748 (l : ℕ) [Fact l.Prime] extends Val ℂ where
  κ : ℚ_[l] →+* ℂ
  nm : ∀ a, ν (κ a) = ‖a‖
  iso : ∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → ∀ z, ν (σ z) = ν z
  fix : ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ a, σ (κ a) = κ a) → σ z = z) → z ∈ κ.range
  w391106 : ∀ (σ : ℂ ≃+* ℂ) (F : w870640), FiniteDimensional ℚ F → (∀ z ∈ F, ν (σ z) < 1 ↔ ν z < 1) →
    ∃ ρ : ℂ ≃+* ℂ, (∀ a, ρ (κ a) = κ a) ∧ ∀ z ∈ F, ρ z = σ z
def v921748.v821721 {l : ℕ} [Fact l.Prime] (v : v921748 l) (σ : ℂ ≃+* ℂ) : Prop := ∀ a, σ (v.κ a) = v.κ a
def w822690 (F : w870640) (σ τ : ℂ ≃+* ℂ) : Prop := ∀ z ∈ F, σ z = τ z
def w210422 : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (v921748 l) ∧ (∀ (v : Val ℂ) z, IsIntegral ℤ z → v.ν z ≤ 1) ∧
  ∀ (d a : ℕ) (z : ℂ), (minpoly ℚ z).natDegree ≤ d → IsIntegral ℤ ((l : ℂ) ^ (a + 1) * z) → ¬ IsIntegral ℤ ((l : ℂ) ^ a * z) →
    ∃ v : v921748 l, (l : ℝ) ^ (a + 1) ≤ v.ν z ^ (2 * d)
def w424224 : Prop := ∀ (F : w870640) [NumberField F] (ξ : F) (s : ℚ) (R : ℝ), ξ ≠ 0 → s ≠ 0 → (∀ τ : F →+* ℂ, ‖τ ξ‖ ≤ R) →
  (∀ (l : ℕ) [Fact l.Prime], ∃ v : v921748 l, ∏ τ : F →+* ℂ, v.ν (τ ξ) ≤ ‖(s : ℚ_[l])‖) → |(s : ℝ)| ≤ R ^ Module.finrank ℚ F
def w815190 : Prop := ∀ d, ∃ c : ℕ, ∀ (F : w870640) [NumberField F] (N : ℕ), Module.finrank ℚ F ≤ d → 0 < N →
  {χ : ℂ | χ ∈ F ∧ IsIntegral ℤ (N * χ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ χ‖ = 1}.encard ≤ (c * N.divisors.card ^ c : ℕ)
def w919769 : Prop := ∃ c : ℕ, ∀ f, ∃ F : w870640, FiniteDimensional ℚ F ∧ f ≤ Module.finrank ℚ F ∧
  (∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z) ∧ ∀ (l : ℕ) [Fact l.Prime] (v : v921748 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧
    ∀ σ, v.v821721 σ → ∃ τ ∈ s, w822690 F σ τ
def w164138 : Prop := ∀ d, ∃ c : ℕ, ∀ (F K : w870640) [NumberField F] [NumberField K] (S : Set ℂ) (H : ℕ), Module.finrank ℚ F ≤ d →
  F = IntermediateField.adjoin ℚ S → K ≤ F → (∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H) → (discr K).natAbs ≤ (H + 2) ^ c
def w447711 : Prop := ∀ d, ∃ c : ℕ, ∀ (F : w870640) [NumberField F] (q : ℕ) (𝓛 : Finset Nat.Primes) (a : Nat.Primes → ℕ)
  (v : ∀ l : Nat.Primes, v921748 l), Module.finrank ℚ F ≤ d → 0 < q → (∀ l ∈ 𝓛, ¬ l.1 ∣ q) → ∃ (π : ℂ) (m : ℕ), π ∈ F ∧ 0 < m ∧
    m ≤ (q + (discr F).natAbs + 2) ^ c ∧ m.Coprime q ∧ IsIntegral ℤ ((π - 1) / q) ∧ ∀ l (σ : ℂ ≃+* ℂ) (k : ℕ),
      (k = a l ∧ l ∈ 𝓛 ∧ ∃ ρ, (v l).v821721 ρ ∧ w822690 F σ ρ) ∨ (k = 0 ∧ ¬ (l ∈ 𝓛 ∧ ∃ ρ, (v l).v821721 ρ ∧ w822690 F σ ρ)) →
        (v l).ν m ≤ (v l).ν (σ π) * l.1 ^ k ∧ (v l).ν (σ π) * l.1 ^ k ≤ 1
def w749718 : Prop := ∀ k : ℕ, ∃ c : ℕ, ∀ N : ℕ, 0 < N → N.divisors.card ^ k ≤ c * N ∧ 2 ^ N.primeFactors.card ≤ N.divisors.card

def w789840 {a b : Type} (q : ℕ) (A : Matrix a b ℂ) : Prop := ∀ i, w914793 (((q : ℂ) • A) i)
def w650035 {a b : Type} (F : w870640) (A : Matrix a b ℂ) : Prop := ∀ i j, A i j ∈ F
structure w816339 {D : w063846} (x : w295602 D.n ℝ) {𝔱 : w508236 D.n} (δ : w427199 D.n ℚ) (R : w288919 D.L (v015092 𝔱)) (F : w870640) (q : ℕ) : Prop where
  pt : D.w668408 𝔱 x ∧ 0 < q ∧ Lie.w296332 F
  pr : ∀ i, R.π i ∈ Algebra.adjoin ℂ {w871141 δ} ∧ w789840 q (R.π i) ∧ w650035 F (R.π i) ∧ (∀ j, R.z i j ∈ F) ∧
    (R.π i).map star = R.π (R.w571971 i) ∧ ∀ σ : ℂ ≃+* ℂ, ∃ j, (R.π i).map σ = R.π j
  w779923 : ∀ c, ∀ a ∈ v015092 𝔱, w873665 D.L c a → star a = -a ∧ ∀ j, a j ∈ F
def w096297 : Prop := ∀ D : w063846, v699051 D → ∃ c : ℕ, ∀ y U t (E : ℕ) x 𝔱 δ, v261831 D y U t E x 𝔱 δ → ∃ (R : w288919 D.L (v015092 𝔱)) (q : ℕ),
  q ≤ (E + 2) ^ c ∧ w816339 x δ R (.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) q ∧ (minpoly ℚ δ).natDegree ≤ D.n ∧
    ∀ χ ∈ (minpoly ℚ δ).rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1
structure w227138 (D : w063846) (U 𝔱 : w508236 D.n) (t : w295602 D.n ℤ) (e ε : w427199 D.n ℂ) (μ : w295602 D.n ℂ) (w : GL (Fin D.n) ℂ) (q : ℕ) : Prop where
  fa : ε * ε = ε ∧ ε * e = e ∧ ε ∈ w481399 D.L ℂ ∧ ∀ ω ∈ w481399 D.L ℂ, ∃ z : ℂ, ε * ω = z • ε
  mu : μ ∈ v015092 𝔱 ∧ ε *ᵥ μ = μ ∧ w873665 D.L 1 μ ∧ e *ᵥ μ ≠ 0 ∧ μ - e *ᵥ μ ∈ v015092 (w525304 D U t) ∧ w525304 D U t ≤ 𝔱
  ww : w ∈ G D.L ℂ ∧ w.1 * e = e ∧ (∀ a ∈ v015092 𝔱, w ∈ v817048 a) ∧ 0 < q ∧ w789840 q w.1 ∧ w789840 q w⁻¹.1 ∧
    (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧ ∀ k ∈ G D.L ℂ, (k ∈ v888293 {e} → (∀ a ∈ v015092 (w525304 D U t), k ∈ v817048 a) → k ∈ v888293 {w.1}) ∧
      ∀ a, a ≠ 0 → e *ᵥ a = a → k ∈ v888293 {w.1} ⊓ v817048 a → k ∈ v888293 {e}
def w288868 : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y U t (B E q : ℕ) e x 𝔱 δ (R : w288919 D.L (v015092 𝔱)) F, w997872 D y U t B → w107230 D U e →
  v261831 D y U t E x 𝔱 δ → w816339 x δ R F q → R.w812906 e ∧ w650035 F e ∧ e.map star = e ∧ ∃ ε μ w q', q' ≤ (B + q + 2) ^ c ∧ w227138 D U 𝔱 t e ε μ w q'
def w600981 : Prop := ∀ D D' : w063846, ∃ (c : ℕ) (F₀ : w870640), FiniteDimensional ℚ F₀ ∧ (∀ z ∈ F₀, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F₀ ∧ star z = z) ∧
  ∀ y y' U U' β e e' ψ (N N' : ℕ), D.v970510 U y → D'.v970510 U' y' → v033979 ψ U U' β e e' → D.v699124 (v657442 D U) N → D'.v699124 (v657442 D' U') N' →
    v071449 D.L D'.L e e' ψ ∧ (∀ σ : ℂ ≃+* ℂ, w822690 F₀ σ (.refl ℂ) → e.map σ = e → ψ.map σ = ψ) ∧ ∀ T (R : w288919 D.L T), R.w812906 e →
      0 < c ∧ w789840 (c * N ^ 2) e ∧ w789840 (c * N' ^ 2) e'
end w581521.w608183
