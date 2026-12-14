import P.M07519

set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open MvPolynomial Matrix
open w810138.F (v556251 w989219 dim w357546 v827334 v807956 w174506 w704162 w348426)

section
variable {A : Type}
def v594145 (V : Set (A → ℂ)) (Z : Set A) (m : ℕ) : Prop := ∀ f : Fin (m + 1) → A → ℂ, (∀ i, f i ∈ V) →
  ∃ a : Fin (m + 1) → ℂ, a ≠ 0 ∧ ∀ y ∈ Z, ∑ i, a i * f i y = 0
def w112245 (V : Set (A → ℂ)) (Z : Set A) (m : ℕ) : Prop := ∃ f : Fin m → A → ℂ, (∀ i, f i ∈ V) ∧
  ∀ a : Fin m → ℂ, (∀ y ∈ Z, ∑ i, a i * f i y = 0) → a = 0
def v593690 (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (e δ : ℕ) : Prop := ∀ k, v594145 (𝓕 k) Z (δ * (k + 1) ^ e)
structure w265480 (𝓕 : ℕ → Set (A → ℂ)) : Prop where
  w220534 : ∀ c : ℂ, (fun _ => c) ∈ 𝓕 0
  zero : ∀ k, 0 ∈ 𝓕 k
  add : ∀ k, ∀ f ∈ 𝓕 k, ∀ g ∈ 𝓕 k, f + g ∈ 𝓕 k
  mul : ∀ j k, ∀ f ∈ 𝓕 j, ∀ g ∈ 𝓕 k, f * g ∈ 𝓕 (j + k)
structure w512839 {κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒯 : Finset (Finset κ)) (𝓕 : ℕ → Set (A → ℂ)) (k₀ : ℕ) : Prop where
  w779923 : w265480 𝓕
  w457948 : v827334 X θ 𝒯 ∧ 0 < k₀ ∧ ∀ i, (θ · i) ∈ 𝓕 k₀
  full : ∀ j, ∀ f ∈ 𝓕 (k₀ * j), ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ X, f y = eval (θ y) P
def w669487 (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) : Prop := Z.Nonempty ∧ ∀ j k, ∀ f ∈ 𝓕 j, ∀ g ∈ 𝓕 k, (∀ y ∈ Z, f y * g y = 0) →
  (∀ y ∈ Z, f y = 0) ∨ ∀ y ∈ Z, g y = 0
def w151012 {ι : Type} (Z : Set A) (s : A → ι → ℂ) : Prop := ∀ j (P : MvPolynomial ι ℂ), P.IsHomogeneous j →
  (∀ y ∈ Z, eval (s y) P = 0) → P = 0
end
def w944105 (P : ∀ {A κ : Type}, Set A → (A → κ → ℂ) → (ℕ → Set (A → ℂ)) → ℕ → Prop) : Prop :=
  ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 𝓕 k₀, w512839 X θ 𝒯 𝓕 k₀ → P X θ 𝓕 k₀

def w556611 : Prop := ∀ (κ : Type) [Fintype κ] (P Q : Ideal (MvPolynomial κ ℂ)) (f : MvPolynomial κ ℂ), P.IsPrime →
  Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes → w348426 P ≤ w348426 Q + 1
def w602770 : Prop := ∀ (A : Type) (𝓕 : ℕ → Set (A → ℂ)) (Z Z' : Set A) (f s : A → ℂ) (w w₀ e δ : ℕ), w265480 𝓕 → Z' ⊆ Z → 0 < w → 0 < w₀ →
  f ∈ 𝓕 w → s ∈ 𝓕 w₀ → (∀ y ∈ Z', f y = 0) → (∀ k, ∀ g ∈ 𝓕 k, ((∀ y ∈ Z, f y * g y = 0) → ∀ y ∈ Z, g y = 0) ∧
    ((∀ y ∈ Z', s y * g y = 0) → ∀ y ∈ Z', g y = 0)) → (v593690 𝓕 Z (e + 1) δ → v593690 𝓕 Z' e (δ * (w * w₀ + 1) ^ (e + 1))) ∧
      (v593690 𝓕 Z 0 δ → Z' = ∅)
def w584708 : Prop := w944105 fun X θ 𝓕 _ => ∀ Z (T : Set _) (w w₀ δ e : ℕ), w989219 X (w357546 θ) Z → v593690 𝓕 Z (dim X (w357546 θ) Z) δ → T ⊆ 𝓕 w →
  0 < w → 0 < w₀ → (∀ y ∈ X, ∃ s ∈ 𝓕 w₀, s y ≠ 0) → v593690 𝓕 (⋃₀ {W | dim X (w357546 θ) W = e ∧ Maximal (fun W => w989219 X (w357546 θ) W ∧
    W ⊆ {y ∈ Z | ∀ f ∈ T, f y = 0}) W}) e (δ * (w * w₀ + 1) ^ dim X (w357546 θ) Z ^ 2)
def w760297 : Prop := w944105 fun X θ 𝓕 _ => ∀ (N : ℕ) (W : Fin N → Set _), (∀ i, w989219 X (w357546 θ) (W i)) → (∀ i j, W i ⊆ W j → i = j) →
  ∃ C, ∀ k (m : Fin N → ℕ), (∀ i, w112245 (𝓕 k) (W i) (m i)) → w112245 (𝓕 (k + C)) (⋃ i, W i) (∑ i, m i)
def w969794 : Prop := ∀ (A ι : Type) [Fintype ι] (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (z : A → ι → ℂ) (w e δ₀ C₀ : ℕ), w265480 𝓕 → w669487 𝓕 Z →
  0 < w → (∀ i, (z · i) ∈ 𝓕 w) → (∀ k, ∀ f ∈ 𝓕 (w * k), ∃ P : Polynomial (MvPolynomial ι ℂ), P.Monic ∧
    (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) ∧ ∀ y ∈ Z, P.eval₂ (eval (z y)) (f y) = 0) →
  (∃ I : Fin (e + 1) → ι, w151012 Z fun y => z y ∘ I) → (∀ k, v594145 (𝓕 k) Z (δ₀ * (k + C₀) ^ e)) →
  ∃ δ C, 0 < δ ∧ δ ≤ e.factorial * w ^ e * δ₀ ∧ v593690 𝓕 Z e δ ∧ (∀ k, w112245 (𝓕 (w * (k + C))) Z (δ * (k + e).choose e)) ∧
    ∀ k j (g : Fin (δ * (k + 1) ^ e + 1) → A → ℂ), ∀ h ∈ 𝓕 j, (∃ y ∈ Z, h y ≠ 0) → (∀ i, g i ∈ 𝓕 (j + w * k) ∧
      ∃ P : Polynomial (MvPolynomial ι ℂ), P.Monic ∧ ∀ y ∈ Z, ∀ t : ℂ, h y ≠ 0 → P.eval₂ (eval (t • z y)) (t ^ k * g i y / h y) = 0) →
      ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ Z, ∑ i, a i * g i y = 0
def w729641 : Prop := w944105 fun {_ κ} X θ 𝓕 k₀ => ∀ (K : Subfield ℂ) ξ (e d N : ℕ) (s : Fin (e + 1) → MvPolynomial κ ℂ) (p : Fin N → _),
  (∀ i, (s i).IsHomogeneous d ∧ ∀ μ, (s i).coeff μ ∈ K) → w174506 θ K (v807956 X θ K ξ) → eval (θ ξ) (s 0) ≠ 0 →
  AlgebraicIndependent K (fun i : Fin e => eval (θ ξ) (s i.succ) / eval (θ ξ) (s 0)) → (∀ i, p i ∈ v807956 X θ K ξ ∧
    ∃ t : ℂ, t ≠ 0 ∧ ∀ j, eval (θ (p i)) (s j) = t * eval (θ ξ) (s j)) → (∀ i j, w810138.w478944 (θ (p i)) (θ (p j)) → i = j) →
  ∃ C, ∀ k, w112245 (𝓕 (k₀ * (d * k + C))) (v807956 X θ K ξ) (N * (k + e).choose e)
def w822534 : Prop := ∀ e, ∃ c : ℕ, ∀ (A : Type) (𝓕 : ℕ → Set (A → ℂ)) (Z : Set A) (π : A → Fin (e + 1) → ℂ) f (w κ δ : ℕ), w265480 𝓕 →
  w669487 𝓕 Z → v593690 𝓕 Z e δ → 0 < w → (∀ i, (π · i) ∈ 𝓕 w) → w151012 Z π → f ∈ 𝓕 κ → (∃ y ∈ Z, f y ≠ 0) →
  ∃ (j : ℕ) (Φ : MvPolynomial (Fin (e + 1)) ℂ), j ≤ (w + κ + δ + 2) ^ c ∧ Φ ≠ 0 ∧ Φ.IsHomogeneous j ∧
    ∀ y ∈ Z, f y = 0 → eval (π y) Φ = 0
def w473236 : Prop := ∀ e, ∃ c : ℕ, ∀ (κ : ℕ) (x : (Fin e → Fin (κ + 1)) → Fin e → ℂ) (P : MvPolynomial (Fin e) ℂ),
  (∀ ν i, ‖x ν i - (ν i : ℕ)‖ ≤ Real.exp (-(κ + 2) ^ c)) → P.totalDegree ≤ κ → (∀ ν, eval (x ν) P = 0) → P = 0
def w687506 : Prop := ∀ e, ∃ c : ℕ, ∀ (A : Type) (l : Filter A) (φ : A → ℂ) (u : A → Fin e → ℂ) (a : ℂ) (κ : ℕ) (B : ℝ)
  (P : MvPolynomial (Option (Fin e)) ℂ), Filter.Tendsto φ l (nhds a) → nhds 0 ≤ l.map u → P ≠ 0 → P.totalDegree ≤ κ → 0 ≤ B →
  (∀ μ, IsIntegral ℤ (P.coeff μ) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (P.coeff μ)‖ ≤ Real.exp B) →
  (∀ᶠ y in l, eval (fun o => o.elim (φ y) (u y)) P = 0) → ∃ d : ℂ, d ≠ 0 ∧ ∀ b ∈ ({d, d * a} : Set ℂ),
    IsIntegral ℤ b ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ b‖ ≤ Real.exp (B + (κ + 2) ^ c)
def w766726 : Prop := ∀ r, ∃ c : ℕ, ∀ (k : IntermediateField ℚ ℂ) (x : Fin r → ℂ) (B : ℝ), FiniteDimensional ℚ k → 0 ≤ B →
  (∀ i, x i ∈ k ∧ ∃ d : ℂ, d ≠ 0 ∧ ∀ b ∈ ({d, d * x i} : Set ℂ), IsIntegral ℤ b ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ b‖ ≤ Real.exp B) →
  ∃ s : ℕ, 0 < s ∧ Real.log s ≤ (Module.finrank ℚ k + B + 2) ^ c ∧ ∀ i, IsIntegral ℤ (s * x i) ∧
    ∀ σ : ℂ ≃+* ℂ, ‖σ (x i)‖ ≤ Real.exp ((Module.finrank ℚ k + B + 2) ^ c)

section
variable {K : Type} [NormedField K] {n : ℕ}
def w732326 (c : ℝ) (g : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j, ‖g i j‖ ≤ c
def w214344 (g : Matrix (Fin n) (Fin n) K) : ℕ := (spectrum K g).ncard
end
def w123404 : Prop := ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (n : ℕ) (G : Subgroup (GL (Fin n) K)) (c : ℝ),
  (∀ g ∈ G, ∃ a ∈ G, ∃ t ∈ G, ∃ b ∈ G, t.1.IsDiag ∧ g = a * t ^ 2 * b ∧ w732326 c a.1 ∧ w732326 c a⁻¹.1 ∧ w732326 c b.1 ∧ w732326 c b⁻¹.1) →
  ∃ c' : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, w732326 R g.1) → ∃ h ∈ G, ∀ g ∈ Δ, w732326 c' (h⁻¹ * g * h).1
def w243012 : Prop := ∀ (K : Type) [NormedField K] (n : ℕ) (𝒮 : Submonoid (Matrix (Fin n) (Fin n) K)),
  (∀ a ∈ Submodule.span K (𝒮 : Set _), (∀ b ∈ 𝒮, (a * b).trace = 0) → a = 0) → (∀ g ∈ 𝒮, ‖g.trace‖ ≤ 1) → ∃ R, ∀ g ∈ 𝒮, w732326 R g
def w289900 : Prop := ∀ n m : ℕ, ∃ 𝒬 : Set (MvPolynomial (Fin n × Fin n) ℤ), ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (g : Matrix (Fin n) (Fin n) K), (spectrum K g).ncard ≤ m ↔ ∀ Q ∈ 𝒬, aeval (fun i => g i.1 i.2) Q = 0
def w447129 : Prop := ∀ (K : Type) [NormedField K] [CharZero K] [IsAlgClosed K] (n m : ℕ) (𝒮 : Submonoid (Matrix (Fin n) (Fin n) K))
  (t : ℕ → K), (∀ j, t j ≠ 0) → Filter.Tendsto t Filter.atTop (nhds 0) → (∀ g ∈ 𝒮, w214344 g ≤ m) → ∀ a ∈ Submodule.span K
    {a | ∃ g : ℕ → _, (∀ j, g j ∈ 𝒮) ∧ Filter.Tendsto (fun j => (t j)⁻¹ • (g j - 1)) Filter.atTop (nhds a)}, w214344 a ≤ m
def w659764 : Prop := ∀ (K : Type) [Field K] (n : ℕ) (𝒮 : Submonoid (Matrix (Fin n) (Fin n) K)), ∃ 𝒮' : Submonoid (Matrix (Fin n) (Fin n) K),
  ∀ g, g ∈ 𝒮' ↔ ∀ Q : MvPolynomial (Fin n × Fin n) K, (∀ a ∈ 𝒮, eval (fun i => a i.1 i.2) Q = 0) → eval (fun i => g i.1 i.2) Q = 0
def w663842 : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : IntermediateField ℚ ℂ) [NumberField L] [NumberField.IsTotallyReal L] [IsGalois ℚ L]
  (j : L →+* PadicAlgCl l) (s : Finset (PadicAlgCl l)), ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : L ≤ F)
    (j' j'' : F →+* PadicAlgCl l), NumberField.IsTotallyReal F ∧
    (∀ a, j' (IntermediateField.inclusion h a) = j a ∧ j'' (IntermediateField.inclusion h a) = j a) ∧
    (∀ b ∈ s, b ∈ Submodule.span ℚ_[l] (Set.range j')) ∧ (∃ a, ‖j' a‖ ≠ ‖j'' a‖) ∧
    ∀ F₄ : Subfield F, F₄ ≠ ⊤ → ∃ i : F →+* PadicAlgCl l, (∃ a, ‖j' a‖ ≠ ‖i a‖) ∧ ∀ a ∈ F₄, i a = j' a
end w581521.w209888
