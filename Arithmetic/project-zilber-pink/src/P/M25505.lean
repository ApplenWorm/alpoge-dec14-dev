import P.M66637
import P.M58596

set_option autoImplicit false
noncomputable section
namespace w581521.w355979
open Matrix

section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K]
def w509195 (g : w427199 n K) : Prop := IsUnit g ∧ ∀ x, g * ad L K x = ad L K (g *ᵥ x) * g
def w132905 (d : w427199 n K) : Prop := ∀ x, d * ad L K x - ad L K x * d = ad L K (d *ᵥ x)
structure w420888 (T : Finset ℤ) (P : ℤ → w427199 n K) : Prop where
  sum : ∑ k ∈ T, P k = 1
  off : ∀ k ∉ T, P k = 0
  w358304 : ∀ k l, k ≠ l → P k * P l = 0
  w059037 : ∀ k l m x, m ≠ k + l → P m * ad L K (P k *ᵥ x) * P l = 0
def w560912 (P : ℤ → w427199 n K) (g : w427199 n K) : Prop := ∀ k l, l < k → P l * g * P k = 0
def v010796 (P : ℤ → w427199 n K) (U : w508236 n) : Prop := ∀ a ∈ U, ∀ k < 0, (P k *ᵥ fun i => (a i : K)) = 0
def w447817 (g : w427199 n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | g.charpoly.IsRoot u}, IsOfFinOrder z → z = 1
variable (ℓ : ℕ) [Fact ℓ.Prime]
def w385141 {m : ℕ} (c : ℤ) (g : Matrix (Fin m) (Fin n) ℚ_[ℓ]) : Prop := ∀ i k, ‖g i k‖ ≤ (ℓ : ℝ) ^ (-c)
def v200799 (j : ℚ_[ℓ] →+* ℂ) : Prop := ∀ z : ℂ, ∃ p : Polynomial ℚ_[ℓ], p ≠ 0 ∧ p.eval₂ j z = 0
end
def w335149 (P : ∀ (D : w063846) (_ : D.v410370) (ℓ : ℕ) [Fact ℓ.Prime], w295602 D.n ℝ → Prop) (S : w911996) : Prop :=
  ∀ (D : w063846) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X, P D (S.C D) ℓ y

def w303248 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ j, v200799 ℓ j
def w400799 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (g : w427199 n ℚ_[ℓ]), w385141 ℓ 2 (g - 1) → w447817 (g.map j)
def w488032 : Prop := ∀ n (L : w148367 n) (g : w427199 n ℂ), w509195 L g → w447817 g → ∃ 𝔥 : Set (w427199 n ℂ),
  (∀ x ∈ 𝔥, w132905 L x ∧ ∀ v, g *ᵥ v = v → x *ᵥ v = 0) ∧ ∀ W, v240138 𝔥 W ↔ v240138 {g} W
def w453838 : Prop := ∀ n (L : w148367 n) (p : w427199 n ℂ), w132905 L p → ⨆ t : ℝ, Module.End.eigenspace p.mulVecLin t = ⊤ →
  ∃ (T : Finset ℤ) (P : ℤ → w427199 n ℂ) (t : ℤ → ℝ), w420888 L T P ∧ StrictMonoOn t (insert 0 T) ∧ t 0 = 0 ∧ ∀ k, p * P k = (t k : ℂ) • P k
def w983227 : Prop := ∀ D : w063846, ∀ y ∈ D.X, ∀ 𝔥 : Set (w427199 D.n ℂ), (∀ x ∈ 𝔥, w132905 D.L x ∧ ∀ c ∈ v015092 (D.w481399 (D.v804134 y)), x *ᵥ c = 0) →
  (∀ T P, w420888 D.L T P → (∀ x ∈ 𝔥, w560912 P x) → v010796 P (D.v804134 y)) →
    (∀ a, (∀ x ∈ 𝔥, x *ᵥ a = 0) → a ∈ v015092 (D.w481399 (D.v804134 y))) ∧ ∀ W, v240138 𝔥 W → ∃ W', IsCompl W W' ∧ v240138 𝔥 W'
def w587707 : Prop := w453838 → w983227
def w664723 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (H : Submonoid (w427199 n ℚ_[ℓ])), (∀ g ∈ H, w385141 ℓ 0 g ∧ ∃ g' ∈ H, g' * g = 1) →
  (∀ W, v240138 ((·.map j) '' {g ∈ H | w385141 ℓ 2 (g - 1)}) W → ∃ W', IsCompl W W' ∧ v240138 ((·.map j) '' {g ∈ H | w385141 ℓ 2 (g - 1)}) W') →
    ∀ W, v240138 (H : Set (w427199 n ℚ_[ℓ])) W → ∃ W', IsCompl W W' ∧ v240138 (H : Set (w427199 n ℚ_[ℓ])) W'
def w096297 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] j, v200799 ℓ j → ∀ Z : Finset ℂ, ∃ (f : Polynomial ℤ) (θ : ℂ), f.Monic ∧
  (f.aroots ℝ).toFinset.card = f.natDegree ∧ Polynomial.aeval θ f = 0 ∧ Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) ∧
    ∀ z ∈ Z, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = z
structure w708367 (D D₁ : w063846) (f : Polynomial ℤ) (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (Ω : w427199 D₁.n ℤ) : Prop where
  hom : D.Hom D₁ (ι.map (Int.cast : ℤ → ℚ))
  w481399 : ∀ x, Ω * ad D₁.L ℤ x = ad D₁.L ℤ x * Ω
  rel : f.Monic ∧ Polynomial.aeval Ω f = 0
  bas : Function.Bijective fun a : Fin f.natDegree → w295602 D.n ℤ => ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ ι *ᵥ a k
def w424432 : Prop := ∀ (D : w063846) (f : Polynomial ℤ), f.Monic → 0 < f.natDegree → (f.aroots ℝ).toFinset.card = f.natDegree →
  ∃ D₁ ι Ω, w708367 D D₁ f ι Ω
def w411425 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) (D D₁ : w063846) f ι Ω (θ : ℂ) T P, w708367 D D₁ f ι Ω →
  Polynomial.aeval θ f = 0 → Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) → w420888 D.L T P →
  (∀ k a b, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = P k a b) → ∃ P₁ : ℤ → w427199 D₁.n ℚ_[ℓ], w420888 D₁.L T P₁ ∧
    (∀ U, v010796 P₁ (U.map (ι.map (Int.cast : ℤ → ℚ)).mulVecLin) → v010796 P U) ∧ ∀ (g : w427199 D.n ℚ_[ℓ]) (g₁ : w427199 D₁.n ℚ_[ℓ]),
      g₁ * ι.map Int.cast = ι.map Int.cast * g → g₁ * Ω.map Int.cast = Ω.map Int.cast * g₁ → w560912 P (g.map j) → w560912 P₁ g₁
def w394847 : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : w063846) (g : w427199 D.n ℚ_[ℓ]), w509195 D.L g → ∃ (L' : w148367 D.n) (J : w295602 D.n ℝ) (h : J ∈ w715738 L')
  (e : ℕ) (A A' : w427199 D.n ℤ) (α : w427199 D.n ℚ), D.v463352 ⟨_, L', J, h⟩ α ∧ (w825663 L' ℤ).det = (w825663 D.L ℤ).det ∧
    A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
    w385141 ℓ 0 (α.map Rat.cast * g⁻¹) ∧ w385141 ℓ 0 (g * α⁻¹.map Rat.cast)
def w447711 : Prop := ∀ (n : ℕ) (Δ : ℤ), ∃ 𝒟 : Set (w148367 n × w295602 n ℝ), 𝒟.Finite ∧ ∀ (L : w148367 n) J (h : J ∈ w715738 L), (w825663 L ℤ).det = Δ →
  ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ w715738 p.1) (κ : w473129 n), w063846.v463352 ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (w430843 κ)

def w588558 : Prop := ∀ D : w063846, (∀ g : w427199 D.n ℤ, w509195 D.L (g.map (Int.cast : ℤ → ℚ)) → ∀ y ∈ D.X, w343542 (g.map Int.cast) *ᵥ y ∈ D.X →
  ∃ γ ∈ D.w499190 1, γ.1 = g) ∧ ∀ γ ∈ D.w499190 3, ∀ y ∈ D.X, v089970 γ y = y → γ = 1
def w993993 (S : w911996) : Prop := w335149 (S := S) fun D C ℓ _ y => (∀ σ u, C.w180751 σ y y u → (∃! g, w977758 ℓ u g) ∧
    ∀ u', C.w180751 σ y y u' → ∀ N, 0 < N → w217210 N (u N) (u' N)) ∧
  (∀ M, 0 < M → ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, C.w180751 σ y y u ∧ w217210 M (u M) 1) ∧
  ∀ s, ∃ H : Submonoid (w427199 D.n ℚ_[ℓ]), C.w687699 ℓ s y = H ∧ ∀ g ∈ H, w509195 D.L g ∧ w385141 ℓ 0 g ∧ (∃ g' ∈ H, g' * g = 1) ∧
    ∀ b, w234091.w776185 D y b → (g *ᵥ fun i => (b i : ℚ_[ℓ])) = fun i => (b i : ℚ_[ℓ])
def w243221 : Prop := ∀ (D D₁ : w063846) (C : D.v410370) (C₁ : D₁.v410370) f ι Ω σ y u v, w708367 D D₁ f ι Ω → C.w180751 σ y y u →
  C₁.w180751 σ (w343542 (ι.map Int.cast) *ᵥ y) (w343542 (ι.map Int.cast) *ᵥ y) v → ∀ N, 0 < N → w217210 N (v N * ι) (ι * u N) ∧ w217210 N (v N * Ω) (Ω * v N)
def w836032 (S : w911996) : Prop := ∀ D : w063846, ∀ y ∈ D.X, ∀ (s : Finset ℂ) (L' : w148367 D.n) J (h : J ∈ w715738 L'), ∃ N : ℕ, 0 < N ∧
  ∀ (d : ℕ) (A A' : w427199 D.n ℤ) (α : w427199 D.n ℚ), 0 < d → D.v463352 ⟨_, L', J, h⟩ α → A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
    A'.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α⁻¹ →
    (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, (S.C D).w180751 σ y y u ∧ w217210 (d ^ 2) (A * u (d ^ 2) * A') 0) →
      ∀ a, w684624 a ∈ D.v804134 y → ∃ b, (N : ℚ) • α *ᵥ w684624 a = w684624 b
def w675701 (S : w911996) : Prop := w335149 (S := S) fun D C ℓ _ y => ∀ s (c : ℕ), ∃ B : ℝ, ∀ g, w509195 D.L g →
  (∀ h ∈ C.w687699 ℓ s y, w385141 ℓ c (h - 1) → w385141 ℓ 0 (g * h * g⁻¹)) → ∀ a, w684624 a ∈ D.v804134 y → ‖g *ᵥ fun i => (a i : ℚ_[ℓ])‖ ≤ B
def w158587 : Prop := w394847 → w447711 → ∀ S, w993993 S → w836032 S → w675701 S
def w316329 (S : w911996) : Prop := w335149 (S := S) fun D C ℓ _ y => ∀ s T (P : ℤ → w427199 D.n ℚ_[ℓ]), w420888 D.L T P →
  (∀ g ∈ C.w687699 ℓ s y, w560912 P g) → v010796 P (D.v804134 y)
def w581936 : Prop := ∀ S, w675701 S → w316329 S
def w282952 (S : w911996) : Prop := w335149 (S := S) fun D C ℓ _ y => ∀ j, v200799 ℓ j → ∀ s T (P : ℤ → w427199 D.n ℂ), w420888 D.L T P →
  (∀ g ∈ C.w687699 ℓ s y, w385141 ℓ 2 (g - 1) → w560912 P (g.map j)) → v010796 P (D.v804134 y)
def w378878 : Prop := w096297 → w424432 → w411425 → w243221 → ∀ S, w993993 S → w316329 S → w282952 S
def w424917 : Prop := w303248 → w400799 → w488032 → w983227 → w664723 → Nonempty w911996 → (∀ S, w993993 S ∧ w282952 S) → w739229

end w581521.w355979
