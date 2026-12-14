import P.M66254

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466
open w357961.w080701 (v908891 w886509)
open w439130.E (v936915 w395727)

def w746031 (I₀ : Finset v642603) (g : w354531) : Prop := w205776 g (w886509 I₀) = w886509 I₀

namespace v501792
variable {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
def w621984 (I₀ I : Finset v642603) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.w953472 m fun P => ∃ (Γ : Type) (E : w131897 → Γ) (x : (A.v163401 P).M.F), Indep E (w886509 I) ∧
    (∀ h : w354531, w746031 I₀ h → w205776 h E = E → h • x = x) ∧
    (∀ g : w354531, w746031 I₀ g → Indep (w205776 g E) (v908891 E (w886509 I₀)) → dist x (g • x) ≤ δ) ∧ dist (A.w420401 P y) x ≤ e
def w888583 (I₀ I : Finset v642603) (F : 𝒜 → v936915) (g : w354531) (p m : ℝ) : Prop :=
  S.w953472 m fun P => ∃ E : w648824 A n P 𝒜, w395727 ((P.1 : ℕ) ^ n) F E p ∧ ∃ (Γ : Type) (V : w131897 → Γ), Indep V (w886509 I) ∧
    ∀ h : w354531, w746031 I₀ h → w205776 h V = V → ∀ α, w205776 h (w205776 g (E α)) = w205776 g (E α)
end v501792

def w264735 {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) : σ ⊕ σ → 𝒮 ⊕ 𝒜 ⊕ 𝒜 → R
  | .inl α => Sum.elim (w α ∘ .inl) (Sum.elim (w α ∘ .inr) 0)
  | .inr α => Sum.elim (w α ∘ .inl) (Sum.elim 0 (w α ∘ .inr))

def w942108 : Prop := ∀ {Γ : Type} (E : w131897 → Γ) (I K K' : Finset v642603) (g : w354531), Disjoint I (K ∪ K') → Disjoint K' K →
  DependsOn E ((I ∪ K : Finset v642603) : Set v642603) → w080701.w617952 g K K' → Indep E (w886509 I) →
  w746031 I g ∧ Indep (w205776 g E) (w886509 (I ∪ K))
def w927243 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → v936915) (I I' : Finset v642603)
  (E₀ : σ → w131897 → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set v642603)) → Disjoint I I' → w395727 q V E₀ p →
  ∃ (E : σ → w131897 → ZMod q) (J : Finset v642603), w395727 q V E p ∧ Disjoint I J ∧ ∀ α, DependsOn (E α) (J : Set v642603)
def w056135 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (F : 𝒜 → v936915)
  (I₀ I : Finset v642603) (g : w354531) (y : A.M.F) (e p m m' : ℝ), S.w836350 F y e p m → S.w888583 I₀ I F g p m' →
  S.w621984 I₀ I (g • y) (2 * (w225675 y.w219048 + e)) e (m + m')
def w183618 : Prop := ∀ {K : Type} [Field K] (W : w058570 K) {Γ : Type} (E : w131897 → Γ) (I₀ : Finset v642603) (x : W.M.F)
  (δ : ℝ), Indep E (w886509 I₀) → (∀ h : w354531, w746031 I₀ h → w205776 h E = E → h • x = x) →
  (∀ g : w354531, w746031 I₀ g → Indep (w205776 g E) (v908891 E (w886509 I₀)) → dist x (g • x) ≤ δ) →
  (∀ h : w354531, w746031 I₀ h → dist x (h • x) ≤ 2 * δ) ∧ ∀ g g' : w354531, w746031 I₀ g → w746031 I₀ g' →
    Indep (w205776 g E) (v908891 E (w886509 I₀)) → Indep (w205776 g' (v908891 (w205776 g E) E)) (v908891 (v908891 (w205776 g E) E) (w886509 I₀)) →
    dist (x ⊞₂ g • x) (g' • (x ⊞₂ g • x)) ≤ √2 * δ
def w813097 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (I₀ I : Finset v642603) (y : A.M.F) (δ e m : ℝ), I₀ ⊆ I →
  S.w135607 y → S.w621984 I₀ I y δ e m →
  (∃ g : w354531, E.v234420.w846758 I g ∧ S.w621984 I₀ I (y ⊞₂ g • y) (√2 * δ) (2 * e + S.v159054) (m + S.w456622)) ∧
  (m + S.w456622 < S.card → ∀ h : w354531, w746031 I₀ h → dist y (h • y) ≤ 2 * δ + 2 * e + S.v159054)
def w968957 : Prop := ∀ {A : v166225} {n : ℕ} (S : v501792 A n) (I₀ I : Finset v642603) (Φ : A.M.F → ℝ) {j₀ : ℕ}
  (h : Fin j₀ → w354531) (a₀ a₁ a' μ : ℝ), I₀ ⊆ I → (∀ l, w746031 I₀ (h l)) → S.v494048 I Φ h a₀ a₁ a' μ → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a' →
  0 ≤ μ → ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D δ e m : ℝ), A.v011500 ρ D y → 2 ^ j * ρ ≤ S.w392597 → 2 ^ j * (D + S.w894435) ≤ S.w806956 →
  S.w621984 I₀ I y δ e m → 0 ≤ δ → 0 ≤ e → m + (j + 1) * S.w456622 < S.card →
  Φ y ≤ (a₀ + j * a') * w225675 y.w219048 + a₁ * (2 * δ / √2 ^ j + 2 * (e + S.v159054)) + μ

def w985239 : Prop := w669826 → w056135
def w401200 : Prop := w942108 → w183618
def w528211 : Prop := w669826 → v518328 → w942108 → w183618 → w813097
def w521315 : Prop := v518328 → w813097 → w968957

end w439130.w906888.w682013
