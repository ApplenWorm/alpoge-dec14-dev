module
public import P.M77800
public import P.M87127

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset Real NumberField IsDedekindDomain Module w439130.V.w618655 Height
open scoped Pointwise Classical

def w003576 : Prop := ∀ {Ω α β γ : Type} (μ : w403676 Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ), μ.w249543 →
  0 ≤ μ.w974530 X Y ∧ μ.w974530 X Y ≤ μ.w536605 X ∧ μ.w536605 X ≤ Real.log #(μ.supp.image X) ∧
  (μ.w321621 Z Y → μ.w974530 X Z ≤ μ.w974530 X Y) ∧ (μ.w321621 Y X → μ.w974530 X Y = 0) ∧
  μ.w974530 (fun ω => (X ω, Z ω)) Y = μ.w974530 Z Y + μ.w974530 X (fun ω => (Y ω, Z ω))

def w652399 (ε κ : ℝ) : Prop := ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂)
  (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.w249543 → μ₂.w249543 →
  (μ₁.v227210 μ₂).w321621 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.v227210 μ₂).v003468 W).w987722 (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.v227210 μ₂).w974530 (fun ω => x ω.1) W ≤ ε * (μ₁.w974530 x al + μ₂.w974530 y be)

def w178240 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ w652399 ε κ

def w022230 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : w403676 Ω₁)
  (μ₂ : w403676 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.w249543 → μ₂.w249543 →
  (μ₁.v227210 μ₂).w321621 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  μ₁.w974530 x al + μ₂.w974530 y be < Real.exp (-21 / ε) →
  (μ₁.v227210 μ₂).w974530 (fun ω => x ω.1) W ≤ ε * (μ₁.w974530 x al + μ₂.w974530 y be)

def w374373 : Prop := ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → ∀ {Ω₁ Ω₂ G α β γ : Type} [AddCommGroup G] (μ₁ : w403676 Ω₁)
  (μ₂ : w403676 Ω₂) (x : Ω₁ → G) (al : Ω₁ → α) (y : Ω₂ → G) (be : Ω₂ → β) (W : Ω₁ × Ω₂ → γ), μ₁.w249543 → μ₂.w249543 →
  (μ₁.v227210 μ₂).w321621 W (fun ω => (al ω.1, be ω.2, x ω.1 + y ω.2)) →
  ((μ₁.v227210 μ₂).v003468 W).w987722 (fun p => x p.1.1 ≠ x p.2.1) ≤ κ →
  (μ₁.v227210 μ₂).w974530 (fun ω => x ω.1) W ≤
    κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * (μ₁.w974530 x al + μ₂.w974530 y be)

def w927101 : Prop := ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ {Ω₁ Ω₂ α β γ : Type}
  (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ),
  μ₁.w249543 → μ₂.w249543 →
  (∀ (l : α) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₁.w987722 (fun ω => lam ω = l ∧ 0 < s * X ω) ≤ μ₁.w987722 fun ω => lam ω = l) →
  (∀ (l : β) (s : ℤ), s = 1 ∨ s = -1 → 2 * μ₂.w987722 (fun ω => mu ω = l ∧ 0 < s * Y ω) ≤ μ₂.w987722 fun ω => mu ω = l) →
  (μ₁.v227210 μ₂).w321621 W (fun ω => (lam ω.1, mu ω.2, X ω.1 + Y ω.2)) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₁.w974530 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam = 0 ∨
    ε * μ₁.w974530 (fun ω => ρ < ((s * X ω : ℤ) : ℝ)) lam <
      (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) →
  (∀ (s : ℤ) (ρ : ℝ), s = 1 ∨ s = -1 → 0 < ρ →
    μ₂.w974530 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu = 0 ∨
    ε * μ₂.w974530 (fun ω => ρ < ((s * Y ω : ℤ) : ℝ)) mu <
      (μ₁.v227210 μ₂).w974530 (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) →
  (μ₁.v227210 μ₂).w987722 (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1 ∨ ∃ Δ : ℕ, 1 ≤ Δ ∧
    κ₁ ≤ ((μ₁.v227210 μ₂).v003468 W).w987722 (fun p => (Δ : ℤ) ≤ |Y p.1.2 - Y p.2.2|) ∧
    μ₁.v359787 (fun ω => |(X ω : ℝ)|) + μ₂.v359787 (fun ω => |(Y ω : ℝ)|) ≤ K₁ * Δ

def w346242 : Prop := ∀ {Ω α β : Type} (μ : w403676 Ω) (T : Ω → α) (V : Ω → β) (E : Ω → Prop) (K γ : ℝ), μ.w249543 →
  0 < γ → μ.w974530 T V ≤ K → γ ≤ μ.w987722 E →
    ∃ τ : β → α, γ / 2 * Real.exp (-2 * K / γ) ≤ μ.w987722 fun ω => E ω ∧ T ω = τ (V ω)

def w435369 : Prop := w003576 → w022230
def w387613 : Prop := w003576 → w374373
def w333643 : Prop := w022230 → w374373 → w178240
def w263807 : Prop := w003576 → w927101
def w112746 : Prop := w003576 → w346242

def w545850 (X : Finset ℂ) (ν : ℂ → ℝ) (θ : ℝ) (x : ℂ) : Set ℤ :=
  {l | ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ l, ν y ≤ (1 - θ) * ∑ y ∈ X with ‖y - x‖ ≤ (2 : ℝ) ^ (l + 5), ν y}

def w020182 : Prop := ∀ (θ : ℝ) (N : ℕ) (X₁ X₂ : Finset ℂ) (ν₁ ν₂ : ℂ → ℝ), 0 < θ → θ < 1 / 4 → 1 ≤ N →
  (∀ y ∈ X₁, 1 / (N : ℝ) ≤ ν₁ y) → (∀ y ∈ X₂, 1 / (N : ℝ) ^ 2 ≤ ν₂ y) → ∑ y ∈ X₁, ν₁ y ≤ 1 → ∑ y ∈ X₂, ν₂ y ≤ 1 →
  (∀ x ∈ X₁, ((w545850 X₁ ν₁ θ x).ncard : ℝ) ≤ 5 * Real.log N / θ) ∧
  (∀ x ∈ X₂, ((w545850 X₂ ν₂ θ x).ncard : ℝ) ≤ 10 * Real.log N / θ) ∧
  ∀ σ c : ℂ, c ≠ 0 → (#((X₁.image (σ - ·)).filter fun a => a * c ∈ X₂ ∧
    ⌊Real.logb 2 ‖c‖⌋ ∉ Set.image2 (· - ·) (w545850 X₂ ν₂ θ (a * c)) (w545850 X₁ ν₁ θ (σ - a))) : ℝ) ≤
      36 ^ (15 * Real.log N / Real.log (1 / (2 * θ)))

def w748991 : Prop := ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ C₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K] (A B C : Finset K)
  (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  C₀ * (finrank ℚ K + 1) * Real.log (2 * finrank ℚ K + 2) ≤ Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) →
  (w403676.v656763 (A ×ˢ B ×ˢ C)).w974530 (fun ω => Quotient.mk (v447657 K) ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N

def w627190 : Prop := w003576 → w020182 → w748991

namespace v750023
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K)

def v317341 (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (w858191 : Setoid K) : v750023 K := ⟨A, n₀, ⊤, w858191, Setoid.comap Prod.snd w858191⟩

def w993365 (σ : v750023 K) : Prop := ∀ a ∈ σ.A', ∀ a' ∈ σ.A', v711957 P σ.n a = v711957 P σ.n a' → a = a'

def w386871 (σ : v750023 K) (R₀ : ℕ) : Prop :=
  #σ.A' * #B * #C ≤ 2 * #((σ.A' ×ˢ B ×ˢ C).filter fun ω => σ.w949345 C ω.1 ω.2.2 < R₀)

end v750023

def w109878 : Prop := w003576 → ∀ (ε κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ₀ : v750023 K), 0 < ε → 0 < κ → κ ≤ 1 / 2 →
  B.Nonempty → C.Nonempty → P.Nonempty → σ₀.v225906 P A C →
  ∃ L : Finset (v750023 K), (∀ τ ∈ L, τ.v225906 P A C ∧ σ₀.n ≤ τ.n ∧ τ.lam ≤ σ₀.lam ∧ τ.mu ≤ σ₀.mu ∧ τ.F ≤ σ₀.F ∧
      (τ.w587621 P A B C ε κ R₀ ∨ τ.w993365 P ∨ τ.w386871 B C R₀)) ∧
    (L : Set (v750023 K)).PairwiseDisjoint v750023.A' ∧ L.biUnion v750023.A' = σ₀.A' ∧
    σ₀.w630835 P B C - ε * σ₀.w250974 P B C - 4 * Real.log 2 / κ ≤ ∑ τ ∈ L, (#τ.A' / #σ₀.A' : ℝ) * τ.w630835 P B C

def v028199 : Prop := w003576 → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (n₀ : HeightOneSpectrum (𝓞 K) → ℤ)
  (w858191 : Setoid K) (L : Finset (v750023 K)),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (w403676.v656763 (A ×ˢ B ×ˢ C)).w974530 (fun ω => Quotient.mk w858191 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  (∀ a ∈ A, ∀ a' ∈ A, v711957 P n₀ a = v711957 P n₀ a') →
  (∀ τ ∈ L, τ.v225906 P A C ∧ τ.mu ≤ w858191 ∧ (τ.w993365 P ∨ τ.w386871 B C R₀)) →
  (L : Set (v750023 K)).PairwiseDisjoint v750023.A' → L.biUnion v750023.A' = A →
  (v750023.v317341 A n₀ w858191).w630835 P B C - η / 70 * (v750023.v317341 A n₀ w858191).w250974 P B C - 4 * Real.log 2 / κ ≤
    ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.w630835 P B C → False

def w006004 : Prop := w003576 → w109878 → v028199 → ∀ (η κ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (N : ℕ) (w858191 : Setoid K),
  0 < η → η ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ → A.Nonempty → B.Nonempty → C.Nonempty → (0 : K) ∉ A →
  (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → P.Nonempty → (∀ q ∉ P, ∀ x ∈ A ∪ C, v121985 q x = 0) →
  Real.log (10 * R₀) ≤ η * Real.log N / 10 → 60 / (κ * η) ≤ Real.log N →
  (w403676.v656763 (A ×ˢ B ×ˢ C)).w974530 (fun ω => Quotient.mk w858191 ω.2.2) (fun ω => ω.1 * ω.2.2) ≤
    η / 70 * Real.log N →
  (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) →
  ∃ σ : v750023 K, σ.mu ≤ w858191 ∧ σ.w587621 P A B C (η / 70) κ R₀

namespace v750023
variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (B C : Finset K) (σ : v750023 K)

def v761862 : Finset (HeightOneSpectrum (𝓞 K)) := P.filter fun q =>
  ¬ (∀ a ∈ σ.A', ∀ a' ∈ σ.A', σ.lam.r a a' → v121985 q a = v121985 q a') ∨ ¬ (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → v121985 q c = v121985 q c')

def w355409 (ω : K × K × K) : K × Quotient σ.lam × Quotient σ.mu :=
  (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)

def w608146 (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (m : K → ℤ) (K₁ κ₁ : ℝ) : Prop := 1 ≤ Δ ∧
  (∀ c ∈ C, ∀ c' ∈ C, σ.mu.r c c' → m c = m c') ∧
  (σ.v008408 B C).v359787 (fun ω => |(v121985 q ω.2.2 : ℝ) - m ω.2.2|) ≤ K₁ * Δ ∧
  κ₁ ≤ ((σ.v008408 B C).v003468 σ.w355409).w987722 fun p => (Δ : ℤ) ≤ |v121985 q p.1.2.2 - v121985 q p.2.2.2|

def w062294 (q : HeightOneSpectrum (𝓞 K)) (Δ R₀ : ℕ) : ℝ :=
  ((σ.v008408 B C).v003468 σ.w355409).w987722 fun p => R₀ ≤ σ.w949345 C p.1.1 p.1.2.2 ∧
    (p.1.2.2 = p.2.2.2 ∨ (Δ : ℤ) ≤ 3 * v121985 q (p.2.2.2 / p.1.2.2 - 1))

end v750023

def w788735 : Prop := w003576 → w927101 → ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  ∃ κ₁ K₁ : ℝ, 0 < κ₁ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : v750023 K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, v121985 q x = 0) → σ.w587621 P A B C ε κ R₀ →
    ∀ q ∈ σ.v761862 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.w608146 B C q Δ m K₁ κ₁

def w730416 : Prop := w003576 → w346242 → ∀ ε κ κ₁ K₁ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 → 0 < κ₁ →
  0 < K₁ → w652399 ε κ → ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : v750023 K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, v121985 q x = 0) → σ.w587621 P A B C ε κ R₀ →
    ∀ q ∈ σ.v761862 P C, ∀ (Δ : ℕ) (m : K → ℤ), σ.w608146 B C q Δ m K₁ κ₁ → κ₃ ≤ σ.w062294 B C q Δ R₀

def w098921 : Prop := ∀ (ε κ κ₁ K₁ κ₃ : ℝ) (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
  (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : v750023 K), 0 < κ → κ ≤ 1 / 2 → 1 ≤ R₀ →
  B.Nonempty → C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, v121985 q x = 0) → σ.mu ≤ v447657 K →
  σ.w587621 P A B C ε κ R₀ →
  (∀ q ∈ σ.v761862 P C, ∃ (Δ : ℕ) (m : K → ℤ), σ.w608146 B C q Δ m K₁ κ₁ ∧ κ₃ ≤ σ.w062294 B C q Δ R₀) →
  v581810 K κ₃ K₁ R₀

def w699853 : Prop := ∀ ε κ : ℝ, 0 < ε → ε ≤ 1 → 0 < κ → κ ≤ 1 / 2 →
  w652399 ε κ → ∃ κ₃ K₁ : ℝ, 0 < κ₃ ∧ 0 < K₁ ∧ ∀ (R₀ : ℕ) (K : Type) [Field K] [NumberField K]
    (P : Finset (HeightOneSpectrum (𝓞 K))) (A B C : Finset K) (σ : v750023 K), 1 ≤ R₀ → B.Nonempty → C.Nonempty →
    (0 : K) ∉ A → (0 : K) ∉ C → (∀ q ∉ P, ∀ x ∈ A ∪ C, v121985 q x = 0) → σ.mu ≤ v447657 K →
    σ.w587621 P A B C ε κ R₀ → v581810 K κ₃ K₁ R₀

def w154484 : Prop := w003576 → w927101 → w346242 → w788735 → w730416 → w098921 → w699853

def Core : Prop := ∀ η : ℝ, 0 < η → ∃ κ K₁ : ℝ, 0 < κ ∧ 0 < K₁ ∧ ∀ r R₀ : ℕ, ∃ N₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (A B C : Finset K) (N : ℕ), A.Nonempty → B.Nonempty →
    C.Nonempty → (0 : K) ∉ A → (0 : K) ∉ C → #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#(A + B) : ℝ) ≤ #A * #B * (N : ℝ) ^ (-η) → (#(A * C) : ℝ) ≤ #A * #C * (N : ℝ) ^ (-η) → v581810 K κ K₁ R₀

def w228006 : Prop := w003576 → w178240 → w927101 → w346242 → w748991 → w006004 → w109878 → v028199 → w699853 →
  Core

def w208737 : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (c c' : K),
  c ≠ 0 → c' ≠ 0 → (∀ q ∉ S, v121985 q c = v121985 q c') → (∀ w : InfinitePlace K, w c' < 2 * w c) →
    v818239 (c' / c) ≤ Real.log 2 + (∑ q ∈ S, |(v121985 q c' : ℝ) - v121985 q c| * w370835 q) / finrank ℚ K

def v286976 : Prop := ∀ (r : ℕ) (H : ℝ), ∃ M : ℕ, ∀ (K : Type) [Field K] [NumberField K] (U : Finset K),
  finrank ℚ K ≤ r → (∀ x ∈ U, v818239 x ≤ H) → #U ≤ M

def w381934 : Prop := ∀ e m : ℕ, ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (U : Fin m → Finset K) (R : ℕ),
  1 ≤ R → (∀ j, R ≤ #(U j)) →
    (#((Fintype.piFinset U).filter fun u => w536890 e u) : ℝ) * R ≤ D * #(Fintype.piFinset U)

def w526484 (G : ℕ → ℕ) : Prop := ∀ g k : ℕ, 3 * k + 2 ≤ g → ∀ (K : Type) [Field K] [NumberField K],
  finrank ℚ K ≤ g → ∀ (s : K) (t : Fin k → K), s ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1) →
    ¬ w536890 (G g) (fun o : Option (Fin k) => o.elim s t) →
    ∀ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∉ Q, v121985 p s = 0 ∧ ∀ j, v121985 p (t j) = 0) →
      ∑ p ∈ Q, ∑ j, (max 0 (v121985 p (t j - 1)) : ℝ) * w370835 p ≤ ∑ p ∈ Q, w370835 p +
        (logHeight₁ s + ∑ j, (logHeight₁ (t j) + 2 * logHeight₁ (t j - 1))) / (g + 1) +
        Real.log |(discr K : ℝ)| + G g

def w192174 : Prop := w450958 → ∀ G, w387988.w610544.w289413 G → w526484 G

def w680348 : Prop := ∀ r : ℕ, ∃ a b : ℝ, ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K) (T : ℝ),
  finrank ℚ K ≤ r → 0 ≤ T → IntermediateField.adjoin ℚ (Set.range u) = ⊤ → (∀ j, v818239 (u j) ≤ T) →
    Real.log |(discr K : ℝ)| ≤ finrank ℚ K * (a * T + b)

def w353198 : Prop := ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K' →+* K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ x : K', v818239 (φ x) = v818239 x) ∧
  ∃ Q : Finset (HeightOneSpectrum (𝓞 K')), (∑ p ∈ Q, w370835 p) / finrank ℚ K' ≤ ∑ q ∈ S, w370835 q ∧
    (∀ x : K', (∑ q ∈ S, (max 0 (v121985 q (φ x)) : ℝ) * w370835 q) / finrank ℚ K ≤
      (∑ p ∈ Q, (max 0 (v121985 p x) : ℝ) * w370835 p) / finrank ℚ K') ∧
    ∀ x : K', x ≠ 0 → (∀ q ∉ S, v121985 q (φ x) = 0) → ∀ p ∉ Q, v121985 p x = 0

def w000936 : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : ℕ) (u : Fin k → K),
  ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (φ : K' →+* K) (u' : Fin k → K'),
    (∀ j, φ (u' j) = u j) ∧ IntermediateField.adjoin ℚ (Set.range u') = ⊤

def w733629 : Prop := ∀ r : ℕ, ∃ a : ℝ, ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (e : ℕ) (C₁ : ℝ),
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : K) (u : Fin k → K) (T : ℝ), 0 ≤ T → s ≠ 0 → (∀ j, u j ≠ 0 ∧ u j ≠ 1) →
    (∀ q ∉ S, v121985 q s = 0 ∧ ∀ j, v121985 q (u j) = 0) → v818239 s ≤ T → (∀ j, v818239 (u j) ≤ T) →
    ¬ w536890 e (fun o : Option (Fin k) => o.elim s u) →
      (∑ q ∈ S, ∑ j, (max 0 (v121985 q (u j - 1)) : ℝ) * w370835 q) / finrank ℚ K ≤
        ∑ q ∈ S, w370835 q + a * T + ε * ∑ j, v818239 (u j) + C₁

def w094449 : Prop := w450958 → w680348 → w353198 → w000936 → ∀ G : ℕ → ℕ, w526484 G → w733629

def w204341 : Prop := ∀ (r : ℕ) (κ K₁ : ℝ), 0 < κ → 0 < K₁ → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ r → ¬ v581810 K κ K₁ R₀

def w934357 : Prop := w208737 → v286976 → w381934 → w733629 → w204341

def w509139 : Prop := w898504 → w650743

structure w836271 : Prop where
  w112242 : w003576
  w180964 : w435369
  w907906 : w387613
  w237268 : w333643
  w684684 : w263807
  w678465 : w112746
  w353806 : w020182
  w629875 : w627190
  w097710 : w109878
  count : v028199
  w231628 : w006004
  w846455 : w788735
  w993569 : w730416
  w016657 : w098921
  w913905 : w154484
  w823173 : w228006
  w709830 : w208737
  w368539 : v286976
  w496137 : w381934
  w613350 : w192174
  w786390 : w680348
  descend : w353198
  w822899 : w000936
  w283289 : w094449
  w741628 : w934357
  w202282 : w509139

theorem w836271.v537254 (s : w836271) : Core :=
  s.w823173 s.w112242 (s.w237268 (s.w180964 s.w112242) (s.w907906 s.w112242))
    (s.w684684 s.w112242) (s.w678465 s.w112242) (s.w629875 s.w112242 s.w353806) s.w231628
    s.w097710 s.count
    (s.w913905 s.w112242 (s.w684684 s.w112242) (s.w678465 s.w112242) s.w846455 s.w993569 s.w016657)

theorem w836271.w490588 (s : w836271) (sizes : w450958) {G : ℕ → ℕ} (frame : w387988.w610544.w289413 G) :
    w204341 :=
  s.w741628 s.w709830 s.w368539 s.w496137
    (s.w283289 sizes s.w786390 s.descend s.w822899 G (s.w613350 sizes G frame))

theorem w836271.w067306 (s : w836271) (sizes : w450958) {G : ℕ → ℕ} (frame : w387988.w610544.w289413 G) :
    w898504 ∧ w650743 := by
  have sp : w898504 := by
    intro d η hη
    obtain ⟨κ, K₁, hκ, hK₁, core⟩ := s.v537254 η hη
    obtain ⟨R₀, -, hR₀⟩ := s.w490588 sizes frame d κ K₁ hκ hK₁
    obtain ⟨N₀, hN₀⟩ := core d R₀
    refine ⟨N₀, fun F _ _ hF A B C N hA hB hC w372906 w547986 hAN hBN w226095 hN => ?_⟩
    by_contra h
    push_neg at h
    exact hR₀ F hF (hN₀ F hF A B C N hA hB hC w372906 w547986 hAN hBN w226095 hN h.1 h.2)
  exact ⟨sp, s.w202282 sp⟩

end w387988.w898504
