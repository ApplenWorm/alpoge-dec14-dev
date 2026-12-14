import P.M93332
import P.M19216

set_option autoImplicit false
noncomputable section
namespace w056784.w023567
open Matrix Complex w810138 w228282 Filter Topology
open MvPolynomial (aeval)
open w299695 (w524132 E w731930)
open w228282.w642562 (w870640 ht w909225 w654877 w892880 w317680 v974390 v720774)
open w228282.w642562.w231710
open w056784.H (w558988 v337716)

def w676963 {γ ν : Type} [Fintype ν] (Y : ℕ) (κ : γ → ℂ) (x v : ν → ℂ) : Prop := ∃ y : ℂ → ν → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧
  HasDerivAt y v 0 ∧ ∀ f, w943200 Y f → aeval (Sum.elim κ x) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim κ (y s)) f = 0
def v054026 {ι σ F : Type} [Field F] (y : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) (s : σ) (j : ι) : F :=
  -aeval (y ∘ w802353 I j) (MvPolynomial.pderiv (some s) (P j)) / aeval (y ∘ w802353 I j) (MvPolynomial.pderiv none (P j))
def w802107 : Prop := ∀ (ι σ F : Type) [Fintype ι] [Fintype σ] [Field F] [CharZero F] (Y Z : ℕ) (z : ι → F) (I : σ → ι) P,
  w151962 Y Z z I P → w524132 Y → Fintype.card ι ≤ Y → w731930 20 Y ≤ Z → ∃ q : Set (MvPolynomial ι ℤ), (∀ f ∈ q, aeval z f = 0) ∧
    (∀ f, w943200 Y f → aeval z f = 0 → f ∈ q) ∧ (∀ 𝒟, (∀ j, w269440 MvPolynomial.X 𝒟 (MvPolynomial.rename (w802353 I j) (P j)) ∈ q) →
      ∀ f ∈ q, w269440 MvPolynomial.X 𝒟 f ∈ q) ∧ ∀ s, ∀ f ∈ q, ∃ f' ∈ q, ∀ (K : Type) [Field K] (y : ι → K),
      (∀ j, aeval (y ∘ w802353 I j) (MvPolynomial.pderiv none (P j)) ≠ 0) →
        aeval y f' = (∏ j, aeval (y ∘ w802353 I j) (MvPolynomial.pderiv none (P j))) * w269440 y (v054026 y I P s) f
def w606822 : Prop := ∀ (γ ν : Type) [Fintype γ] [Fintype ν] (k : w870640) (X Y : ℕ) (κ : γ → k) (x : ν → k),
  v568754 X Y (Sum.elim κ x) → ∀ v ∈ w978905 (w731930 4 X) κ x, w676963 Y (v337716 κ) (v337716 x) (v337716 v)
def w641060 : Prop := ∀ (ι : Type) [Fintype ι] (k : w870640) (X Y : ℕ) (z : ι → k) (𝒟 : ι → MvPolynomial ι ℤ) (c : ℂ), v568754 X Y z →
  (∀ j, w943200 Y (𝒟 j)) → (fun j => aeval z (𝒟 j)) ∈ w040741 (w731930 4 X) z → ∀ y : ℂ → ι → ℂ, y 0 = v337716 z →
  (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt y (fun j => c * aeval (y s) (𝒟 j)) s) →
    ∀ f, w943200 Y f → aeval z f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (y s) f = 0
variable {g r M : ℕ}
def w560654 (N : ℕ) (T : w300491 (g + r)) (c₀ : w570889 r → w529675 g M) : Prop := ∀ v : w247873 g r M → ℂ,
  w676963 N (fun o : Option (w529675 g M) => o.elim (w642562.w882505 M) (v455516 M (c₀ none) (v918804 T)))
    (fun p => w228282.co M T p / w228282.co M T (p.1, c₀ p.1)) v →
  ∃ Δ : w300491 (g + r), Δ.IsSymm ∧ v918804 Δ = 0 ∧ ∀ p, v p = v974390 M (v918804 T) (c₀ p.1) (w226452 T p.1) (w226452 Δ p.1) p.2
def w067418 : Prop := ∀ g M, v080436 7 g M → ∀ r R, w863139 g r M R → ∀ T ∈ w982834 g r, ∀ c₀ : w570889 r → w529675 g M,
  (∀ o, w228282.co M T (o, c₀ o) ≠ 0) → w560654 (E 10 R) T c₀
def w146287 {ν : Type} {k : w870640} [NumberField k] (W : Submodule k (ν → k)) (x : ν → k) (w757149 : ValuationSubring ℂ → Prop)
    (Y : ℝ) : Prop := ∀ (τ : Type) [Fintype τ] (ρ a n : ℕ) (d : Fin ρ → ν → k) (w553964 : ν → Bool) (t : τ → k) (y y' : k),
  0 < a → ρ = Module.finrank k W → (∀ i, d i ∈ W) → y' ≠ 0 →
  (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, w553964 j = true → x j ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
      (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ w757149 O → v (x j) = 1) ∧ ∀ E R, w650785 v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
      w988684 v (w641249 w553964 x d) (w895879 v w553964 x) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) → w877789 (y / y') ≤ a * Y + n * (ht t + 1)

abbrev w217210 (M : ℕ) (T : w300491 (g + r)) := {c : w570889 r → w529675 g M // ∀ o, w228282.co M T (o, c o) ≠ 0}
instance (T : w300491 (g + r)) : Fintype (w217210 M T) := Fintype.ofFinite _
structure w632472 (g r M : ℕ) (k : w870640) (X α : Type) where
  T : w300491 (g + r)
  c₀ : w217210 M T
  e : X → w570889 r → ℤ
  𝒟 : w529675 g M → w529675 g M → w529675 g M → w785210 g M
  W : w529675 g M → w785210 g M
  a : α → k
  ζ : k
  u : w529675 g M → k
  x : w217210 M T × (w247873 g r M ⊕ X) → k
  A : w570889 r → w529675 g M → w529675 g M → k
  w757149 : ValuationSubring ℂ → Prop
namespace w632472
variable {k : w870640} {X α : Type} [Fintype X] [Fintype α] (D : w632472 g r M k X α)
abbrev w648101 := w217210 M D.T × (w247873 g r M ⊕ X)
abbrev Φ := w217210 M D.T × X
def v760515 : α ⊕ Option (Fin 4 × w529675 g M) → k := Sum.elim D.a (w500984 D.ζ D.u 0 0)
def w131897 (v : D.w648101 → k) (p : w247873 g r M) : k := ∑ c, D.A p.1 p.2 c * v (D.c₀, .inl (p.1, c))
def w511031 (v : D.w648101 → k) (j : D.Φ) : k := (D.x (j.1, .inr j.2))⁻¹ * v (j.1, .inr j.2)
def v413562 (δ : D.w648101 → k) (φ : D.Φ → k) (c : w217210 M D.T) (χ : X) : k := φ (c, χ) - ∑ o, D.e χ o *
  aeval (w500984 D.ζ D.u (fun b => D.w131897 δ (o, b)) fun b => D.x (c, .inl (o, b))) (D.W (c.1 o))
def w599387 (v : D.w648101 → k) (Δ : w300491 (g + r)) : Prop := Δ.IsSymm ∧ v918804 Δ = 0 ∧ ∀ c : w217210 M D.T,
  (∀ p, (v (c, .inl p) : ℂ) = v974390 M (v918804 D.T) (c.1 p.1) (w226452 D.T p.1) (w226452 Δ p.1) p.2) ∧
  ∀ χ, (D.w511031 v (c, χ) : ℂ) = ∑ o, D.e χ o * w169090 M D.T Δ (c.1 o) o 0 0
def w760012 (v : AbsoluteValue k ℝ) (c : w217210 M D.T) : Prop := ∀ p, v (D.x (c, .inl p)) ≤ 1
structure v364617 (N : ℕ) : Prop where
  w641148 : w524132 N
  card : 2 * Fintype.card D.w648101 + Fintype.card (α ⊕ w550987 g r M X) ≤ N
  mem : D.T ∈ w982834 g r
  ζ : (D.ζ : ℂ) = w642562.w882505 M
  u : ∀ c, (D.u c : ℂ) = v455516 M (D.c₀.1 none) (v918804 D.T) c
  x : ∀ c j, (D.x (c, j) : ℂ) = w902116 c.1 D.e D.T j
  w636601 : w632181 (v918804 D.T) (D.c₀.1 none) D.𝒟 D.W
  sq : ∀ c, w558988 N (D.W c) ∧ ∀ a b, w558988 N (D.𝒟 c a b)
  e : ∀ χ, ∑ o, D.e χ o = 0 ∧ ∀ o, (D.e χ o).natAbs ≤ N
  cons : ∃ (n : ℤ) (s : Finset (w892880 r)) (b : w892880 r → X), n ≠ 0 ∧ n.natAbs ≤ N ∧
    ∀ χ o, n * D.e χ o = ∑ μ ∈ s, D.e χ (some μ) * D.e (b μ) o
  A : ∀ o w b, v974390 M (v918804 D.T) (D.c₀.1 none) 0 w b = ∑ c, D.A o b c * v974390 M (v918804 D.T) (D.c₀.1 o) (w226452 D.T o) w c
  tan : w560654 N D.T D.c₀.1
  om : ∀ (v : AbsoluteValue k ℝ) E c o, w650785 v E → v 2⁻¹ ≤ E → (∀ b, v (D.u b) ≤ E ∧ v (D.u b)⁻¹ ≤ E) → D.w760012 v c →
    ∃ A : w529675 g M → w529675 g M → k, (∀ a b, v (A a b) ≤ E ^ N) ∧
      ∀ w b, v974390 M (v918804 D.T) (D.c₀.1 none) 0 w b = ∑ a, A b a * v974390 M (v918804 D.T) (c.1 o) (w226452 D.T o) w a
  tor : ∀ (v : AbsoluteValue k ℝ) c χ (O : ValuationSubring ℂ), D.w760012 v c → (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ D.w757149 O →
    v (D.x (c, .inr χ)) = 1
  par : ∀ (Δ : w300491 (g + r)) (S : w300491 r), Δ.IsSymm → v918804 Δ = 0 → S.IsSymm →
    (∀ f, w943200 N f → aeval (Sum.elim (v337716 D.a) (w902116 D.c₀.1 D.e D.T)) f = 0 →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (v337716 D.a) (w902116 D.c₀.1 D.e (w754461 D.T Δ S s))) f = 0) →
    ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), w902116 D.c₀.1 D.e (w754461 D.T Δ S s) j = w902116 D.c₀.1 D.e D.T j
end w632472
def w662836 (P : ∀ {g r M : ℕ} {k : w870640} [NumberField k] {X α γ : Type} [Fintype X] [Fintype α] [Fintype γ],
    w632472 g r M k X α → ℕ → (γ → k) → Prop) : Prop := ∀ g r M (k : w870640) [NumberField k] (X α γ : Type) [Fintype X] [Fintype α]
  [Fintype γ] (D : w632472 g r M k X α) N (κ : γ → k), D.v364617 N → Set.range D.v760515 ⊆ Set.range κ → P D N κ
def w719686 : Prop := w662836 fun D N κ => ∀ X Y, N ≤ X → v568754 X Y (Sum.elim κ D.x) → ∀ v ∈ w978905 (w731930 4 X) κ D.x, ∃ Δ, D.w599387 v Δ
def w344126 : Prop := w662836 fun {_ _ _ k} _ {_ _ γ} _ _ _ D N κ => ∀ (γ' : Type) [Fintype γ'] (κ' : γ' → k) Y δ Δ φ, N ≤ Y →
  Fintype.card γ ≤ Y → δ ∈ w978905 Y κ D.x → D.w599387 δ Δ → Set.range κ ∪ Set.range (D.w131897 δ) ⊆ Set.range κ' →
  Sum.elim (0 : D.w648101 → k) φ ∈ w978905 (w731930 9 Y) κ' (Sum.elim D.x (D.w511031 δ)) →
    (fun j : D.w648101 => Sum.elim (fun _ => 0) (fun χ => D.x j * φ (j.1, χ)) j.2) ∈ w978905 Y κ D.x
def w104943 : Prop := w662836 fun {_ r M _} _ {_ _ _} _ _ _ D N κ => ∀ δ Δ φ, D.w599387 δ Δ → Set.range (D.w131897 δ) ⊆ Set.range κ →
  Sum.elim δ φ ∈ w978905 (w731930 9 N) κ (Sum.elim D.x (D.w511031 δ)) → ∃ S : w300491 r, S.IsSymm ∧ ∀ c χ, (D.v413562 δ φ c χ : ℂ) =
    ∑ o, D.e χ o * (v720774 M (v918804 D.T) (D.c₀.1 none) 0 (w226452 Δ o) + 2 * Real.pi * I * (2 * v385319 S o))
def w793860 : Prop := w662836 fun D N κ => ∀ X Y δ Δ φ, w731930 9 N ≤ X → v568754 X Y (Sum.elim κ (Sum.elim D.x (D.w511031 δ))) → D.w599387 δ Δ →
  Set.range (D.w131897 δ) ∪ Set.range (D.v413562 δ φ D.c₀) ⊆ Set.range κ →
  Sum.elim δ φ ∈ w978905 (w731930 4 X) κ (Sum.elim D.x (D.w511031 δ)) → δ = 0
def w632472.w328365 {k : w870640} {X α : Type} (D : w632472 g r M k X α) {ρ : ℕ} (d : Fin ρ → D.w648101 → k) : Prop :=
  ∃ I : Fin ρ → w247873 g r M, (Matrix.of fun j i => D.w131897 (d i) (I j)) = 1
def w920300 : Prop := w662836 fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.w648101 → k)) (Y : ℝ), W ≠ ⊥ →
  (∀ v ∈ W, ∃ Δ, D.w599387 v Δ) → w146287 W D.x D.w757149 Y → ht κ + 1 ≤ Y →
  (∃ δ ∈ W, δ ≠ 0 ∧ D.w131897 δ = 0 ∧ D.v413562 δ 0 D.c₀ = 0 ∧ ht (D.w511031 δ) ≤ w731930 9 N * Y) ∨ ∃ (ρ : ℕ) (d : Fin (ρ + 1) → D.w648101 → k),
    ρ + 1 = Module.finrank k W ∧ (∀ i, d i ∈ W) ∧ D.w328365 d ∧ ht (D.w131897 (d 0)) ≤ w731930 9 N * Y
def w296086 : Prop := w662836 fun {_ _ _ k} _ {_ _ _} _ _ _ D N κ => ∀ (W : Submodule k (D.w648101 ⊕ D.Φ → k)) (Y : ℝ) ρ
  (d : Fin (ρ + 1) → D.w648101 → k) (φ : Fin (ρ + 1) → D.Φ → k), ρ + 1 = Module.finrank k W →
  (∀ i, Sum.elim (d i) (φ i) ∈ W ∧ ∃ Δ, D.w599387 (d i) Δ) → D.w328365 d → Set.range (D.w131897 (d 0)) ⊆ Set.range κ →
  (∀ c, D.v413562 (d 0) (φ 0) c = D.v413562 (d 0) (φ 0) D.c₀) → w146287 W (Sum.elim D.x (D.w511031 (d 0))) D.w757149 Y → ht κ + 1 ≤ Y →
    ht (D.v413562 (d 0) (φ 0) D.c₀) ≤ w731930 9 N * Y
def w811879 : Prop := w662836 fun {_ _ _ k} _ {_ _ _} _ _ _ D N _ => ∀ t, w654877 k D.w757149 t →
  ht D.x ≤ E 3 N * (ht D.v760515 + (w909225 k + t + Module.finrank ℚ k))
def w424917 : Prop := w811879 → w134636

end w056784.w023567
