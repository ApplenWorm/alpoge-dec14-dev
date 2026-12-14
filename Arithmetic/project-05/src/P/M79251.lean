module
public import P.M26525
public import P.M82260

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w607049 w439130.V

structure w473788.w126505 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : w473788 ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) where
  w821796 : ω.w402805 o ξ
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation k K K)
  e : Fin n → Fin ω.g → k
  independent : LinearIndependent k e
  w164313 : ∀ i a, ω.v080867 a o ξ (D i) = algebraMap k K (e i a)
  regular : ∀ b, ω.Λ b = ∅ → ∀ i l, D i (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def w473788.v721114 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w473788 ρ)
    {K : Type} [Field K] [Algebra k K] (ξ : Fin (r + 1) → K)
    (Q : ∀ (F : Type) [Field F] [NumberField F], w439130.V.v294081 K F → ℝ → Prop) : Prop :=
  ∃ A : ℝ, ∀ ε > (0 : ℝ), ∃ 𝒢 : Finset K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ z : w439130.V.v294081 K F, (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q F z t →
      t ≤ ε * logHeight (fun l => z.val (ξ l)) + A * ω.w166049 (fun l => z.val (ξ l)) +
        C * (1 + Real.log |(discr F : ℝ)|)

def w623583 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    v178736 ρ → ∀ (ω : w473788 ρ) (_ : ω.w606158), ω.v862333 → ω.v556251 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.v079265 o ξ →
      Nonempty (ω.w126505 o ξ)

def w806713 : Prop := w366495 → w578328 → w623583

def w765016 : Prop := w389554 Set.univ fun C L => C * (1 + L)

def w626652 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
    ∀ (ω : w473788 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.w126505 o ξ), ∀ (B : Type) [Finite B] (u : B → K) (i : B → Fin Φ.n), (∀ β, Φ.D (i β) (u β) ≠ 0) →
    ω.v721114 ξ fun F _ _ z t => ∃ a b, t = w449595 (fun β : Option B => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β))
      (fun β (_ : Unit) => β.elim 1 fun β => z.val (u β)) a b

def w793169 : Prop := w765016 → w626652

def v837920 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
    ∀ (ω : w473788 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.w126505 o ξ), ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → ω.w524619 o ξ σ → ∃ N : ℕ, ω.v721114 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      t = ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) +
        ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
          N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def w867066 : Prop := w626652 → v837920

def w058161 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
    ∀ (ω : w473788 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.w126505 o ξ), ω.v862333 → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ (ι' : Type) [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k),
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), w309589 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ω.v721114 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

def w869816 : Prop := w626652 → w058161

def w874317 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
    ∀ (ω : w473788 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.w126505 o ξ), ω.v862333 → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ s : MvPolynomial (Fin (r + 1)) k,
    aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ω.v721114 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def w812110 : Prop := w626652 → w058161 → w874317

def w743285 : Prop := w623583 → v837920 → w874317 → w568470 → w849153

def w493976 : Prop := w623583 → v837920 → w058161 → w568470 → w600196

def w601603 : Prop := w623583 → w570587

end w387988.w430892
