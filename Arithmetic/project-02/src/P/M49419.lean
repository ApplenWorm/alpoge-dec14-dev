module
public import P.M36394

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 w439130.V.v801307
open w439130.v896959 (w168457 w627752)
open w439130.V (w021680)

def w014311 : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (w021680 c x g)

def w177875 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n → (eval x den).coeff 0 ≠ 0 →
    w445050 p K n (β := β) den ≠ 0

def w527525 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (γ α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (τ : v409706 α β μ → ℝ)
    (γ' t s : ℝ) (w142515 : ℕ → ℝ) (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (x : v409706 α β μ → 𝓞 F)
    (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))),
    (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (w080701.w702044 p))) →
    (∀ i, (specialize (ϕ i ∘ c) den).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, w363468 p (w080701.w702044 p) n (specialize (ϕ i ∘ c) den) (fun l => specialize (ϕ i ∘ c) (num l)) e u
      (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ w142515 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤
      w142515 (j + 1)) →
    (∀ Q ∈ null (ι := v409706 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p (w080701.w702044 p) n k'
        (fun q => eval₂ ((WittVector.map C).comp (ϕ q.2))
          (fun l => w317477 p (fun _ : v409706 α β μ × Fin d => n) (w080701.w702044 p) (l, q.2))
          (w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1))
        (fun q => τ q.1) w142515
        (fun j _ => (∏ i, w199037 p _ (w080701.w702044 p) (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else G (j - 1))) (d + 1),
      ev (w080701.w702044 p) _ (fun q => ϕ q.2 (x q.1)) Q = 0) →
    (p : ℤ) ∣ Algebra.norm ℤ (x (.inr (.inl 1)) * w021680 c (fun l => x (.inl (.inl l))) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det)

def w789996 : Prop :=
  w740849 → w086682 → w362138 → w014311 → w527525

end w439130.v262029.w487073.w836271
