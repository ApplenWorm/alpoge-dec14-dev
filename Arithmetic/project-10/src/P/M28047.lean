module
public import P.M16869

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w740849
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.V.v801307

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}

def w101140 (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    w300491 p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (w007973 K n (v409706 α β μ × Fin d)) := fun q =>
  eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : v409706 α β μ × Fin d => n) K (l, q.2))
    (w101214 (den q.2) (num q.2) e u a E mon q.1)

def v485645 (G : ℕ → ℕ) : ℕ → Unit → w007973 K n (v409706 α β μ × Fin d) := fun j _ =>
  (∏ i, w199037 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1))

def w767405 (k' : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (τ : v409706 α β μ → ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ) (j : ℕ) :
    Submodule K (w007973 K n (v409706 α β μ × Fin d)) :=
  null (ι := v409706 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
    (w101140 p K n den num e u a E mon) (fun q => τ q.1) γ (v485645 p K n G) j

def w516845 (j : Fin 4) (i : Fin d) : w007973 K n (v409706 α β μ × Fin d) :=
  w199037 p _ K (X ((.inr (.inl j) : v409706 α β μ), i))

def w991323 (den : Fin d → MvPolynomial α (WittVector p K)) (i : Fin d) : w007973 K n (v409706 α β μ × Fin d) :=
  (eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : v409706 α β μ × Fin d => n) K ((.inl (.inl l) : v409706 α β μ), i))
    (den i)).coeff 0 ^ p ^ (n - 1)

def w881378 (e : σ → α) (h : MvPolynomial σ K) (i : Fin d) : w007973 K n (v409706 α β μ × Fin d) :=
  w199037 p _ K (rename (fun s => ((.inl (.inl (e s)) : v409706 α β μ), i)) h)

def w076424 (den : Fin d → MvPolynomial α (WittVector p K)) (E : ℕ) : w007973 K n (v409706 α β μ × Fin d) :=
  ∏ i, (w516845 (β := β) (μ := μ) p K n 1 i * w991323 (β := β) (μ := μ) p K n den i) ^ E

def w453350 [Fintype μ] (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) :
    w007973 K n (v409706 α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • w199037 p _ K (X ((.inr (.inr (.inr (b, j, true))) : v409706 α β μ), i))

def w817672 [Fintype μ] (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K)
    (a' E : ℕ) (G : ℕ → ℕ) (b : Fin d → μ) : w007973 K n (v409706 α β μ × Fin d) :=
  w076424 (β := β) (μ := μ) p K n den E * ∏ i : Fin d, (w453350 (β := β) p K n mon (h i) (b i) i ^ (a' + G i) *
    ∏ i' ∈ Finset.univ.erase i, w516845 (β := β) (μ := μ) p K n 3 i' ^ G i)
end

def w668553 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n k : ℕ) {ι κ : Type}
  (r : w300491 p κ (w007973 K n ι)) (q : κ), 0 < n → 1 ≤ k → (r q).coeff 0 ^ p ^ (n - 1) ∈ w783971 p K n k r

def w533142 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  [Fintype μ] (n d k a E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ), 0 < n → 1 ≤ k →
  ∀ i : Fin d,
    w516845 (β := β) (μ := μ) p K n 1 i - w516845 (β := β) (μ := μ) p K n 0 i * w991323 (β := β) (μ := μ) p K n den i ∈
        w783971 p K n k (w101140 p K n den num e u a E mon) ∧
    w516845 (β := β) (μ := μ) p K n 2 i -
        w199037 p _ K (X ((.inl (.inl u) : v409706 α β μ), i)) ^ a * w516845 (β := β) (μ := μ) p K n 1 i ^ E ∈
        w783971 p K n k (w101140 p K n den num e u a E mon) ∧
    (∀ b j, w199037 p _ K (X ((.inr (.inr (.inr (b, j, true))) : v409706 α β μ), i)) -
        (w199037 p _ K (X ((.inr (.inr (.inl b)) : v409706 α β μ), i)) *
            w881378 (β := β) (μ := μ) p K n e (monomial (mon j) 1) i +
          w516845 (β := β) (μ := μ) p K n 3 i * w199037 p _ K (X ((.inr (.inr (.inr (b, j, false))) : v409706 α β μ), i))) ∈
        w783971 p K n k (w101140 p K n den num e u a E mon)) ∧
    ∀ k₀ ≤ k, (w783971 p K n k₀ (rel p K n (den i) (num i))).map
        (pull p K n (fun l : α ⊕ β => ((.inl l : v409706 α β μ), i))).toLinearMap ≤
      w783971 p K n k (w101140 p K n den num e u a E mon)

def w388873 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₁ : ℕ, ∀ k' ≥ c₁,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : v409706 α β μ → ℝ) (γ' t : ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ),
    (∀ i, (den i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) →
    (∀ i, w363468 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    ∃ h : Fin d → MvPolynomial σ K, (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) ∧
      w076424 (β := β) (μ := μ) p K n den E * ∏ i, w881378 (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
        (w767405 p K n k' den num e u a E mon τ γ G 1 ⊔ w783971 p K n k' (w101140 p K n den num e u a E mon)) *
          w271546 p _ K 1 c₁

def w378302 : Prop := ∀ (d N n a' κ E c₁ : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (a : ℕ) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K) (τ : v409706 α β μ → ℝ) (t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ i, (h i).IsHomogeneous κ) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    w076424 (β := β) (μ := μ) p K n den E * ∏ i, w881378 (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
      (w767405 p K n k' den num e u a E mon τ γ G 1 ⊔ w783971 p K n k' (w101140 p K n den num e u a E mon)) *
        w271546 p _ K 1 c₁ →
    ∀ b : Fin d → μ, w817672 (β := β) p K n den mon h a' E G b ∈ w767405 p K n k' den num e u a E mon τ γ G (d + 1)

def w690241 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype μ]
  [DecidableEq μ] (n d κ a' E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ)
  (h : Fin d → MvPolynomial σ K) (G : ℕ → ℕ) (x : w300491 p (v409706 α β μ × Fin d) K), 0 < n →
  Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) →
  (∀ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
    (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 ≠ 0) →
  ∃ b : Fin d → μ, ev K _ x (w817672 (β := β) p K n den mon h a' E G b) ≠ 0

def w035076 : Prop := v483322 → w668553 → w533142
def w641767 : Prop := v483322 → w533142 → w388873
def w282373 : Prop := w389789 → w533142 → w378302

theorem w761214 (w699032 : w668553) (w546284 : w035076) (one : w641767)
    (descend : w282373) (last : w690241) : w236609 := by
  intro w564485 w691511 d N n k a a' κ E hn
  have hb := w546284 w564485 w699032
  obtain ⟨c₁, hc₁⟩ := one w564485 hb d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := descend w691511 hb d N n a' κ E c₁ hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨max k₀ c₁, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden w295639 hsurj hτ hs w225853 w528902
    hγ x hx => ?_⟩
  by_contra w713276
  push Not at w713276
  obtain ⟨h, hh, hstart⟩ :=
    hc₁ k' (le_of_max_le_right hk') p K α β σ μ den num e u mon τ γ' t γ G hden hτ w225853 w528902
  obtain ⟨b, hb'⟩ := last p K α β σ μ n d κ a' E den mon h G x hn w295639 hsurj hh w713276
  exact hb' (hx _ (hk₀ k' (le_of_max_le_left hk') p K α β σ μ den num e u a mon h τ t s γ hden w295639 hsurj
    (fun i => (hh i).2) hτ hs hγ hstart b))

end w439130.v262029.w487073.w740849
