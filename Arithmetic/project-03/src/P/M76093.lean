module
public import P.M93135
public import P.M99312

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655
open w439130.w966260.v542217 (w007973 pull v483322)

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type}

def w418905 (f : MvPolynomial ι ℤ) : WittVector p (w007973 K 2 ι) := aeval (w317477 p (fun _ : ι => 2) K) f

def w899055 (f : MvPolynomial ι ℤ) : w007973 K 2 ι := (w418905 p K f).coeff 0 ^ p

def w298735 (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (w007973 K 2 ι) :=
  Submodule.span K {a | ∃ i, ∃ j < 2, a = (w418905 p K (ρ i)).coeff j} * w271546 p _ K 1 b

def w175660 (ρ : κ → MvPolynomial ι ℤ) (b : ℕ) : Submodule K (w007973 K 2 ι) :=
  w783971 p K 2 b (fun i => w418905 p K (ρ i)) * w271546 p _ K 1 b

structure w427842 (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (t : ℕ)
    (𝒯 : w007973 K 2 ι →ₗ[K] w007973 K 2 ι) : Prop where
  degree : ∀ (τ : ι → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ A ∈ w271546 p _ K τ γ,
    𝒯 A ∈ w271546 p _ K τ (γ + t * t₀)
  w800170 : ∀ h A, 𝒯 (w899055 p K h * A) = w899055 p K h * 𝒯 A
  value : ∀ x : w300491 p ι K, w090242 (Set.range ρ) Δ x → ∀ A,
    ev K _ x (𝒯 A) = (aeval x Δ).coeff 0 ^ (2 * p) * ev K _ x A
  null : ∀ b, ∀ A ∈ w298735 p K ρ b, 𝒯 A ∈ w175660 p K ρ (b + t)
end Defs

def w907463 {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (Δ : MvPolynomial ι ℤ) (c : ℕ) : Prop :=
  ∀ N : ℕ, ∃ η : ι → MvPolynomial (ι ⊕ Option κ) ℤ,
    (∀ l, ∀ m ∈ (η l).support, 1 ≤ ∑ i, m (.inr (some i)) ∧ m (.inr none) ≤ 2 * ∑ i, m (.inr (some i)) ∧
      ∑ l', m (.inl l') ≤ c * ∑ i, m (.inr (some i))) ∧
    ∀ i, aeval (fun l => X (.inl l) + η l) (ρ i) - (rename .inl (ρ i) - X (.inr (some i))) ∈
      Ideal.span (Set.range fun i : κ => (X (.inr (some i)) : MvPolynomial (ι ⊕ Option κ) ℤ)) ^ N ⊔
        Ideal.span {X (.inr none) * rename .inl Δ - 1}

def w856342 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p] (f : MvPolynomial ι ℤ),
  (∀ (c : ℕ) (τ : ι → ℝ) (t : ℝ), f.totalDegree ≤ c → 0 ≤ t → (∀ l, τ l ≤ t) →
    (w418905 p K f).coeff 0 ∈ w271546 p _ K τ (c * t / p) ∧ (w418905 p K f).coeff 1 ∈ w271546 p _ K τ (c * t)) ∧
  w899055 p K f = w199037 p _ K (map (Int.castRingHom K) f) ∧
  ∀ (S : Type) [CommRing S] [Algebra K S] (x : w300491 p ι S), ∀ j < 2,
    ev K _ x ((w418905 p K f).coeff j) = (aeval x f).coeff j

def w850287 : Prop := ∀ (K β : Type) [Field K] [IsAlgClosed K] [Fintype β] (ν : β → Polynomial K)
  (h : MvPolynomial β K), (∀ b, ν b ≠ 0) →
  (∀ x : β → K, (∀ b, (ν b).eval (x b) = 0 ∧ (Polynomial.derivative (ν b)).eval (x b) ≠ 0) → eval x h = 0) →
    (∏ b, Polynomial.aeval (X b) (Polynomial.derivative (ν b))) ^ 2 * h ∈
      Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K))

def w096530 : Prop := ∀ (K β : Type) [Field K] [Fintype β] (ν : β → Polynomial K) (r : MvPolynomial β K),
  r ∈ Ideal.span (Set.range fun b => (Polynomial.aeval (X b) (ν b) : MvPolynomial β K)) →
    (∀ b, r.degreeOf b < (ν b).natDegree) → r = 0

def w991324 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
  (Δ : MvPolynomial ι ℤ) (c : ℕ), w907463 ρ Δ c → (∀ i, (ρ i).totalDegree ≤ c) → Δ.totalDegree ≤ c →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], p ≠ 2 → (w418905 p K Δ).coeff 0 ≠ 0 →
    ∃ 𝒯, w427842 p K ρ Δ (9 * c + 2) 𝒯

variable (G : ℕ → ℕ)

def w180154 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : v810778 ι) (g : ℕ), 𝒟.v686540 g →
  w907463 𝒟.rel 𝒟.v511422 (G g) ∧ (∀ l, v992012 (G g) (𝒟.rel l)) ∧ v992012 (G g) 𝒟.v511422 ∧ v992012 (G g) 𝒟.lead

def v287214 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : v810778 ι) (g : ℕ), 𝒟.v686540 g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ w271546 p (fun _ : ι => 2) K 1 g,
    ∃ A' ∈ w271546 p (fun _ : ι => 2) K 1 (G g), (∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0) ∧
      w899055 p K 𝒟.v511422 ^ g * A - A' ∈ w298735 p K 𝒟.rel (G g)

def w112445 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : v810778 ι) (g : ℕ), 𝒟.v686540 g →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ∀ A ∈ w271546 p (fun _ : ι => 2) K 1 g,
    ∃ r : w007973 K 2 ι, (∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree) ∧
      w899055 p K 𝒟.lead ^ g * A - r ∈
        Submodule.span K (Set.range fun l => (w418905 p K (𝒟.rel l)).coeff 0) * w271546 p _ K 1 (G g)

def v092584 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : v810778 ι) (g : ℕ), 𝒟.v686540 g →
  ∃ e ≤ G g, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    ∀ A ∈ w271546 p (fun _ : ι => 2) K 1 g, (∀ x : w300491 p ι K, w090242 (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A = 0) →
      w899055 p K 𝒟.E ^ e * A ∈ w298735 p K 𝒟.rel (G g)

def w933120 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : v810778 ι) (g : ℕ), 𝒟.v686540 g →
  ∃ t ≤ G g, ∀ a : ℕ, ∃ e k : ℕ, e + k ≤ G (g + a) ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p], p ≠ 2 →
    ∀ (u : ι) (τ : ι → ℝ) (t₀ γ : ℝ) (P R : w007973 K 2 ι) (x₀ : w300491 p ι K), (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      P ∈ w271546 p _ K τ γ → P ∈ w271546 p _ K 1 g → R ∈ w271546 p _ K 1 g →
      (∀ x : w300491 p ι K, w090242 (Set.range 𝒟.rel) 𝒟.E x → ev K _ x P = (x u).coeff 0 ^ p * ev K _ x R) →
      w090242 (Set.range 𝒟.rel) 𝒟.E x₀ → ev K _ x₀ P ≠ 0 →
      ∃ Y B : w007973 K 2 ι, Y ∈ w271546 p _ K τ (a * γ + t * t₀) ∧ Y ∈ w271546 p _ K 1 k ∧ B ∈ w271546 p _ K 1 k ∧
        w899055 p K 𝒟.E ^ e * (Y - w899055 p K (X u) ^ a * B) ∈ w175660 p K 𝒟.rel k ∧ ev K _ x₀ Y ≠ 0

def w627607 {ι κ : Type} (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) :
    κ ⊕ Fin 2 → MvPolynomial (ι ⊕ Fin 3) ℤ := Sum.elim (fun i => rename .inl (ρ i))
  ![X (.inr 1) - X (.inr 0) * rename .inl E, X (.inr 2) - X (.inl u) ^ a * X (.inr 1) ^ e]

def w903410 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (E : MvPolynomial ι ℤ)
  (u : ι) (d a e k g : ℕ), d + a + e + k ≤ g → E.totalDegree ≤ g → ∀ k' ≥ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (τ : ι ⊕ Fin 3 → ℝ) (γ' : ℝ) (γ : ℕ → ℝ)
    (Y B : Fin d → w007973 K 2 ι), (∀ i, Y i ∈ w271546 p _ K (τ ∘ .inl) γ' ∧ Y i ∈ w271546 p _ K 1 k ∧ B i ∈ w271546 p _ K 1 k ∧
      w899055 p K E ^ e * (Y i - w899055 p K (X u) ^ a * B i) ∈ w175660 p K ρ k) →
    d * (γ' + e * τ (.inr 1)) ≤ γ 0 →
    ∏ i, w199037 p _ K (X (.inr 1, i)) ^ e * pull p K 2 (fun l => (.inl l, i)) (Y i) ∈
      null (ι := (ι ⊕ Fin 3) × Fin d) (κ := (κ ⊕ Fin 2) × Fin d) (φ := Unit) p K 2 k'
        (fun q => aeval (fun l => w317477 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) K (l, q.2)) (w627607 ρ E u a e q.1))
        (fun q => τ q.1) γ (fun _ _ => (∏ i, w199037 p _ K (X (.inr 2, i))) ^ 1) 1

def w752548 : Prop := ∀ G G', Lift G G' → w180154 G'
def w110458 : Prop := w856342 → w991324
def w221155 : Prop := w856342 → ∀ G G', Lift G G' → w180154 G → v287214 G'
def w788409 : Prop := w856342 → w883086 → ∀ G G', Lift G G' → w180154 G → w112445 G'
def w970710 : Prop := w856342 → w927302 → w850287 → w096530 → ∀ G G', Lift G G' →
  w180154 G → v287214 G → w112445 G → v092584 G'
def w827254 : Prop := w856342 → w991324 → ∀ G G', Lift G G' → w180154 G → v092584 G → w933120 G'
def w012601 : Prop := v483322 → w856342 → ∀ G G', Lift G G' → w903410 G'

end w439130.w250134.w618655
