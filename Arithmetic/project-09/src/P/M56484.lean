module
public import P.M71008
public import P.M52671
public import P.M58801

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

def v023688 (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

inductive w667447 (ι V : Type)
  | t (z : V) (T : Finset ι) (θ : ℝ)
  | c (ω : ι → ℝ≥0) (γ : ℝ)
namespace w667447
variable {ι V : Type}
def v364617 (k : ℕ) : w667447 ι V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k
def w231743 (A : Set V) : w667447 ι V → Prop
  | .t z _ _ => z ∈ A
  | .c _ _ => True
end w667447

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def w124998 : w667447 ι V → Submodule (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N)
  | .t z T θ => w181772 p dep _ N (w084218 dep _ (w664217 p _ (y z)) (w502878 T) (θ * N))
  | .c ω γ => w181772 p dep _ N (w240864 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def w726233 (x x' : w689164 (w667447 ι V)) : ℝ :=
  w850890 (x.eval (w124998 p dep N y)) (x'.eval (w124998 p dep N y)) / Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N)
end

structure w793557 (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : w689164 (w667447 ι V)
structure v922959 (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pl : List (w793557 ι V)
def v922959.S {ι V : Type} (r : v922959 ι V) : w689164 (w667447 ι V) := .atom (.t r.z r.T r.θ)
def v922959.K {ι V : Type} (o : V) (r : v922959 ι V) : w689164 (w667447 ι V) :=
  .v350108 (.atom (.c r.ω r.γ)) (r.pl.map fun f => f.P ⊓ .atom (.t o {f.ϖ} (f.g + r.θ)))

structure w673368 : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (v922959 ι V)
attribute [instance] w673368.fin w673368.dec
namespace w673368
variable (T : w673368)
structure v855993 : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => w560388.w779380.w756867 (r.K T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules, r.S.v783589 (w667447.v364617 T.k) ∧ (r.K T.o).v783589 (fun a => a.v364617 T.k ∧ a.w231743 T.small) ∧
    ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
def w828347 (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * w726233 p T.dep N y r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (w726233 p T.dep N y r.S f.P + w726233 p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, v023688 (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * v023688 (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  w031609 : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ v023688 (y r.z f.ϖ) ∧
          2 * v023688 (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def w165908 (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → v023688 M ≤ T.k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.w828347 p N y fun v l => v023688 (y v l) / J
end w673368
def v700657 : Prop := ∀ T : w673368, T.v855993 → ∃ J₀ Q : ℕ, T.w165908 J₀ Q
def w032986 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ T : w673368, T.v855993 → T.w165908 (F T.k) (F T.k)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
def w783971 (r : w300491 p κ (v129527 K fun _ : ι => n)) : Submodule K (v129527 K fun _ : ι => n) :=
  (w360719 p (fun _ : κ => n) K 1 1 ⊓ w271546 p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap
def null (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → v129527 K fun _ : ι => n) :
    ℕ → Submodule K (v129527 K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => null r τ γ U j ⊔ w271546 p _ K 1 k ⊓ w271546 p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ w783971 p K n k r ⊔ null r τ γ U j) * w271546 p _ K 1 k
end
def v665907 {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop := F.totalDegree ≤ k ∧ ∀ a, Q * v023688 (F.coeff a) ≤ J

def v285448 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, v023688 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, v665907 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, v665907 k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        v023688 (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (v023688 (eval z (u j f)) / J)) →
    M ≠ 0 → v023688 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (w080701.w702044 p) n k (fun i => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)) τ γ
        (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z) F = 0

open NumberField in
def w763284 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ v023688 (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (v023688 (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → v023688 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (w080701.w702044 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (w080701.w702044 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, w199037 p _ _ (X (u j, i))) ^ g j) s,
        ev (w080701.w702044 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end w439130
