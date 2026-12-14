import P.M44363
import P.M28987
import P.M57941

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959
open w357961.w560388 (w689164 w850890)

abbrev v608917 (p : ℕ) [Fact p.Prime] : Type := WittVector p (w080701.w702044 p)

def w370835 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := v023688 (Algebra.norm ℤ x) / Module.finrank ℚ F

def w837088 {F : Type} [Field F] [NumberField F] {ι : Type} (k Q : ℕ) (J : ℝ) (ρ : MvPolynomial ι (𝓞 F)) : Prop :=
  ρ.totalDegree ≤ k ∧ ∀ a, Q * w168457 (ρ.coeff a) ≤ J

def w793878 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n k : ℕ) (ρ : κ → MvPolynomial ι (v608917 p)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) : ℕ → Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n) :=
  null (φ := Unit) p (w080701.w702044 p) n k
    (fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)) τ γ
    fun j _ => w199037 p _ _ (X (u j)) ^ g j

def w546075 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n s k : ℕ) (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ w793878 p n k ρ u g τ γ s, ev (w080701.w702044 p) (fun _ : ι => n) z G = 0

section Calculus
variable (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ)

def w923919 (ok : 𝓞 F → Prop) : Prop :=
  ∀ (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F),
    (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) → (∀ i, w837088 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ ok (z (u j)) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (z (u j)) / J)) →
    M ≠ 0 → w370835 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* v608917 p), IsUnit (σ M) ∧ k < p ∧
      w546075 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ

def w509073 : Prop := w923919 F ι κ n s k Q J fun u => u ≠ 0

def w265919 : Prop := w923919 F ι κ n s k Q J fun u => ∀ φ : F →+* ℂ, house (u : F) ≤ 3 * ‖φ u‖

def w072665 : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ w370835 (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (w j) / J)) →
    M ≠ 0 → w370835 M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (w168457 (y l) - e l * Real.log q) ≤ J) →
      (∀ i, w837088 k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* v608917 p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → v608917 p, (∀ l, (q : v608917 p) ^ e l * z l = σ (y l)) →
          w546075 p n s k z (fun i => MvPolynomial.map σ (ρ i)) pl g τ γ
end Calculus

def w635847 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ → ℕ → ℕ → ℕ → ℝ → Prop)
    (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (J : ℝ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k → v088870 (B k) F ≤ J → P F ι κ n s k (B k) J

def w984917 (B : ℕ → ℕ) : Prop := w635847 (fun F _ _ ι κ _ _ => w509073 F ι κ) B
def w278550 (B : ℕ → ℕ) : Prop := w635847 (fun F _ _ ι κ _ _ => w265919 F ι κ) B
def w514377 (B : ℕ → ℕ) : Prop := w635847 (fun F _ _ ι κ _ _ => w072665 F ι κ) B

section Mirror
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → v608917 p)
def v753862 : w667447 ι V → Submodule (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N)
  | .t z T θ => w181772 p dep _ N (w084218 dep _ (y z) (w502878 T) (θ * N))
  | .c ω γ => w181772 p dep _ N (w240864 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def w957111 (x x' : w689164 (w667447 ι V)) : ℝ :=
  w850890 (x.eval (v753862 p dep N y)) (x'.eval (v753862 p dep N y)) /
    Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N)
end Mirror

section Machine
variable {F : Type} [Field F] [NumberField F] (T : w673368)

structure w639301 (Q : ℕ) (J : ℝ) (q : ℕ) (M : 𝓞 F) (y : T.V → T.ι → 𝓞 F) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (w168457 (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  w031609 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, y r.z f.ϖ ∣ M ∧ 2 * w370835 (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J
  flat : w399445 T.n F ≤ J ∧ (∀ l, w399445 T.n F ≤ T.τ l * J) ∧ (∀ v l, w780992 T.n (y v l)) ∧
    ∀ v ∈ T.small, ∀ l, ∃ c : ℤ, y v l = c

variable (F) in
def w196341 (Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → w370835 M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w639301 T Q J q M y e → ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* v608917 p) (N : ℝ),
      p ≠ q ∧ IsUnit (σ M) ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y' : T.V → T.ι → v608917 p,
        (∀ v l, (q : v608917 p) ^ e v l * y' v l = (WittVector.frobenius)^[T.n - T.dep l] (σ (y v l))) →
        E.w017769 T (w957111 p T.dep N y') (fun v l => w370835 (y v l) / J) (1 / T.k)
end Machine

def w184612 (T : w673368) : Prop := ∀ r ∈ T.rules, r.pl.length ≤ 1

def w410218 (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : w673368) (J : ℝ), T.v855993 → w184612 T → (∀ l, T.τ l ≤ 1) →
    v088870 (B T.k) F ≤ J → w196341 F T (B T.k) J

def w580150 : Prop := ∀ B : ℕ → ℕ, w410218 B → w514377 (E.w305122 B)
def w958914 : Prop := ∀ B : ℕ → ℕ, w514377 B → w278550 (E.w295084 B)
end w439130.w906888

namespace w439130.w906888
def w096240 (B : ℕ → ℕ) (k : ℕ) : ℕ := 100 * k ^ 2 * (B (8 * k ^ 2) + 1)
def w195240 : Prop := ∀ B : ℕ → ℕ, w278550 B → w984917 (w096240 B)

theorem w897056 {B : ℕ → ℕ} (hM : w410218 B) (h₁ : w580150) (h₂ : w958914) (h₃ : w195240) :
    w984917 (w096240 (E.w295084 (E.w305122 B))) := h₃ _ (h₂ _ (h₁ _ hM))
end w439130.w906888
