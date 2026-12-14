import P.M47801

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w183838 v931748 w049056 w067364 w737806 w811319 w161995 w482709 w665140
  w438915 w892533 w768393 w754557 w858058)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def w754248 (ρ : κ → MvPolynomial ι (v608917 p)) : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)
def w171754 (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → v129527 (w080701.w702044 p) fun _ : ι => n :=
  fun j _ => w199037 p _ _ (X (u j)) ^ g j
end

def w574440 {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R) (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (w927159 n k τ) a ≤ E i) ∧ E i ≤ (n + 1) * k ^ 3

def w476260 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    w574440 n k τ ρ E →
  ∀ i < s, ∀ P ∈ w949381.w707803 p n k (w754248 p n ρ) τ γ (w171754 p n u g) i,
    w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P ∈ w271546 p _ (w080701.w702044 p) (w183838 n k τ) (w665140 n k γ i) ∧
    v931748 p (w080701.w702044 p) n k hn τ (w665140 n k γ i) (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P) ∈
      null p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) (w716883 n k τ u) (w451514 k γ)
        (w171754 p n (w829441 s) g) (i + 1)

def w978104 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (w927159 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ).toRingHom (w754248 p n ρ i)).coeff j =
    (w892533 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n (E i) *
      eval₂ (WittVector.map C) (w768393 p (w080701.w702044 p) n) (w195741 (s := s) (w927159 n k τ) (E i) (ρ i))).coeff j ∧
  w754557 (w080701.w702044 p) n hn ((w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (w768393 p (w080701.w702044 p) n) (w195741 (s := s) (w927159 n k τ) (E i) (ρ i))).coeff j

def w982419 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (w927159 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ w067364 p (w080701.w702044 p) n k τ (E i * p ^ j)

def w421625 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → w574440 n k τ ρ E →
  ∀ c ∈ w783971 p (w080701.w702044 p) n k (w754248 p n ρ), ∀ A ∈ w271546 p _ (w080701.w702044 p) 1 k,
    w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ (c * A) ∈ w271546 p _ (w080701.w702044 p) (w183838 n k τ) (w438915 n k) ∧
    v931748 p (w080701.w702044 p) n k hn τ (w438915 n k) (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ (c * A)) ∈
      w783971 p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) * w271546 p _ (w080701.w702044 p) 1 (2 * (w438915 n k : ℝ))

def w594122 : Prop := w737806 → w811319 → w161995 → w482709 → w978104 → w982419 → w421625

def w511561 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ w271546 p _ (w080701.w702044 p) 1 k,
    w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ (w171754 p n u g j () * A) ∈
      w271546 p _ (w080701.w702044 p) (w183838 n k τ) (w438915 n k) ∧
    v931748 p (w080701.w702044 p) n k hn τ (w438915 n k) (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ (w171754 p n u g j () * A)) ∈
      (Submodule.span _ {w171754 p n (w829441 (ι := ι) s) g j ()} ⊔
        w783971 p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u))) * w271546 p _ (w080701.w702044 p) 1 (2 * (w438915 n k : ℝ))

def w654932 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ) (j : Fin s),
  ((w754248 p n (w126728 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      w783971 p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n),
    α ∈ w271546 p _ _ 1 (2 * (a + G)) ∧ β ∈ w271546 p _ _ 1 (2 * (a + G)) ∧ γ ∈ w271546 p _ _ 1 (2 * (a + G)) ∧
    1 = w858058 p _ n hn ^ a * α + w199037 p _ _ (X (w147868 j () 0)) ^ G * β +
      ((w754248 p n (w126728 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def w723055 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (w927159 n k τ l : ℝ) ≤ w582906 n k * τ l + 1 ∧ w927159 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (w582906 n k : ℝ) * γ i + n * k ≤ w665140 n k γ i ∧ n * k + w665140 n k γ i ≤ w438915 n k ∧ w029735 n k * w665140 n k γ i ≤ w451514 k γ i) ∧
  4 * w438915 n k + 2 * k ≤ w093005 k

def w201212 : Prop := w737806 → w811319 → w421625 → w511561 → w654932 → w723055 → w476260

def w827254 : Prop := w476260 → w158493 → w158038

end w439130.w906888.w735106
