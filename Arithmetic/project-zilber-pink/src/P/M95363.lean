import P.M32103
import P.M93254

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Polynomial
open w692049 (w793557 w277309 Eqv w269440)
open w293723 (w686899)
open Top (w559729)

abbrev w509195 := ℂ ≃+* ℂ
def v050344 (k : w559729) (σ : w509195) : Prop := ∀ a ∈ k, σ a = a
def One {p : ℕ} (v : w793557 p) (k : w559729) : Prop := w686899 v ∧ ∀ a ∈ k, ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε
def w365625 {p : ℕ} (v : w793557 p) (e : ℕ) (τ : w509195) : Prop := 0 < e ∧ ∀ a, IsAlgebraic ℚ a → v.ν a ≤ 1 → v.ν (τ a - a ^ p ^ e) < 1
def w153377 {n : ℕ} (M : ℕ) (α β : w427199 n ℚ) : Prop := ∃ (d : ℕ) (A : w427199 n ℤ), d.Coprime M ∧ (d : ℚ) • (α - β) = (M : ℚ) • w277309 A
abbrev w022064 {n : ℕ} (δ : w427199 n ℚ) : Set ℂ := (minpoly ℚ δ).rootSet ℂ
def w068089 (R : Set ℂ) (P : ℚ[X]) : Prop := ∀ a ∈ R, aeval a P ≠ 0 ∧ ∀ b ∈ R, a * b ∈ R → aeval (a * b) P = aeval a P * aeval b P

def w969626 : Prop := ∀ (k E : w559729) (τ : w509195) (r : ℕ), FiniteDimensional ℚ E → k ≤ E → v050344 k τ → 0 < r →
  ∃ (p : ℕ) (v : w793557 p), ¬ p ∣ r ∧ One v k ∧ ∀ a ∈ E, v.σ a = τ a
def w014741 : Prop := E.w722121 → w293723.w435401 → w969626
def w250404 : Prop := ∀ (f : ℚ[X]) (F : ℂ → ℂ), (∀ σ : w509195, ∀ a ∈ f.rootSet ℂ, σ (F a) = F (σ a)) →
  ∃ P : ℚ[X], ∀ a ∈ f.rootSet ℂ, aeval a P = F a
def w969794 : Prop := ∀ (K : w559729) [FiniteDimensional ℚ K] (θ : K) (m : ℕ), IsIntegral ℤ θ → 0 < m →
  (∀ q, q.Prime → q ≤ Module.finrank ℚ K → q ∣ m) → ∃ (a : K) (t : ℕ), IsIntegral ℤ ((a - θ) / m) ∧ 0 < t ∧
    ∏ φ : K →ₐ[ℚ] ℂ, φ a = t ∧ ∀ q, q.Prime → q ∣ t → ¬ q ∣ m → ∃ w : w793557 q, One w K ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def w350986 : Prop := ∀ (k E : w559729) (p e m : ℕ) (v : w793557 p) (τ : w509195), FiniteDimensional ℚ E → k ≤ E → v050344 k τ → w365625 v e τ →
  0 < m → m.Coprime p → ∃ (K : w559729) (_ : FiniteDimensional ℚ K) (a : K) (s : Finset ℕ) (j i : ℕ → ℕ), k ≤ K ∧
    IsIntegral ℤ ((a - 1) / m) ∧ ∏ φ : K →ₐ[ℚ] ℂ, φ a = (p ^ e * ∏ q ∈ s, q ^ j q : ℕ) ∧ v050344 E (τ ^ (1 + ∑ q ∈ s, i q * j q)) ∧
    ∀ q ∈ s, ¬ q ∣ m * p ∧ ∃ w : w793557 q, One w k ∧ (∀ b ∈ E, w.σ b = (τ ^ i q) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def w055195 : Prop := w969794 → w350986
def w313396 : Prop := ∀ (n N : ℕ) (δ₀ : w427199 n ℚ) (wt : ℂ → ℤ) (k : w559729) (u : w509195 → ℕ → w427199 n ℤ), 0 < N → (minpoly ℚ δ₀).Separable →
  FiniteDimensional ℚ k → (∀ b ∈ w022064 δ₀, b ∈ k ∧ ‖b‖ = 1 ∧ |wt b| ≤ 1 ∧ wt b⁻¹ = -wt b) →
  (∀ M, 0 < M → (∀ σ σ', v050344 k σ → v050344 k σ' → w217210 M (u (σ * σ') M) (u σ M * u σ' M)) ∧
    (∀ σ M', v050344 k σ → M' ∣ M → w217210 M' (u σ M') (u σ M)) ∧ ∃ E : w559729, FiniteDimensional ℚ E ∧ ∀ σ, v050344 E σ → w217210 M (u σ M) 1) →
  (∀ q (w : w793557 q), ¬ q ∣ N → One w k → ∃ P : ℚ[X], (∀ b ∈ w022064 δ₀, ‖aeval b P‖ = 1 ∧ w.ν (aeval b P) = w.ν q ^ wt b) ∧
    ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ₀ P) (w277309 (u w.σ M))) →
  ∀ p e (v : w793557 p) τ, v050344 k τ → w365625 v e τ → ∃ P : ℚ[X], (∀ b ∈ w022064 δ₀, ‖aeval b P‖ = 1 ∧ IsIntegral ℤ (p ^ e * aeval b P)) ∧
    ∀ M, 0 < M → M.Coprime p → Eqv p M (aeval δ₀ P) (w277309 (u τ M))
def w066563 : Prop := w250404 → w350986 → w313396
def w562011 : Prop := ∀ (L : w559729) (a : ℂ) (e : ℕ), Complex.I ∈ L → a ∈ L → FiniteDimensional ℚ L → 0 < e →
  (∀ σ, v050344 L σ → ∃ b, b ^ e = a ∧ σ b = b) → ∃ b ∈ L, b ^ e = a
def w607806 : Prop := ∀ n, ∃ c, 0 < c ∧ ∀ (δ : w427199 n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : w427199 n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ w068089 (w022064 δ) P
def w019372 : Prop := w969626 → w250404 → w562011 → w607806
def w180689 : Prop := ∀ (n r : ℕ) [Fact r.Prime], ∃ c, 0 < c ∧ ∀ (ζ : w427199 n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
def w555942 : Prop := ∀ (k : w559729) (c N : ℕ), FiniteDimensional ℚ k → 0 < c → 0 < N → ∃ c', 0 < c' ∧
  ∀ (l : ℕ) (G : Submonoid w509195) (E : w559729), l.Prime → FiniteDimensional ℚ E → (∀ σ, v050344 E σ → σ ∈ G) →
    (∀ ρ, v050344 k ρ → ∀ σ ∈ G, ρ * σ * ρ⁻¹ ∈ G) → (∀ p (v : w793557 p), ¬ p ∣ N * l → One v k → v.σ ^ (c * w269440 c p) ∈ G) →
    ∀ σ, v050344 k σ → σ ^ c' ∈ G
def w867534 : Prop := w969626 → w555942
def w035105 : Prop := ∀ (n m : ℕ) (δ : w427199 n ℚ) (F : Type) [Field F] [CharZero F] (Q : MvPolynomial (Fin n × Fin n) F), 0 < m →
  (minpoly ℚ δ).Separable → w153377 3 δ 1 → (∀ j, MvPolynomial.eval (fun i => ((δ ^ (m * j)) i.1 i.2 : F)) Q = 0) →
    ∀ j, MvPolynomial.eval (fun i => ((δ ^ j) i.1 i.2 : F)) Q = 0
def w896733 : Prop := ∀ n c : ℕ, Set.Finite {R : Set (Fin n → ℤ) | ∃ (p : ℕ) (f : ℚ[X]) (a : Fin n → ℂ), p.Prime ∧ f.natDegree ≤ n ∧
  (∀ b ∈ f.rootSet ℂ, ‖b‖ = 1 ∧ IsIntegral ℤ (p ^ c * b)) ∧ (∀ i, a i ∈ f.rootSet ℂ) ∧ R = {m | IsOfFinOrder (∏ i, a i ^ m i)}}

end w581521.w851932
