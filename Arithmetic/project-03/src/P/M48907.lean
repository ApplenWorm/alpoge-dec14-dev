module
public import P.M83298

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w772755
open Module w351061 Filter w439130.V.w564828.v786994 w439130.V.w564828.v131027

section
variable {K : Type} [Field K] [CharZero K]
def v333374 {m : ℕ} (u : Fin m → Derivation ℚ K K) : Module.End ℚ K := (List.ofFn fun j => (u j : K →ₗ[ℚ] K)).prod
def w034233 {r : ℕ} (v : Fin r → Derivation ℚ K K) (m : ℕ) : Submodule K (K →ₗ[ℚ] K) :=
  Submodule.span K {φ | ∃ j < m, ∃ a : Fin j → Fin r, φ = v333374 (v ∘ a)}
def v440608 {n k : ℕ} (t : Fin n → K) (a : Fin n → Fin k) : K := ∏ j, t j ^ (a j : ℕ)
def w585074 {r : ℕ} {τ : Type} [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K) : Prop :=
  ∀ c : τ → K, (∀ l a, v a (c l) = 0) → ∑ l, c l * x l = 0 → c = 0
end

def w211262 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.w901989 v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.w026923 v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ ∀ a b, ⁅v' a, v' b⁆ = 0

def w519471 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v v' : Fin r → Derivation ℚ X.K X.K) (μ : ℝ), X.w026923 v →
  Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.w794445 Φ v μ → X.w794445 Φ v' μ

def w997846 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r m : ℕ) (v : Fin r → Derivation ℚ K K)
  (c : Fin m → Fin r → K) (g : K), (v333374 fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g -
    g • ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (v333374 (v ∘ a) : K →ₗ[ℚ] K) ∈ w034233 v m

def v452639 : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), w585074 v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (Matrix.of fun b l => v333374 (v ∘ a b) (x l)).det ≠ 0

def w204763 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.w026923 v → ¬ X.w465757 v →
    ∃ t : Fin (r + 1) → X.K, (∀ j, t j ≠ 0) ∧ ∀ k, w585074 v (v440608 (k := k) t)

def w856203 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (r n : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (t : Fin n → X.K),
  X.w026923 v → ∃ (N C : ℕ) (G : Fin N → X.K), ∀ (k m : ℕ) (a : Fin m → Fin r) (b : Fin n → Fin k),
    ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ C * (k + m) ∧ MvPolynomial.aeval G P = v333374 (v ∘ a) (v440608 t b)

def w512530 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (t : Fin (r + 1) → X.K) (A : ℕ), X.w026923 v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ (k : ℕ) (y : (Fin (r + 1) → Fin k) → 𝒮.𝔸.L), y ≠ 0 ∧
      (∀ᶠ i in 𝒮.U, ∀ w b, w440787 w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ m < A * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.ι (v333374 (v ∘ a) (v440608 t b)) = 0

def w243684 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.w302273 Φ → X.w026923 v → (∀ Φ', X.w302273 Φ' → Φ ⊆ Φ' → X.w794445 Φ' v μ) → ∀ η > (0 : ℝ),
    ∃ Φ₁, X.w302273 Φ₁ ∧ Φ ⊆ Φ₁ ∧ ∀ Φ', X.w302273 Φ' → Φ₁ ⊆ Φ' → X.w907786 Φ' (X.w628129 v) ≤ X.w907786 Φ₁ (X.w628129 v) + η

def w409673 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ S : Finset X.K) (r m : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.w302273 Φ → X.w026923 v → ∃ (Φ' : Finset X.K) (c : (Fin r → X.K) → Matrix (Fin r) (Fin r) X.K),
    X.w302273 Φ' ∧ Φ ⊆ Φ' ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)) ∧
      c f * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧ ∀ x ∈ S, w440787 w (𝒮.𝔸.val i (X.ι x)) ≤ 1 →
        ∀ a : Fin m → Fin r, w440787 w (𝒮.𝔸.val i (X.ι (v333374 (fun j => ∑ b, c f (a j) b • v b) x))) *
          v542752 (v485645 w) (w581994 X Φ (w380655 X v) i w) ^ 2 ^ m ≤ v542752 (v485645 w) (w581994 X Φ' (w380655 X v) i w) ^ 2 ^ m

def w123670 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (n : ℕ) (t : Fin n → X.K), (∀ j, t j ≠ 0) → ∃ H : ℝ,
  ∀ (Φ : Finset X.K) (r k m : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ) (y : (Fin n → Fin k) → 𝒮.𝔸.L),
    X.w302273 Φ → X.w026923 v → (∀ Φ', X.w302273 Φ' → Φ ⊆ Φ' → X.w794445 Φ' v (-lam)) →
    (∀ᶠ i in 𝒮.U, ∀ w b, w440787 w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) →
    (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (v333374 (v ∘ a) (v440608 t b)) = 0) →
    (∃ a : Fin m → Fin r, ∑ b, y b * X.ι (v333374 (v ∘ a) (v440608 t b)) ≠ 0) → m * lam ≤ k * H

def w181169 : Prop := w306177 → w211262
def w460314 : Prop := w306177 → w204763
def w324656 : Prop := w189488 → w339979 → w856203 → w512530
def w899545 : Prop := w189488 → w110534 → w205268 → w625208 → w243684
def w881289 : Prop := w189488 → w110534 → w205268 → w409673
def w393100 : Prop := w189488 → w110534 → w205268 → w625208 → w997846 → w243684 → w409673 →
  w123670
def w727071 : Prop := w211262 → w519471 → v452639 → w204763 →
  w512530 → w123670 → w248512

theorem w822482 (values : w189488) (w580392 : w339979) (expansion : w306177)
    (w683356 : w110534) (w412403 : w205268) (sum : w625208) (span : w519471) (leading : w997846)
    (wronskian : v452639) (degree : w856203) (commuting : w181169)
    (independent : w460314) (small : w324656) (stationary : w899545)
    (w045661 : w881289) (order : w393100) (w926195 : w727071) : w248512 :=
  w926195 (commuting expansion) span wronskian (independent expansion) (small values w580392 degree)
    (order values w683356 w412403 sum leading (stationary values w683356 w412403 sum) (w045661 values w683356 w412403))

end w439130.V.w564828.w772755
