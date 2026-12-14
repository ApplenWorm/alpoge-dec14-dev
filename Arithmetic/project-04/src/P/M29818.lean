import P.M43977

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 w740347.w196953.J Submodule Set
open Fintype (card)
open w848704 (w687479)
section w395860
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
def w141995 (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop :=
  ∀ O, w927134 k O → ∀ π, w369767 O π → w588642 D O m (g * π ^ (m - m ⌈/⌉ μ O)) (w O)
def w345036 (D : σ → Derivation k K K) (m : ℕ) (g : K) : Prop := w141995 D (fun _ => m) m (fun _ => 1) g
def w269095 (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) : Prop := ∀ n (x : Fin n → K), ∃ m > 0, ∃ g ≠ 0, ∀ a ∈ insert 1 (range x), w141995 D μ m (fun _ => 1) (g * a) ∧ w345036 D m (g * a)
def w098625 (y : σ → K) (D : σ → K → K) {M n : ℕ} (x : Fin M → K) (m : ℕ) (s : Fin n → K) {b l : ℕ} (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → σ → K) (N : ℕ) : Prop :=
  insert 1 (range y) ⊆ range x ∧ (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ (∀ j, X i * e i j ∈ range x) ∧ ∃ o, s o ≠ 0 ∧ (∀ j, X i * s j / s o ∈ range x) ∧
    s o = (∏ j, e i j) * ((Matrix.of fun a c => D a (h i c)).det / ∏ c, h i c) ^ m) ∧ v657442 k x ^ (l + 2 + N) ≤ v657442 k (X ^ (l + 2)) * v657442 k x ^ N
end w395860
abbrev w236054 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] := ∀ (I L : Type) [Field L] [Algebra Ω L], (I → R →ₐ[Ω] L) → ValuationSubring L → ℕ
section
variable (k : Type) {Ω R L κ τ I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] (μ : w236054 Ω R) (t : τ → Ω) (y : κ → R)
def w236054.v122109 : ValuationSubring R → ℕ := μ Unit R fun _ => .id Ω R
def w122644 [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, w387038 (k := k) (Z t y ι) D → w141995 D (μ I L ι) m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
structure w911996 [Algebra k Ω] (D : κ → Derivation Ω R R) : Prop where
  inv : ∀ (I I' L L' : Type) [Field L] [Algebra Ω L] [Field L'] [Algebra Ω L'] [Fintype I] (ι : I → R →ₐ[Ω] L) (e : I' ≃ I) (α : L ≃ₐ[Ω] L') O, v499093 ι →
    μ I' L' (fun i => (α : L →ₐ[Ω] L').comp (ι (e i))) O = μ I L ι (O.comap (α : L →+* L'))
  fin : ∃ (n : ℕ) (x : Fin n → R), ∀ O, w927134 Ω O → (∀ i, x i ∈ O) → μ.v122109 O = 1
  w641148 : w269095 D μ.v122109
  w957393 : ∀ m > 0, ∀ n (g : Fin n → R), (∀ i, w141995 D μ.v122109 m (fun _ => 1) (g i) ∧ w345036 D m (g i)) → ∃ (l : ℕ) (b : Fin l → Ω),
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, w225957 k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, w122644 k μ t y ι m c b (∏ i, ι i (g (J i)))
end
def w944105 (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → w236054 Ω R → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D μ, v021549 k Ω → IsTranscendenceBasis k t → w387038 y D → v775441 Ω R → w911996 k μ t y D → p Ω R τ κ t y D μ
def w015025 : Prop := w558847 fun k K _ _ _ _ _ _ _ D => ∀ μ m w, (∃ U : Submodule k K, ∀ g, g ∈ U ↔ w141995 D μ m w g) ∧ (∀ g, w161820 D m w g → w141995 D μ m w g) ∧
  ∀ g, w141995 D μ m w g → (∀ m' w' g', w141995 D μ m' w' g' → w141995 D μ (m + m') (fun O => w O * w' O) (g * g')) ∧ (∀ w' μ', (∀ O, w O ≤ w' O ∧ (μ' O = 0 ∨ 0 < μ O ∧ μ O ≤ μ' O)) → w141995 D μ' m w' g) ∧
    ∀ n (x : Fin n → K), (∀ O, w927134 k O → (∀ i, x i ∈ O) → μ O = 1) → w161820 D m (fun O => w O * ht x O ^ m) g
def w530843 : Prop := w558847 fun F K κ _ _ _ _ _ _ D => ∀ m > 0, ∀ s ≠ 0, w345036 D m s → ∀ O : ValuationSubring K, Over F O → ∃ (l : ℕ) (e : Fin l → K) (h : κ → K),
  (∀ j, e j ∈ O) ∧ (∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) ∧ s = (∏ j, e j) * (w707046 D h / ∏ c, h c) ^ m
def w811194 : Prop := w558847 fun F K κ _ _ _ _ _ y D => ∀ m > 0, ∀ n (s : Fin n → K), s ≠ 0 → (∀ i, w345036 D m (s i)) → w194778 F (range s) →
  ∃ (M b l N c : ℕ) (x : Fin M → K) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (θ : K), w098625 (k := F) y (D ·) x m s X e h N ∧ adjoin F (range x) = ⊤ ∧
    θ ≠ 0 ∧ 0 < c ∧ (∀ i, θ * x i ∈ v657442 F s ^ c) ∧ ∀ i, ∀ d ≠ (0 : K), ∃ (P : MvPolynomial κ F) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧
      X i ^ A * (∏ j, e i j) ^ B * (MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ v657442 F x ^ A
def w442062 : Prop := w046856 fun Ω R _ _ _ => ∀ M (x : Fin M → R), ∀ θ ≠ (0 : R), 1 ∈ range x → adjoin Ω (range x) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → ∃ c : ℕ, ∃ d ≠ (0 : R), ∀ l : ℕ, ∃ K : ℕ → Submodule Ω R, v887503 (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ span Ω {θ ^ l} * v657442 Ω x ^ c) ∧ θ ^ l * d ∈ K 0
def w700156 : Prop := w944105 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), w450223 Ω ψ ∧ (∀ i, w141995 D μ.v122109 m (fun _ => 1) (ψ i)) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), w225957 w687479 Ω R (Λ × Fin r) fun _ _ _ _ _ ι => w122644 w687479 μ t y ι m c b (g • w059037 ψ ι)
def w909973 : Prop := w944105 w687479 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, w141995 D μ.v122109 m (fun _ => 1) (ψ i)) ∧
  ∀ n, w225957 w687479 Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, w122644 w687479 μ t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
end w803620
