import P.M50111

set_option autoImplicit false
noncomputable section
namespace w581521.W
open Matrix Complex MvPolynomial MeasureTheory
open w810138 (w478944)
open w810138.F (w340002)

section
variable {A κ : Type} (X : Set A)
def Int (K : Set ℂ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
  (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, (P.coeff m).coeff μ ∈ K) ∧
    ∀ y ∈ X, P.eval₂ (eval (b y)) (a y) = 0
structure w943200 (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  w403806 : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  w715738 : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, w134706 B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
def v658437 (b : A → κ → ℂ) : Prop := ∀ j P, IsHomogeneous P j → (∀ y ∈ X, eval (b y) P = 0) → P = 0
end
def w577144 : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, w134706 B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, w134706 (ρ * (B + ρ)) (v j)}
def w727806 : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), v441415 X B k a b → ((∀ i, v441415 X B' k' (b · i) c) → v441415 X (B + k * B') (k * k') a c) ∧
    v441415 X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ v441415 X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, w134706 B' d → v441415 X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, v441415 X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def w243048 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 ≤ B → w943200 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, v658437 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    w134706 ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ v441415 X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b

section
variable {e : ℕ} (t : Fin e → ℂ)
def w043453 (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ w340002) →
  (eval t p ∈ O ↔ ∀ μ, p.coeff μ ∈ O)
def w953472 (L : ℕ) (C : ℝ) (a : ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧
  ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ w340002, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S → ‖φ a‖ ≤ C
def Dual (δ : Fin e → Derivation ℚ ℂ ℂ) : Prop := ∀ i j, δ i (t j) = if i = j then 1 else 0
def v457408 : Subfield ℂ := w340002 ⊔ Subfield.closure (Set.range t)
def w747304 (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, w043453 t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def w816339 {κ : Type} (Q : ℕ) (x : κ → ℂ) (f : ℂ) : Prop := ∃ R : Polynomial (MvPolynomial κ ℂ), R.map (eval x) ≠ 0 ∧
  R.natDegree ≤ Q ∧ (∀ m, (R.coeff m).totalDegree ≤ Q ∧ ∀ μ, (R.coeff m).coeff μ ∈ w340002) ∧ R.eval₂ (eval x) f = 0
def Le {κ : Type} [Fintype κ] (B : ℝ) (w : ℕ) (a : ℂ) (b : κ → ℂ) : Prop :=
  (∀ (O : ValuationSubring ℂ) ρ, (∀ i, ρ * b i ∈ O) → ρ ^ w * a ∈ O) ∧ ∀ φ : ℂ ≃+* ℂ, ‖φ a‖ ≤ Real.exp B * ‖φ ∘ b‖ ^ w
def v231836 {e : ℕ} (δ : Fin e → Derivation ℚ ℂ ℂ) (f : Fin e → ℂ) : ℂ := (Matrix.of fun i j => δ i (f j) / f j).det
def w792960 : Prop := ∀ e, ∃ c : ℝ, ∀ (p : MvPolynomial (Fin e) ℂ) (S : Set (Fin e → ℂ)) (C : ℝ), 2 * volume S ≤ 1 →
  (∀ x, ‖x‖ ≤ 1 → x ∉ S → ‖eval x p‖ ≤ C) → ∀ x, ‖x‖ ≤ 1 → ‖eval x p‖ ≤ Real.exp (c * p.totalDegree) * C
def w895720 : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) w340002 k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, w043453 t O → a ∈ O) →
  w953472 t 2 (Real.exp B) a → v441415 (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def w751762 : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → w747304 t δ 1 (v457408 t) ∧ ∀ (E : IntermediateField (v457408 t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (v457408 t) E → FiniteDimensional E E' → w747304 t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → w747304 t δ (ν * μ) E'.toSubfield
def w119352 : Prop := ∃ c : ℝ, ∀ (g : ℂ → ℂ) (r : ℝ) (n : ℕ), 0 < r → DifferentiableOn ℂ g (Metric.ball 0 r) →
  (∀ s ∈ Metric.ball (0 : ℂ) r, g s ≠ 0) → (∀ v, {s ∈ Metric.ball (0 : ℂ) r | g s = v}.encard ≤ n) →
    r * ‖deriv g 0 / g 0‖ ≤ c * n
def w395854 : Prop := ∀ e (p : MvPolynomial (Fin e) ℂ) (j : Fin e) (η : ℝ), p ≠ 0 → volume {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧
  ∃ s : ℂ, ‖s‖ ≤ η ∧ eval (x + Pi.single j s) p = 0} ≤ ENNReal.ofReal (4 ^ e * p.totalDegree * η ^ 2)
def w445754 : Prop := ∀ e, ∃ c : ℕ, ∀ (t : Fin e → ℂ) δ Q L f j, Dual t δ → w816339 Q t f → w953472 t L ((Q + L + 2) ^ c) (δ j f / f)
def w471454 : Prop := ∀ e, ∃ c : ℕ, ∀ (κ : Type) (t : κ → ℂ) (x : Fin e → ℂ) Q f, (∀ i, w816339 Q t (x i)) → w816339 Q x f →
  w816339 ((Q + 2) ^ c) t f

section
variable (D : w063846)
abbrev v426578 : ℕ := w293545 D.L D.y₀
def w053045 (β : Fin (v426578 D) → w295602 D.n ℂ) : Prop := LinearIndependent ℂ β ∧ ∀ i, D.pm D.y₀ *ᵥ β i = β i
def v592540 (v : w295602 D.n ℂ) (f : w295602 D.n ℝ → ℂ) (y : w295602 D.n ℝ) : ℂ :=
  deriv (fun s : ℂ => f (Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • v))) 0
def v778588 (β : Fin (v426578 D) → w295602 D.n ℂ) (s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ) (y : w295602 D.n ℝ) : ℂ :=
  (Matrix.of fun j => (Fin.cons (s y j) fun i => v592540 D (β i) (s · j) y : Fin (v426578 D + 1) → ℂ)).det
variable {r : ℕ} (M w : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ)
structure v200799 (Δ : ℕ) : Prop where
  pos : v699051 D ∧ 0 < M ∧ 3 ∣ M ∧ 0 < w ∧ w + r ≤ Δ
  w357546 : ∀ i, D.w387038 M w (z · i)
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, w478944 (z y) (z y') → ∃ γ ∈ D.w499190 M, y' = v089970 γ y
  w729444 : ∀ β, w053045 D β → ∀ y ∈ D.X, ∃ J, v778588 D β (fun x => z x ∘ J) y ≠ 0
  int : ∀ M' k f, 0 < M' → D.w387038 M' (w * k) f → Int D.X Set.univ k f z
  dim : ∀ M' k n (f : Fin n → w295602 D.n ℝ → ℂ), 0 < M' → (∀ i, D.w387038 M' k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → n ≤ Δ * M' ^ D.n ^ 2 * (k + 1) ^ v426578 D
  w749805 : ∀ β J, ∀ ε > 0, w053045 D β → ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X \ w059429 (D.w499190 M) K,
    ‖v778588 D β (fun x => z x ∘ J) y‖ ^ w ≤ ε * ‖z y‖ ^ (w * (v426578 D + 1) + 1)
  w030417 : ∀ y ∈ D.X, ∃ a, a ⬝ᵥ z y ≠ 0 ∧ ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ x ∈ D.X \ w059429 (D.w499190 M) K, ‖a ⬝ᵥ z x‖ ≤ ε * ‖z x‖
  w978679 : ∀ k f g φ, D.w387038 M k f → D.w387038 M k g → D.w750543 φ → (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨
    ∀ y ∈ D.X, φ y = φ D.y₀
def w241030 (Q : ℕ) (S : Set (w295602 D.n ℝ)) : Prop := S ⊆ D.X ∧ ∀ k ≤ Q, ∀ f, D.w387038 M k f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0
def w156585 (β : Fin (v426578 D) → w295602 D.n ℂ) (lam : ℂ) (Q : ℕ) (B : ℝ) : Prop := w053045 D β ∧ lam ≠ 0 ∧ ∃ S, w241030 D M Q S ∧ ∀ y ∈ S,
  ∃ l : ℂ, l ≠ 0 ∧ (∀ i, w134706 B (l * z y i)) ∧ ∀ J, w134706 B (l ^ (w * (v426578 D + 1) + 1) * (lam * v778588 D β (fun x => z x ∘ J) y ^ w))
def v893965 {κ : Type} (u : w295602 D.n ℝ → κ → ℂ) (β : Fin (v426578 D) → w295602 D.n ℂ) (y : w295602 D.n ℝ)
    (δ : Fin (v426578 D) → Derivation ℚ ℂ ℂ) : Prop := y ∈ D.X ∧ w810138.F.w174506 u w340002 D.X ∧ D.X ⊆ w810138.F.v807956 D.X u w340002 y ∧
  ∀ i j k, u y k ≠ 0 → δ i (u y j / u y k) = v592540 D (β i) (fun x => u x j / u x k) y
def w667749 (β : Fin (v426578 D) → w295602 D.n ℂ) (lam : ℂ) (Δ : ℕ) (B : ℝ) : Prop := ∃ d, d ≠ 0 ∧ w134706 B d ∧
  ∃ (J : Fin (v426578 D) → Fin r) (j₀ : Fin r), ∀ y δ, v893965 D z β y δ → ∃ n ≤ Δ, ∃ f : Fin n → Fin (v426578 D) → ℂ,
    (∀ a j, w816339 Δ (fun i => z y (J i) / z y j₀) (f a j)) ∧ ∀ i, Le B w (d * z y i / lam) fun a => v231836 δ (f a)
end
def w625077 (P : ℕ → ∀ (D : w063846) {r : ℕ}, ℕ → ℕ → (w295602 D.n ℝ → Fin r → ℂ) → ℕ → Prop) : Prop :=
  ∀ n, ∃ c : ℕ, ∀ (D : w063846) r M w (z : w295602 D.n ℝ → Fin r → ℂ) Δ, D.n ≤ n → M ≤ Δ → v200799 D M w z Δ → P c D M w z Δ
def w193504 : Prop := w625077 fun c D _ M _ _ Δ => ∀ (k r' n : ℕ) (u : w295602 D.n ℝ → Fin r' → ℂ) (h g : w295602 D.n ℝ → Fin n → ℂ) (k' : ℕ)
  S (B : ℝ), 0 ≤ B → w241030 D M (k + k') S → (∀ i, D.w387038 M k (u · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ j, D.w387038 M k' (g · j) ∧ ∃ a, ∀ y ∈ D.X, h y j = a ⬝ᵥ u y) → (∀ y ∈ D.X, h y ≠ 0 ∧ ∃ s : ℂ, g y = s • h y) →
  (∃ y ∈ D.X, g y ≠ 0) → (∀ y ∈ S, v413262 B (u y) ∧ (g y ≠ 0 → v413262 B (g y))) → ∃ (lam : ℂ) (a : Fin n → Fin r' → ℂ), lam ≠ 0 ∧
    (∀ j i, w134706 ((Δ + k + n + B + 2) ^ c) (a j i)) ∧ ∀ y ∈ D.X, ∀ j, lam * h y j = a j ⬝ᵥ u y
def w111948 : Prop := w625077 fun c D _ M w z Δ => ∀ r' (u : w295602 D.n ℝ → Fin r' → ℂ) β Q S (B : ℝ), 0 ≤ B → w053045 D β →
  (Δ + 2) ^ c ≤ Q → w241030 D M Q S → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.w387038 M (w * (w * (v426578 D + 1) + 1)) f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ u y) → (∀ y ∈ S, v413262 B (z y) ∧ v413262 B (u y)) →
    ∃ lam, w156585 D M w z β lam Q ((Δ + B + 2) ^ c)
def w656040 : Prop := w625077 fun _ D r M _ z _ => ∀ β, w053045 D β → ∀ y ∈ D.X, ∃ A : Matrix (Fin (v426578 D + 1)) (Fin r) ℂ,
  (∀ i, Int D.X Set.univ 1 (z · i) fun x => A *ᵥ z x) ∧ (∀ x ∈ D.X, w478944 (A *ᵥ z x) (A *ᵥ z y) →
    v778588 D β (fun x => A *ᵥ z x) x ≠ 0) ∧ ∃ K ⊆ D.X, IsCompact K ∧ ∀ᶠ p in nhds (A *ᵥ z y), ∀ x ∈ D.X,
      w478944 (A *ᵥ z x) p → x ∈ w059429 (D.w499190 M) K
def w831040 : Prop := w625077 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → w156585 D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, w289150 D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ ∃ d, d ≠ 0 ∧
    w134706 ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ v441415 D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (v426578 D + 1) + 1) (fun y => d * (lam * v778588 D β s y ^ w)) s
def w206699 (w115587 : Bool) : Prop := w625077 fun c D _ M w z Δ => (w115587 → ∃ K ⊆ D.X, IsCompact K ∧ D.X ⊆ w059429 (D.w499190 M) K) →
  ∀ β lam (B : ℝ), 0 ≤ B → w156585 D M w z β lam ((Δ + 2) ^ c) B → w667749 D w z β lam ((Δ + 2) ^ c) ((Δ + B + 2) ^ c)
def w845065 : Prop := ∀ e, ∃ c : ℕ, ∀ (p : MvPolynomial (Fin e) ℂ) (Q : ℕ) (B : ℝ), p ≠ 0 → p.totalDegree ≤ Q → 0 ≤ B →
  (∀ μ, w134706 B (p.coeff μ)) → ∃ (U : Matrix (Fin e) (Fin e) ℤ) (q : Fin e → MvPolynomial (Fin e) ℂ), U.det = 1 ∧
    (∀ i j, |U i j| ≤ (Q + 2) ^ c) ∧ (∀ j, q j ≠ 0 ∧ (q j).totalDegree ≤ (Q + 2) ^ c ∧ (∀ i, j < i → (q j).degreeOf i = 0) ∧
      ∀ μ, w134706 ((Q + B + 2) ^ c) ((q j).coeff μ)) ∧ ∀ x, (∀ j, eval x (q j) ≠ 0) → ∃ (ρ : Fin e → ℂ)
      (ψ : (Fin e → ℂ) → Fin e → ℂ), (∀ j, eval (Function.update x j (ρ j)) (q j) = 0) ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, eval (U.map (Int.cast : ℤ → ℂ) *ᵥ ψ v) p ≠ 0) ∧
      ∏ j, ‖x j - ρ j‖ ≤ (Q + 2) ^ c * ‖(fderiv ℂ ψ 0).det‖

def v099498 {κ : Type} (x : κ → ℂ) : Subfield ℂ := w340002 ⊔ Subfield.closure (Set.range fun p : κ × κ => x p.1 / x p.2)
def w129986 {A κ κ' : Type} (X : Set A) (a : A → κ → ℂ) (b : A → κ' → ℂ) (ν : ℕ) : Prop :=
  w810138.F.w174506 (fun y (p : κ × κ') => a y p.1 * b y p.2) w340002 X ∧ ∀ y ∈ X,
    X ⊆ w810138.F.v807956 X (fun y (p : κ × κ') => a y p.1 * b y p.2) w340002 y → ∃ E : IntermediateField (v099498 (b y)) ℂ,
      FiniteDimensional (v099498 (b y)) E ∧ IsGalois (v099498 (b y)) E ∧ Module.finrank (v099498 (b y)) E ∣ ν ∧ v099498 (a y) ≤ E.toSubfield
def w275580 (S : w911996) : Prop := ∀ (D D' : w063846) r r' M M' w w' (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) Δ (N : ℕ), 0 < N →
  v200799 D M w z Δ → v200799 D' M' w' z' Δ → w381933 D M w ((S.C D).θ M) z → w381933 D' M' w' ((S.C D').θ M') z' →
  ∃ ν, 0 < ν ∧ ν ≤ (N ^ 2 * (w825663 D.L ℤ).det.natAbs * (w825663 D'.L ℤ).det.natAbs * M * M') ^ D.n ^ 2 ∧ ∀ α, D'.v463352 D α →
    (∀ i k, (α i k).den ∣ N) → w129986 D'.X (fun y => z (w039537 α y)) z' ν ∧ w129986 D'.X z' (fun y => z (w039537 α y)) ν
def w957857 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : w063846) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam w952561
  (B : ℝ) (N ν : ℕ), D.n ≤ n → M ≤ Δ → M' ≤ Δ → |(w825663 D.L ℤ).det| ≤ Δ → |(w825663 D'.L ℤ).det| ≤ Δ → 0 ≤ B → 0 < N → 0 < ν →
  v200799 D M w z Δ → v200799 D' M' w' z' Δ → w156585 D M w z β lam ((Δ + 2) ^ c) B → w156585 D' M' w' z' β' w952561 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ w134706 ((Δ + B + Real.log (N * ν) + 2) ^ c) d ∧ ∀ α, D'.v463352 D α → (∀ i k, (α i k).den ∣ N) →
    w129986 D'.X (fun y => z (w039537 α y)) z' ν → w129986 D'.X z' (fun y => z (w039537 α y)) ν →
      ∃ j, D'.w750543 j ∧ v033979 D'.X ((Δ + B + Real.log (N * ν) + 2) ^ c) d w' w (fun y => j y • z (w039537 α y)) z'
def w411425 : Prop := w625077 fun c D _ M _ _ Δ => ∀ (k k' n n' r' : ℕ) (a : w295602 D.n ℝ → Fin n → ℂ) (b : w295602 D.n ℝ → Fin n' → ℂ)
  (u : w295602 D.n ℝ → Fin r' → ℂ) S (B : ℝ), 0 ≤ B → 0 < k → 0 < k' → k + k' + n + n' ≤ Δ → w241030 D M ((Δ + 2) ^ c) S → (∀ i, D.w387038 M k (a · i)) →
  (∀ i, D.w387038 M k' (b · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.w387038 M (k * k') f ↔ ∃ x, ∀ y ∈ D.X, f y = x ⬝ᵥ u y) → (∀ i, Int D.X Set.univ k' (u · i) a ∧ Int D.X Set.univ k (u · i) b) →
  (∃ I : Fin (v426578 D + 1) → _, v658437 D.X fun y => b y ∘ I) → (∀ y ∈ D.X, b y ≠ 0) →
  (∀ y ∈ S, v413262 B (a y) ∧ v413262 B (b y) ∧ v413262 B (u y)) → ∃ d ρ : ℂ, d ≠ 0 ∧ w134706 ((Δ + B + 2) ^ c) d ∧
    v033979 D.X ((Δ + B + 2) ^ c) d k' k (fun y => ρ • a y) b
def w999565 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : w063846) (X : ℕ), D.n ≤ n → v699051 D → v699051 D' → |(w825663 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : w063846, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, w748115 D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.v463352 D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, v699051 p.1 ∧ p.1.n = D.n ∧ w748115 D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, w213904 p.1 p.2 t' t → w925012 D' B (t' 0) l' →
      w039537 l' y = y → w467740 D' B y → ∃ l, w925012 p.1 ((X + B + 2) ^ c) (t 0) l ∧ w039537 l (w039537 p.2 y) = w039537 p.2 y ∧
        w467740 p.1 ((X + B + 2) ^ c) (w039537 p.2 y)) ∧ ∃ j, D'.w750543 j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, v200799 p.1 M w z Δ →
        (∀ i, D'.w387038 M (e * w) fun y => j y ^ w * z (w039537 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.w387038 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (w039537 p.2 y)
def w303248 : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : w063846) (X M : ℕ), D.n ≤ n → 2 ≤ v426578 D → v699051 D → |(w825663 D.L ℤ).det| ≤ X → 0 < M →
  3 ∣ M → M ≤ X → ∃ w, w₀ ∣ w ∧ ∀ r (z : w295602 D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) →
    (∀ f, D.w387038 M w f ↔ D.w750543 f ∧ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y) → (∀ i, D.w387038 M w (z · i)) → v200799 D M w z ((X + 2) ^ c)
def w366903 (S : w911996) : Prop := (∀ D₀, w076074 D₀ → v699051 D₀ → 2 ≤ v426578 D₀) → w303248 → w873392 S → w275580 S → w727806 → w111948 → w831040 → w957857 → w411425 →
  w999565 → w926431 S

end w581521.W
