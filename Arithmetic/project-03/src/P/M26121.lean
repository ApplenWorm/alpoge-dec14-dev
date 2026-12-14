module
public import P.M67458

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w227852 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ L : ℕ, 0 < L ∧
    L ≤ w026530 (Module.finrank ℚ K) ∧ ∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1

def w872613 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w019829 k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (β γ : Fin k → K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      Function.Injective β ∧ (∀ j, β j ≠ 0) ∧ IntermediateField.adjoin ℚ (Set.range β) = ⊤ ∧
      (∀ j, w321066 (β j) ≤ H) ∧ w819823 β ≤ k * H ∧
      (∀ j, w321066 (γ j) ≤ w352530 k H) ∧ ∀ m, (u m : K) = ∑ j, γ j * β j ^ m

def w995612 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k L hβ hγ : ℕ) (β γ : Fin k → K),
    Function.Injective β → (∀ j, β j ≠ 0) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) →
    (∀ j, w321066 (β j) ≤ hβ) → (∀ j, w321066 (γ j) ≤ hγ) → ∀ r : ℕ, r < L →
    ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ w792472 α ∧ (∀ s, e s ≠ 0) ∧
      (∀ s, w321066 (α s) ≤ L * hβ) ∧ (∀ s, w321066 (e s) ≤ k * (hγ + L * hβ + 1)) ∧
      ∀ m : ℕ, ∑ j, γ j * β j ^ (L * m + r) = ∑ s, e s * α s ^ m

def w498912 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K),
    w819823 x ≤ ∑ j, w321066 (x j) ∧ v818239 x ≤ w819823 x

def w895441 : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ) (R : ℝ), 0 < R → (∀ m, (w429092 e z R m).im = 0) →
    ∀ m₁, (w429092 e z R m₁).re < 0 → ∀ M : ℕ, ∃ m, M ≤ m ∧ (w429092 e z R m).re < 0

def w493600 : Prop := w025597 → w895441

def w818995 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h D : ℕ) (α e : Fin n → K),
    w792472 α → (∀ s, e s ≠ 0) → (∀ s, w321066 (α s) ≤ h) →
    (∀ s, w321066 (e s) ≤ h) → Real.log |(discr K : ℝ)| ≤ D →
    (∀ m, (w389621 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0) →
    ∀ R : ℝ, (∃ s, ‖σ (α s)‖ = R) → (∀ s, ‖σ (α s)‖ ≤ R) →
    ∀ m, w493020 A n (Module.finrank ℚ K) h D ≤ m →
      (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 ∧
      ((0 < (w389621 (fun s => σ (e s)) (fun s => σ (α s)) m).re ∧
          0 < (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m).re) ∨
        ((w389621 (fun s => σ (e s)) (fun s => σ (α s)) m).re < 0 ∧
          (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0))

def w866871 : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ, w663054 → w944254 → w643663 → w498912 →
    w283715 A → w818995 A

def w005845 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Fin n → K) (h : ℕ), (∀ j, μ j ≠ 0) →
    (∀ j, w321066 (μ j) ≤ h) →
    ∃ (r : ℕ) (b : Fin r → Fin n → ℤ),
      (∀ i j, |b i j| ≤ w803121 n (Module.finrank ℚ K) h) ∧
      (∀ i, ∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ b i j) ^ m = 1) ∧
      ∀ c : Fin n → ℤ, (∃ m : ℕ, 0 < m ∧ (∏ j, μ j ^ c j) ^ m = 1) →
        ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)

def w522002 : Prop := w218396 → w637014 → w643663 → w005845

def w651625 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, w321066 (c i) ≤ h) →
    ∃ A : Matrix (Fin s → Fin (2 * w518697 s D₀)) (Fin s → Fin (2 * w518697 s D₀)) (Polynomial K),
      (∀ a b, (A a b).natDegree ≤ w958964 s D₀) ∧
      (∀ a b l, w321066 ((A a b).coeff l) ≤ w084524 s m D₀ h) ∧
      ∀ (u : ℂ) (x : Fin s → ℂ), (∀ j, x j ≠ 0) →
        (∀ j, x j ^ (w518697 s D₀ : ℤ) - x j ^ (-(w518697 s D₀ : ℤ)) =
          -u * ∑ i, (e i j : ℂ) * σ (c i) * w337575 x (e i)) →
        ∀ a, ∑ b, ((A a b).map σ).eval u * w337575 x (w484003 (w518697 s D₀) b) =
          w964535 (fun i => σ (c i)) e x * w337575 x (w484003 (w518697 s D₀) a)

def w207837 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Polynomial ℂ)) (y₀ : ℂ),
    (∀ ε : ℝ, 0 < ε → ∀ U : ℝ, ∃ u y : ℂ, U ≤ ‖u‖ ∧ ‖y - y₀‖ < ε ∧
      ((w681034 A).map (Polynomial.evalRingHom y)).eval u = 0) →
    (w681034 A).leadingCoeff.eval y₀ = 0

def w136042 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] (T hA : ℕ)
    (A : Matrix ι ι (Polynomial K)), (∀ a b, (A a b).natDegree ≤ T) →
    (∀ a b l, w321066 ((A a b).coeff l) ≤ hA) →
    (∀ i l, w321066 (((w681034 A).coeff i).coeff l) ≤ w439661 (Fintype.card ι) T hA) ∧
      ∀ i, ((w681034 A).coeff i).natDegree ≤ Fintype.card ι

def w362419 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (s m D₀ h : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ), (∀ i j, |e i j| ≤ D₀) → (∀ i, w321066 (c i) ≤ h) →
    (∀ x, w069693 x → (w964535 (fun i => σ (c i)) e x).im = 0) →
    (∀ x, w069693 x → 0 ≤ (w964535 (fun i => σ (c i)) e x).re) ∨
      ∃ x, w069693 x ∧ (w964535 (fun i => σ (c i)) e x).re ≤
        -1 / (w055708 (Module.finrank ℚ K) s m D₀ h : ℝ)

def w183595 : Prop :=
  w948250 → w651625 → w207837 → w136042 → w673999 →
    w643663 → w362419

def w624443 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (n h : ℕ) (α e : Fin n → K) (R : ℝ),
    (∀ s, α s ≠ 0) → (∀ s, w321066 (α s) ≤ h) → (∀ s, w321066 (e s) ≤ h) →
    (∀ m, (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0) →
    (∃ m₁, (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m₁).re < 0) →
    ∀ N₀ : ℕ, ∃ m, N₀ ≤ m ∧ m < N₀ + w748694 n (Module.finrank ℚ K) h ∧
      (w429092 (fun s => σ (e s)) (fun s => σ (α s)) R m).re < 0

def w017560 : Prop :=
  w227852 → w005845 → w688536 → w068704 → w362419 →
    w643663 → w624443

def w015580 : Prop :=
  ∀ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (C : ℕ × ℕ → ℕ), Computable A → Computable C →
    Computable₂ (w707927 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))) ∧
      Computable₂ (w114975 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d)))

end w439130.v447140.v804606
