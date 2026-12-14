import Mathlib
import P.M38332

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071

open UpperHalfPlane Metric

noncomputable section

def w221971 (u : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)

def v017302 : Set ℂ := {u | 0 < u.im}

def R : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ 1 ≤ u.im}

def w478872 (z : ℂ) : ℂ := w796585 (UpperHalfPlane.ofComplex z)

def w289926 {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun k => w478872 (z k)

def w046811 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (l : ℕ) (f : ℂ → F) (ζ : ℂ) : F :=
  ((l.factorial : ℂ)⁻¹) • iteratedDeriv l f ζ

structure w558414 (n : ℕ) where
  e : Fin n → ℕ
  φ : Fin n → ℂ → ℂ
  B : ℝ
  w253539 : ℝ
  diff : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1)
  bound : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B
  w973946 : 0 < w253539
  w134588 : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, w253539 ≤ (φ k q).im

def w558414.β {n : ℕ} (P : w558414 n) (u : ℂ) : Fin n → ℂ :=
  fun k => (P.e k : ℂ) * u + P.φ k (w221971 u)

def w122918 {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ F ∈ G, MvPolynomial.eval x F = 0}

structure w569116 (n : ℕ) where
  G : Finset (MvPolynomial (Fin n) ℂ)
  S : Finset (Fin n)
  c : Fin n → ℂ
  w447370 : Fin n → Fin n → Polynomial (Polynomial ℂ)
  const : ∀ k, k ∉ S → ∀ x ∈ w122918 G, x k = c k
  w619004 : ∀ i ∈ S, ∀ k ∈ S, w447370 i k ≠ 0
  w016705 : ∀ i ∈ S, ∀ k ∈ S, ∀ x ∈ w122918 G, Polynomial.evalEval (x i) (x k) (w447370 i k) = 0
  fibre : ∀ i ∈ S, ∀ a : ℂ, {x | x ∈ w122918 G ∧ x i = a}.Finite

def w569116.V {n : ℕ} (C : w569116 n) : Set (Fin n → ℂ) := w122918 C.G

def Over {n : ℕ} (P : w558414 n) (C : w569116 n) : Prop :=
  (∀ u ∈ v017302, w289926 (P.β u) ∈ C.V) ∧
    (∀ k, k ∉ C.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ v017302, P.β u k = z) ∧
      ∀ k ∈ C.S, ¬ ∃ z : ℂ, ∀ u ∈ v017302, P.β u k = z

def w151439 {n : ℕ} (f : ℂ → Fin n → ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ Q : MvPolynomial S ℂ, (∀ u ∈ v017302, MvPolynomial.eval (fun k : S => f u k) Q = 0) → Q = 0

def Indep {n : ℕ} (P : w558414 n) (S : Finset (Fin n)) : Prop := w151439 P.β S

def w626052 (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) : Prop :=
  0 < g.det ∧ (g 0 0 : ℂ) * z + (g 0 1 : ℂ) = w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def v943885 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) : Prop :=
  ∃ (t : ℂ → ℂ) (ch : (a : ι) → ℂ → κ a → ℂ),
    (∀ u ∈ U, ‖t u‖ ≤ r) ∧
      (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
        (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
          (∀ a, ‖ch a 0‖ = 1) ∧
            ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def w310941 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (N : ℝ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ N ∧ U ⊆ ⋃ j, W j ∧
    ∀ j, v943885 c r η (W j) ∨ (W j).Subsingleton

def w027635 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ), r ≤ r' → η ≤ η' → U' ⊆ U → v943885 c r η U → v943885 c r' η' U'

def w499398 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ) (N N' : ℝ), r ≤ r' → η ≤ η' → U' ⊆ U → N ≤ N' →
      w310941 c r η U N → w310941 c r' η' U' N'

def w904453 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (U U' : Set ℂ) (N N' : ℝ), w310941 c r η U N → w310941 c r η U' N' →
      w310941 c r η (U ∪ U') (N + N')

def w659911 : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (m : ℕ) (U : Fin m → Set ℂ) (N : Fin m → ℝ), (∀ j, w310941 c r η (U j) (N j)) →
      w310941 c r η (⋃ j, U j) (∑ j, N j)

def w091073 (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def v089970 {n : ℕ} (γ : Fin n → Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => w091073 (γ k) (z k)

def v667774 {n : ℕ} (N : ℕ) (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  w528275 N (x i) (x k) ∧ (i = k → 2 ≤ N)

def w290948 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ w687955 p ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ v667774 N x i k ∧ v667774 N' x i' k'}

def w534286 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (T : Finset (Fin n))
    (p : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∀ i ∈ T, ∀ c : ℂ, w974330 c → ∃ x ∈ w227577 p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ i ∈ T, ∀ k ∈ T, ∀ N : ℕ, i ≠ k →
      ∃ x ∈ w227577 p, ¬ w528275 N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def w859593 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    p.IsPrime → ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → w534286 {i, k, i', k'} p → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
          (w290948 p i k i' k' X).Finite ∧ ((w290948 p i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

def w174256 : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → w733392.w386165 A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ w974330 x → w528275 N x y →
          (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
        ∀ x : ℂ, x ∈ F → w974330 x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ w528275 N x x

theorem w682405 (u : ℂ) : ‖w221971 u‖ = Real.exp (-2 * Real.pi * u.im) := by
  unfold w221971
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem w764173 (u : ℂ) : w221971 (u + 1) = w221971 u := by
  unfold w221971
  rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]

theorem w048903 (u : ℂ) : w221971 u = Function.Periodic.qParam 1 u := by
  unfold w221971 Function.Periodic.qParam
  congr 1
  push_cast
  ring

theorem w177289 : Complex.I ∈ R := by
  simp [R]

theorem w788328 : R ⊆ v017302 := fun u hu => by
  have h : 1 ≤ u.im := hu.2.2
  show 0 < u.im
  linarith

theorem w018188 (τ : ℍ) : w478872 (τ : ℂ) = w796585 τ := by
  unfold w478872
  rw [UpperHalfPlane.ofComplex_apply]

theorem w426528 {ι : Type} [Fintype ι] (v : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖v‖ ≤ C ↔ ∀ k, ‖v k‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC

theorem w558414.w158440 {n : ℕ} (P : w558414 n) (u : ℂ) (k : Fin n) :
    P.β (u + 1) k = P.β u k + P.e k := by
  simp only [w558414.β, w764173]
  ring

def w558414.w102703 (n : ℕ) : w558414 n where
  e := fun _ => 0
  φ := fun _ _ => Complex.I
  B := 1
  w253539 := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  w973946 := one_pos
  w134588 := fun _ _ _ => by simp

instance (n : ℕ) : Inhabited (w558414 n) := ⟨w558414.w102703 n⟩

theorem w070541 (z : ℂ) : w626052 1 z z := by
  refine ⟨by simp, ?_⟩
  simp

theorem v667774.v207317 {n : ℕ} {N : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : v667774 N x i k) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h.1 (w684496 _ _)
  · exact h0

theorem w947914 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) {U : Set ℂ} (hU : U.Subsingleton) : w310941 c r η U 1 :=
  ⟨1, fun _ => U, by simp, fun u hu => Set.mem_iUnion.2 ⟨0, hu⟩, fun _ => Or.inr hU⟩

theorem w855248 {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) : w310941 c r η ∅ 0 :=
  ⟨0, Fin.elim0, by simp, Set.empty_subset _, fun j => Fin.elim0 j⟩

theorem w463291 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (x : Fin n → K) (hx : x ∈ w227577 p) : (fun k => algebraMap K ℂ (x k)) ∈ w687955 p := by
  intro F hF
  have h := hx F hF
  have : MvPolynomial.aeval (fun k => algebraMap K ℂ (x k)) F = algebraMap K ℂ (MvPolynomial.eval x F) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  rw [this, h, map_zero]

end

end w099071
