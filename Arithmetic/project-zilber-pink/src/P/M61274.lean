import Mathlib
import P.M22590
import P.M98368
import P.M37629
import P.M14070
import P.M18978

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.C

noncomputable section

def w195382 (m : ℕ) : Set ℂ :=
  {x | w974330 x ∧ x ∈ algebraicClosure ℚ ℂ ∧ (minpoly ℚ x).natDegree ≤ m}

def w390237 {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then w974330 (x i) else ¬ w974330 (x i) ∧ ∃ N : ℕ, w528275 N (x i) (x k)

def w767229 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K) : Fin n → ℂ :=
  fun a => algebraMap K ℂ (y a)

def w662685 : Prop := ∀ N : ℕ, 2 ≤ N → {x : ℂ | w528275 N x x}.Finite

def w484418 : Prop :=
  ∀ (N : ℕ) (σ : ℂ →+* ℂ) (x : ℂ), w528275 N x x → w528275 N (σ x) (σ x)

def w928075 : Prop := ∀ N : ℕ, 2 ≤ N → ∀ x : ℂ, w528275 N x x → x ∈ algebraicClosure ℚ ℂ

def w139207 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B → ∀ m : ℕ, (w195382 m).Finite

def w883914 : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → w733392.w386165 A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (w297251 t) x → IsAlgebraic (w297251 t) y →
          (minpoly (w297251 t) x).natDegree ≤ m → (minpoly (w297251 t) y).natDegree ≤ m →
            ¬ w974330 x → w528275 N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
        ∀ x : ℂ, IsAlgebraic (w297251 t) x → (minpoly (w297251 t) x).natDegree ≤ m → w974330 x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ w528275 N x x

def w150965 : Prop :=
  ∀ (K : Type) [Field K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
      ∃ K0 : IntermediateField (w297251 t) ℂ, FiniteDimensional (w297251 t) K0 ∧
        ∀ σ : ℂ →ₐ[K0] ℂ, ∀ x ∈ w687955 p, (fun a => σ (x a)) ∈ w687955 p

def w811879 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → w733392.w386165 A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
        ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → w534286 {i, k, i', k'} p →
          {x | x ∈ w687955 p ∧ w390237 x i k ∧ w390237 x i' k'}.Finite

def w806327 : Prop := w099071.w924622

def w224513 : Prop :=
  ∀ (k : Type) [Field k] [Algebra k ℂ] (ι : Type) (G : MvPolynomial ι ℂ),
    ∃ (q : ℕ) (b : Fin q → ℂ) (Ψ : Fin q → MvPolynomial ι k),
      LinearIndependent k b ∧
        G = ∑ j, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap k ℂ) (Ψ j)

def w175183 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
    (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ∀ G : MvPolynomial (Fin n) ℂ, (∀ y ∈ w227577 p, MvPolynomial.eval (w767229 y) G = 0) →
        ∀ x ∈ w687955 p, MvPolynomial.eval x G = 0

def w521944 : Prop :=
  w099071.J.w108132 → w099071.J.w935334 → w099071.G.w847895 → v739701 → w662685 ∧ w928075

def w896279 : Prop := w662685 → w174256 → w139207

def w294074 : Prop :=
  w139207 → w534748 → w790561 → w400965 → w099071.G.w847895 → w099071.J.w935334 → w174256 → w928075 → w883914

def w779692 : Prop :=
  v739701 → w400965 → w099071.G.w847895 → w099071.J.w935334 → w859593 → w883914 → w150965 → w811879

def w301649 : Prop := w811879 → w099071.J.w834119 → w806327

def w516088 : Prop := w224513 → w175183

def w835665 : Prop :=
  w811879 → w175183 → w099071.P.w153466 → w099071.J.w108132 → w099071.J.w446259 → w099071.w687323

def w253906 : Prop :=
  w662685 ∧ w484418 ∧ w928075 ∧ w139207 ∧ w883914 ∧ w150965 ∧ w811879 ∧ w224513 ∧ w175183

def w302105 : Prop :=
  w859593 → w174256 → w099071.G.w847895 → w099071.J.w108132 → w099071.J.w834119 → w099071.J.w935334 →
    v739701 → w370804 → w533548 → w790561 → w400965 → w150965 → w099071.w924622

def w653559 : Prop :=
  w859593 → w174256 → w099071.G.w847895 → w099071.J.w108132 → w099071.J.w446259 → w099071.J.w935334 → w099071.P.w153466 →
    v739701 → w370804 → w533548 → w790561 → w400965 → w150965 → w224513 → w099071.w687323

theorem w398414 : w806327 = w099071.w924622 := rfl

theorem w491874 (h : w099071.G.w847895) : w484418 := fun N σ x hx => h σ N x x hx

theorem w374817 {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : w390237 x i k) : w895908 x i k := by
  unfold w390237 at h
  unfold w895908
  split_ifs at h ⊢ with hik
  · exact h
  · exact h.2

theorem w092600 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) (w713276 : s(i, k) ≠ s(i', k')) :
    {x | x ∈ w687955 p ∧ w390237 x i k ∧ w390237 x i' k'} ⊆
      {x | x ∈ w687955 p ∧ ∃ i k i' k' : Fin n, s(i, k) ≠ s(i', k') ∧ w895908 x i k ∧ w895908 x i' k'} :=
  fun _ ⟨hx, h1, h2⟩ => ⟨hx, i, k, i', k', w713276, w374817 h1, w374817 h2⟩

theorem w290505 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (y : Fin n → K) (hy : y ∈ w227577 p) : w767229 y ∈ w687955 p :=
  w463291 p y hy

theorem w768737 (h2 : w521944) (hB : w896279) (hL : w294074) (hC : w779692)
    (w512847 : w301649) : w302105 := by
  intro w377638 w820497 w417284 w620031 w998820 w388537 w821773 w573715 w569648 w726338 w736210 hT
  have c2 := h2 w620031 w388537 w417284 w821773
  have w221899 := hB c2.1 w820497
  have w854164 := hL w221899 (w350807 w620031 w573715 w569648) w726338 w736210 w417284 w388537 w820497 c2.2
  exact w512847 (hC w821773 w736210 w417284 w388537 w377638 w854164 hT) w998820

theorem w354412 (h2 : w521944) (hB : w896279) (hL : w294074) (hC : w779692)
    (w816854 : w516088) (hA : w835665) : w653559 := by
  intro w377638 w820497 w417284 w620031 w968288 w388537 hJ2 w821773 w573715 w569648 w726338 w736210 hT w866059
  have c2 := h2 w620031 w388537 w417284 w821773
  have w221899 := hB c2.1 w820497
  have w854164 := hL w221899 (w350807 w620031 w573715 w569648) w726338 w736210 w417284 w388537 w820497 c2.2
  exact hA (hC w821773 w736210 w417284 w388537 w377638 w854164 hT) (w816854 w866059) hJ2 w620031 w968288

end

end w099071.C
