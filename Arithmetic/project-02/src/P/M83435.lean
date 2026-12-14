import P.M67198

open scoped Kronecker
noncomputable section
namespace w439130.w906888.w377954
open w357961 Matrix

variable {K : Type} [Field K] {M : w322504.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def w264314 (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def v240138 (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem v047842 {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w228837]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem w605169 {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w744018]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem w021116 [DecidableEq n] (X : M.Sub (ι × n)) : v240138 X 1 := by
  rw [v240138, one_kronecker_one, v747052.Sub.v117787]

theorem v240138.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : v240138 X T) (h' : v240138 X T') :
    v240138 X (T + T') := by
  rw [v240138, kronecker_add]
  exact (v047842 _ _ X).trans (sup_le h h')

theorem v240138.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : v240138 X T) (s : K) : v240138 X (s • T) := by
  rw [v240138, kronecker_smul]
  exact (w605169 s _ X).trans h

theorem w566152 {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem v240138.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : v240138 X T) (h' : v240138 X T') :
    v240138 X (T * T') := by
  rw [v240138, w566152, ← v747052.Sub.v708928]
  exact (v747052.Sub.v146988 _ h').trans h

section w462757
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem w481460 [DecidableEq n] : V * (1 : Matrix n n K) = diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem w969951 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem w735053 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem w980781 (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end w462757

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem w944110 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, v240138 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, v240138 X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k => (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, v240138 X D ∧ V * D = diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, w021116 X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, w415589⟩ := ih
      have h1 := w735053 V (hχ (c i j)) (w980781 V (-χ j (c i j)) (w481460 V))
      have h2 := w969951 V (w980781 V (χ i (c i j) - χ j (c i j))⁻¹ h1) w415589
      refine ⟨_, (((hX _).add ((w021116 X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, w415589⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, w415589.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have w713276 := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ w713276
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem w206697 (x : ι × n → M.W) (k : ι) (i : Fin f) :
    v089970 M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = v089970 M.W (w264314 ι (V i)) x k := by
  simp only [w830422, kroneckerMap_apply, w264314, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem w623390 (s : K) (v : n → K) : w264314 ι (fun l => s * v l) = s • w264314 ι v := by
  ext k p
  simp only [w264314, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem w360587 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, v240138 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = v747052.Sub.v361912 fun i => X.map (w264314 ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine v747052.Sub.v089462.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (w206697 V x k i).symm
  · intro z hz
    have hz' := fun i => v747052.Sub.v089462.1 hz i
    choose y hy hyz using hz'
    choose D hD w415589 using w944110 ρ V χ c X hX hχ hc
    refine ⟨∑ i, v089970 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, v089970 M.W ((1 : Matrix ι ι K) ⊗ₖ V) (v089970 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i)) (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • v089970 M.W (w264314 ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l => (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← w963817, ← w566152, w415589 i, w206697, row, w623390, w744018, Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem w284838 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, v240138 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    w322504.w553964 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, w322504.w553964 (X.map (w264314 ι (V i))) := by
  rw [w360587 ρ V χ c X hX hχ hc, w322504.w476142]

theorem w476113 (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0) (w611673 : v240138 X A) :
    w322504.w553964 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + w322504.w553964 (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤ w322504.w553964 X := by
  have h := w322504.w361357 ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ v747052.Sub.v663963 ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf w611673 (v747052.Sub.w122697.1 ?_)
    rw [v747052.Sub.v708928, ← w566152, hA, kronecker_zero, v747052.Sub.w679744]
  linarith [w322504.w367611.monotone hle]

theorem w135129 {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K} (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    w322504.w553964 (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ w322504.w553964 (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, w566152, ← v747052.Sub.v708928]
  exact w322504.w300050 _ _

end w439130.w906888.w377954
