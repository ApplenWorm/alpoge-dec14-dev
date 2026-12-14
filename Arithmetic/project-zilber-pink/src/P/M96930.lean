import P.M33608
import P.M38260
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w641763
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w624951 w177209 w990159 w154094 w919917)
open w810138.w527224 (w488775 w901829 w175802 v393366 w889322 v968609 Eqv w419497)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open w810138.w527224.G
section
variable {m n k : Type}
def v083616 (x : Matrix m n ℚ) : Matrix m n ℂ := x.map (Rat.cast : ℚ → ℂ)
theorem w307899 (x : Matrix m n ℚ) : v708981 (w343542 x) = v083616 x := by ext; simp [v708981, w343542, v083616]
theorem w413424 (x y : Matrix m n ℝ) : v708981 (x + y) = v708981 x + v708981 y := by ext; simp [v708981]
theorem w199307 (x y : Matrix m n ℝ) : v708981 (x - y) = v708981 x - v708981 y := by ext; simp [v708981]
theorem w466020 (a : ℝ) (x : Matrix m n ℝ) : v708981 (a • x) = (a : ℂ) • v708981 x := by ext; simp [v708981]
theorem w203413 [Fintype n] (x : Matrix m n ℝ) (y : Matrix n k ℝ) : v708981 (x * y) = v708981 x * v708981 y :=
  Matrix.map_mul (f := ofRealHom)
theorem w494560 (x y : Matrix m n ℚ) : v083616 (x + y) = v083616 x + v083616 y := by ext; simp [v083616]
theorem w642257 (x y : Matrix m n ℚ) : v083616 (x - y) = v083616 x - v083616 y := by ext; simp [v083616]
theorem w315169 (a : ℚ) (x : Matrix m n ℚ) : v083616 (a • x) = (a : ℂ) • v083616 x := by ext; simp [v083616]
theorem w728465 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : v083616 (x * y) = v083616 x * v083616 y :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem w283705 (x y : Matrix m n ℚ) : w343542 (x + y) = w343542 x + w343542 y := by ext; simp [w343542]
theorem w388003 (x y : Matrix m n ℚ) : w343542 (x - y) = w343542 x - w343542 y := by ext; simp [w343542]
theorem w932100 [Fintype n] (x : Matrix m n ℚ) (y : Matrix n k ℚ) : w343542 (x * y) = w343542 x * w343542 y :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem w756336 (K : Type) [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ w821985 K U := Submodule.subset_span ⟨x, h, rfl⟩
theorem w983115 {K W : Type} [Field K] [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)}
    (φ : Matrix m n K →ₗ[K] W) (V : Submodule K W) (h : ∀ x ∈ U, φ (x.map (Rat.cast : ℚ → K)) ∈ V) :
    ∀ y ∈ w821985 K U, φ y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap φ)).2 (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hy
theorem w507199 {U : Submodule ℚ (Matrix m n ℚ)} {y} (h : y ∈ w821985 ℝ U) : v708981 y ∈ w821985 ℂ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    exact (w307899 x).symm ▸ w756336 ℂ hx
  | zero => exact (show v708981 (0 : Matrix m n ℝ) = 0 by ext; simp [v708981]).symm ▸ zero_mem _
  | add _ _ _ _ a b => rw [w413424]; exact add_mem a b
  | smul a _ _ b => rw [w466020]; exact Submodule.smul_mem _ _ b
theorem w321799 [Fintype m] [Fintype n] (y : Matrix m n ℂ) : y ∈ w821985 ℂ (⊤ : Submodule ℚ (Matrix m n ℚ)) := by
  classical
  rw [Matrix.matrix_eq_sum_single y]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have : single i j (y i j) = y i j • (single i j (1 : ℚ)).map (Rat.cast : ℚ → ℂ) := by
    ext a b
    simp only [single, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [this]
  exact Submodule.smul_mem _ _ (w756336 ℂ trivial)
def w078097 [Fintype m] [Fintype n] (l : Matrix m n ℤ) : Matrix m n ℂ →ₗ[ℂ] ℂ where
  toFun := v780494 l
  map_add' x y := by simp [v780494, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [v780494, Finset.mul_sum, mul_left_comm]
theorem w077738 [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) : w078097 l (v083616 x) = (v780494 l x : ℚ) := by
  change v780494 l (v083616 x) = _
  simp [v780494, v083616]
theorem w375764 [Fintype m] [Fintype n] {l : Matrix m n ℤ} {U : Submodule ℚ (Matrix m n ℚ)} (h : ∀ y ∈ U, v780494 l y = 0) :
    ∀ y ∈ w821985 ℂ U, w078097 l y = 0 :=
  w983115 (w078097 l) ⊥ fun x hx => (w077738 l x).trans (by rw [h x hx, Rat.cast_zero])
def w231743 (x : Matrix m n ℚ) : Prop := ∀ i j, x i j ∈ (Int.castRingHom ℚ).range
theorem w231743.map (z : Matrix m n ℤ) : w231743 (z.map Int.cast) := fun i j => ⟨z i j, rfl⟩
theorem w231743.add {x y : Matrix m n ℚ} (h : w231743 x) (h' : w231743 y) : w231743 (x + y) := fun i j => add_mem (h i j) (h' i j)
theorem w231743.v121055 {x y : Matrix m n ℚ} (h : w231743 x) (h' : w231743 y) : w231743 (x - y) := fun i j => sub_mem (h i j) (h' i j)
theorem w231743.smul {x : Matrix m n ℚ} (h : w231743 x) (q : ℕ) : w231743 ((q : ℚ) • x) := fun i j => mul_mem (natCast_mem _ q) (h i j)
theorem w231743.mul [Fintype n] {x : Matrix m n ℚ} {y : Matrix n k ℚ} (h : w231743 x) (h' : w231743 y) : w231743 (x * y) :=
  fun i j => sum_mem fun a _ => mul_mem (h i a) (h' a j)
theorem w709518 [Fintype m] [Fintype n] (l : Matrix m n ℤ) (x : Matrix m n ℚ) (d : ℕ) (hd : 0 < d) (h : w231743 ((d : ℚ) • x))
    (h0 : v780494 l x ≠ 0) : 1 ≤ d * ‖w078097 l (v083616 x)‖ := by
  obtain ⟨z, hz⟩ : (d : ℚ) * v780494 l x ∈ (Int.castRingHom ℚ).range := by
    simp only [v780494, Finset.mul_sum]
    exact sum_mem fun i _ => sum_mem fun j _ => by
      rw [mul_left_comm]; exact mul_mem (intCast_mem _ _) (h i j)
  have hz' : (z : ℚ) = d * v780494 l x := hz
  have h1 : z ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (Nat.cast_ne_zero.2 hd.ne') h0 (by simpa using hz'.symm)
  have h2 : (z : ℂ) = d * (v780494 l x : ℚ) := by exact_mod_cast hz'
  rw [w077738, ← Complex.norm_natCast, ← norm_mul, ← h2, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h1
variable {X : ℝ} {a b : ℕ}
theorem w593478 {x : Matrix m n ℂ} (hX : 2 ≤ X) (h : w488775 (X ^ a) x) (hab : a ≤ b) : w488775 (X ^ b) x :=
  w006661 h (pow_le_pow_right₀ (by linarith) hab)
theorem w824374 (hX : 2 ≤ X) (a : ℕ) : X ^ a + X ^ a ≤ X ^ (a + 1) := by
  rw [← two_mul, pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
theorem w068051 [Fintype n] {x : Matrix m n ℂ} {y : Matrix n k ℂ} (hX : 2 ≤ X) (hn : (Fintype.card n : ℝ) ≤ X)
    (h : w488775 (X ^ a) x) (h' : w488775 (X ^ b) y) : w488775 (X ^ (a + b + 1)) (x * y) :=
  w006661 (w267958 h h') (by rw [pow_succ', pow_add]; exact mul_le_mul_of_nonneg_right hn (by positivity))
theorem w499122 {ι : Type} [Fintype ι] {x : ι → Matrix m n ℂ} (hX : 2 ≤ X) (hn : (Fintype.card ι : ℝ) ≤ X)
    (h : ∀ i, w488775 (X ^ a) (x i)) : w488775 (X ^ (a + 1)) (∑ i, x i) := fun i j => by
  rw [Matrix.sum_apply]
  refine (norm_sum_le_of_le _ fun s _ => h s i j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right hn (by positivity)
theorem w912094 [Fintype m] [Fintype n] {l : Matrix m n ℤ} {x : Matrix m n ℂ} {μ : ℝ} (hX : 2 ≤ X) (hμ : 0 ≤ μ)
    (hm : (Fintype.card m : ℝ) ≤ X) (hn : (Fintype.card n : ℝ) ≤ X) (h : w488775 X l) (h' : w488775 μ x) :
    ‖w078097 l x‖ ≤ X ^ 3 * μ := by
  refine (norm_sum_le_of_le (n := fun _ => X * (X * μ)) _ fun i _ =>
    (norm_sum_le_of_le (n := fun _ => X * μ) _ fun j _ => ?_).trans ?_).trans ?_
  · rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul (h i j) (h' i j) (norm_nonneg _) (by linarith)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (le_of_eq (by ring))
def w446238 (F : w300491 (g + r) → Matrix m n ℂ) : Prop := ∀ i j, w932335 fun T => F T i j
theorem w446238.const (x : Matrix m n ℂ) : w446238 fun _ : w300491 (g + r) => x := fun _ _ _ _ => differentiable_const _
theorem w446238.sub' (e : m → Fin (g + r)) (e' : n → Fin (g + r)) : w446238 fun T : w300491 (g + r) => T.submatrix e e' :=
  fun _ _ _ h => h _ _
variable {F F' : w300491 (g + r) → Matrix m n ℂ}
theorem w446238.add (h : w446238 F) (h' : w446238 F') : w446238 fun T => F T + F' T := fun i j T hT => (h i j T hT).add (h' i j T hT)
theorem w446238.v121055 (h : w446238 F) (h' : w446238 F') : w446238 fun T => F T - F' T := fun i j T hT => (h i j T hT).sub (h' i j T hT)
theorem w446238.smul (h : w446238 F) (c : ℂ) : w446238 fun T => c • F T := fun i j T hT => (h i j T hT).const_mul c
theorem w446238.v159054 (h : w446238 F) : w446238 fun T => (F T)ᵀ := fun i j => h j i
theorem w446238.mul [Fintype n] {F' : w300491 (g + r) → Matrix n k ℂ} (h : w446238 F) (h' : w446238 F') : w446238 fun T => F T * F' T :=
  fun i j T hT => Differentiable.fun_sum fun a _ => (h i a T hT).mul (h' a j T hT)
theorem w446238.v078602 {ι : Type} [Fintype ι] {F : ι → w300491 (g + r) → Matrix m n ℂ} (h : ∀ i, w446238 (F i)) :
    w446238 fun T => ∑ i, F i T := fun i j T hT => by
  simp only [Matrix.sum_apply]
  exact Differentiable.fun_sum fun a _ => h a i j T hT
theorem w446238.v780494 [Fintype m] [Fintype n] (h : w446238 F) (l : Matrix m n ℤ) : w932335 fun T => w078097 l (F T) := fun T hT =>
  Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => (h i j T hT).const_mul _
end

section
variable {R S : Type} [Field R] [Field S]
theorem w551462 (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply, apply_ite f]
theorem w448506 (f : R →+* S) (p q : w228282.w772616 g r R) : (w601501 p q).map f = w601501 (p.map f) (q.map f) := by
  rw [w601501, w601501, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, w551462,
    transpose_map, transpose_map]
theorem w629108 (f : R →+* S) (P : Fin r → Fin r → v460876 g R) (x : w228282.w772616 g r R) :
    (v644959 P x).map f = v644959 (fun j k => (P j k).map f) (x.map f) := by
  ext a b
  simp [v644959, Matrix.sum_apply, Matrix.mul_apply, single, apply_ite f]
def w176804 (R : Type) [Field R] : w228282.w772616 g r R →ₗ[R] w228282.w772616 g r R →ₗ[R] w599178 r R := LinearMap.mk₂ R w601501
  (fun a b c => by simp only [w601501, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [w601501, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
  (fun a b c => by simp only [w601501, Matrix.mul_add, transpose_add, Matrix.add_mul]; abel)
  (fun a b c => by simp only [w601501, Matrix.mul_smul, transpose_smul, Matrix.smul_mul, smul_sub])
theorem w968964 (p q : w228282.w772616 g r R) : w601501 p q = w176804 R p q := rfl
theorem w419177 (p : w228282.w772616 g r R) : w176804 R p p = 0 := sub_self _
theorem w580215 {p q : w228282.w772616 g r R} (h : pᵀ * J (Fin g) R * q = 0) : w176804 R p q = 0 := by
  have := congrArg transpose h
  rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg, transpose_zero,
    neg_eq_zero, ← Matrix.mul_assoc] at this
  rw [← w968964, w601501, h, this, sub_zero]
theorem w242256 {γ : v460876 g R} (h : γᵀ * J (Fin g) R * γ = J (Fin g) R) (p q : w228282.w772616 g r R) :
    w176804 R (γ * p) (γ * q) = w176804 R p q := by
  have e : ∀ p q : w228282.w772616 g r R, (γ * p)ᵀ * J (Fin g) R * (γ * q) = pᵀ * J (Fin g) R * q := fun p q => by
    conv_rhs => rw [← h]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [← w968964, ← w968964, w601501, w601501, e, e]
def w730604 (P : Fin r → Fin r → v460876 g R) : w228282.w772616 g r R →ₗ[R] w228282.w772616 g r R where
  toFun := v644959 P
  map_add' x y := by simp only [v644959, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [v644959, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
theorem w508276 {m n : Type} (a b : Matrix (Fin g) m R) (c d : Matrix (Fin g) n R) :
    (fromRows a b)ᵀ * J (Fin g) R * fromRows c d = bᵀ * c - aᵀ * d := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_neg]
  abel
end
theorem w206354 {U : Submodule ℚ (w228282.w772616 g r ℚ)} {L : Sub r} (h : ∀ v ∈ U, ∀ v' ∈ U, w601501 v v' ∈ L) {p q}
    (hp : p ∈ w821985 ℂ U) (hq : q ∈ w821985 ℂ U) : w176804 ℂ p q ∈ w821985 ℂ L := by
  refine w983115 (w176804 ℂ p) _ (fun y hy => ?_) q hq
  rw [← LinearMap.flip_apply]
  refine w983115 _ _ (fun x hx => ?_) p hp
  have e : v083616 (w601501 x y) = w601501 (v083616 x) (v083616 y) := w448506 (Rat.castHom ℂ) x y
  have := w756336 ℂ (h x hx y hy)
  change v083616 _ ∈ _ at this
  rw [e] at this
  exact this
theorem w042297 {p q : w228282.w772616 g r ℚ} (hp : w231743 p) (hq : w231743 q) : w231743 (w176804 ℚ p q) := by
  have w513829 : w231743 (J (Fin g) ℚ) := by
    rintro (i | i) (j | j) <;> simp only [Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, neg_mem_iff, zero_mem]
    all_goals split_ifs <;> simp only [zero_mem, one_mem]
  exact ((w231743.mul (fun i j => hq j i) w513829).mul hp).v121055 ((w231743.mul (fun i j => hp j i) w513829).mul hq)

end w228282.w642562.w641763
