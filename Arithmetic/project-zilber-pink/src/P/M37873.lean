import P.M28984
import P.M67464
import P.M95539
set_option autoImplicit false
noncomputable section
namespace w228282.w468798.w799655
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K m n k : Type} [Field K] [CharZero K]
theorem v797687 {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} (h : Y ∈ w821985 K U) :
    ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    intro l
    convert U.smul_mem (l 1) hA using 1
    ext i j
    change l ((A i j : ℚ) : K) = l 1 * A i j
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_one_eq_cast]
  | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact U.zero_mem
  | add x y _ _ hx hy => intro l; rw [Matrix.map_add _ (map_add l)]; exact U.add_mem (hx l) (hy l)
  | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
theorem w699484 [Fintype m] [Fintype n] (W : Submodule K (Matrix m n K)) (Y : Matrix m n K)
    (h : ∀ l : K →ₗ[ℚ] ℚ, (Y.map l).map (Rat.cast : ℚ → K) ∈ W) : Y ∈ W := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
      b i • (Y.map (b.coord i)).map (Rat.cast : ℚ → K) := by
    ext p q
    conv_lhs => rw [← b.linearCombination_repr (Y p q), Finsupp.linearCombination_apply]
    rw [Matrix.sum_apply, Finsupp.sum_of_support_subset (b.repr (Y p q))
      (Finset.subset_biUnion_of_mem (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (p, q)))
      (fun i a => a • b i) fun _ _ => zero_smul _ _]
    exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, mul_comm]; rfl
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (h _)
theorem w869529 [Fintype n] (A : Matrix m n ℚ) (Y : Matrix n k K) (l : K →ₗ[ℚ] ℚ) :
    (A.map (Rat.cast : ℚ → K) * Y).map l = A * Y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem w973129 [Fintype n] (Y : Matrix m n K) (A : Matrix n k ℚ) (l : K →ₗ[ℚ] ℚ) :
    (Y * A.map (Rat.cast : ℚ → K)).map l = Y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem v146168 [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) :
    (A * B).map (Rat.cast : ℚ → K) = A.map (Rat.cast : ℚ → K) * B.map (Rat.cast : ℚ → K) :=
  Matrix.map_mul (f := Rat.castHom K)
theorem v367423 (A B : Matrix m n ℚ) : (A - B).map (Rat.cast : ℚ → K) = A.map Rat.cast - B.map Rat.cast :=
  Matrix.map_sub _ Rat.cast_sub _ _
omit [CharZero K] in
theorem w884038 {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) :
    A.map (Rat.cast : ℚ → K) ∈ w821985 K U := Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] in
theorem w144677 {U : Submodule ℚ (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ U, A.map (Rat.cast : ℚ → K) ∈ W) : w821985 K U ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)
theorem w357304 {s : Set (Matrix m n ℚ)} (W : Submodule K (Matrix m n K))
    (h : ∀ A ∈ s, A.map (Rat.cast : ℚ → K) ∈ W) {A : Matrix m n ℚ} (hA : A ∈ Submodule.span ℚ s) :
    A.map (Rat.cast : ℚ → K) ∈ W :=
  (Submodule.span_le (p := (W.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix)).2 h hA
end
theorem w085446 {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ}
    (h : Y ∈ w821985 ℝ U) : v708981 Y ∈ w821985 ℂ U :=
  w699484 _ _ fun l => w884038 (v797687 h (l ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ)))
theorem w203413 {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : v708981 (A * B) = v708981 A * v708981 B :=
  Matrix.map_mul (f := ofRealHom)
theorem w199307 {m n : Type} (A B : Matrix m n ℝ) : v708981 (A - B) = v708981 A - v708981 B := Matrix.map_sub _ ofReal_sub _ _
theorem w276835 {m n : Type} (A : Matrix m n ℚ) : v708981 (A.map Rat.cast) = A.map Rat.cast := by ext; simp [v708981]
theorem w005627 : ∃ l : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, l q = q :=
  let ⟨l, hl⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective 
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  ⟨l, fun q => LinearMap.congr_fun hl q⟩

section
variable {R R' : Type} [Field R] [Field R']
theorem w766806 {m : Type} (f : R →+ R') (x : Matrix m (w613553 g) R) :
    (x * J (Fin g) R).map f = x.map f * J (Fin g) R' := by
  ext i (j | j) <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem w593683 {m : Type} (f : R →+ R') (x : Matrix (w613553 g) m R) :
    (J (Fin g) R * x).map f = J (Fin g) R' * x.map f := by
  ext (i | i) j <;> simp [Matrix.mul_apply, J, Matrix.one_apply]
theorem w666946 (f : R →+ R') {a : v460876 g R} (h : w238469 a) : w238469 (a.map f) := by
  have h1 := congrArg (fun x : v460876 g R => x.map f) (show aᵀ * J (Fin g) R + J (Fin g) R * a = 0 from h)
  simp only [Matrix.map_add _ (map_add f), w766806, w593683, Matrix.map_zero _ (map_zero f)] at h1
  exact h1
theorem w728194 (f : R →+ R') (c : R) (a : v460876 g R) (v : w772616 g r R) (S : w599178 r R) :
    (v602622 c a v S).map f = v602622 (f c) (a.map f) (v.map f) (S.map f) := by
  have h := w766806 f vᵀ
  ext i j
  obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨j, rfl⟩ := (w694113 g r).surjective j
  simp only [v602622, w683382, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, ← transpose_map, ← h]
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [Matrix.one_apply, apply_ite f]
def w660852 (g : ℕ) (R : Type) [Field R] : Submodule R (v460876 g R) where
  carrier := {a | w238469 a}
  zero_mem' := by simp [w238469]
  add_mem' := fun {x y} (hx : w238469 x) (hy : w238469 y) => by
    change w238469 _
    unfold w238469 at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  smul_mem' := fun a x (hx : w238469 x) => by
    change w238469 _
    unfold w238469 at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]
theorem w770359 : w238469 (0 : v460876 g R) := (w660852 g R).zero_mem
theorem w931690 {a : v460876 g R} (h : w238469 a) (x y : w772616 g r R) : w601501 (a * x) y = -w601501 x (a * y) := by
  have h1 : aᵀ * J (Fin g) R = -(J (Fin g) R * a) := eq_neg_of_add_eq_zero_left h
  simp only [w601501, transpose_mul, Matrix.mul_assoc _ aᵀ, h1, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
  abel
theorem w580215 (x : w772616 g r R) : w601501 x 0 = 0 := (w176804 R x).map_zero
theorem w932000 (x : w772616 g r R) : w601501 0 x = 0 := (w176804 R).map_zero₂ x
theorem w315849 : v602622 (0 : R) (0 : v460876 g R) (0 : w772616 g r R) 0 = 0 := by simp [v602622, w683382]
def w906864 (m1 : w819929) (R : Type) [Field R] : (R × v460876 g R × w772616 g r R × w599178 r R) →ₗ[R] v460876 (g + r) R where
  toFun p := v602622 p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := by
    simpa using ((m1 g r).1 R p.1 q.1 1 p.2.1 q.2.1 p.2.2.1 q.2.2.1 p.2.2.2 q.2.2.2).1.symm
  map_smul' t p := by simpa [w315849] using ((m1 g r).1 R 0 p.1 t 0 p.2.1 0 p.2.2.1 0 p.2.2.2).1.symm
variable (m1 : w819929) (c c' : R) (a a' : v460876 g R) (v v' : w772616 g r R) (S S' : w599178 r R)
include m1
theorem w659188 : v602622 c a v S + v602622 c' a' v' S' = v602622 (c + c') (a + a') (v + v') (S + S') :=
  ((w906864 m1 R).map_add (c, a, v, S) (c', a', v', S')).symm
theorem w979114 : v602622 c a v S - v602622 c' a' v' S' = v602622 (c - c') (a - a') (v - v') (S - S') :=
  ((w906864 m1 R).map_sub (c, a, v, S) (c', a', v', S')).symm
theorem w651891 (t : R) : t • v602622 c a v S = v602622 (t * c) (t • a) (t • v) (t • S) :=
  ((w906864 m1 R).map_smul t (c, a, v, S)).symm
theorem w913491 : w769232 (v602622 c a v S) = a := ((m1 g r).1 R c c c a a v v S S).2.2.1
theorem w573579 : (w601501 v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {c c' a a' v v' S S'}
theorem w108492 (h : v602622 c a v S = v602622 c' a' v' S') : a = a' ∧ v = v' ∧ S = S' :=
  (((m1 g r).1 R c c' c a a' v v' S S').2.1.1 h).2
theorem w474558 (h : w238469 a) (h' : w238469 a') : v602622 c a v S * v602622 c' a' v' S' - v602622 c' a' v' S' * v602622 c a v S =
    v602622 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (w601501 v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem w450718 (h : w238469 a) (h' : w238469 a') : v602622 0 a v S * v602622 0 a' v' S' - v602622 0 a' v' S' * v602622 0 a v S =
    v602622 0 (a * a' - a' * a) (a * v' - a' * v) (w601501 v v') := by
  rw [w474558 m1 h h']; simp
end

theorem w703319 (c : ℚ) (a : v460876 g ℚ) (v : w772616 g r ℚ) (S : w599178 r ℚ) :
    w228282.toC (v602622 c a v S) = v602622 (c : ℂ) (w228282.toC a) (v.map Rat.cast) (S.map Rat.cast) :=
  w728194 (Rat.castHom ℂ).toAddMonoidHom c a v S
theorem w955214 {a : v460876 g ℚ} (h : w238469 a) : w238469 (w228282.toC a) := w666946 (Rat.castHom ℂ).toAddMonoidHom h
theorem w121806 {𝔩 : Lie g} (W : Submodule ℂ (v460876 g ℂ)) (h : ∀ A ∈ 𝔩, w228282.toC A ∈ W) : w228282.v015092 𝔩 ≤ W :=
  w144677 (U := 𝔩.toSubmodule) W h
theorem w338315 {𝔩 : Lie g} {A : v460876 g ℚ} (h : A ∈ 𝔩) : w228282.toC A ∈ w228282.v015092 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem w210872 {𝔩 : Lie g} {Y : v460876 g ℂ} (h : Y ∈ w228282.v015092 𝔩) (l : ℂ →ₗ[ℚ] ℚ) : Y.map l ∈ 𝔩 :=
  v797687 (U := 𝔩.toSubmodule) h l
theorem w173408 {𝔩 : Lie g} {Y : v460876 g ℝ} (h : Y ∈ w398963 𝔩) : v708981 Y ∈ w228282.v015092 𝔩 := w085446 (U := 𝔩.toSubmodule) h
theorem w128584 (A B : v460876 g ℚ) : w228282.toC (A * B) = w228282.toC A * w228282.toC B := v146168 A B
theorem w945738 (A B : v460876 g ℚ) : w228282.toC (A - B) = w228282.toC A - w228282.toC B := v367423 A B
theorem w551332 {𝔩 : Lie g} (h : w810138.w522554 𝔩) {a : v460876 g ℂ} (ha : a ∈ w228282.v015092 𝔩) : w238469 a :=
  w121806 (w660852 g ℂ) (fun A hA => w955214 (h A hA)) ha
theorem w267521 {𝔩 : Lie g} {a z : v460876 g ℂ} (ha : a ∈ w228282.v015092 𝔩) (hz : z ∈ w228282.v015092 𝔩) : a * z - z * a ∈ w228282.v015092 𝔩 := by
  refine w121806 ((w228282.v015092 𝔩).comap (LinearMap.mulRight ℂ z - LinearMap.mulLeft ℂ z)) (fun A hA => ?_) ha
  refine w121806 ((w228282.v015092 𝔩).comap (LinearMap.mulLeft ℂ (w228282.toC A) - LinearMap.mulRight ℂ (w228282.toC A)))
    (fun B hB => ?_) hz
  change w228282.toC A * w228282.toC B - w228282.toC B * w228282.toC A ∈ w228282.v015092 𝔩
  rw [← w128584, ← w128584, ← w945738]
  exact w338315 (𝔩.lie_mem hA hB)
def w481399 {n K : Type} [Field K] [Fintype n] [DecidableEq n] (z : Matrix n n K) : Submodule K (Matrix n n K) :=
  LinearMap.ker (LinearMap.mulLeft K z - LinearMap.mulRight K z)
theorem w860166 {n K : Type} [Field K] [Fintype n] [DecidableEq n] {z a : Matrix n n K} :
    a ∈ w481399 z ↔ z * a = a * z := LinearMap.mem_ker.trans sub_eq_zero

theorem w779766 {τ : w300491 g} (h : τ.IsSymm) : w238469 (v708981 (w040329 τ)) := by
  refine w666946 ofRealHom.toAddMonoidHom (a := w040329 τ) ?_
  have h1 : (τ.map re)ᵀ = τ.map re := (h.map re).eq
  have h2 : (τ.map im)ᵀ = τ.map im := (h.map im).eq
  have h3 : (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re)ᵀ = τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re := by
    simp only [transpose_add, transpose_mul, transpose_nonsing_inv, h1, h2, Matrix.mul_assoc]
  rw [w238469, w040329, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  generalize τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re = Z at h3 ⊢
  simp [transpose_nonsing_inv, h1, h2, h3]

theorem w832667 {G : ℕ} (T : w300491 G) : w805591 T * w073643 T = 0 := by simp [w805591, w073643, fromCols_mul_fromRows]
theorem w889202 {T : w300491 (g + r)} (h : (w676138 T).det ≠ 0) (y : v460876 (g + r) ℂ) :
    ev T y = 0 ↔ (w779923 T - I • 1) * y * (w779923 T + I • 1) = 0 := by
  have u : IsUnit (w676138 T).det := isUnit_iff_ne_zero.2 h
  have f1 := Matrix.mul_nonsing_inv _ u
  have f2 := Matrix.nonsing_inv_mul _ u
  have hR : ∀ k : w300491 (g + r), w676138 T * fromRows k (0 : w300491 (g + r)) = w073643 T * k := fun k => by
    rw [w676138, fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have e : ∀ (t : ℂ) (a b : w300491 (g + r)), (w779923 T + t • (1 : v460876 (g + r) ℂ)) * (w676138 T * fromRows a b) =
      w676138 T * fromRows ((I + t) • a) ((-I + t) • b) := fun t a b => by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_smul, w779923, Matrix.mul_assoc,
      ← Matrix.mul_assoc (w676138 T)⁻¹, f2, Matrix.one_mul, Matrix.mul_assoc, fromBlocks_mul_fromRows, ← Matrix.mul_add]
    congr 1
    ext (i | i) j <;> simp [add_mul]
  have d : ∀ M : Matrix (w613553 (g + r)) (Fin (g + r)) ℂ,
      M = w676138 T * fromRows ((w676138 T)⁻¹ * M).toRows₁ ((w676138 T)⁻¹ * M).toRows₂ := fun M => by
    rw [fromRows_toRows, ← Matrix.mul_assoc, f1, Matrix.one_mul]
  have w399631 : I + I ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero
  rw [sub_eq_add_neg, ← neg_smul]
  change w805591 T * y * w073643 T = 0 ↔ _
  constructor
  · intro h0
    have h1 : y * w073643 T = w073643 T * (y * w073643 T).toRows₂ := by
      rw [Matrix.mul_assoc] at h0
      generalize y * w073643 T = M at h0 ⊢
      rw [← fromRows_toRows M, w805591, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h0
      conv_lhs => rw [← fromRows_toRows M, h0]
      rw [w073643, fromRows_mul, Matrix.one_mul]
    have h2 : (w779923 T + -I • (1 : v460876 (g + r) ℂ)) * (y * w073643 T) = 0 := by
      rw [h1, ← hR, e, add_neg_cancel, zero_smul, smul_zero, fromRows_zero, Matrix.mul_zero]
    have h3 : ∀ M : Matrix (w613553 (g + r)) (Fin (g + r)) ℂ, 
        (w779923 T + -I • (1 : v460876 (g + r) ℂ)) * y * (w779923 T + I • (1 : v460876 (g + r) ℂ)) * M = 0 := fun M => by
      rw [Matrix.mul_assoc, d M, e, neg_add_cancel, zero_smul, hR, ← Matrix.mul_assoc, Matrix.mul_assoc _ y, h2,
        Matrix.zero_mul]
    generalize (w779923 T + -I • 1) * y * (w779923 T + I • 1) = X at h3 ⊢
    rw [← Matrix.mul_one X, ← fromCols_toCols (1 : v460876 (g + r) ℂ), mul_fromCols, h3, h3, fromCols_zero]
  · intro h0
    have h1 := congrArg (fun X : v460876 (g + r) ℂ => X * (w676138 T * fromRows (1 : w300491 (g + r)) (0 : w300491 (g + r)))) h0
    simp only [Matrix.mul_assoc, e, smul_zero, Matrix.zero_mul] at h1
    rw [hR, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, smul_eq_zero_iff_right w399631,
      d (y * w073643 T), e] at h1
    have h2 := congrArg (fun X : Matrix (w613553 (g + r)) (Fin (g + r)) ℂ => (w676138 T)⁻¹ * X) h1
    simp only [← Matrix.mul_assoc (w676138 T)⁻¹ (w676138 T), f2, Matrix.one_mul, Matrix.mul_zero] at h2
    rw [← fromRows_zero, fromRows_ext_iff, ← neg_add, smul_eq_zero_iff_right (neg_ne_zero.2 w399631)] at h2
    rw [Matrix.mul_assoc, d (y * w073643 T), h2.2, hR, ← Matrix.mul_assoc, w832667, Matrix.zero_mul]
theorem w632412 {T : w300491 (g + r)} (h : (w676138 T).det ≠ 0) : (w779923 T - I • 1) * (w779923 T + I • 1) = 0 := by
  have h1 := (w889202 h 1).1 (by rw [ev, Matrix.mul_one]; exact w832667 T)
  rwa [Matrix.mul_one] at h1

end w228282.w468798.w799655
