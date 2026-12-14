import P.M08948
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section ring
variable {R : Type} [CommRing R]
def w427383 (A : v460876 g R) : w613553 g × w613553 g → R := fun p => A p.1 p.2
def v482476 (x : w613553 g × w613553 g → R) : v460876 g R := Matrix.of fun i j => x (i, j)
theorem w327076 (v : w662671 g R) (A : v460876 g R) : w427383 (v987712 v A) = v *ᵥ w427383 A := rfl
theorem w889865 (v w : w662671 g R) (Y : v460876 g R) : v987712 (v * w) Y = v987712 v (v987712 w Y) :=
  congrArg v482476 (Matrix.mulVec_mulVec (w427383 Y) v w).symm
theorem w151683 (Y : v460876 g R) : v987712 (1 : w662671 g R) Y = Y := congrArg v482476 (Matrix.one_mulVec (w427383 Y))
theorem w227500 (v w : w662671 g R) (Y : v460876 g R) : v987712 (v - w) Y = v987712 v Y - v987712 w Y :=
  congrArg v482476 (Matrix.sub_mulVec v w (w427383 Y))
theorem w311449 (v w : w662671 g R) (Y : v460876 g R) : v987712 (v + w) Y = v987712 v Y + v987712 w Y :=
  congrArg v482476 (Matrix.add_mulVec v w (w427383 Y))
theorem v501751 (a : R) (v : w662671 g R) (Y : v460876 g R) : v987712 (a • v) Y = a • v987712 v Y :=
  congrArg v482476 (Matrix.smul_mulVec a v (w427383 Y))
theorem w471671 (Y : v460876 g R) : v987712 (0 : w662671 g R) Y = 0 := congrArg v482476 (Matrix.zero_mulVec (w427383 Y))
theorem w243295 {v w : w662671 g R} (h : ∀ Y, v987712 v Y = v987712 w Y) : v = w := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  exact congrArg w427383 (h (v482476 x))
theorem w018545 (a b Y : v460876 g R) : v987712 (a ⊗ₖ b) Y = a * Y * bᵀ := by
  ext i j
  simp only [v987712, of_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem w868788 (x A : v460876 g R) : v987712 (w411305 x) A = x * A - A * x := by
  rw [w411305, w227500, w018545, w018545]; simp
theorem w169061 {S : Type} [CommRing S] (f : R →+* S) (v : w662671 g R) (Y : v460876 g R) :
    (v987712 v Y).map f = v987712 (v.map f) (Y.map f) := by
  ext i j; simp [v987712]
theorem w248230 {S : Type} [CommRing S] (f : R →+* S) (x : v460876 g R) : (w411305 x).map f = w411305 (x.map f) := by
  ext p q
  simp [w411305, kroneckerMap_apply, one_apply, apply_ite f]
def w447472 (R : Type) [CommRing R] : v460876 g R →ₗ[R] w662671 g R where
  toFun := w411305
  map_add' x y := w243295 fun A => by simp only [w311449, w868788]; noncomm_ring
  map_smul' a x := w243295 fun A => by simp [v501751, w868788, smul_sub]
theorem w670152 (x y : v460876 g R) : w411305 (x - y) = w411305 x - w411305 y := (w447472 R).map_sub x y
theorem w442824 (x y : v460876 g R) : w411305 (x + y) = w411305 x + w411305 y := (w447472 R).map_add x y
theorem w049285 (a : R) (x : v460876 g R) : w411305 (a • x) = a • w411305 x := (w447472 R).map_smul a x
theorem w184190 (x y : v460876 g R) : w411305 (x * y - y * x) = w411305 x * w411305 y - w411305 y * w411305 x :=
  w243295 fun A => by simp only [w227500, w889865, w868788]; noncomm_ring
theorem w775884 (a b : v460876 g R) (y : w662671 g R) : w387423 a b y = w411305 a * y - y * w411305 b := rfl
theorem w769228 (a b a' b' : v460876 g R) : w387423 (a - a') (b - b') = w387423 a b - w387423 a' b' := by
  ext1 y; simp only [LinearMap.sub_apply, w775884, w670152]; noncomm_ring
theorem w953218 (a : v460876 g R) (h : a * a = -1) : w411305 a * w411305 a * w411305 a + 4 • w411305 a = 0 :=
  w243295 fun A => by
    have : (4 • w411305 a : w662671 g R) = w411305 a + w411305 a + w411305 a + w411305 a := by abel
    simp only [this, w311449, w889865, w868788, w471671]
    linear_combination (norm := noncomm_ring) h * a * A - 3 * h * A * a + 3 * a * A * h - A * a * h
theorem w851677 (a : v460876 g R) (h : a * a = -1) : w387423 a a * (w387423 a a ^ 2 + 4) * (w387423 a a ^ 2 + 16) = 0 := by
  have k := w953218 a h
  ext1 y
  simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, w775884, Module.End.ofNat_apply,
    LinearMap.zero_apply]
  generalize w411305 a = E at k
  linear_combination (norm := noncomm_ring) (E * E + 16) * k * y - 5 * E * k * y * E + 10 * k * y * E * E
    - y * (E * E + 16) * k + 5 * E * y * E * k - 10 * E * E * y * k
theorem w192163 (γ δ : w467740 g) : w154094 R (γ * δ) = w154094 R γ * w154094 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem w081574 : w154094 R (1 : w467740 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w886952 (γ : w467740 g) : w154094 R γ * w154094 R γ⁻¹ = 1 := by rw [← w192163, mul_inv_cancel, w081574]
theorem w428556 (γ : w467740 g) : w154094 R γ⁻¹ * w154094 R γ = 1 := by rw [← w192163, inv_mul_cancel, w081574]
theorem w155566 (γ : w467740 g) : (w154094 R γ)⁻¹ = w154094 R γ⁻¹ := Matrix.inv_eq_right_inv (w886952 γ)
theorem w238173 (γ δ : w467740 g) (x : v460876 g R) : w919917 R (γ * δ) x = w919917 R γ (w919917 R δ x) := by
  simp only [w919917, _root_.mul_inv_rev, w192163, mul_assoc]
theorem w903492 (x : v460876 g R) : w919917 R (1 : w467740 g) x = x := by simp [w919917, w081574]
theorem w501556 (γ : w467740 g) (x y : v460876 g R) : w919917 R γ (x * y) = w919917 R γ x * w919917 R γ y := by
  have := w428556 (R := R) γ
  simp only [w919917]
  linear_combination (norm := noncomm_ring) -(w154094 R γ * x * this * y * w154094 R γ⁻¹)
theorem w560700 (γ : w467740 g) (x y : v460876 g R) : w919917 R γ (x - y) = w919917 R γ x - w919917 R γ y := by
  simp only [w919917]; noncomm_ring
theorem w571660 (γ : w467740 g) (x : v460876 g R) : w919917 R γ (w919917 R γ⁻¹ x) = x := by rw [← w238173, mul_inv_cancel, w903492]
theorem w195912 (γ : w467740 g) (x : v460876 g R) : w919917 R γ⁻¹ (w919917 R γ x) = x := by rw [← w238173, inv_mul_cancel, w903492]
theorem w174126 (γ : w467740 g) (A : v460876 g R) : v987712 ((w416691 γ).map (Int.cast : ℤ → R)) A = w919917 R γ A := by
  have : (w416691 γ).map (Int.cast : ℤ → R) = w154094 R γ ⊗ₖ (w154094 R γ⁻¹)ᵀ := by
    ext p q; simp [w416691, w154094, kroneckerMap_apply]
  rw [this, w018545, transpose_transpose]; rfl
theorem w841914 (γ : w467740 g) (A : v460876 g R) :
    (w416691 γ).map (Int.cast : ℤ → R) * w411305 A = w411305 (w919917 R γ A) * (w416691 γ).map (Int.cast : ℤ → R) :=
  w243295 fun Y => by simp only [w889865, w868788, w174126, w560700, w501556]
theorem w435973 (γ : w467740 g) : (w154094 R γ)ᵀ * J (Fin g) R * w154094 R γ = J (Fin g) R := by
  have h := congrArg (fun M : v460876 g ℤ => M.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have w513829 : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [w513829] at h; exact h
theorem w929157 (γ : w467740 g) (x : v460876 g R) (h : w238469 x) : w238469 (w919917 R γ x) := by
  have h1 := w435973 (R := R) γ
  have h2 := w886952 (R := R) γ
  have h3 := congrArg transpose h2
  rw [transpose_mul, transpose_one] at h3
  simp only [w238469, w919917, transpose_mul] at h ⊢
  generalize w154094 R γ⁻¹ = b at *
  generalize w154094 R γ = a at *
  linear_combination (norm := noncomm_ring) bᵀ * h * b + bᵀ * xᵀ * h1 * b + bᵀ * h1 * x * b
    - bᵀ * xᵀ * aᵀ * J (Fin g) R * h2 - h3 * J (Fin g) R * a * x * b
theorem w253527 {x y : v460876 g R} (h : w238469 x) (k : w238469 y) : w238469 (x - y) := by
  simp only [w238469, transpose_sub] at h k ⊢
  linear_combination (norm := noncomm_ring) h - k
end ring

theorem w027128 (γ δ : w467740 g) : w416691 (γ * δ) = w416691 γ * w416691 δ := by
  simp only [w416691, ← mul_kronecker_mul, _root_.mul_inv_rev, Submonoid.coe_mul, transpose_mul]
theorem w513907 : w416691 (1 : w467740 g) = 1 := by simp [w416691]
theorem w787193 (γ : w467740 g) : w416691 γ * w416691 γ⁻¹ = 1 := by rw [← w027128, mul_inv_cancel, w513907]
theorem w107333 (γ : w467740 g) : w416691 γ⁻¹ * w416691 γ = 1 := by rw [← w027128, inv_mul_cancel, w513907]
theorem w923733 (γ : w467740 g) (A : v460876 g ℤ) : v987712 (w416691 γ) A = γ.1 * A * (γ⁻¹).1 := by
  rw [w416691, w018545, transpose_transpose]
theorem w729119 (γ : w467740 g) : γ.1 * (γ⁻¹).1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
theorem w596642 (γ : w467740 g) : (γ⁻¹).1 * γ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
theorem w272353 (γ : w467740 g) (x : v460876 g ℤ) : w416691 γ * w411305 x * w416691 γ⁻¹ = w411305 (γ.1 * x * (γ⁻¹).1) :=
  w243295 fun A => by
    have h := w729119 γ
    simp only [w889865, w868788, w923733, inv_inv]
    linear_combination (norm := noncomm_ring) γ.1 * x * (γ⁻¹).1 * A * h - h * A * γ.1 * x * (γ⁻¹).1
section w269440
variable {m n k : Type} {l : ℕ}
theorem w899084 [Fintype n] (x : Matrix m n ℤ) {y : Matrix n k ℤ} (h : w385141 l y) : w385141 l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h c b).mul_left _
theorem w307545 [Fintype n] {x : Matrix m n ℤ} (h : w385141 l x) (y : Matrix n k ℤ) : w385141 l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h a c).mul_right _
theorem w493598 {x y : Matrix m n ℤ} (h : w385141 l x) (h' : w385141 l y) : w385141 l (x + y) := fun a b => (h a b).add (h' a b)
theorem w434880 {x y : Matrix m n ℤ} (h : w385141 l x) (h' : w385141 l y) : w385141 l (x - y) := fun a b => (h a b).sub (h' a b)
theorem w923038 {x : Matrix m n ℤ} (h : w385141 l x) : w385141 l (-x) := fun a b => (h a b).neg_right
end w269440
theorem w506522 {N : ℕ} (γ : w467740 g) (h : w217070 N γ.1 1) : w217070 N (γ⁻¹).1 1 := by
  have : (γ⁻¹).1 - 1 = -((γ⁻¹).1 * (γ.1 - 1)) := by rw [mul_sub, w596642]; simp
  have h2 : w385141 N ((γ⁻¹).1 - 1) := this ▸ w923038 (w899084 _ h)
  exact h2
theorem w123229 (γ : w467740 g) (h : w217070 4 γ.1 1) : w385141 4 (w416691 γ - 1) := by
  intro p q
  have e : (w416691 γ - 1) p q = (γ.1 - 1) p.1 q.1 * (γ⁻¹).1 q.2 p.2 + (1 : v460876 g ℤ) p.1 q.1 * ((γ⁻¹).1 - 1) q.2 p.2 := by
    rw [← one_kronecker_one]
    simp only [w416691, Matrix.sub_apply, kroneckerMap_apply, transpose_apply, one_apply, eq_comm (a := q.2)]
    ring
  rw [e]
  exact ((h _ _).mul_right _).add ((w506522 γ h _ _).mul_left _)
theorem w064635 (x y : w662671 g ℤ) : w678029 (x * y) = w678029 x * w678029 y := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem w902903 (x y : w662671 g ℤ) : w678029 (x - y) = w678029 x - w678029 y := by ext; simp [w678029]
theorem w957317 : w678029 (1 : w662671 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w351777 (x : v460876 g ℤ) : toR (v886128 x) = x.map (Int.cast : ℤ → ℝ) := by ext; simp [toR, v886128]
theorem w940235 (x : v460876 g ℤ) : w678029 (w411305 x) = w411305 (x.map (Int.cast : ℤ → ℝ)) := w248230 (Int.castRingHom ℝ) x
theorem w649775 (γ : w467740 g) (A : v460876 g ℝ) : w678029 (w416691 γ) * w411305 A = w411305 (w919917 ℝ γ A) * w678029 (w416691 γ) := w841914 γ A
theorem w616202 (γ : w467740 g) : w678029 (w416691 γ) * w678029 (w416691 γ⁻¹) = 1 := by rw [← w064635, w787193, w957317]
theorem w257909 (γ : w467740 g) : w678029 (w416691 γ⁻¹) * w678029 (w416691 γ) = 1 := by rw [← w064635, w107333, w957317]
theorem w177758 (γ δ : w467740 g) (a b : v460876 g ℝ) (y : w662671 g ℝ) : w387423 (w919917 ℝ γ a) (w919917 ℝ δ b) (w678029 (w416691 γ) * y * w678029 (w416691 δ⁻¹)) =
    w678029 (w416691 γ) * w387423 a b y * w678029 (w416691 δ⁻¹) := by
  have h1 := w649775 γ a
  have h2 := w649775 δ⁻¹ (w919917 ℝ δ b)
  rw [w195912] at h2
  simp only [w775884]
  linear_combination (norm := noncomm_ring) -(h1 * y * w678029 (w416691 δ⁻¹)) - w678029 (w416691 γ) * y * h2
theorem w982188 (w079641 : v972529) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g ∧ w040329 (v089970 γ.1 τ) = w919917 ℝ γ (w040329 τ) := by
  obtain ⟨a1, a2, -, w560602⟩ := w079641 g
  obtain ⟨w747348, w583709, -⟩ := (w560602 _ (a2 γ).1).2 τ h
  rw [a1, w583709, w351777]
  exact ⟨w747348, congrArg (fun z => w154094 ℝ γ * w040329 τ * z) (w155566 γ)⟩

theorem w057319 : w700457 := fun _ => ⟨w027128, w513907, w123229, fun x => by rw [w940235, w351777],
  fun x => w248230 ofRealHom x, fun R _ => ⟨w889865, fun _ _ => w243295, w868788,
    fun γ A => ⟨w174126 γ A, w841914 γ A⟩, ⟨w447472 R, fun _ => rfl⟩, w184190, w851677⟩⟩

section w236842
variable {m n k R : Type} [SeminormedRing R] {a b : ℝ}
theorem w006661 {x : Matrix m n R} (h : w488775 a x) (hab : a ≤ b) : w488775 b x := fun i j => (h i j).trans hab
theorem w267958 [Fintype n] {x : Matrix m n R} {y : Matrix n k R} (h : w488775 a x) (h' : w488775 b y) :
    w488775 (Fintype.card n * (a * b)) (x * y) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun c _ => ?_).trans (by simp))
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i c)))
theorem w129098 {x y : Matrix m n R} (h : w488775 a x) (h' : w488775 b y) : w488775 (a + b) (x + y) :=
  fun i j => (norm_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem w083196 {x y : Matrix m n R} (h : w488775 a x) (h' : w488775 b y) : w488775 (a + b) (x - y) :=
  fun i j => (norm_sub_le _ _).trans (add_le_add (h i j) (h' i j))
theorem w418729 {x : Matrix m n R} (h : w488775 a x) : w488775 a (-x) := fun i j => by simpa using h i j
theorem w292773 {x : Matrix m n R} (h : w488775 a x) : w488775 a xᵀ := fun i j => h j i
theorem w136660 [DecidableEq n] [NormOneClass R] : w488775 1 (1 : Matrix n n R) := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem w677139 {x : Matrix m m R} {y : Matrix n n R} (h : w488775 a x) (h' : w488775 b y) : w488775 (a * b) (x ⊗ₖ y) :=
  fun p q => (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h p.1 q.1)))
theorem w001993 {x : Matrix m n ℤ} : w488775 a (x.map (Int.cast : ℤ → ℝ)) ↔ w488775 a x := by
  simp only [w488775, map_apply, Int.norm_cast_real]
theorem w914652 {x : Matrix m n ℝ} : w488775 a (x.map ofReal) ↔ w488775 a x := by
  simp only [w488775, map_apply, Complex.norm_real]
end w236842
theorem w874914 {R : Type} [SeminormedCommRing R] [NormOneClass R] {a : ℝ} {x : v460876 g R} (h : w488775 a x) :
    w488775 (2 * a) (w411305 x) := w006661 (w083196 (w677139 h w136660) (w677139 w136660 (w292773 h))) (by linarith)
theorem w021302 (C : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + k, fun B hB => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hB n)) (by positivity)

end w810138.w527224.G
