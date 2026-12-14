import Mathlib
import P.M59757
import P.M95539
import P.M00724
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

def v498322 (i j : Fin g) : w612121 g := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem w740389 (v : w541248 g) (i j : Fin g) : sym v i j = v (v498322 i j) := by
  unfold sym v498322
  rw [of_apply]
  split_ifs <;> rfl
theorem w539251 (i j : Fin g) : v498322 i j = v498322 j i := by
  unfold v498322
  split_ifs with h1 h2 h2
  · obtain rfl := le_antisymm h1 h2
    rfl
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2
theorem w620206 (v : w541248 g) : (sym v)ᵀ = sym v := by
  ext i j
  rw [transpose_apply, w740389, w740389, w539251]
theorem w016746 (v : w541248 g) : w074208 (sym v) = v := by
  funext p
  unfold w074208
  rw [w740389, v498322, dif_pos p.2]
theorem w809892 {A : w300491 g} (h : Aᵀ = A) : sym (w074208 A) = A := by
  ext i j
  unfold sym w074208
  rw [of_apply]
  split_ifs
  · rfl
  · exact congrFun (congrFun h i) j
theorem w401125 {v w : w541248 g} (h : sym v = sym w) : v = w := by rw [← w016746 v, h, w016746]
def w574846 : w541248 g →ₗ[ℂ] w300491 g where
  toFun := sym
  map_add' := fun v w => by ext i j; simp only [w740389, Pi.add_apply, Matrix.add_apply]
  map_smul' := fun c v => by ext i j; simp only [w740389, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
def w349199 : w300491 g →ₗ[ℂ] w541248 g where
  toFun := w074208
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
theorem w697300 (a : Fin g) : sym (Pi.single (⟨(a, a), le_rfl⟩ : w612121 g) (1 : ℂ)) = single a a 1 := by
  rw [← w809892 (A := single a a 1) (transpose_single a a 1)]
  congr 1
  funext p
  simp only [w074208, single, of_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]

theorem w435973 (R : Type) [CommRing R] (γ : w467740 g) : (w154094 R γ)ᵀ * Matrix.J (Fin g) R * w154094 R γ = Matrix.J (Fin g) R := by
  have w513829 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom R) = Matrix.J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply]
  have := congrArg (fun A => A.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map, w513829] at this
  exact this

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem w339855 {φ : E → w541248 g} {x : E} (h : AnalyticAt ℂ φ x) (i j : Fin g) :
    AnalyticAt ℂ (fun y => sym (φ y) i j) x := by
  simp only [w740389]
  exact analyticAt_pi_iff.1 h _
theorem w647851 {φ : E → w541248 g} {x : E} (h : DifferentiableAt ℂ φ x) (z : E) :
    w069117 ℂ (fun y => sym (φ y)) x z = sym (fderiv ℂ φ x z) := by
  ext i j
  simp only [w069117, of_apply, w740389]
  rw [(hasFDerivAt_pi'.1 h.hasFDerivAt (v498322 i j)).fderiv]
  rfl
theorem w710913 {m n : Type} (A : Matrix m n ℂ) (x z : E) : w069117 ℂ (fun _ => A) x z = 0 := by
  ext i j
  simp [w069117]
theorem w251237 {m m' n : Type} (f : E → Matrix m n ℂ) (f' : E → Matrix m' n ℂ) (x z : E) :
    w069117 ℂ (fun y => fromRows (f y) (f' y)) x z = fromRows (w069117 ℂ f x z) (w069117 ℂ f' x z) := by
  ext (i | i) j <;> rfl
theorem w863123 {m m' n : Type} {f : E → Matrix m n ℂ} {f' : E → Matrix m' n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (h' : ∀ i j, AnalyticAt ℂ (fun y => f' y i j) x) :
    ∀ i j, AnalyticAt ℂ (fun y => fromRows (f y) (f' y) i j) x := by
  rintro (i | i) j
  exacts [h i j, h' i j]
theorem w650030 {l m n : Type} [Fintype m] (A : Matrix l m ℂ) {f : E → Matrix m n ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => f y i j) x) (z : E) : w069117 ℂ (fun y => A * f y) x z = A * w069117 ℂ f x z := by
  rw [w917986 (f := fun _ => A) (fun _ _ => analyticAt_const) h, w710913, Matrix.zero_mul, zero_add]
theorem w256645 {m n κ : Type} [Fintype κ] (f : E → Matrix m n ℂ) (x : E) (t : κ → ℂ) (z : κ → E) :
    w069117 ℂ f x (∑ p, t p • z p) = ∑ p, t p • w069117 ℂ f x (z p) := by
  ext i j
  simp only [w069117, of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
end

theorem w194303 (v z : w541248 g) : w069117 ℂ (fun y => sym y) v z = sym z := by
  have h1 := w647851 (g := g) (differentiableAt_id (x := v)) z
  rw [fderiv_id] at h1
  exact h1

theorem w554763 (γ : w467740 g) (v : w541248 g) (i j : Fin g) : AnalyticAt ℂ (fun y => den γ.1 (sym y) i j) v :=
  (w132309 (f := fun _ => (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) (fun _ _ => analyticAt_const)
    (w339855 analyticAt_id) i j).add analyticAt_const

theorem w832200 (τ a b : w300491 g) : (fromRows τ (1 : w300491 g))ᵀ * Matrix.J (Fin g) ℂ * fromRows a b = a - τᵀ * b := by
  rw [Matrix.mul_assoc, Matrix.J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  simp [sub_eq_neg_add]

theorem w235935 : w107383 := by
  intro _ w345179 g γ v z hd
  have w000881 : ∀ᶠ y in 𝓝 v, (den γ.1 (sym y)).det ≠ 0 := (w431027 (w554763 γ v)).continuousAt.eventually_ne hd
  obtain ⟨han, -, hP, -⟩ := (w345179 g v).2 γ hd
  have h1 := w741565 (𝕜 := ℂ) (w000881.mono fun y hy => ((w345179 g y).2 γ hy).2.2.1) z
  rw [w650030 (f := fun y => fromRows (sym y) (1 : w300491 g)) _
      (w863123 (f' := fun _ => 1) (w339855 analyticAt_id) fun _ _ => analyticAt_const),
    w917986 (f := fun y => fromRows (sym (w177209 γ y)) (1 : w300491 g))
      (w863123 (f' := fun _ => 1) (w339855 han) fun _ _ => analyticAt_const) (w554763 γ v),
    w251237, w251237, w710913, w647851 han.differentiableAt, w194303] at h1
  have h2 := congrArg (fun A => (w154094 ℂ γ * fromRows (sym v) (1 : w300491 g))ᵀ * Matrix.J (Fin g) ℂ * A) h1
  conv_rhs at h2 => rw [hP]
  have h3 : ∀ A : Matrix (w768082 g) (Fin g) ℂ, (w154094 ℂ γ * fromRows (sym v) (1 : w300491 g))ᵀ * Matrix.J (Fin g) ℂ *
      (w154094 ℂ γ * A) = (fromRows (sym v) (1 : w300491 g))ᵀ * Matrix.J (Fin g) ℂ * A := fun A => by
    conv_rhs => rw [← w435973 ℂ γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  have h4 : ∀ (P A : Matrix (w768082 g) (Fin g) ℂ) (j k : w300491 g), (P * j)ᵀ * Matrix.J (Fin g) ℂ * (A * k) =
      jᵀ * (Pᵀ * Matrix.J (Fin g) ℂ * A) * k := fun P A j k => by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [h3, Matrix.mul_add, h4, h4, w832200, w832200, w832200, w620206, w620206] at h2
  simpa using h2.symm

section
variable {X : Type} (𝓜 : Subalgebra ℂ (X → ℂ))
def w087111 {m n : Type} (f : X → Matrix m n ℂ) : Prop := ∀ i j, (fun v => f v i j) ∈ 𝓜
variable {𝓜}
theorem w971496 {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∑ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.sum_mem (t := s) fun k _ => h k
  rwa [Finset.sum_fn] at this
theorem w664564 {κ : Type} (s : Finset κ) {f : κ → X → ℂ} (h : ∀ k, f k ∈ 𝓜) :
    (fun v => ∏ k ∈ s, f k v) ∈ 𝓜 := by
  have := 𝓜.prod_mem (t := s) fun k _ => h k
  rwa [Finset.prod_fn] at this
theorem w874083 (c : ℂ) : (fun _ => c) ∈ 𝓜 := 𝓜.algebraMap_mem c
theorem w087111.const {m n : Type} (A : Matrix m n ℂ) : w087111 𝓜 fun _ => A := fun _ _ => w874083 _
theorem w087111.mul {l m n : Type} [Fintype m] {f : X → Matrix l m ℂ} {f' : X → Matrix m n ℂ} (h : w087111 𝓜 f)
    (h' : w087111 𝓜 f') : w087111 𝓜 fun v => f v * f' v := fun i j =>
  w971496 Finset.univ fun k => 𝓜.mul_mem (h i k) (h' k j)
theorem w087111.v159054 {m n : Type} {f : X → Matrix m n ℂ} (h : w087111 𝓜 f) : w087111 𝓜 fun v => (f v)ᵀ := fun i j => h j i
theorem w087111.smul {m n : Type} {f : X → Matrix m n ℂ} {c : X → ℂ} (hc : c ∈ 𝓜) (h : w087111 𝓜 f) :
    w087111 𝓜 fun v => c v • f v := fun i j => 𝓜.mul_mem hc (h i j)
theorem w087111.det {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : w087111 𝓜 f) :
    (fun v => (f v).det) ∈ 𝓜 := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact w971496 _ fun σ => 𝓜.mul_mem (w874083 _) (w664564 _ fun i => h (σ i) i)
theorem w087111.v179057 {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : w087111 𝓜 f) :
    w087111 𝓜 fun v => (f v).adjugate := fun i j => by
  simp only [Matrix.adjugate_apply]
  refine w087111.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_
  by_cases hh : a = j
  · subst hh
    simp only [Matrix.updateRow_self]
    exact w874083 _
  · simp only [Matrix.updateRow_ne hh]
    exact h a b
theorem w087111.v308409 {n : Type} [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ} (h : w087111 𝓜 f)
    (hd : (fun v => (f v).det⁻¹) ∈ 𝓜) : w087111 𝓜 fun v => (f v)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.v179057.smul hd
end

end w810138.w468798
