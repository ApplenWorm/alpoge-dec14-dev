import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w778853
open Matrix
section
variable {A : Type} [CommRing A] {p n : ℕ} {x y : A} {u w : ℕ → ℤ}
def v644959 (p : ℕ) (x : A) (u : ℕ → ℤ) : Prop := ∀ k, (p : A) ^ k ∣ x - u (p ^ k)
theorem w783424 {k : ℕ} : x ≡ y [SMOD (Ideal.span {(p : A)} ^ k • ⊤ : Submodule A A)] ↔ (p : A) ^ k ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
theorem w084346 {k : ℕ} {a b : ℤ} (h : ((p ^ k : ℕ) : ℤ) ∣ a - b) : (p : A) ^ k ∣ (a : A) - b := by
  simpa using map_dvd (Int.castRingHom A) h
theorem w353326 (z : ℤ) : v644959 p (z : A) fun _ => z := fun _ => by simp
theorem v644959.mul (h : v644959 p x u) (h' : v644959 p y w) : v644959 p (x * y) fun N => u N * w N := fun k => by
  convert ((h' k).mul_left x).add ((h k).mul_right (w (p ^ k))) using 1
  push_cast
  ring
theorem v644959.v078602 {x : Fin n → A} {u : Fin n → ℕ → ℤ} (h : ∀ i, v644959 p (x i) (u i)) : v644959 p (∑ i, x i) fun N => ∑ i, u i N := fun k => by
  rw [Int.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => h i k
def w056814 (p : ℕ) (g : Matrix (Fin n) (Fin n) A) (u : ℕ → Matrix (Fin n) (Fin n) ℤ) : Prop := ∀ i j, v644959 p (g i j) fun N => u N i j
variable {g g' : Matrix (Fin n) (Fin n) A} {s s' : ℕ → Matrix (Fin n) (Fin n) ℤ}
theorem w506142 (B : Matrix (Fin n) (Fin n) ℤ) : w056814 p ((Int.castRingHom A).mapMatrix B) fun _ => B := fun _ _ => w353326 _
theorem w056814.mul (h : w056814 p g s) (h' : w056814 p g' s') : w056814 p (g * g') fun N => s N * s' N := fun i j => v644959.v078602 fun k => (h i k).mul (h' k j)
variable (c : IsAdicComplete (Ideal.span {(p : A)}) A) (q : 0 < p)
include c q
theorem w056814.eq (h : w056814 p g s) (h' : w056814 p g' s') (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (s N - s' N) i j) : g = g' :=
  Matrix.ext fun i j => sub_eq_zero.1 (c.toIsHausdorff.haus _ fun k => w783424.2 (by
    convert ((h i j k).sub (h' i j k)).add (w084346 (e _ (pow_pos q k) i j)) using 1
    ring))
theorem w988174 (h : ∀ N N' : ℕ, 0 < N' → N ∣ N' → ∀ i j, (N : ℤ) ∣ (s N - s N') i j) : ∃ g : Matrix (Fin n) (Fin n) A, w056814 p g s := by
  have := fun i j => c.toIsPrecomplete.prec (f := fun k => (s (p ^ k) i j : A)) fun {a b} l =>
    w783424.2 (w084346 (h _ _ (pow_pos q b) (pow_dvd_pow p l) i j))
  choose g e using this
  exact ⟨of g, fun i j k => w783424.1 (e i j k).symm⟩
end
variable {n : ℕ}
open scoped Matrix.Norms.Operator in
theorem w482185 (B : Matrix (Fin n) (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (h : ∀ t : ℝ, (B *ᵥ fun i => ((NormedSpace.exp (t • A) *ᵥ y) i : ℂ)) = 0) : (B *ᵥ fun i => ((A *ᵥ y) i : ℂ)) = 0 := by
  let Λ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Fin n → ℂ :=
    B.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft _ ∘ₗ (mulVecBilin ℝ ℝ).flip y
  have d := (LinearMap.toContinuousLinearMap Λ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const A (0 : ℝ))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at d
  exact d.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin n → ℂ)).congr_of_eventuallyEq (.of_forall h))
theorem w314679 {κ : Matrix (Fin n) (Fin n) ℂ} (s : ∀ u v, u ⬝ᵥ κ *ᵥ v = v ⬝ᵥ κ *ᵥ u) (N : Submodule ℂ (Fin n → ℂ))
    (h : ∀ x ∈ N, (∀ y ∈ N, y ⬝ᵥ κ *ᵥ x = 0) → x = 0) : ∃ ε : Matrix (Fin n) (Fin n) ℂ, (∀ x, ε *ᵥ x ∈ N) ∧ (∀ x ∈ N, ε *ᵥ x = x) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ x ∈ N, A *ᵥ x ∈ N) → (∀ u v, (A *ᵥ u) ⬝ᵥ κ *ᵥ v = -(u ⬝ᵥ κ *ᵥ A *ᵥ v)) → ε * A = A * ε := by
  have m : ∀ x, x ∈ (toBilin' κ).orthogonal N ↔ ∀ y ∈ N, y ⬝ᵥ κ *ᵥ x = 0 := fun x =>
    forall₂_congr fun y _ => by rw [← toBilin'_apply']
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' κ) (W := N) fun u v e => by
    rwa [toBilin'_apply', s, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun x a b => h x a ((m x).1 b))
  obtain ⟨f, f1, f2⟩ : ∃ f : (Fin n → ℂ) →ₗ[ℂ] N, (∀ x : N, f x = x) ∧ ∀ x ∈ (toBilin' κ).orthogonal N, f x = 0 :=
    ⟨LinearMap.ofIsCompl c LinearMap.id 0, fun x => by simp, fun x a => LinearMap.ofIsCompl_apply_right c ⟨x, a⟩⟩
  have e : ∀ x, LinearMap.toMatrix' (N.subtype ∘ₗ f) *ᵥ x = f x := LinearMap.toMatrix'_mulVec _
  have e1 : ∀ x ∈ N, (f x).1 = x := fun x a => congrArg Subtype.val (f1 ⟨x, a⟩)
  refine ⟨LinearMap.toMatrix' (N.subtype ∘ₗ f), fun x => e x ▸ (f x).2, fun x a => (e x).trans (e1 x a), fun A a k =>
    ext_iff_mulVec.2 fun x => ?_⟩
  obtain ⟨y, b, z, d, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
  rw [← mulVec_mulVec, ← mulVec_mulVec, e, e, mulVec_add, map_add, map_add, f2 z d, f2 (A *ᵥ z) ((m _).2 fun t q => by
    rw [← neg_eq_zero, ← k, (m z).1 d _ (a t q)]), add_zero, add_zero, e1 y b, e1 _ (a y b)]
theorem w065926 (P : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (z : Matrix (Fin n) (Fin n) ℂ)
    (k : ∀ φ : ℂ →ₗ[ℚ] ℚ, (z.map φ).map (Rat.cast : ℚ → ℂ) ∈ P) : z ∈ P := by
  classical
  have b := Module.Basis.ofVectorSpace ℚ ℂ
  have e : z = ∑ k ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support,
      b k • (z.map (b.coord k)).map (Rat.cast : ℚ → ℂ) := Matrix.ext fun i j =>
    (b.linearCombination_repr (z i j)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support) (Finset.mem_univ (i, j))) _ fun _ _ => by simp).trans
        (by simp [Matrix.sum_apply, Rat.smul_def, mul_comm]))
  rw [e]
  exact sum_mem fun i _ => P.smul_mem _ (k _)
theorem w555022 (φ : ℂ →ₗ[ℚ] ℚ) {z : Matrix (Fin n) (Fin n) ℂ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : z * A.map (Int.cast : ℤ → ℂ) = A.map (Int.cast : ℤ → ℂ) * z) :
    z.map φ * A.map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * z.map φ := Matrix.ext fun i j => by
  have s : ∀ (x : ℂ) (m : ℤ), φ (m * x) = m * φ x := fun x m => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  simpa only [Matrix.mul_apply, map_sum, Matrix.map_apply, mul_comm (z i _), mul_comm (φ (z i _)), s] using congrArg φ (congrFun₂ h i j)
theorem v163401 {F Ω : Type} [Field F] [Field Ω] (χ : F →+* Ω) (E : Ω ≃+* Ω) (h : ∀ a, ∃ b, χ b = E (χ a)) (h' : ∀ b, ∃ a, χ b = E (χ a)) :
    ∃ Ψ : F ≃+* F, ∀ a, χ (Ψ a) = E (χ a) := by
  choose P e using h
  let f : F →+* F := ⟨⟨⟨P, χ.injective (by simp [e])⟩, fun a b => χ.injective (by simp [e])⟩, χ.injective (by simp [e]),
    fun a b => χ.injective (by simp [e])⟩
  exact ⟨.ofBijective f ⟨f.injective, fun b => (h' b).imp fun a q => χ.injective ((e a).trans q.symm)⟩, e⟩
open MvPolynomial in
theorem w905297 {ι k R : Type} [Field k] [Algebra k ℂ] [CommRing R] [Algebra k R] {P : MvPolynomial ι k} {j : ℕ} (h : P.IsHomogeneous j)
    (σ : ℂ ≃+* ℂ) (c : ∀ a ∈ P.coeffs, σ (algebraMap k ℂ a) = algebraMap k ℂ a) (e e' : R →ₐ[k] ℂ) (b : ι → R) (t : ℂ)
    (q : ∀ i, σ (e (b i)) = t * e' (b i)) : σ (e (aeval b P)) = t ^ j * e' (aeval b P) := by
  simp only [aeval_def, eval₂_eq, map_sum, Finset.mul_sum, map_mul, map_prod, map_pow, AlgHom.commutes, q, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [c _ (coeff_mem_coeffs d (mem_support_iff.1 m)), ← h.degree_eq_sum_deg_support m, mul_left_comm]
end w581521.w167885.w778853
