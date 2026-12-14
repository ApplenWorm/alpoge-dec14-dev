import P.M38144
import P.M41650

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w569026.w617357
open Matrix Polynomial w581521.w964983.G Function
open NormedSpace (exp)
section
variable {R : Type} [Ring R] [Algebra ℝ R] {G : Submodule ℝ R} (w059037 : ∀ x ∈ G, ∀ y ∈ G, x * y - y * x ∈ G)
include w059037
theorem w107538 {x : R} (h : x ∈ G) (n : ℕ) : ∀ M ∈ G ^ n, x * M - M * x ∈ G ^ n := by
  induction n with
  | zero =>
    intro M u
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (pow_zero G ▸ u)
    rw [Algebra.commutes, sub_self]; exact zero_mem _
  | succ n i =>
    rw [pow_succ]
    refine fun M u => Submodule.mul_induction_on u (fun P p Q q => ?_) fun a b p q => ?_
    · rw [show x * (P * Q) - P * Q * x = (x * P - P * x) * Q + P * (x * Q - Q * x) by noncomm_ring]
      exact add_mem (Submodule.mul_mem_mul (i P p) q) (Submodule.mul_mem_mul p (w059037 x h Q q))
    · rw [show x * (a + b) - (a + b) * x = (x * a - a * x) + (x * b - b * x) by noncomm_ring]; exact add_mem p q
theorem w020471 (f : R →+ ℂ) (J : R) (wt : ∀ Q, Commute Q J → f Q = 0) (dec : ∀ x ∈ G, ∃ x₁ ∈ G, ∃ k ∈ G, ∃ x₀ ∈ G, ∃ c d : ℂ,
    x = x₁ + k + x₀ ∧ Commute k J ∧ (∀ M, f (x₁ * M) = c * f M) ∧ ∀ M, f (M * x₀) = d * f M) (n : ℕ) : ∀ M ∈ G ^ n, f M = 0 := by
  have key : ∀ i j, (∀ n < i + j, ∀ M ∈ G ^ n, f M = 0) → ∀ P ∈ G ^ i, ∀ Q ∈ G ^ j, Commute Q J → f (P * Q) = 0 := fun i => by
    induction i with
    | zero =>
      intro j _ P u Q _ c
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (pow_zero G ▸ u)
      exact wt _ (.mul_left (Algebra.commutes r J) c)
    | succ i h =>
      intro j z P u Q q c
      have z' : ∀ A ∈ G ^ i, ∀ B ∈ G ^ j, f (A * B) = 0 := fun A a B b =>
        z (i + j) (by omega) _ (pow_add G i j ▸ Submodule.mul_mem_mul a b)
      refine Submodule.mul_induction_on (C := fun P => f (P * Q) = 0) (pow_succ G i ▸ u) (fun P p x a => ?_) fun a b p q => by
        rw [add_mul, map_add, p, q, add_zero]
      obtain ⟨x₁, a1, k, a2, x₀, a3, c', d, rfl, e, l, r⟩ := dec x a
      rw [show P * (x₁ + k + x₀) * Q = x₁ * (P * Q) - (x₁ * P - P * x₁) * Q + P * (k * Q) + P * Q * x₀ + P * (x₀ * Q - Q * x₀) by
        noncomm_ring, map_add, map_add, map_add, map_sub, l, r, z' P p Q q, z' _ (w107538 w059037 a1 i P p) Q q, z' P p _ (w107538 w059037 a3 j Q q),
        h (j + 1) (fun n w => z n (by omega)) P p _ (pow_succ' G j ▸ Submodule.mul_mem_mul a2 q) (e.mul_left c)]
      simp
  induction n using Nat.strong_induction_on with
  | _ n h => exact fun M u => mul_one M ▸ key n 0 h M u 1 (pow_zero G ▸ Submodule.mem_one.2 ⟨1, map_one _⟩) (.one_left _)
end
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def v463679 (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => v918804 (update (fun _ => 1) l x), fun x y => by ext; simp only [w375566, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [w375566, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg v918804 (update_eq_self l _)).trans w567117) fun x y => .symm ((w553196 _ _).trans (congrArg v918804 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem w510786 {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (v463679 l x) (v463679 l' y) :=
  (w553196 _ _).trans (.trans (congrArg v918804 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (w553196 _ _).symm)
theorem w781551 (x y : Matrix ι ι ℂ) : w387857 κ (x * y - y * x) = w387857 κ x * w387857 κ y - w387857 κ y * w387857 κ x := by
  change ∑ l, v463679 l _ = (∑ l, v463679 l x) * (∑ l, v463679 l y) - (∑ l, v463679 l y) * ∑ l, v463679 l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, v463679 l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (w510786 h.symm x y),
    map_sub, map_mul, map_mul]
theorem w344475 (x : Matrix ι ι ℂ) : exp (w387857 κ x) = w687699 κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, v463679 l x) = v918804 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ite_false]; exact w567117.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => w510786 (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (v463679 l x) = v463679 l (exp x) from (NormedSpace.map_exp (v463679 (ι := ι) l) (v463679 l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (w553196 _ _).trans (congrArg v918804 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg v918804 (funext fun l => by simp))
theorem w282551 (x : Matrix ι ι ℂ) : (w387857 κ x)ᵀ = w387857 κ xᵀ := by
  ext I J
  simp only [w387857, LinearMap.coe_mk, AddHom.coe_mk, transpose_apply, Matrix.sum_apply, w375566, Matrix.one_apply, eq_comm]
def F (Y : Matrix κ ι ℂ) (X : Matrix ι κ ℂ) : Matrix (κ → ι) (κ → ι) ℂ →ₗ[ℂ] ℂ where
  toFun M := w399324 Y ⬝ᵥ M *ᵥ w399324 Xᵀ
  map_add' _ _ := by rw [add_mulVec, dotProduct_add]
  map_smul' _ _ := by rw [smul_mulVec, dotProduct_smul]; rfl
variable {Y X' : Matrix κ ι ℂ} {X Y' : Matrix ι κ ℂ} {x j α P E : Matrix ι ι ℂ}
theorem w429721 (u : Y * Y' = 1) (h : Commute x (Y' * Y)) (M) : F Y X (w387857 κ x * M) = (x * (Y' * Y)).trace * F Y X M := by
  have : Y * x = Y * x * Y' * Y := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h.eq, Matrix.mul_assoc, ← Matrix.mul_assoc, u, Matrix.one_mul]
  show w399324 Y ⬝ᵥ _ *ᵥ _ = _ * (w399324 Y ⬝ᵥ _)
  rw [← mulVec_mulVec, dotProduct_mulVec, w029297 this, smul_dotProduct, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]; rfl
theorem w568547 (u : X' * X = 1) (h : Commute x (X * X')) (M) : F Y X (M * w387857 κ x) = (x * (X * X')).trace * F Y X M := by
  have : Xᵀ * xᵀ = (X' * x * X)ᵀ * Xᵀ := by
    rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc, Matrix.mul_assoc, u,
      Matrix.mul_one]
  show w399324 Y ⬝ᵥ _ *ᵥ _ = _ * (w399324 Y ⬝ᵥ _)
  rw [← mulVec_mulVec, ← vecMul_transpose (w387857 κ x), w282551, w029297 this, mulVec_smul, dotProduct_smul, trace_transpose,
    Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]; rfl
theorem w945853 (σ : ℂ →+* ℂ) (M) : F (Y.map σ) (X.map σ) (M.map σ) = σ (F Y X M) := by
  have : ∀ A : Matrix κ ι ℂ, w399324 (A.map σ) = σ ∘ w399324 A := fun A => funext fun I => (σ.map_det _).symm
  show w399324 _ ⬝ᵥ _ *ᵥ w399324 (Xᵀ.map σ) = σ (_ ⬝ᵥ _)
  rw [this, this, σ.map_dotProduct]
  exact congrArg _ (funext fun I => (σ.map_mulVec _ _ I).symm)
theorem w895861 (h : F Y X (w687699 κ x) = 0) : (Y * x * X).det = 0 := by
  have e : w399324 Xᵀ = w687699 κ X *ᵥ w399324 1 := by
    rw [← vecMul_transpose, show (w687699 κ X)ᵀ = w687699 κ Xᵀ from rfl, w844873, Matrix.one_mul]
  have z : ∀ Z : Matrix κ κ ℂ, w399324 Z = Z.det • w399324 (1 : Matrix κ κ ℂ) := fun Z => funext fun I => by
    show det (Z.submatrix id I) = Z.det * det ((1 : Matrix κ κ ℂ).submatrix id I)
    rw [← det_mul]; congr 1; ext; simp [Matrix.mul_apply, Matrix.one_apply]
  have c : w399324 (1 : Matrix κ κ ℂ) = fun I => ((w399324 (1 : Matrix κ κ ℝ) I : ℝ) : ℂ) := funext fun I =>
    .trans (congrArg det (by ext; simp [Matrix.one_apply, apply_ite])) (Complex.ofRealHom.map_det _).symm
  change w399324 Y ⬝ᵥ _ *ᵥ _ = 0 at h
  rw [e, mulVec_mulVec, ← w557286, dotProduct_mulVec, w844873, z, smul_dotProduct, ← Matrix.mul_assoc, c] at h
  refine (mul_eq_zero.1 h).resolve_right fun h => ?_
  have : w399324 (1 : Matrix κ κ ℝ) ⬝ᵥ w399324 1 = 0 := by simp only [dotProduct] at h ⊢; exact_mod_cast h
  simpa [w399324] using congrFun (dotProduct_self_eq_zero.1 this) id

theorem w684590 {n : ℕ} (r : (Fin n → ℝ) →ₗ[ℝ] Matrix ι ι ℂ) (w059037 : ∀ x y, ∃ z, r z = r x * r y - r y * r x) (σ : ℂ →+* ℂ)
    (fx : ∀ k, (r (Pi.single k 1)).map σ = r (Pi.single k 1)) (p : P * P = P) (e : E * E = E) (t : P.trace = E.trace)
    (jp : Commute j (P.map σ)) (w022695 : Commute j (E.map σ)) (d : (j * P.map σ).trace ≠ (j * E.map σ).trace)
    (dec : ∀ x, ∃ x₁ k x₀, x = x₁ + k + x₀ ∧ Commute (r x₁) (E.map σ) ∧ Commute (r k) j ∧ Commute (r x₀) (P.map σ)) :
    ∀ B ∈ Submonoid.closure (exp '' Set.range r), ∃ v, v ≠ 0 ∧ P *ᵥ v = v ∧ E *ᵥ B *ᵥ v = 0 := by
  obtain ⟨N, X', X, rfl, u, -⟩ := w433583 P p
  obtain ⟨N', Y, Y', rfl, w, -⟩ := w433583 E e
  obtain rfl : N = N' := by
    rw [trace_mul_comm, u, trace_mul_comm, w, trace_one, trace_one] at t
    simpa using t
  simp only [Matrix.map_mul] at jp w022695 d dec
  have u' : X'.map σ * X.map σ = 1 := by rw [← Matrix.map_mul, u, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have w' : Y.map σ * Y'.map σ = 1 := by rw [← Matrix.map_mul, w, Matrix.map_one _ (map_zero σ) (map_one σ)]
  let D := (w387857 (a := ι) (R := ℂ) (Fin N)).restrictScalars ℝ ∘ₗ r
  have z := w020471 (G := LinearMap.range D) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      obtain ⟨z, h⟩ := w059037 x y
      exact ⟨z, (congrArg (w387857 (Fin N)) h).trans (w781551 _ _)⟩) (F (Y.map σ) (X.map σ)).toAddMonoidHom (w387857 _ j)
    (fun Q c => (mul_eq_zero.1 ((sub_mul _ _ _).trans (sub_eq_zero.2 ((w568547 u' jp Q).symm.trans
      ((congrArg _ c.eq).trans (w429721 w' w022695 Q)))))).resolve_left (sub_ne_zero.2 d)) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨x₁, k, x₀, rfl, a, b, c⟩ := dec x
      exact ⟨_, ⟨x₁, rfl⟩, _, ⟨k, rfl⟩, _, ⟨x₀, rfl⟩, _, _, by rw [map_add, map_add], sub_eq_zero.1
        ((w781551 (r k) j).symm.trans (by rw [b.eq, sub_self, map_zero])), w429721 w' a, w568547 u' c⟩)
  let S := Algebra.adjoin ℂ (Set.range fun k => D (Pi.single k 1))
  have w617143 : ∀ M ∈ S, F Y X M = 0 := fun M h => by
    refine (Submodule.span_le (p := LinearMap.ker (F Y X))).2 (fun M h => ?_) ((Algebra.adjoin_eq_span ℂ _).le h)
    obtain ⟨⟨n, a⟩, b⟩ : (∃ n, M ∈ LinearMap.range D ^ n) ∧ M.map σ = M := by
      induction h using Submonoid.closure_induction with
      | mem _ h => obtain ⟨k, rfl⟩ := h; exact ⟨⟨1, (pow_one (LinearMap.range D)).ge ⟨_, rfl⟩⟩, (w032287 σ _).trans (congrArg _ (fx k))⟩
      | one => exact ⟨⟨0, (pow_zero (LinearMap.range D)).ge (Submodule.mem_one.2 ⟨1, map_one _⟩)⟩, Matrix.map_one _ (map_zero σ) (map_one σ)⟩
      | mul _ _ _ _ a b =>
        obtain ⟨⟨i, a⟩, a'⟩ := a; obtain ⟨⟨k, b⟩, b'⟩ := b
        exact ⟨⟨i + k, pow_add (LinearMap.range D) i k ▸ Submodule.mul_mem_mul a b⟩, by rw [Matrix.map_mul, a', b']⟩
    exact (map_eq_zero σ).1 ((w945853 σ M).symm.trans ((congrArg _ b).trans (z n M a)))
  intro B h
  have : w687699 (Fin N) B ∈ S := by
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := h
      open scoped Matrix.Norms.Operator in
      refine w344475 (κ := Fin N) (r x) ▸ NormedSpace.exp_mem (R := ℂ) (s := S) S.toSubmodule.closed_of_finiteDimensional ?_
      show D x ∈ S
      rw [pi_eq_sum_univ' x, map_sum]
      exact sum_mem fun k _ => by
        rw [map_smul, ← Complex.coe_smul]; exact S.smul_mem (Algebra.subset_adjoin ⟨k, rfl⟩) _
    | one => rw [w567117]; exact one_mem S
    | mul _ _ _ _ a b => rw [w557286]; exact mul_mem a b
  obtain ⟨v, v0, w573381⟩ := exists_mulVec_eq_zero_iff.2 (w895861 (w617143 _ this))
  refine ⟨X *ᵥ v, fun h => v0 ?_, by rw [mulVec_mulVec, Matrix.mul_assoc, u, Matrix.mul_one], ?_⟩
  · rw [← one_mulVec v, ← u, ← mulVec_mulVec, h, mulVec_zero]
  · rw [← mulVec_mulVec, mulVec_mulVec _ Y, mulVec_mulVec _ (Y * B), w573381, mulVec_zero]
end w581521.w569026.w617357
