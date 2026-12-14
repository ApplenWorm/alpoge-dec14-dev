import Mathlib
set_option autoImplicit false

namespace w675311.C.w172155
open MvPolynomial Matrix
variable {k R : Type} [Field k] [Field R] [Algebra k R] {N n : ℕ}

theorem w023005 {c e : ℕ} {M : Matrix (Fin c) (Fin c) (MvPolynomial (Fin N) k)} (h : ∀ i j, (M i j).IsHomogeneous e) : M.det.IsHomogeneous (c * e) := by
  rw [det_apply']
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  simpa using (isHomogeneous_C (Fin N) ((Equiv.Perm.sign s : ℤ) : k)).mul (IsHomogeneous.prod Finset.univ _ (fun _ => e) fun i _ => h (s i) i)

variable {y : Fin n → R} {D : Fin n → Derivation k R R}
def w324956 (D : Fin n → Derivation k R R) (f : R) : Fin (n + 1) → R := Fin.cons f fun a => D a f

theorem w515110 {ι : Type} {f : ι → R} (w085608 : f ≠ 0) (top : IntermediateField.adjoin k {w | ∃ i j, w = f i / f j} = ⊤) (du : ∀ a b, D a (y b) = if a = b then 1 else 0) :
    ∃ S : Fin (n + 1) → ι, (Matrix.of fun i => w324956 D (f (S i))).det ≠ 0 := by
  have li : LinearIndependent R fun b i => w324956 D (f i) b := Fintype.linearIndependent_iff.2 fun v h => by
    have w537118 : ∀ w, (∑ a, v (.succ a) • D a) w = ∑ a, v (.succ a) * D a w := fun w =>
      (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := R) (M := R)) _ _) w).trans (Finset.sum_apply _ _ _)
    have e : ∀ i, (∑ a, v (.succ a) • D a) (f i) = -v 0 * f i := fun i => by
      have := congrFun h i
      simp [w324956, Fin.sum_univ_succ] at this
      rw [w537118]
      linear_combination this
    have z : ∀ w, (∑ a, v (.succ a) • D a) w = 0 := fun w => by
      clear w537118
      generalize ∑ a, v (.succ a) • D a = δ at e
      induction (top.ge trivial : w ∈ _) using IntermediateField.adjoin_induction with
      | mem _ h => obtain ⟨i, j, rfl⟩ := h; rw [δ.leibniz_div, e, e]; simp [mul_left_comm, mul_comm]
      | algebraMap a => exact δ.map_algebraMap a
      | add a b _ _ p q => rw [map_add, p, q, add_zero]
      | inv a _ p => rw [δ.leibniz_inv, p, smul_zero]
      | mul a b _ _ p q => rw [δ.leibniz, p, q, smul_zero, smul_zero, add_zero]
    obtain ⟨i, n⟩ := Function.ne_iff.1 w085608
    exact Fin.cases (neg_eq_zero.1 ((mul_eq_zero.1 ((e i).symm.trans (z _))).resolve_right n)) fun a => by simpa [du] using (w537118 _).symm.trans (z (y a))
  by_contra! c
  have := MultilinearMap.ext_of_span_eq_top (φ := (detRowAlternating (n := Fin (n + 1)) (R := R)).toMultilinearMap) (φ' := 0)
    (fun _ => span_flip_eq_top_iff_linearIndependent.2 li) c
  exact one_ne_zero (det_one.symm.trans (DFunLike.congr_fun this (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)))

theorem v509967 (top : IntermediateField.adjoin k {(0 : R)} = ⊤) (du : ∀ a b, D a (y b) = if a = b then 1 else 0) : IsEmpty (Fin n) := ⟨fun a => by
  obtain ⟨c, h⟩ := IntermediateField.mem_bot.1 ((top.symm.trans IntermediateField.adjoin_zero).le (trivial : y a ∈ ⊤))
  simpa [← h] using du a a⟩

theorem v749107 [IsAlgClosed k] {J : Type} {G : J → MvPolynomial (Fin N) k} {x : Fin N → R} (ch : ∀ a (p : MvPolynomial (Fin N) k), D a (aeval x p) = ∑ i, aeval x (pderiv i p) * D a (x i))
    (z : ∀ j, aeval x (G j) = 0) {l : Fin N} (w702372 : x l ≠ 0) {h : Fin (n + 1) → MvPolynomial (Fin N) k} (d : (Matrix.of fun i => w324956 D (aeval x (h i))).det ≠ 0) :
    ∃ (p : Fin N → k) (w : Fin n → Fin N → k), (p ≠ 0 ∧ ∀ j, eval p (G j) = 0) ∧ (∀ a j, ∑ i, eval p (pderiv i (G j)) * w a i = 0) ∧ ∀ c : Fin (n + 1) → k,
      ∑ i, c i * eval p (h i) = 0 → (∀ a, ∑ i, c i * ∑ j, eval p (pderiv j (h i)) * w a j = 0) → c = 0 := by
  let T : MvPolynomial (Fin N) k → Fin (n + 1) → MvPolynomial (Fin (n + 1) × Fin N) k := fun f =>
    Fin.cons (rename (0, ·) f) fun a => ∑ j, rename (0, ·) (pderiv j f) * X (a.succ, j)
  let ξ : Fin (n + 1) × Fin N → R := fun u => w324956 D (x u.2) u.1
  have e : ξ ∘ (0, ·) = x := rfl
  have t : ∀ f b, aeval ξ (T f b) = w324956 D (aeval x f) b := fun f => Fin.cases (by simp [T, w324956, aeval_rename, e]) fun a => by
    simp only [T, w324956, Fin.cons_succ, map_sum, map_mul, aeval_rename, e, aeval_X, ch]
    rfl
  have := RingHom.ker_isPrime (aeval ξ : MvPolynomial _ k →ₐ[k] R)
  obtain ⟨p, m, q⟩ : ∃ p ∈ zeroLocus k (RingHom.ker (aeval ξ : MvPolynomial _ k →ₐ[k] R)), aeval p (X (0, l) * (Matrix.of fun i => T (h i)).det) ≠ 0 := by
    by_contra! c
    have := (IsPrime.vanishingIdeal_zeroLocus (K := k) _).le (mem_vanishingIdeal_iff.2 c)
    rw [RingHom.mem_ker, map_mul, aeval_X, AlgHom.map_det] at this
    exact mul_ne_zero w702372 d ((congrArg (x l * det ·) (Matrix.ext fun i b => (t (h i) b).symm)).trans this)
  rw [map_mul, aeval_X, AlgHom.map_det, mul_ne_zero_iff] at q
  have g : ∀ j b, aeval p (T (G j) b) = 0 := fun j b => m _ ((t _ b).trans (by rw [z]; exact Fin.cases rfl (fun a => map_zero (D a)) b))
  refine ⟨p ∘ (0, ·), fun a j => p (a.succ, j), ⟨fun r => q.1 (congrFun r l), fun j => by simpa [T, eval_rename] using g j 0⟩,
    fun a j => by simpa [T, eval_rename] using g j a.succ, fun c c0 c1 => eq_zero_of_vecMul_eq_zero q.2 (_root_.funext (Fin.cases ?_ fun a => ?_))⟩
  · simpa [T, vecMul, dotProduct, eval_rename] using c0
  · simpa [T, vecMul, dotProduct, eval_rename] using c1 a
end w675311.C.w172155
