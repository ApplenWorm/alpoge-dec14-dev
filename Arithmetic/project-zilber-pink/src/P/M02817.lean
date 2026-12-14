import P.M17705

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem v113546 {κ : Type} [Fintype κ] {x : ℂ → κ → ℂ} {y : κ → ℂ} (h : ∀ k, HasDerivAt (x · k) (y k) 0) (P : MvPolynomial κ ℂ) :
    HasDerivAt (fun t => eval (x t) P) (∑ k, eval (x 0) (pderiv k P) * y k) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    convert hp.fun_mul (h i) using 1
    · simp
    · simp [pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite, Finset.sum_mul, add_comm, mul_comm,
        mul_left_comm, Finset.mul_sum, mul_add]
theorem w545415 {V W W' ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    {f : V → W} (hf : IsLinearMap ℂ f) (ψ : W →ₗ[ℂ] W') (hψ : Function.Injective ψ) (H : ι → V) :
    (Submodule.span ℂ (f '' Submodule.span ℂ (Set.range H))).map ψ = Submodule.span ℂ (Set.range fun k => ψ (f (H k))) ∧
      Module.finrank ℂ (Submodule.span ℂ (f '' Submodule.span ℂ (Set.range H))) = (Set.range fun k => ψ (f (H k))).finrank ℂ := by
  refine (and_iff_left_of_imp fun e => ?_).2 ?_
  · rw [Set.finrank, ← e]
    exact (Submodule.equivMapOfInjective ψ hψ _).finrank_eq
  · rw [show f = hf.mk' f from rfl, Submodule.span_image, Submodule.span_eq, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    rfl
def w996675 {n : ℕ} {K : Type} (d : K × w613553 n × w613553 n → ℂ) : Submodule ℂ (v460876 n ℂ) :=
  Submodule.span ℂ (Set.range fun k => Matrix.of fun i j => d (k, i, j))
theorem v319415 (k : w582045) (n μ μ' : ℕ) (K : Type) [Fintype K] : ∃ (L : Type) (_ : Fintype L)
    (R : L → MvPolynomial ((K × w613553 n × w613553 n) ⊕ v297605 n) ℂ), ∀ d T,
    ((∀ l, eval (Sum.elim d (v676901 T)) (R l) = 0) ↔ w439201 (w996675 d) T ≤ μ ∧ w928543 (w996675 d) T ≤ μ') ∧ (w439201 (w996675 d) T = μ → ∀ Δ,
      (∀ l, deriv (fun e : ℂ => eval (Sum.elim d (v676901 (T + e • Δ))) (R l)) 0 = 0) → ∀ Y ∈ w996675 d, w805591 T * Y * w073643 T = 0 →
        (w805591 Δ - w805591 0) * Y * w073643 T + w805591 T * Y * (w073643 Δ - w073643 0) ∈
          Submodule.span ℂ ((fun A : v460876 n ℂ => w805591 T * A * w073643 T) '' w996675 d)) := by
  obtain ⟨n₀, P₀, h₀⟩ := k.w879589 K (v297605 n) μ
  obtain ⟨n₁, P₁, h₁⟩ := k.w879589 K (Fin n × w613553 n ⊕ w613553 n × Fin n) μ'
  obtain ⟨L', R', H', e⟩ : ∃ (L' : Matrix (Fin n) (w613553 n) _) (R' : Matrix (w613553 n) (Fin n) _) (H' : K → v460876 n _), ∀ d T,
      L'.map (eval (Sum.elim d (v676901 T))) = w805591 T ∧ R'.map (eval (Sum.elim d (v676901 T))) = w073643 T ∧
        ∀ k, (H' k).map (eval (Sum.elim d (v676901 T))) = Matrix.of fun i j => d (k, i, j) :=
    ⟨fromCols 1 (Matrix.of fun i j => -X (.inr (i, j))), fromRows (Matrix.of fun i j => X (.inr (i, j))) 1,
      fun k => Matrix.of fun i j => X (.inl (k, i, j)), fun d T => ⟨by
        ext i (j | j) <;> simp [w805591, v676901, one_apply, apply_ite (eval _)], by
        ext (i | i) j <;> simp [w073643, v676901, one_apply, apply_ite (eval _)], fun k => by ext; simp⟩⟩
  let w652736 : w300491 n →ₗ[ℂ] v297605 n → ℂ := ⟨⟨v676901, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let ψ₁ : Matrix (Fin n) (w613553 n) ℂ × Matrix (w613553 n) (Fin n) ℂ →ₗ[ℂ] Fin n × w613553 n ⊕ w613553 n × Fin n → ℂ :=
    ⟨⟨fun A => Sum.elim (fun e => A.1 e.1 e.2) fun e => A.2 e.1 e.2, fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩,
      fun _ _ => funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  have i0 : Function.Injective w652736 := fun _ _ h => Matrix.ext fun i j => congrFun h (i, j)
  have e0 : ∀ d T l, eval (Sum.elim d (v676901 T)) (bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) =
      eval (fun p => w652736 (w805591 T * (Matrix.of fun i j => d (p.1, i, j)) * w073643 T) p.2) (P₀ l) := fun d T l => by
    rw [w979088]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    rfl
  refine ⟨_, inferInstance, Sum.elim (fun l => bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) fun l => bind₁ (fun p =>
    p.2.elim (fun q => (L' * H' p.1) q.1 q.2) fun q => (H' p.1 * R') q.1 q.2) (P₁ l), fun d T => ?_⟩
  obtain ⟨r1, r2⟩ := w545415 (f := fun A : v460876 n ℂ => w805591 T * A * w073643 T) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ w652736 i0
    fun k => Matrix.of fun i j => d (k, i, j)
  obtain ⟨-, w080042⟩ := w545415 (f := fun A : v460876 n ℂ => (w805591 T * A, A * w073643 T)) ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ ψ₁
    (fun _ _ h => Prod.ext (Matrix.ext fun i j => congrFun h (.inl (i, j))) (Matrix.ext fun i j => congrFun h (.inr (i, j))))
    fun k => Matrix.of fun i j => d (k, i, j)
  rw [w439201, w928543, w996675, r2, w080042, ← (h₀ _).1, ← (h₁ _).1, Sum.forall]
  refine ⟨and_congr (forall_congr' fun l => Eq.congr_left (e0 d T l)) (forall_congr' fun l => Eq.congr_left ?_),
    fun h Δ h' Y hY h0 => ?_⟩
  · rw [Sum.elim_inr, w979088]
    simp only [← (e d T).1, ← (e d T).2.1, ← (e d T).2.2, ← Matrix.map_mul]
    exact congrArg (eval · _) (funext fun ⟨_, q⟩ => by cases q <;> rfl)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hY
  have w802905 : ∀ t : ℂ, w805591 (T + t • Δ) = w805591 T + t • (w805591 Δ - w805591 0) := fun t => by ext i (j | j) <;> simp [w805591, add_comm]
  have w538570 : ∀ t : ℂ, w073643 (T + t • Δ) = w073643 T + t • (w073643 Δ - w073643 0) := fun t => by ext (i | i) j <;> simp [w073643]
  replace h' := fun l => h' (.inl l)
  simp only [Sum.elim_inl, e0, w802905, w538570] at h'
  generalize w805591 Δ - w805591 0 = A, w073643 Δ - w073643 0 = B, w805591 T = A₀, w073643 T = B₀ at *
  have w269440 : ∀ (H : v460876 n ℂ) p, HasDerivAt (fun t : ℂ => w652736 ((A₀ + t • A) * H * (B₀ + t • B)) p)
      (w652736 (A * H * B₀ + A₀ * H * B) p) 0 := fun H p => by
    convert (((hasDerivAt_id' (0 : ℂ)).mul_const (w652736 (A * H * B₀ + A₀ * H * B) p)).fun_add (((hasDerivAt_id' (0 : ℂ)).fun_mul
      (hasDerivAt_id' (0 : ℂ))).mul_const (w652736 (A * H * B) p))).const_add (w652736 (A₀ * H * B₀) p) using 1
    · funext t
      simp [Matrix.add_mul, Matrix.mul_add]
      ring
    · simp
  obtain ⟨_, a1, a2⟩ := r1.ge ((h₀ _).2 h (fun k => w652736 (A * (Matrix.of fun i j => d (k, i, j)) * B₀ +
    A₀ * (Matrix.of fun i j => d (k, i, j)) * B)) (fun l => by
      simpa only [zero_smul, add_zero] using (v113546 (fun p : K × v297605 n => w269440 _ p.2) (P₀ l)).deriv.symm.trans (h' l)) a (by
        simpa only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_zero]
          using congrArg w652736 h0))
  refine (congrArg (· ∈ _) (i0 (a2.trans ?_))).mp a1
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, map_add, smul_add,
    Finset.sum_add_distrib]
end N
end w228282
