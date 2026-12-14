import P.M01006
import P.M02817
import P.M51579

set_option autoImplicit false
noncomputable section
namespace w228282.w334846
open Matrix Complex w810138 Filter Topology Metric MvPolynomial w228282.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w829585 {σ τ : Type} {f : σ → MvPolynomial τ ℂ} {P : MvPolynomial σ ℂ} {a b : ℕ} (hP : P.totalDegree ≤ a)
    (hf : ∀ i, (f i).totalDegree ≤ b) : (bind₁ f P).totalDegree ≤ a * b := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((le_totalDegree hm).trans hP)
theorem w380406 {σ l m n : Type} [Fintype m] {A : Matrix l m (MvPolynomial σ ℂ)} {B : Matrix m n (MvPolynomial σ ℂ)} {a b : ℕ}
    (h : ∀ i j, (A i j).totalDegree ≤ a) (h' : ∀ i j, (B i j).totalDegree ≤ b) (i : l) (j : n) :
    ((A * B) i j).totalDegree ≤ a + b :=
  totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (Nat.add_le_add (h i k) (h' k j))
theorem w704041.v957260 {σ : Type} {a : ℕ} {P : MvPolynomial σ ℂ} (h : w704041 a fun x => eval x P) : P.totalDegree ≤ a :=
  let ⟨_, q, e⟩ := h
  MvPolynomial.funext e ▸ q

open w228282.w990568 in
theorem w409448 (ι κ : Type) [Fintype ι] [Fintype κ] (μ : ℕ) : ∃ (L : Type) (P : L → MvPolynomial (ι × κ) ℂ),
    (∀ l, (P l).totalDegree ≤ μ + 1) ∧
    ∀ x : ι → κ → ℂ, ((∀ l, eval (fun e => x e.1 e.2) (P l) = 0) ↔ (Set.range x).finrank ℂ ≤ μ) ∧
    ((Set.range x).finrank ℂ = μ → ∀ y : ι → κ → ℂ,
      (∀ l, ∑ e, eval (fun e => x e.1 e.2) (pderiv e (P l)) * y e.1 e.2 = 0) →
        ∀ a : ι → ℂ, ∑ i, a i • x i = 0 → ∑ i, a i • y i ∈ Submodule.span ℂ (Set.range x)) := by
  refine ⟨(Fin (μ + 1) → ι → ℂ) × ((κ → ℂ) →ₗ[ℂ] Fin (μ + 1) → ℂ), fun p => (o153732 p.1 p.2).det, fun p => w704041.v957260 ?_,
    fun x => ⟨⟨fun h => by_contra fun c => ?_, fun h p => w652520 p.1 p.2 x h⟩, fun e y h a ha => by_contra fun c => ?_⟩⟩
  · simp only [det_apply', map_sum, map_mul, map_prod, map_intCast]
    exact w704041.v078602 fun s => ((w704041.const (a := 0) _).mul (w704041.v227210 (a := 1) fun i => ⟨o153732 p.1 p.2 (s i) i,
      totalDegree_finsetSum_le fun e _ => (isHomogeneous_C_mul_X _ _).totalDegree_le, fun _ => rfl⟩)).mono (by omega)
  · obtain ⟨A, hA⟩ := w750734 x (not_le.1 c)
    obtain ⟨L, hL⟩ := v904143 hA
    have : eval (fun e => x e.1 e.2) (o153732 A L).det = 0 := h (A, L)
    rw [RingHom.map_det, show (eval fun e => x e.1 e.2).mapMatrix (o153732 A L) = 1 from Matrix.ext fun k l =>
      (w847212 A L x k l).trans (by rw [hL, one_apply, Pi.single_apply]; simp only [eq_comm]), det_one] at this
    exact one_ne_zero this
  · obtain ⟨A, hA⟩ := w750734 x e.ge
    obtain ⟨L, hL⟩ := v904143 (hA.finCons fun m => c (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) m))
    have e1 : ∀ l, eval (fun e => x e.1 e.2) (o153732 (Fin.cons a A) L 0 l) = 0 := fun l => by
      rw [w847212, Fin.cons_zero, ha, map_zero]; rfl
    have e2 : ∀ l, w269440 (fun e => x e.1 e.2) (fun e => y e.1 e.2) (o153732 (Fin.cons a A) L 0 l) = if l = 0 then 1 else 0 :=
      fun l => (w378419 _ _ _).trans ((w847212 (Fin.cons a A) L y 0 l).trans
        ((congrFun (hL 0) l).trans (Pi.single_apply _ _ _)))
    have w694113 : (eval fun e => x e.1 e.2).mapMatrix ((o153732 (Fin.cons a A) L).submatrix Fin.succ Fin.succ) = 1 :=
      Matrix.ext fun k l => (w847212 (Fin.cons a A) L x k.succ l.succ).trans ((congrFun (hL k.succ) l.succ).trans (by
        rw [one_apply, Pi.single_apply]; simp only [Fin.succ_inj, eq_comm]))
    have : w269440 (fun e => x e.1 e.2) (fun e => y e.1 e.2) (o153732 (Fin.cons a A) L).det = 0 := h (Fin.cons a A, L)
    simp only [det_succ_row_zero, map_sum, w837436, map_mul, e1, e2, mul_zero, zero_mul,
      add_zero, zero_add, mul_ite, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.succAbove_zero,
      RingHom.map_det, w694113] at this
    simp at this

theorem w080310 (n μ μ' : ℕ) (K : Type) [Fintype K] : ∃ (L : Type)
    (R : L → MvPolynomial ((K × w613553 n × w613553 n) ⊕ v297605 n) ℂ), (∀ l, (R l).totalDegree ≤ (μ + μ' + 1) * 3) ∧ ∀ d T,
    ((∀ l, eval (Sum.elim d (v676901 T)) (R l) = 0) ↔ w439201 (w996675 d) T ≤ μ ∧ w928543 (w996675 d) T ≤ μ') ∧ (w439201 (w996675 d) T = μ → ∀ Δ,
      (∀ l, deriv (fun e : ℂ => eval (Sum.elim d (v676901 (T + e • Δ))) (R l)) 0 = 0) → ∀ Y ∈ w996675 d, w805591 T * Y * w073643 T = 0 →
        (w805591 Δ - w805591 0) * Y * w073643 T + w805591 T * Y * (w073643 Δ - w073643 0) ∈
          Submodule.span ℂ ((fun A : v460876 n ℂ => w805591 T * A * w073643 T) '' w996675 d)) := by
  obtain ⟨n₀, P₀, d₀, h₀⟩ := w409448 K (v297605 n) μ
  obtain ⟨n₁, P₁, d₁, h₁⟩ := w409448 K (Fin n × w613553 n ⊕ w613553 n × Fin n) μ'
  obtain ⟨L', R', H', ⟨w444354, w214359, w797778⟩, e⟩ : ∃ (L' : Matrix (Fin n) (w613553 n) _) (R' : Matrix (w613553 n) (Fin n) _) (H' : K → v460876 n _),
      ((∀ i j, totalDegree (L' i j) ≤ 1) ∧ (∀ i j, totalDegree (R' i j) ≤ 1) ∧ ∀ k i j, totalDegree (H' k i j) ≤ 1) ∧ ∀ d T,
      L'.map (eval (Sum.elim d (v676901 T))) = w805591 T ∧ R'.map (eval (Sum.elim d (v676901 T))) = w073643 T ∧
        ∀ k, (H' k).map (eval (Sum.elim d (v676901 T))) = Matrix.of fun i j => d (k, i, j) :=
    ⟨fromCols 1 (Matrix.of fun i j => -X (.inr (i, j))), fromRows (Matrix.of fun i j => X (.inr (i, j))) 1,
      fun k => Matrix.of fun i j => X (.inl (k, i, j)), ⟨by
        rintro i (j | j) <;> simp [one_apply, apply_ite totalDegree], by
        rintro (i | i) j <;> simp [one_apply, apply_ite totalDegree], fun _ _ _ => (totalDegree_X _).le⟩, fun d T => ⟨by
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
  refine ⟨_, Sum.elim (fun l => bind₁ (fun p => (L' * H' p.1 * R') p.2.1 p.2.2) (P₀ l)) fun l => bind₁ (fun p =>
    p.2.elim (fun q => (L' * H' p.1) q.1 q.2) fun q => (H' p.1 * R') q.1 q.2) (P₁ l), Sum.rec
      (fun l => (w829585 (d₀ l) fun p => w380406 (w380406 w444354 (w797778 _)) w214359 _ _).trans (by omega))
      (fun l => (w829585 (b := 1 + 1) (d₁ l) fun ⟨_, q⟩ => by
        cases q
        exacts [w380406 w444354 (w797778 _) _ _, w380406 (w797778 _) w214359 _ _]).trans (by omega)), fun d T => ?_⟩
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

end w228282.w334846
