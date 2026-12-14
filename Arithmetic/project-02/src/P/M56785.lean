import P.M15291
noncomputable section
namespace w439130.w893729.w052580
open Module NumberField KaehlerDifferential w285463
open Scheme (w799124)
open scoped ENNReal NNReal
namespace w835530
theorem v586606 {L : Type} [Field L] [NumberField L] {x : L} (hx : x ≠ 0) :
    ∑ v : InfinitePlace L, v.mult * Real.log (v x) + ∑ᶠ v : FinitePlace L, Real.log (v x) = 0 := by
  have h := prod_abs_eq_one hx
  have h1 := congrArg Real.log h
  rw [Real.log_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h), Real.log_one,
    Real.log_finprod fun w => FinitePlace.pos_iff.2 hx,
    Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx).ne'] at h1
  simpa only [Real.log_pow] using h1
theorem v843634 {ι : Type} {a : ι → ℝ} (h : {v | a v ≠ 1}.Finite) :
    Function.HasFiniteSupport fun v => Real.log (a v) :=
  h.subset fun v w573381 h' => w573381 (by simp only [h', Real.log_one])
theorem w718506 {L V : Type} [Field L] [AddCommGroup V] [Module L V] {n : ℕ} (γ P : Matrix (Fin n) (Fin n) L)
    (s : Fin n → V) (i : Fin n) : ∑ j, (γ * P) i j • s j = ∑ k, γ i k • ∑ j, P k j • s j := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm
theorem w493942 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {d : Derivation L K K} {t : K}
    {m n : ℕ} {h : ℝ} {s : Fin n → K} (hs : v359387 d m s) (H : ∀ (γ : InfinitePlace L → Matrix (Fin n) (Fin n) L)
      (γ' : FinitePlace L → Matrix (Fin n) (Fin n) L),
      (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → w588337 σ m (∑ j, γ v i j • s j) t ≤ 1) →
      (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, v795747 d (v142819 v) m (∑ j, γ' v i j • s j)) →
      {v : FinitePlace L | v (γ' v).det ≠ 1}.Finite → ∑ v : InfinitePlace L, v.mult * Real.log (v (γ v).det) +
        ∑ᶠ v : FinitePlace L, Real.log (v (γ' v).det) ≤ h) : w748890 d t m h := by
  intro n' s' γ γ' hs' h1 h2 h3
  have e : Submodule.span L (.range s') = Submodule.span L (.range s) :=
    Submodule.ext fun φ => (hs'.2 φ).symm.trans (hs.2 φ)
  obtain rfl : n' = n := by
    have h := finrank_span_eq_card hs'.1
    rw [e, finrank_span_eq_card hs.1] at h
    simpa using h.symm
  have hP : ∀ i, ∃ c : Fin n' → L, ∑ j, c j • s j = s' i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun L).1 (e ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose P hP using hP
  have P0 : (Matrix.of P).det ≠ 0 := by
    refine ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1
      (LinearIndependent.of_comp (Fintype.linearCombination L s) ?_))).ne_zero
    convert hs'.1 using 1
    exact funext fun i => hP i
  have hr : ∀ (A : Matrix (Fin n') (Fin n') L) i, ∑ j, (A * Matrix.of P) i j • s j = ∑ j, A i j • s' j := fun A i => by
    simp only [w718506, Matrix.of_apply, hP]
  have hf : {v : FinitePlace L | v (Matrix.of P).det ≠ 1}.Finite := FinitePlace.hasFiniteMulSupport P0
  have key := H (fun v => γ v * Matrix.of P) (fun v => γ' v * Matrix.of P)
    (fun v => ⟨by rw [Matrix.det_mul]; exact mul_ne_zero (h1 v).1 P0, fun i => by rw [hr]; exact (h1 v).2 i⟩)
    (fun v => ⟨by rw [Matrix.det_mul]; exact mul_ne_zero (h2 v).1 P0, fun i => by rw [hr]; exact (h2 v).2 i⟩)
    ((h3.union hf).subset fun v w573381 => by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact w573381 (by rw [Matrix.det_mul, map_mul, h.1, h.2, one_mul]))
  have e1 : ∀ v : InfinitePlace L, Real.log (v (γ v * Matrix.of P).det) =
      Real.log (v (γ v).det) + Real.log (v (Matrix.of P).det) := fun v => by
    rw [Matrix.det_mul, map_mul, Real.log_mul (InfinitePlace.pos_iff.2 (h1 v).1).ne' (InfinitePlace.pos_iff.2 P0).ne']
  have e2 : ∀ v : FinitePlace L, Real.log (v (γ' v * Matrix.of P).det) =
      Real.log (v (γ' v).det) + Real.log (v (Matrix.of P).det) := fun v => by
    rw [Matrix.det_mul, map_mul, Real.log_mul (FinitePlace.pos_iff.2 (h2 v).1).ne' (FinitePlace.pos_iff.2 P0).ne']
  simp only [e1, e2, mul_add, Finset.sum_add_distrib] at key
  rw [finsum_add_distrib (v843634 h3) (v843634 hf)] at key
  linarith [v586606 P0]
theorem w063671 {E K L K' : Type} [Field E] [Field K] [Field L] [Field K'] [Algebra E K] [Algebra E L]
    [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K']
    (O : ValuationSubring L) {S : Set K} {x : K} (hx : x ∈ Submodule.span (O.comap (algebraMap E L)) S) :
    algebraMap K K' x ∈ Submodule.span O (algebraMap K K' '' S) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have : algebraMap K K' (a • x) = (⟨algebraMap E L a, a.2⟩ : O) • algebraMap K K' x := by
      change algebraMap K K' ((a : E) • x) = algebraMap E L a • algebraMap K K' x
      simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    rw [this]
    exact Submodule.smul_mem _ _ hx
theorem w835024 {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring L) {n : ℕ} {s : Fin n → K}
    (hs : LinearIndependent L s) {γ β : Matrix (Fin n) (Fin n) L}
    (h : ∀ i, ∑ j, γ i j • s j ∈ Submodule.span O (.range fun i => ∑ j, β i j • s j)) :
    ∃ c ∈ O, γ.det = c * β.det := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun O).1 (h i)
  have e : γ = (Matrix.of c).map O.subtype * β := by
    ext i j
    refine Fintype.linearIndependent_iffₛ.1 hs _ _ ?_ j
    rw [w718506, ← hc i]
    rfl
  refine ⟨_, (Matrix.of c).det.2, ?_⟩
  rw [e, Matrix.det_mul]
  congr 1
  exact (O.subtype.map_det _).symm
end w835530
end w439130.w893729.w052580
