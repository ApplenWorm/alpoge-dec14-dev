module
public import P.M61271

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial Matrix

section w353198

variable {k K σ τ μ ι : Type} [Field k] [Field K] [Fintype ι]

theorem w471040.v074346 (A : Matrix μ ι (MvPolynomial σ k)) {β : ℕ}
    (φ : MvPolynomial σ k →+* MvPolynomial τ K) (Λ : MvPolynomial τ K →+ MvPolynomial σ k)
    (hΛ : ∀ a p, Λ (φ a * p) = a * Λ p) (w729146 : ∀ a, Λ (φ a) = a)
    (hφ : ∀ a, (φ a).totalDegree ≤ a.totalDegree) (w540204 : ∀ p, (Λ p).totalDegree ≤ p.totalDegree)
    (D : Set (MvPolynomial τ K)) (hD : ∀ d ∈ D, ∀ p, (d * p).totalDegree ≤ p.totalDegree)
    (hgen : ∀ c, c ∈ AddSubmonoid.closure {x | ∃ a, ∃ d ∈ D, x = φ a * d})
    (h : w471040 (A.map φ) β) : w471040 A β := by
  have key : ∀ w : ι → MvPolynomial τ K,
      (A *ᵥ fun i => Λ (w i)) = fun m => Λ ((A.map φ *ᵥ w) m) := by
    intro w; funext m
    simp only [mulVec, dotProduct, map_apply, map_sum, hΛ]
  have back : ∀ x : ι → MvPolynomial σ k,
      (A.map φ *ᵥ fun i => φ (x i)) = fun m => φ ((A *ᵥ x) m) := by
    intro x; funext m; exact (RingHom.map_mulVec φ A x m).symm
  refine ⟨fun x hx => ?_, fun x e he => ?_⟩
  · have h0 : (A.map φ *ᵥ fun i => φ (x i)) = 0 := by
      rw [back, hx]; funext m; simp
    have gen : ∀ v : ι → MvPolynomial τ K, A.map φ *ᵥ v = 0 → (∀ i, (v i).totalDegree ≤ β) → ∀ c,
        (fun i => Λ (c * v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro v w573381 w624778 c
      refine AddSubmonoid.closure_induction
        (motive := fun c _ => (fun i => Λ (c * v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}) ?_ ?_ ?_ (hgen c)
      · rintro z ⟨a, d, hd, rfl⟩
        have hz : (fun i => Λ (φ a * d * v i)) = a • fun i => Λ (d * v i) := by
          funext i; simp [mul_assoc, hΛ]
        rw [hz]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, fun i => ?_⟩)
        · have w672845 : (A.map φ *ᵥ fun i => d * v i) = d • (A.map φ *ᵥ v) := by
            rw [← mulVec_smul]; rfl
          rw [key, w672845, w573381]; funext m; simp
        · exact (w540204 _).trans ((hD d hd _).trans (w624778 i))
      · convert Submodule.zero_mem _ using 1; funext i; simp
      · intro z z' _ _ hz hz'
        convert Submodule.add_mem _ hz hz' using 1; funext i; simp [add_mul]
    have w920414 : ∀ y ∈ Submodule.span (MvPolynomial τ K)
        {v | A.map φ *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}, ∀ c,
        (fun i => Λ (c * y i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem v w573381 => exact gen v w573381.1 w573381.2
      | zero => intro c; convert Submodule.zero_mem _ using 1; funext i; simp
      | add y y' _ _ hy hy' =>
        intro c; convert Submodule.add_mem _ (hy c) (hy' c) using 1; funext i; simp [mul_add]
      | smul a y _ hy =>
        intro c; convert hy (c * a) using 1; funext i; simp [mul_assoc]
    simpa [w729146] using w920414 _ (h.1 _ h0) 1
  · obtain ⟨x', hx', w795580⟩ := h.2 (fun i => φ (x i)) e (by
      intro m; rw [back]; exact (hφ _).trans (he m))
    refine ⟨fun i => Λ (x' i), ?_, fun i => (w540204 _).trans (w795580 i)⟩
    rw [key, hx', back]; funext m; simp [w729146]

theorem w471040.w222239 (e : σ ≃ τ) (A : Matrix μ ι (MvPolynomial σ k)) {β : ℕ}
    (h : w471040 (A.map (rename e)) β) : w471040 A β := by
  refine w471040.v074346 A (rename e).toRingHom (rename e.symm).toRingHom.toAddMonoidHom ?_ ?_ ?_ ?_ {1} ?_ ?_ h
  · intro a p; simp [rename_rename]
  · intro a; simp [rename_rename]
  · intro a; exact totalDegree_rename_le _ _
  · intro p; exact totalDegree_rename_le _ _
  · rintro d rfl p; simp
  · intro c
    exact AddSubmonoid.subset_closure ⟨rename e.symm c, 1, rfl, by simp [rename_rename]⟩

theorem w639892 {p : MvPolynomial τ K} {q : MvPolynomial τ k}
    (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree :=
  Finset.sup_mono h

def v044204 [Algebra k K] (l : K →ₗ[k] k) : MvPolynomial τ K →+ MvPolynomial τ k where
  toFun p := AddMonoidAlgebra.map l.toAddMonoidHom p
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

theorem v007950 [Algebra k K] (l : K →ₗ[k] k) (p : MvPolynomial τ K) (m : τ →₀ ℕ) :
    (v044204 l p).coeff m = l (p.coeff m) :=
  coeff_addMonoidAlgebraMap _ _ _

theorem w471040.w081458 [Algebra k K] (l : K →ₗ[k] k) (hl : ∀ r, l (algebraMap k K r) = r)
    (A : Matrix μ ι (MvPolynomial τ k)) {β : ℕ} (h : w471040 (A.map (map (algebraMap k K))) β) :
    w471040 A β := by
  classical
  refine w471040.v074346 A (map (algebraMap k K)) (v044204 l) ?_ ?_ ?_ ?_ (Set.range C) ?_ ?_ h
  · intro a p; ext m
    simp only [v007950, coeff_mul, map_sum, coeff_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  · intro a; ext m; simp [v007950, coeff_map, hl]
  · intro a; exact w639892 (support_map_subset _ _)
  · intro p
    refine w639892 fun m hm => ?_
    rw [mem_support_iff, v007950] at hm
    rw [mem_support_iff]
    intro h0; exact hm (by rw [h0, map_zero])
  · rintro _ ⟨b, rfl⟩ p
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_C])
  · intro c
    induction c using MvPolynomial.induction_on' with
    | monomial u b =>
      exact AddSubmonoid.subset_closure ⟨monomial u 1, C b, ⟨b, rfl⟩, by
        rw [map_monomial, map_one, mul_comm, C_mul_monomial, mul_one]⟩
    | add p q hp hq => exact AddSubmonoid.add_mem _ hp hq

end w353198

theorem w028818 : w757250 0 fun _ => 0 := by
  intro g k μ ι _ _ _ _ A _ _
  have w795580 : ∀ p : MvPolynomial (Fin 0) k, p.totalDegree = 0 := fun p => by
    rw [p.eq_C_of_isEmpty]; exact totalDegree_C _
  exact ⟨fun x hx => Submodule.subset_span ⟨hx, fun i => by simp [w795580]⟩,
    fun x e _ => ⟨x, rfl, fun i => by simp [w795580]⟩⟩

theorem w081001 (h : w783810) (n : ℕ) : w757250 n (w565234 n) := by
  induction n with
  | zero => exact w028818
  | succ n ih => exact h n _ ih

theorem w477694 (k : Type) [Field k] : ∃ (K : Type) (_ : Field K) (_ : Infinite K)
    (_ : Algebra k K) (l : K →ₗ[k] k), ∀ r, l (algebraMap k K r) = r := by
  have : Infinite (FractionRing (Polynomial k)) :=
    Infinite.of_injective (algebraMap (Polynomial k) (FractionRing (Polynomial k)))
      (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)))
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap k (FractionRing (Polynomial k)))
    (LinearMap.ker_eq_bot.mpr (algebraMap k (FractionRing (Polynomial k))).injective)
  exact ⟨_, inferInstance, this, inferInstance, l, fun r => by simpa using LinearMap.congr_fun hl r⟩

theorem w029676 : w708602 := by
  intro w424931 g k σ μ ι _ _ _ _ A hcard w795580
  obtain ⟨K, _, _, _, l, hl⟩ := w477694 k
  have hB := w081001 w424931 (Fintype.card σ) g K μ ι
    ((A.map (rename (Fintype.equivFin σ))).map (map (algebraMap k K))) hcard fun m i =>
      (w639892 (support_map_subset _ _)).trans
        ((totalDegree_rename_le _ _).trans (w795580 m i))
  exact w471040.w222239 (Fintype.equivFin σ) A (w471040.w081458 l hl _ hB)

end w439130.w364882
