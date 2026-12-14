import P.M17705

set_option autoImplicit false
noncomputable section
namespace w228282.w334846
open Matrix Complex w810138 Filter Topology Metric MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {σ : Type} {a b : ℕ} {F F' : (σ → ℂ) → ℂ}
def w704041 (a : ℕ) (F : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ a ∧ ∀ x, eval x P = F x
theorem w704041.const (c : ℂ) : w704041 a fun _ : σ → ℂ => c := ⟨C c, by simp, fun _ => eval_C _⟩
theorem w704041.v910903 (i : σ) : w704041 1 fun x => x i := ⟨X i, (totalDegree_X _).le, fun _ => eval_X _⟩
theorem w704041.mono (h : w704041 a F) (e : a ≤ b) : w704041 b F := h.imp fun _ c => ⟨c.1.trans e, c.2⟩
theorem w704041.mul (h : w704041 a F) (h' : w704041 b F') : w704041 (a + b) fun x => F x * F' x :=
  let ⟨P, p, e⟩ := h
  let ⟨Q, q, e'⟩ := h'
  ⟨P * Q, (totalDegree_mul _ _).trans (Nat.add_le_add p q), fun x => by rw [map_mul, e, e']⟩
theorem w704041.v078602 {ι : Type} [Fintype ι] {H : ι → (σ → ℂ) → ℂ} (h : ∀ i, w704041 a (H i)) : w704041 a fun x => ∑ i, H i x := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun x => by simp only [map_sum, e]⟩
theorem w704041.v227210 {m : ℕ} {H : Fin m → (σ → ℂ) → ℂ} (h : ∀ i, w704041 a (H i)) : w704041 (m * a) fun x => ∏ i, H i x := by
  choose P p e using h
  exact ⟨∏ i, P i, (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => p i).trans (by simp)),
    fun x => by simp only [map_prod, e]⟩
theorem w704041.v757872 {m n : Type} [Fintype m] [Fintype n] {A : (σ → ℂ) → Matrix m n ℂ} (h : ∀ i j, w704041 a fun x => A x i j)
    (φ : Matrix m n ℂ →ₗ[ℂ] ℂ) : w704041 a fun x => φ (A x) := by
  classical
  have := w704041.v078602 fun i => w704041.v078602 fun j => (h i j).mul (w704041.const (a := 0) (φ (single i j 1)))
  convert this using 2 with x
  conv_lhs => rw [matrix_eq_sum_single (A x)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem w356231 {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : (σ → ℂ) → V → W) (hf : ∀ x, IsLinearMap ℂ (f x)) (h : ∀ A (φ : W →ₗ[ℂ] ℂ), w704041 a fun x => φ (f x A))
    (U : Submodule ℂ V) (μ : ℕ) : ∃ 𝒬 : Set (MvPolynomial σ ℂ), (∀ P ∈ 𝒬, P.totalDegree ≤ (μ + 1) * a) ∧
      ∀ x, (∀ P ∈ 𝒬, eval x P = 0) ↔ Module.finrank ℂ (Submodule.span ℂ (f x '' U)) ≤ μ := by
  have : ∀ p : (Fin (μ + 1) → U) × (W →ₗ[ℂ] Fin (μ + 1) → ℂ),
      w704041 ((μ + 1) * a) fun x => (Matrix.of fun i => p.2 (f x (p.1 i))).det := fun p => by
    simp only [det_apply']
    exact w704041.v078602 fun s => ((w704041.const (a := 0) _).mul (w704041.v227210 fun i => h _ (LinearMap.proj i ∘ₗ p.2))).mono (by omega)
  choose P p e using this
  refine ⟨Set.range P, Set.forall_mem_range.2 p, fun x => ?_⟩
  simp only [Set.forall_mem_range, e]
  refine ⟨fun z => by_contra fun c => ?_, fun c p => by_contra fun n => ?_⟩
  · obtain ⟨v, w573381⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt (not_le.1 c))
    choose A a1 a2 using fun k => (Submodule.span_eq (U.map ((hf x).mk' _))).le (v k).2
    obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ fun k => (v k : W)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (w573381.map' _ (Submodule.ker_subtype _)).fintypeLinearCombination_injective)
    have := z (fun k => ⟨A k, a1 k⟩, L)
    rw [show (Matrix.of fun i => L (f x (A i))) = 1 from Matrix.ext fun i j => by
      have : L (v i) = Pi.single i 1 := by simpa using LinearMap.congr_fun hL (Pi.single i 1)
      rw [of_apply, show f x (A i) = v i from a2 i, this, one_apply, Pi.single_apply]
      simp only [eq_comm], det_one] at this
    exact one_ne_zero this
  · have := (LinearIndependent.of_comp (v := fun k => (⟨f x (p.1 k), Submodule.subset_span ⟨_, (p.1 k).2, rfl⟩⟩ :
      Submodule.span ℂ (f x '' U))) (p.2 ∘ₗ Submodule.subtype _)
      (linearIndependent_rows_of_det_ne_zero n)).fintype_card_le_finrank.trans c
    simp at this
end

def w273579 (ι : Type) (δ : ℕ) (U : Submodule ℂ (v460876 (g + r) ℂ)) : Prop := ∃ 𝒬 : Set (MvPolynomial (ι ⊕ v297605 (g + r)) ℂ),
  (∀ P ∈ 𝒬, P.totalDegree ≤ δ) ∧ ∀ d, ∀ T ∈ w982834 g r, (∀ P ∈ 𝒬, eval (Sum.elim d (v676901 T)) P = 0) ↔ w779923 T ∈ U

theorem w736714 (l : w326116) (ι : Type) {𝔥 : Lie (g + r)} {y : w300491 (g + r)} (a : w668408 𝔥 y) :
    w273579 ι ((4 * ((g + r) * (g + r)) + 1) * 2) (v015092 𝔥) := by
  let p : (ι ⊕ v297605 (g + r) → ℂ) → w300491 (g + r) := fun x => Matrix.of fun i j => x (.inr (i, j))
  have w736987 : ∀ i j, w704041 1 fun x => w805591 (p x) i j := by
    rintro i (j | j)
    · exact w704041.const ((1 : w300491 (g + r)) i j)
    · simpa [w805591, p] using (w704041.const (a := 0) (-1)).mul (w704041.v910903 (Sum.inr (i, j) : ι ⊕ v297605 (g + r)))
  have w085012 : ∀ i j, w704041 1 fun x => w073643 (p x) i j := by
    rintro (i | i) j
    · exact w704041.v910903 (Sum.inr (i, j) : ι ⊕ v297605 (g + r))
    · exact w704041.const ((1 : w300491 (g + r)) i j)
  have m1 : ∀ (A : v460876 (g + r) ℂ) i j, w704041 1 fun x => (w805591 (p x) * A) i j := fun A i j =>
    w704041.v078602 fun k => (w736987 i k).mul (w704041.const (a := 0) _)
  have w066881 : ∀ (A : v460876 (g + r) ℂ) i j, w704041 1 fun x => (A * w073643 (p x)) i j := fun A i j =>
    w704041.v078602 fun k => (w704041.const (a := 0) _).mul (w085012 k j)
  obtain ⟨𝒬, w087246, w105579⟩ := w356231 (a := 2) (fun x (A : v460876 (g + r) ℂ) => w805591 (p x) * A * w073643 (p x))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩)
    (fun A => w704041.v757872 fun i j => w704041.v078602 fun k => (m1 A i k).mul (w085012 k j)) (v015092 𝔥) (w439201 (v015092 𝔥) y)
  obtain ⟨w529624, w358612, w862949⟩ := w356231 (a := 1) (fun x (A : v460876 (g + r) ℂ) => (w805591 (p x) * A, A * w073643 (p x)))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩) (fun A φ => by
      obtain ⟨P, w747348, w583709⟩ := w704041.v757872 (m1 A) (φ ∘ₗ LinearMap.inl _ _ _)
      obtain ⟨Q, w462446, w810668⟩ := w704041.v757872 (w066881 A) (φ ∘ₗ LinearMap.inr _ _ _)
      exact ⟨P + Q, (totalDegree_add _ _).trans (max_le w747348 w462446), fun x => by
        rw [map_add, w583709, w810668]; simp [← map_add]⟩) (v015092 𝔥) (w928543 (v015092 𝔥) y)
  have w575353 : w439201 (v015092 𝔥) y ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : w928543 (v015092 𝔥) y ≤ 4 * ((g + r) * (g + r)) :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  refine ⟨𝒬 ∪ w529624, fun P h => h.elim (fun h => (w087246 P h).trans (by omega)) fun h => (w358612 P h).trans (by omega), fun d T hT => ?_⟩
  simp only [Set.mem_union, or_imp, forall_and, w105579, w862949]
  exact (((l.w098096 g r).1 𝔥 y a).1 T hT).symm.trans ⟨fun h => h.2.2, fun h => ⟨hT, a.2.1, h⟩⟩

theorem w895102 {n : ℕ} {T : ℂ → w300491 n} (h : w750543 (w536605 T)) {𝒞 : Set (w300491 n)} (c : 𝒞.Countable) (h1 : ∀ᶠ t in 𝓝 0, T t ∈ 𝒞) :
    ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht => Matrix.ext fun i j => by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (ball_mem_nhds 0 one_pos))
  refine (N.w899827 h (i, j)).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => T 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (Metric.eventually_nhds_iff_ball.2 ⟨ε, e0, fun u hu => ?_⟩) ht
  exact (c.image fun A => A i j).isTotallyDisconnected _ (Set.image_subset_iff.2 fun t ht => ⟨_, (he t ht).1, rfl⟩)
    ((convex_ball _ _).isPreconnected.image _ ((h (i, j)).continuousOn.mono fun t ht => (he t ht).2))
    ⟨u, hu, rfl⟩ ⟨0, mem_ball_self e0, rfl⟩

end w228282.w334846
