import P.M40018
set_option autoImplicit false

noncomputable section
namespace w341306.w618655.w963808
open MvPolynomial w419881.w688233

section
variable {ι : Type}
def w684624 (P : MvPolynomial ι ℤ) : MvPolynomial ι ℂ := MvPolynomial.map (algebraMap ℤ ℂ) P
theorem w175675 (y : ι → ℂ) (P : MvPolynomial ι ℤ) : eval y (w684624 P) = aeval y P := by rw [w684624, eval_map, aeval_def]
theorem w293491 (i : ι) (P : MvPolynomial ι ℤ) : pderiv i (w684624 P) = w684624 (pderiv i P) := pderiv_map
theorem w342578 (P : MvPolynomial ι ℤ) : (∀ x : ι → ℂ, aeval x P = 0) ↔ P = 0 := by
  refine ⟨fun h => map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _) ?_, fun h x => by rw [h, map_zero]⟩
  rw [map_zero]
  exact MvPolynomial.funext fun x => ((w175675 x P).trans (h x)).trans (map_zero _).symm
variable [Fintype ι]
theorem w226084 {b : ℕ} (a : (Fin b → Option ι) → ℤ) : v752736 (fun w => (a w : ℂ)) = w684624 (v116123 a) := by
  rw [w684624, v116123, v752736, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul, map_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  cases w j <;> simp
theorem w564597 {b : ℕ} (Φ : MvPolynomial ι ℤ → Prop) :
    (∃ c : (Fin b → Option ι) → ℤ, (∀ w, (c w).natAbs ≤ b) ∧ Φ (v116123 c)) ↔ ∃ P, w689164 b P ∧ Φ P :=
  ⟨fun ⟨c, h, k⟩ => ⟨_, ⟨c, h, rfl⟩, k⟩, fun ⟨_, ⟨c, h, e⟩, k⟩ => ⟨c, h, e ▸ k⟩⟩
theorem w338231 (b : ℕ) (y : ι → ℂ) : (¬ ∃ P, w689164 b P ∧ aeval y P = 0 ∧ ¬ ∀ x : ι → ℂ, aeval x P = 0) ↔ v810589 b y :=
  ⟨fun h P w e => (w342578 P).1 (by_contra fun n => h ⟨P, w, e, n⟩), fun h ⟨P, w, e, n⟩ => n ((w342578 P).2 (h P w e))⟩
end

section
variable {n d N : ℕ}
theorem w643380 (y : w529675 n d N → ℂ) : (w596710 y).totalDegree ≤ d := by
  refine IsHomogeneous.totalDegree_le (IsHomogeneous.sum _ _ _ fun w _ => IsHomogeneous.C_mul ?_ _)
  have h := IsHomogeneous.prod Finset.univ (fun j : Fin d => (X (w j) : MvPolynomial (Fin n) ℂ)) (fun _ => 1) fun j _ => isHomogeneous_X ℂ _
  simpa using h
theorem w963992 (y : w529675 n d N → ℂ) (x : Fin n → ℂ) : ∑ w : Fin d → Fin n, y (.inl w) * ∏ j, x (w j) = eval x (w596710 y) := by
  simp only [w596710, map_sum, map_mul, map_prod, eval_C, eval_X]
theorem w923645 (y : w529675 n d N → ℂ) :
    (∀ i (x : Fin n → ℂ), x i ^ N = ∑ j, eval x (v752736 fun w => y (.inr ((i, j), w))) * eval x (pderiv j (w596710 y))) ↔ w418408 y := by
  refine forall_congr' fun i => Iff.trans (forall_congr' fun x => ?_) MvPolynomial.funext_iff.symm
  simp only [map_sum, map_mul, map_pow, eval_X]
  rfl
theorem w140134 (g : Fin n → Fin n → ℂ) (F : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    eval (fun i => ∑ j, g i j * x j) F = eval x (subst (Matrix.of g) F) := by
  unfold subst
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, eval_X, aeval_X, map_sum, eval_C, Matrix.of_apply]
theorem w861483 (g : Matrix (Fin n) (Fin n) ℂ) (F : MvPolynomial (Fin n) ℂ) : (subst g F).totalDegree ≤ F.totalDegree := by
  have h : ∀ i, (∑ j, C (g i j) * X j : MvPolynomial (Fin n) ℂ).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X ℂ j).C_mul _
  unfold subst
  conv_lhs => rw [← F.sum_homogeneousComponent, map_sum]
  refine totalDegree_finsetSum_le fun e he => ?_
  have h1 := ((homogeneousComponent_isHomogeneous e F).aeval _ h).totalDegree_le
  have h2 := Finset.mem_range.1 he
  omega
theorem w294367 {ι : Type} [Fintype ι] {p : ℕ} (b : ℕ) (F : MvPolynomial (Fin n) ℂ) (y : ι → ℂ) (τ : Fin p → ℂ) :
    (∃ g g' : Fin n → Fin n → ℂ, (∀ i k, (i = k → ∑ j, g i j * g' j k = 1) ∧ (¬ i = k → ∑ j, g i j * g' j k = 0)) ∧ (∀ i j, w851393 b y (g i j)) ∧
      ∀ u, (∃ m, (subst (Matrix.of g) F).coeff m = u) → w851393 b τ u) ↔
    ∃ g g' : Matrix (Fin n) (Fin n) ℂ, g * g' = 1 ∧ (∀ i j, w851393 b y (g i j)) ∧ ∀ α, w851393 b τ ((subst g F).coeff α) := by
  constructor
  · rintro ⟨g, g', h1, h2, h3⟩
    refine ⟨Matrix.of g, Matrix.of g', Matrix.ext fun i k => ?_, h2, fun α => h3 _ ⟨α, rfl⟩⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    split_ifs with e
    · exact (h1 i k).1 e
    · exact (h1 i k).2 e
  · rintro ⟨g, g', h1, h2, h3⟩
    refine ⟨fun i j => g i j, fun i j => g' i j, fun i k => ⟨fun e => ?_, fun e => ?_⟩, h2, ?_⟩
    · rw [← Matrix.mul_apply, h1, e, Matrix.one_apply_eq]
    · rw [← Matrix.mul_apply, h1, Matrix.one_apply_ne e]
    · rintro _ ⟨m, rfl⟩
      exact h3 m
end
end w341306.w618655.w963808
