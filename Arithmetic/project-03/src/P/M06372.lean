import P.M12102
import P.M82021
import P.M55249
import P.M90061

namespace w595962

open w242173.K Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem w030019 {z : Fin g → ℂ} : z ∈ v610481 Ω ↔ ∃ l, w443008 Ω (w502884 l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      w443008 Ω (w502884 (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [w443008, w502884, w040329, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, w573381⟩ => ⟨_, (e v).symm.trans w573381⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem w756788 (h : w421579 Ω) : Differentiable ℂ (w619250 2 Ω) :=
  differentiableOn_univ.1 (w706034 (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem w177399 (h : w421579 Ω) : w100347 (w619250 2 Ω) (v610481 Ω) := by
  obtain ⟨P, hP⟩ := h.w867373
  have e : ∀ a, w619250 2 Ω (P a) = ex (-((2 : ℕ) ^ 2 * (w040329 a.1 ⬝ᵥ w443008 Ω a))) • v821038 2 Ω a := fun a => by
    rw [h.w176660, smul_smul, ← w340837, neg_add_cancel, w340790, one_smul, hP]
  refine ⟨w756788 h, fun z => ?_, fun _ _ _ => h.w768222, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (w384488 _) (h.w937067 even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [w030019, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (w384488 _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.v803332 hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.w520184 even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (w384488 _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      w030019.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [w502884]

theorem w717270 (h : w421579 Ω) (a : V (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ v779970 2 Ω ((2 : ℝ) • a) = c • w619250 2 Ω (w443008 Ω a) := by
  refine ⟨_, w384488 _, Eq.trans (funext fun b => ?_) (h.w176660 2 a)⟩
  rw [w791820 h, w242173.K.v821038, Nat.cast_ofNat]

private theorem w199669 {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v w573381 => by_contra fun v0 => hn v v0 w573381)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem w931664 (h : w421579 Ω) (a : V (Fin g)) (b : w529675 (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * v761929 2 Ω a b (some i) = ex (w040329 a.1 ⬝ᵥ w443008 Ω a) *
      (2 * Real.pi * Complex.I * a.1 i * w619250 2 Ω ((2 : ℂ)⁻¹ • w443008 Ω a) b +
        fderiv ℂ (w619250 2 Ω) ((2 : ℂ)⁻¹ • w443008 Ω a) (Pi.single i 2⁻¹) b) := by
  have d₁ := (w234976 h (a + v749107 b) i).const_mul (ex (sym (v749107 b) a))
  have d₂ := (w047628.w355684 ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (w040329 a.1 ⬝ᵥ w443008 Ω a)))).fun_mul
      (hasDerivAt_pi.1 (w937230 (w756788 h) ((2 : ℂ)⁻¹ • w443008 Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [v761929, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • w443008 Ω a + s • (Pi.single i 2⁻¹ : Fin g → ℂ) + 0) =
        w443008 Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := w080561 h.1 a (v749107 b)
    simp only [w619250, v384309, id, mul_smul, e₁, ← tsum_mul_left, ← w340837]
    refine tsum_congr fun l => congrArg ex ?_
    rw [w268921 h.1 (a + v749107 b) fun i => l i, w672494 a (v749107 b)]
    simp only [w479325, Prod.fst_add, w523211, two_smul, dotProduct_add, add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, w040329]
    push_cast
    ring

theorem w157150 (g : ℕ) : v924004 g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, w573381⟩ := w199669 (A := v761929 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • w443008 Ω a with hz
  set E : ℂ := ex (w040329 a.1 ⬝ᵥ w443008 Ω a) with hE
  have w465394 : E ≠ 0 := w384488 _
  have hn : ∀ b, v761929 2 Ω a b none = E * w619250 2 Ω z b := fun b => by
    have e := congrFun (h.w176660 2 ((2 : ℝ)⁻¹ • a)) b
    rw [w242173.K.v821038, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← w791820 h, w371225, Prod.smul_fst,
      w024670] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * w619250 2 Ω z b) + ∑ i, v761929 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun w573381 b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.w768222 (z := z) (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ w465394 ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (w619250 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, v761929 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * w619250 2 Ω z b) * ∑ i, v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * w931664 h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, w277002⟩ := Function.ne_iff.1 ((w177399 h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, w465394, show w619250 2 Ω z b ≠ 0 from w277002] using hb b
  · exact h2 i

end w595962
