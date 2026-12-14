import P.M91906
import P.M85454

noncomputable section

open MvPolynomial w439130.V.w052580 w439130.w772194.w112967

namespace w439130.w772194.v795747

namespace w981698

theorem w794514 {k : Type} [Field k] [Algebra k ℂ] {N : ℕ} (y : v506607 N)
    (p : MvPolynomial (Fin N) k) : eval y (map (algebraMap k ℂ) p) = aeval y p := by
  rw [eval_map, aeval_def]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w924477 [Algebra k ℂ] (Y₀ Y : v827334 k K) (S : Set (v506607 (Y.M + 1)))
    (hS : w911593 (k := k) Y.x S) :
    ∃ (dA w187344 : ℕ) (a₀ : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k)
      (q : K),
      q ≠ 0 ∧ (∀ i, (a₀ i).IsHomogeneous (1 + dA)) ∧ (∀ l, (b l).IsHomogeneous (1 + w187344)) ∧
        (∀ i, aeval Y.x (a₀ i) = q * Y₀.x i) ∧ aeval Y.x h ≠ 0 ∧
          ∀ y ∈ S, ∀ l, aeval (fun i => aeval y (a₀ i)) (b l) = aeval y h * y l := by
  obtain ⟨dA, A, w413276, hA, _, w586426, w769255⟩ := w387302 (k := k) Y.x 0 Y.x_zero Y₀.x
    (fun i => by rw [Y.w501751]; exact IntermediateField.mem_top)
  obtain ⟨w187344, b, w514821, hbt, w055743⟩ :=
    w621603 (AlgHom.id k K) Y₀.x 0 Y₀.x_zero Y.x Y.x_zero
    (fun l => by simp only [AlgHom.id_apply]; rw [Y₀.w501751]; exact IntermediateField.mem_top)
  have hAx : (fun i => aeval Y.x (A i)) = fun i => aeval Y.x w413276 * Y₀.x i :=
    funext fun i => by rw [w769255, mul_comm]
  have w435220 : ∀ (p : MvPolynomial (Fin (Y₀.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval Y.x (aeval A p) = aeval Y.x w413276 ^ m * aeval Y₀.x p := fun p m hp => by
    rw [v713420, hAx, w290024 hp]
  refine ⟨dA, w187344, fun i => X 0 * A i, b, X 0 ^ w187344 * aeval A (b 0), aeval Y.x w413276, w586426,
    fun i => (isHomogeneous_X _ _).mul (hA i), w514821, fun i => ?_, ?_, fun y hy l => ?_⟩
  · rw [map_mul, aeval_X, Y.x_zero, one_mul, w769255, mul_comm]
  · rw [map_mul, map_pow, aeval_X, Y.x_zero, one_pow, one_mul, w435220 _ _ (w514821 0)]
    exact mul_ne_zero (pow_ne_zero _ w586426) w055743
  · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
        MvPolynomial (Fin (Y.M + 1)) k).IsHomogeneous (1 + dA * (1 + w187344)) :=
      ((isHomogeneous_X _ _).mul ((w514821 l).aeval A hA)).sub
        ((isHomogeneous_X _ _).mul ((w514821 0).aeval A hA))
    have h0 := ((hS y).1 hy).2 _ _ hH (by
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, w435220 _ _ (w514821 l), w435220 _ _ (w514821 0),
        hbt l, Y.x_zero]
      ring)
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
    have w573381 : (fun i => aeval y (X 0 * A i)) = fun i => y 0 * aeval y (A i) :=
      funext fun i => by rw [map_mul, aeval_X]
    rw [w573381, w290024 (w514821 l), ← v713420 y A, map_mul, map_pow, aeval_X]
    linear_combination y 0 ^ w187344 * h0

end w981698

open w981698 in
theorem w000685 : w078455 := by
  intro w422377 hLog w254772 w897386 w123472 k K _ _ _ _ Y n s d e g G hn w592256 hg hgx hG w860779 hMod
  have : CharZero k := (RingHom.charZero_iff (algebraMap k ℂ).injective).mpr inferInstance
  obtain ⟨Y', hY'⟩ := hLog k K Y n s d g w592256 hg hgx
  obtain ⟨C, ω, ε, w814020, hMin, hinner⟩ := w254772 k K Y Y' n s d g w592256 hg hY'
  obtain ⟨ξ, D, w900349, ζ, w194282, w114966⟩ := w897386 k K Y Y' n s d _ _ g ω ε w592256 hMin
  have hcone : w911593 (k := k) Y'.x C.w715738 := w814020.1
  obtain ⟨dA, w187344, a₀, b, h, q, hq, ha₀, hb, hax, hhx, w759487⟩ :=
    w924477 Y Y' C.w715738 hcone
  have w307406 : ∀ y ∈ C.w715738, ∀ (H : MvPolynomial (Fin (Y'.M + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval Y'.x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hcone y).1 hy).2 H m hH h0
  have w086290 : (fun i => aeval Y'.x (a₀ i)) = fun i => q * Y.x i := funext hax
  have hbound : ∀ y ∈ C.v668078, aeval y (h * aeval a₀ G) ≠ 0 →
      ∃ B, ∀ᶠ x in nhds y, C.w292626 x B := by
    intro y hy hy0
    rw [map_mul] at hy0
    have hh : aeval y h ≠ 0 := left_ne_zero_of_mul hy0
    have w312585 : aeval (fun i => aeval y (a₀ i)) G ≠ 0 := by
      have := right_ne_zero_of_mul hy0
      rwa [v713420] at this
    refine w422377 (Y'.M + 1) n (Y.M + 1) (1 + w187344) (1 + dA) C
      {y : v506607 (Y.M + 1) | w733592.w405265 Y y ∧ ∃ l, aeval y (g l) ≠ 0} {y | aeval y G = 0}
      (fun i => map (algebraMap k ℂ) (a₀ i)) (fun l => map (algebraMap k ℂ) (b l))
      (map (algebraMap k ℂ) h) (fun h0 => h0.1.1 rfl) ?_ hMod (by omega) (fun i => (hb i).map _)
      (fun i => (ha₀ i).map _) ?_ ?_ y hy ?_ ?_
    · rintro z ⟨⟨w333658, w382856⟩, l, hl⟩ c hc
      have hcz : c • z = fun i => c * z i := rfl
      refine ⟨⟨smul_ne_zero hc w333658, fun G' e' hG' h0 => ?_⟩, l, ?_⟩
      · rw [hcz, w290024 hG', w382856 G' e' hG' h0, mul_zero]
      · rw [hcz, w290024 (hg l)]
        exact mul_ne_zero (pow_ne_zero _ hc) hl
    · intro z hz
      obtain ⟨a, e₁, c, ha, hane, l, hl⟩ := hinner z hz
      have w171814 : (fun i => aeval Y'.x (a i)) = fun i => c * Y.x i := funext fun i => (ha i).2
      refine ⟨fun i => map (algebraMap k ℂ) (a i), ?_, fun z' hz' i i' => ?_⟩
      · simp only [w794514]
        refine ⟨⟨hane, fun G' e' hG' h0 => ?_⟩, l, hl⟩
        rw [← v713420]
        refine w307406 z hz.1 _ _ (hG'.aeval a fun i => (ha i).1) ?_
        rw [v713420, w171814, w290024 hG', h0, mul_zero]
      · simp only [eval_mul, w794514]
        have h0 := w307406 z' hz' (a i * a₀ i' - a i' * a₀ i) _
          (((ha i).1.mul (ha₀ i')).sub ((ha i').1.mul (ha₀ i))) (by
            rw [map_sub, map_mul, map_mul, (ha i).2, (ha i').2, hax, hax]
            ring)
        rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
        exact h0
    · intro z hz l
      simp only [w794514]
      exact w759487 z hz l
    · rwa [w794514]
    · intro hmem
      apply w312585
      simpa only [w794514, Set.mem_ofPred_eq] using hmem
  have w713276 : aeval Y'.x (h * aeval a₀ G) ≠ 0 := by
    rw [map_mul, v713420, w086290, w290024 hG]
    exact mul_ne_zero hhx (mul_ne_zero (pow_ne_zero _ hq) w860779)
  obtain ⟨m, j, w, hjm, hw, hW⟩ := w123472 k K n Y' C ω ε ξ D w900349 ζ (h * aeval a₀ G) hn w814020 w194282 w713276
    (fun y hy hy0 => hbound y hy hy0)
  exact w114966 m j w hjm hw hW

end w439130.w772194.v795747
