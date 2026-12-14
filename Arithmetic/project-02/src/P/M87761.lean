import P.M64888
import P.M81503

noncomputable section

namespace w439130.w618655

open w893729 w893729.v010040 Module NumberField w848704 MvPolynomial

open w908363 in
theorem w414512 : w763815 := by
  rintro w459411 ⟨c₁, t1, w027095⟩ ⟨c₀, w525304, hE⟩
  have w654577 : w733139 fun p : ℕ × ℕ × ℕ × w639696 => v874003 (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1)) :=
    w733139.w874928 (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
  refine ⟨fun p => c₀ (c₁ (p.1, p.2.1), p.2.1, p.2.2.1, v874003 (p.2.2.2.val / (p.2.1 * c₁ (p.1, p.2.1) + 1))),
    w525304.comp (w733139.v908891 (by fun_prop) (w733139.v908891 (by fun_prop) (w733139.v908891 (by fun_prop) w654577))),
    fun d s A ε hε a₀ hA => ?_⟩
  obtain ⟨D, w058356, hD⟩ := w027095 d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, w019127, hZc, w512847⟩ := hE D s A (ε / (s * D + 1)) hε' a₀ hA
  refine ⟨Z, w019127, by subst w058356; exact hZc, fun F _ _ _ hF b hb => ?_⟩
  obtain ⟨E, _, _, _, w193190, hFE, w639603, hγ⟩ := hD F hF b hb
  choose b' hb' using w639603
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  have hinj : Function.Injective b' := fun i j h => hb.inj (by simp [h])
  have w713276 : ∀ i, b' i ≠ 0 := fun i h => hb.ne i (by simp [h])
  obtain ⟨r, u, ⟨w537358, w390048⟩, w214820, w214884, w686411⟩ := w512847 E b' w193190 hinj w713276
  have w152520 : 0 ≤ ht (fun i => up (b' i)) :=
    (w459411.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hsum : (∑ i, Height.logHeight₁ (b' i)) ≤ s * (D * ht (fun i => up (b' i))) := by
    calc (∑ i, Height.logHeight₁ (b' i)) ≤ ∑ _i : Fin s, (D * ht (fun i => up (b' i))) := by
          refine Finset.sum_le_sum fun i _ => (w459411.part.2 E (Fin s) b' i).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast w193190) w152520
      _ = s * (D * ht (fun i => up (b' i))) := by simp
  have hη : ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1) ≤ ε * (ht (fun i => up (b' i)) + 1) := by
    have hs : (0 : ℝ) ≤ s * D := by positivity
    have key : (∑ i, Height.logHeight₁ (b' i)) + 1 ≤ (s * D + 1) * (ht (fun i => up (b' i)) + 1) := by
      nlinarith
    calc ε / (s * D + 1) * (∑ i, Height.logHeight₁ (b' i) + 1)
        ≤ ε / (s * D + 1) * ((s * D + 1) * (ht (fun i => up (b' i)) + 1)) := by gcongr
      _ = ε * (ht (fun i => up (b' i)) + 1) := by field_simp
  refine ⟨r, fun a i => up (u a i), ⟨fun a p hp h0 => ?_, fun n hn T => ?_⟩,
    ⟨fun γ i j hij a => ?_, fun σ => ?_, fun v w573381 p hp hvp => ?_⟩⟩
  · have w918091 : aeval b' p = 0 := (algebraMap E w687479).injective (by rw [map_zero, ← h0]; exact (w362437 b' p).symm)
    have := w537358 a p hp w918091
    have hg : ∀ i, w466165 (fun i => up (b' i)) p i = up (w466165 b' p i) := fun i => w362437 b' (pderiv i p)
    calc ∑ i, up (u a i) * w466165 (fun i => up (b' i)) p i = ∑ i, up (u a i * w466165 b' p i) := by
          simp only [hg, map_mul]
      _ = up (∑ i, u a i * w466165 b' p i) := (map_sum _ _ _).symm
      _ = 0 := by rw [this]; exact map_zero (algebraMap E w687479)
  · rcases w390048 n hn T with ⟨q, hq, h⟩ | h
    · refine Or.inl ⟨q, hq, ?_⟩
      have := w362437 (b' ∘ T) q
      rw [h] at this
      exact this.trans (map_zero (algebraMap E w687479))
    · right
      simpa [Function.comp_def] using (linearIndependent_algebraMap_comp_iff (S := w687479)).2 h
  · obtain ⟨φ, hφ⟩ := hγ γ
    have hij' : φ (b' i) = b' j := (algebraMap E w687479).injective ((hφ (b' i)).trans hij)
    show γ (up (u a i)) = up (u a j)
    rw [← w214820 φ i j hij' a]
    exact (hφ (u a i)).symm
  · intro a
    have hw := w214884 (InfinitePlace.mk (σ.comp (algebraMap E w687479))) a
    refine ⟨fun i => ?_, fun π => ?_⟩
    · have h1 := hw.1 i
      rw [InfinitePlace.apply] at h1
      calc ‖σ (up (u a i) / up (b' i))‖ = ‖(σ.comp (algebraMap E w687479)) (u a i / b' i)‖ := by simp
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
    · have h1 := hw.2 π
      rw [InfinitePlace.apply] at h1
      calc ‖σ (v836415 (fun i => up (b' i)) (fun i => up (u a i)) π)‖
          = ‖(σ.comp (algebraMap E w687479)) (v836415 b' (u a) π)‖ := by rw [w961087]; rfl
        _ ≤ _ := h1
        _ ≤ _ := Real.exp_le_exp.2 hη
  · obtain ⟨l, -, t, ht, htv⟩ := w459411.restrict E v w573381 ⟨p, hp.ne_zero, hvp⟩
    have w159769 : l (p : E) < 1 := by
      have := (v387518 ht htv (p : E) 1).2
      simp only [map_natCast, map_one] at this
      exact this.1 hvp
    exact w907202 ht htv b' u p (w686411 l p hp w159769)

end w439130.w618655
