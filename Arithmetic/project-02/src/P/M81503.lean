import P.M56606

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704 MvPolynomial

namespace w908363

variable {E : Type} [Field E] [NumberField E] [Algebra E w687479]

omit [NumberField E] in
lemma w362437 {ι : Type} (x : ι → E) (p : MvPolynomial ι ℤ) :
    aeval (fun i => up (x i)) p = up (aeval x p) :=
  MvPolynomial.aeval_algebraMap_apply w687479 x p

lemma w961087 {s : ℕ} (b w : Fin s → E) (π : Fin s × Fin s) :
    v836415 (fun i => up (b i)) (fun i => up (w i)) π = up (v836415 b w π) := by
  simp [v836415]

lemma v387518 {v : AbsoluteValue w687479 ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (w573381 : ∀ a : E, v (up a) = l a ^ t) (x y : E) :
    (v (up x) ≤ v (up y) ↔ l x ≤ l y) ∧ (v (up x) < v (up y) ↔ l x < l y) := by
  rw [w573381, w573381]
  exact ⟨Real.rpow_le_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht,
    Real.rpow_lt_rpow_iff (apply_nonneg l x) (apply_nonneg l y) ht⟩

lemma w907202 {v : AbsoluteValue w687479 ℝ} {l : FinitePlace E} {t : ℝ} (ht : 0 < t)
    (w573381 : ∀ a : E, v (up a) = l a ^ t) {s r : ℕ} (b : Fin s → E) (u : Fin r → Fin s → E) (p : ℕ)
    (h : v088177 l b u p) : v088177 v (fun i => up (b i)) (fun a i => up (u a i)) p := by
  have le := fun x y => (v387518 ht w573381 x y).1
  have lt := fun x y => (v387518 ht w573381 x y).2
  have eq : ∀ x y : E, v (up x) = v (up y) → l x = l y := fun x y h =>
    le_antisymm ((le x y).1 h.le) ((le y x).1 h.ge)
  have e1 : v (up (1 : E)) = 1 := by simp
  have l1 : l (1 : E) = 1 := map_one l
  obtain ⟨⟨ρ, c0, h1, h2, h3⟩, hc, hu, hr⟩ := h
  refine ⟨⟨fun a => up (ρ a), fun π => up (c0 π), fun a => ?_, fun π => ?_, fun a π => ?_⟩,
    fun a i => ?_, fun a i hi => ?_, fun a i j l' hj hl heq => ?_⟩
  · have hx : (p : w687479) * up (ρ a) = up ((p : E) * ρ a) := by simp
    show v ((p : w687479) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h1 a).trans_eq l1.symm)).trans_eq e1
  · exact ((le _ 1).2 ((h2 π).trans_eq l1.symm)).trans_eq e1
  · have hx : v836415 (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a) =
        up (v836415 b (u a) π - c0 π * ρ a) := by simp [v836415]
    show v (v836415 (fun i => up (b i)) (fun i => up (u a i)) π - up (c0 π) * up (ρ a)) ≤ 1
    rw [hx]; exact ((le _ 1).2 ((h3 a π).trans_eq l1.symm)).trans_eq e1
  · have hx : (p : w687479) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : w687479) * up (u a i)) ≤ v (up (b i))
    rw [hx]; exact (le _ _).2 (hc a i)
  · have w860464 : l (b i) = 1 := (eq (b i) 1 (hi.trans e1.symm)).trans l1
    have hx : (p : w687479) * up (u a i) = up ((p : E) * u a i) := by simp
    show v ((p : w687479) * up (u a i)) < 1
    rw [hx]; exact ((lt _ 1).2 ((hu a i w860464).trans_eq l1.symm)).trans_eq e1
  · have hb1 : up (b i) - up (b j) = up (b i - b j) := by simp
    have hb2 : up (b i) - up (b l') = up (b i - b l') := by simp
    have heq' : l (b i - b j) = l (b i - b l') := eq _ _ (by rw [← hb1, ← hb2]; exact heq)
    have hx : (p : w687479) * (v836415 (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        v836415 (fun i => up (b i)) (fun i => up (u a i)) (i, l')) =
        up ((p : E) * (v836415 b (u a) (i, j) - v836415 b (u a) (i, l'))) := by simp [v836415]
    show v ((p : w687479) * (v836415 (fun i => up (b i)) (fun i => up (u a i)) (i, j) -
        v836415 (fun i => up (b i)) (fun i => up (u a i)) (i, l'))) < 1
    rw [hx]; exact ((lt _ 1).2 ((hr a i j l' hj hl heq').trans_eq l1.symm)).trans_eq e1

end w908363

open w908363 in
theorem w455124 : w908363 := by
  intro w459411 w027095 hE d s A ε hε
  obtain ⟨D, hD⟩ := w027095 d s
  have hε' : 0 < ε / (s * D + 1) := by positivity
  obtain ⟨Z, w019127, w512847⟩ := hE D s A (ε / (s * D + 1)) hε'
  refine ⟨Z, w019127, fun F _ _ _ hF b hb => ?_⟩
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

end w439130.w893729.v010040
