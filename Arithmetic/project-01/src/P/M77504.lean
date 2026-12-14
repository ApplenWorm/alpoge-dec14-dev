import P.M47487

noncomputable section

open Polynomial Complex

namespace w675311.w776185.w557516

section alg
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem w245040 {T T' X : A} (h : T' * X = X * T) (p : ℂ[X]) : aeval T' p * X = X * aeval T p := by
  induction p using Polynomial.induction_on with
  | C a => simp only [aeval_C]; exact Algebra.commutes a X
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial m a hm =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval T), aeval_X, aeval_X, mul_assoc, h, ← mul_assoc, hm, mul_assoc]

theorem w755921 {x y : A} (h : x + x = y + y) : x = y := by
  have h2 : (2 : ℂ) • x = (2 : ℂ) • y := by rw [two_smul, two_smul, h]
  have := congrArg (fun z => (2 : ℂ)⁻¹ • z) h2
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using this

theorem w480021 {m : ℕ} {T t : A} (hT : w409929 m T) (ht : t * t = 1) (hc : Commute T t) : w409929 (m + 1) (T + t) := by
  unfold w409929 at hT ⊢
  have e1 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (v272779 (m + 1))).comp (X + 1) =
      Lagrange.nodal (Finset.range (m + 1)) (v272779 m) * (X - C (v272779 m (m + 1))) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, ← Finset.prod_range_succ (fun i => X - C (v272779 m i)), Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    have : v272779 (m + 1) j = v272779 m j + 1 := by simp only [v272779]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_add, map_one]
    ring
  have e2 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (v272779 (m + 1))).comp (X - 1) =
      Lagrange.nodal (Finset.range (m + 1)) (v272779 m) * (X - C (v272779 (m + 1) 0)).comp (X - 1) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_range_succ', mul_comp, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have : v272779 (m + 1) (j + 1) = v272779 m j - 1 := by simp only [v272779]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_sub, map_one]
    ring
  have f1 := congrArg (aeval T) e1
  have f2 := congrArg (aeval T) e2
  rw [aeval_comp, map_mul, hT, zero_mul] at f1 f2
  simp only [map_add, map_sub, aeval_X, map_one] at f1 f2
  have g1 : (T + t) * (1 + t) = (1 + t) * (T + 1) := by
    linear_combination (norm := noncomm_ring) ht + hc.eq
  have g2 : (T + t) * (1 - t) = (1 - t) * (T - 1) := by
    linear_combination (norm := noncomm_ring) - ht - hc.eq
  have w456038 := w245040 g1 (Lagrange.nodal (Finset.range (m + 1 + 1)) (v272779 (m + 1)))
  have w475049 := w245040 g2 (Lagrange.nodal (Finset.range (m + 1 + 1)) (v272779 (m + 1)))
  rw [f1, mul_zero] at w456038
  rw [f2, mul_zero] at w475049
  apply w755921
  linear_combination (norm := noncomm_ring) w456038 + w475049

theorem w856671 {ι : Type} (t : ι → A) (ht : ∀ j, t j * t j = 1) (hc : ∀ j k, j ≠ k → Commute (t j) (t k)) (s : Finset ι) :
    w409929 s.card (∑ j ∈ s, t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w409929, Lagrange.nodal_eq, v272779]
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_comm (t i)]
    exact w480021 ih (ht i) (Commute.sum_left _ _ _ fun j hj => hc j i fun e => hi (e ▸ hj))

theorem w550926 (p q y : A) (α β : ℂ) (h1 : y * p + p * y = α • 1) (h2 : y * q + q * y = β • 1) :
    (p * q - 1) * y - y * (p * q - 1) = β • p - α • q := by
  have e1 : (y * p + p * y) * q = α • q := by rw [h1, smul_mul_assoc, one_mul]
  have e2 : p * (y * q + q * y) = β • p := by rw [h2, mul_smul_comm, mul_one]
  rw [← e1, ← e2]
  noncomm_ring

theorem w825115 {x₁ x₂ y₁ y₂ : A} (w206190 : x₁ * y₁ + y₁ * x₁ = 0) (h12 : x₁ * y₂ + y₂ * x₁ = 0) (h21 : x₂ * y₁ + y₁ * x₂ = 0)
    (w209487 : x₂ * y₂ + y₂ * x₂ = 0) (r s s' : ℂ) :
    (r • (x₁ + s • x₂)) * (r • (y₁ + s' • y₂)) + (r • (y₁ + s' • y₂)) * (r • (x₁ + s • x₂)) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
  linear_combination (norm := module) (r * r) • w206190 + (r * r * s') • h12 + (r * r * s) • h21 + (r * r * s * s') • w209487

def v231836 {n : ℕ} (j k : Fin n) : ℂ := if j = k then 1 else 0

theorem w168646 {n : ℕ} (j k : Fin n) : v231836 j k = v231836 k j := by simp only [v231836, eq_comm]

structure w661643 {n : ℕ} (a b a' b' : Fin n → A) : Prop where
  w141433 : ∀ j k, a j * a k + a k * a j = 0
  w085426 : ∀ j k, a j * b k + b k * a j = 0
  w128421 : ∀ j k, b j * b k + b k * b j = 0
  w763293 : ∀ j k, a' j * a' k + a' k * a' j = 0
  w785741 : ∀ j k, a' j * b' k + b' k * a' j = 0
  w586645 : ∀ j k, b' j * b' k + b' k * b' j = 0
  aa' : ∀ j k, a j * a' k + a' k * a j = v231836 j k • 1
  w230757 : ∀ j k, a j * b' k + b' k * a j = 0
  w057469 : ∀ j k, b j * a' k + a' k * b j = 0
  w518684 : ∀ j k, b j * b' k + b' k * b j = v231836 j k • 1

variable {n : ℕ} {a b a' b' : Fin n → A}

theorem w661643.v699322 (h : w661643 a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a k - b' k) + (a k - b' k) * (a j + s • b' j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.w141433 j k - h.w230757 j k + s • h.w230757 k j - s • h.w586645 j k

theorem w661643.w838305 (h : w661643 a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a' k - b k) + (a' k - b k) * (a j + s • b' j) = ((1 - s) * v231836 j k) • 1 := by
  have e := h.w518684 k j
  rw [w168646] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.aa' j k - h.w085426 j k + s • h.w785741 k j - s • e

theorem w661643.w223984 (h : w661643 a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a k - b' k) + (a k - b' k) * (a' j + s • b j) = ((1 - s) * v231836 j k) • 1 := by
  have e := h.aa' k j
  rw [w168646] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) e - h.w785741 j k + s • h.w085426 k j - s • h.w518684 j k

theorem w661643.v979193 (h : w661643 a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a' k - b k) + (a' k - b k) * (a' j + s • b j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.w763293 j k - h.w057469 k j + s • h.w057469 j k - s • h.w128421 j k

def v594492 (a b a' b' : Fin n → A) (k : Fin n) : A := (a k - b' k) * (a' k - b k) - 1

theorem w661643.w370229 (h : w661643 a b a' b') (s : ℂ) (j k : Fin n) :
    v594492 a b a' b' k * (a j + s • b' j) - (a j + s • b' j) * v594492 a b a' b' k = ((1 - s) * v231836 j k) • (a k - b' k) := by
  rw [v594492, w550926 _ _ _ _ _ (h.v699322 s j k) (h.w838305 s j k), zero_smul, sub_zero]

theorem w661643.v685860 (h : w661643 a b a' b') (s : ℂ) (j k : Fin n) :
    v594492 a b a' b' k * (a' j + s • b j) - (a' j + s • b j) * v594492 a b a' b' k = -(((1 - s) * v231836 j k) • (a' k - b k)) := by
  rw [v594492, w550926 _ _ _ _ _ (h.w223984 s j k) (h.v979193 s j k), zero_smul, zero_sub]

theorem w661643.w138478 (h : w661643 a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, v594492 a b a' b' k) * (a j + s • b' j) - (a j + s • b' j) * ∑ k, v594492 a b a' b' k = (1 - s) • (a j - b' j) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.w370229 s j k]
  simp [v231836]

theorem w661643.w568236 (h : w661643 a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, v594492 a b a' b' k) * (a' j + s • b j) - (a' j + s • b j) * ∑ k, v594492 a b a' b' k = -((1 - s) • (a' j - b j)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.v685860 s j k]
  simp [v231836]

theorem w661643.w779923 (h : w661643 a b a' b') : w409929 n (∑ k, v594492 a b a' b' k) := by
  have := w856671 (v594492 a b a' b') (fun j => ?_) (fun j k hjk => ?_) Finset.univ
  · simpa only [Finset.card_univ, Fintype.card_fin] using this
  · have e1 := h.v699322 (-1) j j
    have e2 := h.w838305 (-1) j j
    have w694113 : ((1 - -1) * v231836 j j : ℂ) • (1 : A) = 1 + 1 := by
      rw [v231836, if_pos rfl, mul_one, sub_neg_eq_add, add_smul, one_smul]
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at e1 e2
    rw [w694113] at e2
    rw [zero_smul] at e1
    have w033666 : (a j - b' j) * (a j - b' j) = 0 := w755921 (by rw [e1, add_zero])
    unfold v594492
    generalize a j - b' j = p at *
    generalize a' j - b j = q at *
    linear_combination (norm := noncomm_ring) p * e2 * q - w033666 * q * q
  · have e1 := h.w370229 (-1) k j
    have e2 := h.v685860 (-1) k j
    rw [neg_smul, one_smul, ← sub_eq_add_neg, v231836, if_neg hjk.symm, mul_zero, zero_smul] at e1 e2
    rw [neg_zero] at e2
    have c1 : Commute (v594492 a b a' b' j) (a k - b' k) := sub_eq_zero.1 e1
    have c2 : Commute (v594492 a b a' b' j) (a' k - b k) := sub_eq_zero.1 e2
    exact (c1.mul_right c2).sub_right (Commute.one_right _)

theorem w661643.w524161 (hP : w580170) (h : w661643 a b a' b') (j : Fin n) (σ : A) (hσ : σ = v458770 n (∑ k, v594492 a b a' b' k)) :
    σ * a j = b' j * σ ∧ σ * b' j = a j * σ ∧ σ * a' j = b j * σ ∧ σ * b j = a' j * σ := by
  obtain ⟨p1, -, w042049, -⟩ := hP A n (∑ k, v594492 a b a' b' k)
  obtain ⟨-, -, -, -, -, -, w087246, w105579, -⟩ := w042049 h.w779923
  have e1 := h.w138478 1 j
  have e2 := h.w568236 1 j
  have w694113 := h.w138478 (-1) j
  have w033666 := h.w568236 (-1) j
  rw [one_smul, sub_self, zero_smul] at e1 e2
  rw [neg_zero] at e2
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_neg_eq_add, one_add_one_eq_two] at w694113 w033666
  rw [← neg_smul] at w033666
  have f1 := (p1 _ _ (sub_eq_zero.1 e1)).2
  have f2 := (p1 _ _ (sub_eq_zero.1 e2)).2
  have w207706 := (w105579 _ w694113).2.2
  have w816711 := (w087246 _ w033666).2.2
  rw [← hσ] at f1 f2 w207706 w816711
  refine ⟨w755921 ?_, w755921 ?_, w755921 ?_, w755921 ?_⟩
  · linear_combination (norm := noncomm_ring) f1 + w207706
  · linear_combination (norm := noncomm_ring) f1 - w207706
  · linear_combination (norm := noncomm_ring) f2 + w816711
  · linear_combination (norm := noncomm_ring) f2 - w816711

theorem w348711 (hP : w580170) {L Λ h N : A} (hs : w880977 L Λ h) (c1 : Commute N L) (c2 : Commute N Λ)
    (hg : w409929 n (N + I • (L - Λ))) : v458770 n (N + I • (L - Λ)) * Λ = -(L * v458770 n (N + I • (L - Λ))) := by
  obtain ⟨p1, -, w042049, -⟩ := hP A n (N + I • (L - Λ))
  obtain ⟨-, -, -, -, -, -, w087246, w105579, -⟩ := w042049 hg
  have w915672 : Commute N h := hs.w921594 ▸ (c1.mul_right c2).sub_right (c2.mul_right c1)
  have r1 := hs.w921594
  have r2 : h * L - L * h = (2 : ℂ) • L := hs.hL
  have w080042 : h * Λ - Λ * h = (-2 : ℂ) • Λ := hs.hΛ
  have hI : (I * I) • (L + Λ) = -(L + Λ) := by rw [I_mul_I, neg_smul, one_smul]
  have e0 : (N + I • (L - Λ)) * (L - Λ) = (L - Λ) * (N + I • (L - Λ)) :=
    ((c1.sub_right c2).add_left ((Commute.refl _).smul_left I)).eq
  have e1 : w654877 (N + I • (L - Λ)) (L + Λ + I • h) 2 := by
    unfold w654877
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq + I • w915672.eq + (2 * I) • r1 - (I * I) • r2 + (I * I) • w080042 - (2 : ℂ) • hI
  have e2 : w654877 (N + I • (L - Λ)) (L + Λ - I • h) (-2) := by
    unfold w654877
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq - I • w915672.eq + (2 * I) • r1 + (I * I) • r2 - (I * I) • w080042 + (2 : ℂ) • hI
  have w085608 := (p1 _ _ e0).2
  have f1 := (w105579 _ e1).2.2
  have f2 := (w087246 _ e2).2.2
  generalize v458770 n (N + I • (L - Λ)) = σ at *
  generalize I • h = h' at *
  refine w755921 (w755921 ?_)
  linear_combination (norm := noncomm_ring) f1 + f2 - w085608 - w085608

end alg

theorem w459907 {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] (x x' : ι → V →L[ℂ] V)
    (H : V → V →L[ℂ] ℂ) (hxx : ∀ i k, x i * x k + x k * x i = 0) (hd : ∀ i, x i * x' i + x' i * x i = 1)
    (ho : ∀ i k, i ≠ k → x i * x' k + x' k * x i = 0)
    (h1 : ∀ i u v, H (x i u) v = H u (x' i v)) (h2 : ∀ i u v, H (x' i u) v = H u (x i v))
    (h0 : ∀ u, u ≠ 0 → (∀ i, x i u = 0) → 0 < (H u u).re) (u : V) (hu : u ≠ 0) : 0 < (H u u).re := by
  classical
  suffices key : ∀ s : Finset ι, ∀ u, u ≠ 0 → (∀ i, i ∉ s → x i u = 0) → 0 < (H u u).re from
    key Finset.univ u hu fun i hi => absurd (Finset.mem_univ i) hi
  have sq : ∀ i v, x i (x i v) = 0 := fun i v => by
    have : x i * x i = 0 := w755921 (by rw [hxx, add_zero])
    exact congrArg (fun f : V →L[ℂ] V => f v) this
  have dec : ∀ i v, x i (x' i v) + x' i (x i v) = v := fun i v => congrArg (fun f : V →L[ℂ] V => f v) (hd i)
  have w456038 : ∀ i k v, x k v = 0 → x k (x i v) = 0 := fun i k v w573381 => by
    have : x k (x i v) + x i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (hxx k i)
    rwa [w573381, map_zero, add_zero] at this
  have w475049 : ∀ i k v, k ≠ i → x k v = 0 → x k (x' i v) = 0 := fun i k v hk w573381 => by
    have : x k (x' i v) + x' i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (ho k i hk)
    rwa [w573381, map_zero, add_zero] at this
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun u hu h => h0 u hu fun i => h i (Finset.notMem_empty i)
  | insert i s hi ih =>
    intro u hu h
    have ih' : ∀ u, (∀ i, i ∉ s → x i u = 0) → 0 ≤ (H u u).re := fun u h => by
      by_cases e : u = 0
      · rw [e, map_zero, zero_re]
      · exact (ih u e h).le
    have m1 : ∀ k, k ∉ s → x k (x i u) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact w456038 _ _ _ (h k (by simp [e, hk]))
    have w066881 : ∀ k, k ∉ s → x k (x i (x' i u)) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact w456038 _ _ _ (w475049 _ _ _ e (h k (by simp [e, hk])))
    have e : H u u = H (x i (x' i u)) (x i (x' i u)) + H (x i u) (x i u) := by
      have : x i (x' i (x i (x' i u))) = x i (x' i u) := by
        have := dec i (x i (x' i u))
        rwa [sq, map_zero, add_zero] at this
      rw [h1, h2, this, h1, ← map_add, dec]
    rw [e, add_re]
    by_cases z : x i u = 0
    · have : x i (x' i u) ≠ 0 := by
        have := dec i u
        rw [z, map_zero, add_zero] at this
        rwa [this]
      exact add_pos_of_pos_of_nonneg (ih _ this w066881) (ih' _ m1)
    · exact add_pos_of_nonneg_of_pos (ih' _ w066881) (ih _ z m1)

end w675311.w776185.w557516
