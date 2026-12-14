import P.M63483
import P.M59499

noncomputable section
namespace w439130.v274497
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.One w439130.w906888 w439130.w906888.w487073
open w351061 (ht)

namespace w151413

theorem w552000 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w186525 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤ v319926 c := by
  unfold v319926
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => w552000 (c k)]

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : w439130.V.w618655.v992012 g P) (hg : g ≤ g') :
    w439130.V.w618655.v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w666759 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : v963597 σ r} {g g' : ℕ} (h : 𝓛.v074912 g)
    (hg : g ≤ g') : 𝓛.v074912 g' :=
  ⟨h.1.trans hg, fun i => w586498 (h.2.1 i) hg, fun i => w586498 (h.2.2 i) hg⟩

theorem w652693 {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : w739731 e r t) (he : e ≤ e') (hr : r ≤ r') : w739731 e' r' t := by
  obtain ⟨H, hH, w795580, hc, w000881⟩ := h
  exact ⟨H, hH, w795580.trans he, fun α => (hc α).trans hr, w000881⟩

theorem w074189 {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ} {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : w739731 e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [w351061.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem w249521 {k : Type} [Field k] {d : ℕ} {𝓛 : v963597 (Fin d) 0} {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (w573381 : w397901 𝓛 c a v) : LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w573381.1, Pi.zero_apply] at h0
  simpa using h0

theorem w152924 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (w632629 : 0 ≤ J) (w573381 : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have w671926 : 0 ≤ A := le_trans (div_nonneg w632629 (by positivity)) w573381
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left w671926 hs1
  have w117673 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have w579527 : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem w184385 {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (w220495 : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C) (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (w513829 : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have w439582 : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have w646646 : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have w234689 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := Finset.sum_le_sum fun i _ => w220495 i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right w439582 w646646
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem w660321 {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (w513829 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast w695770 hG
  push_cast at h1 w513829
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := w513829

theorem w994591 {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (w513829 : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast w359505 Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end w151413

theorem w653428 : w678471 := by
  intro w862524 w204204 w703352 w180920 w384468 w618489 w121071 w350212 w961347 k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize w659003 hs hL w677666
    w513829
  have w312752 : 6 ≤ w006416 d := w151413.w622896 d
  have w742565 : 16 * d ^ 2 ≤ w006416 d := w151413.w838026 d
  have w006444 : 4 * (n + 2) * w006416 d ≤ w476793 d n L := (w151413.w239210 d n L).2
  have hS0 : 0 ≤ w067547 (2 ^ 2 ^ w476793 d n L) k := le_trans zero_le_one ((w862524 k).2 _).1
  obtain ⟨w112325, hJ1⟩ := w151413.w994591 (w151413.w186525 c) hS0 w513829
  have w632629 : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, w913974 k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact w151413.w074189 (t := w913974 k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg w632629 (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, w573381⟩ := w703352 k d 𝓛 c _ w659003
  obtain ⟨N, ξ, hN, hξ, w169087⟩ := w350212 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (w006416 d) := le_max_left _ _
  have hg2 : w006416 d ≤ max (2 ^ 2 ^ L) (w006416 d) := le_max_right _ _
  have hsize' := w151413.w666759 hsize hg1
  rcases w180920 d k d _ N 𝓛 c _ v ξ le_rfl hsize' w659003 w573381 fun i => w151413.w586498 (hξ i) hg2 with
    hrel | w833760
  ·
    have w378092 := w151413.w958955 w204204 d n L
    exact w151413.w652693 hrel w378092
      (w151413.w660321 w378092 (by linarith [w151413.w186525 c]) hS0 w513829)
  have hG := w169087 k F x₀ 𝓛.s v hd hx0 hx1 (w151413.w249521 w573381) w833760
  obtain ⟨r, w172253, c', x, V, A, f, hr, hsr, w845553, w353434, hc', w552858, w326316, hxf, hxP⟩ :=
    w384468 k d _ (w006416 d) N 𝓛 c _ v ξ (by omega) hg2 hsize' w659003 w573381 hξ hz
  have w413845 : 2 * ((n : ℝ) + 2) * (w006416 d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * w006416 d : ℕ) : ℝ) ≤ (w476793 d n L : ℝ) := by exact_mod_cast w006444
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (w006416 d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * w481695 x₀ - w006416 d :=
    w151413.w152924 hs w632629 w677666 w413845
  have hG' : w360535 x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine w121071 k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (w913974 k d x₀) (ξ i) ≠ 0} => aeval (w913974 k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (w913974 k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (w913974 k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have w220495 : ∀ l, ht (x l) ≤ (w006416 d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + w006416 d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (w618489 k F d x₀ hd).2 _ P hP
  have w223204 : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * w006416 d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := w151413.w184385 _ w220495 hcard w312752 w742565 hJ1
  have w234689 : 2 * w006416 d ≤ w006416 d ^ 3 := by
    have e : w006416 d ^ 3 = w006416 d * w006416 d * w006416 d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul w312752 w312752))
  have hrel := w961347 k (w006416 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r w172253 c' x V A (ht x₀) (by omega)
    (w151413.w136259 d n L hL) hs hr (by omega) w845553
    (w151413.w666759 w353434 (w151413.w431118 d L)) w552858 (by rw [hc']; exact w513829) hsum hG'
  rw [w326316] at hrel
  exact hrel

end w439130.v274497
