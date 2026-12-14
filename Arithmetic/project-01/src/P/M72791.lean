import P.M62199
import P.M12959

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185

namespace w675311.w776185

namespace w108747

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)

theorem w444036 (X Y : E n →L[ℝ] E n) : G.w107538 (X - Y) = G.w107538 X - G.w107538 Y := by
  unfold w451715.w107538
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, map_sub, map_sub, sub_mul, sub_mul]
  abel

theorem w570667 : ∃ C > (0 : ℝ), ∀ X : E n →L[ℝ] E n, ‖G.w107538 X‖ ≤ C * ‖X‖ := by
  obtain ⟨c, hc, he⟩ : ∃ c, 0 < c ∧ ∀ ξ : E n →L[ℝ] ℂ, ‖G.e ξ‖ ≤ c * ‖ξ‖ := G.e.bound
  refine ⟨∑ j, (c * ‖w833574 j‖ * ‖G.a' j‖ + c * ‖w391106 (w833574 j)‖ * ‖G.b' j‖) + 1, by positivity, fun X => ?_⟩
  have key : ∀ (ξ : E n →L[ℝ] ℂ) (T : V →L[ℂ] V), ‖G.e (ξ ∘L X) * T‖ ≤ c * ‖ξ‖ * ‖T‖ * ‖X‖ := by
    intro ξ T
    calc ‖G.e (ξ ∘L X) * T‖ ≤ ‖G.e (ξ ∘L X)‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ c * (‖ξ‖ * ‖X‖) * ‖T‖ := mul_le_mul_of_nonneg_right ((he _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ξ X) hc.le)) (norm_nonneg _)
      _ = c * ‖ξ‖ * ‖T‖ * ‖X‖ := by ring
  calc ‖G.w107538 X‖ ≤ ∑ j, (c * ‖w833574 j‖ * ‖G.a' j‖ + c * ‖w391106 (w833574 j)‖ * ‖G.b' j‖) * ‖X‖ := by
        unfold w451715.w107538
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_)
        rw [add_mul]
        exact add_le_add (key _ _) (key _ _)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

theorem w722476 {Z₀ Z : w990568 n} (K₀ : v827334 G Z₀) (K : v827334 G Z) (X₁ X₂ : K₀.S →L[ℂ] K₀.S) (e : K.S →L[ℂ] K₀.S)
    (e' : K₀.S →L[ℂ] K.S) (Y₁ Y₂ : K.S →L[ℂ] K.S) (u : K₀.S) (c : w289150 n Z₀.M) (y : E n) :
    G.rep (K₀.ι ((X₁ - X₂ - (2 : ℂ) • v978183 e e' (Y₁ + Y₂)) u)) c y = G.rep (K₀.ι (X₁ u)) c y - G.rep (K₀.ι (X₂ u)) c y -
      (2 : ℂ) • (G.rep (K₀.ι (v978183 e e' Y₁ u)) c y + G.rep (K₀.ι (v978183 e e' Y₂ u)) c y) := by
  simp only [w451715.rep, v978183, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_sub, map_add, map_smul, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply]

variable [FiniteDimensional ℂ V]

theorem conj (h2 : w306521) (h3 : w451153) {A P : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (X : E n →L[ℝ] E n) : G.Γ A * G.w107538 X * G.Γ P = G.w107538 (P * X * A) := by
  have h0 : X * A = A * (P * X * A) := by rw [← mul_assoc, ← mul_assoc, hr, one_mul]
  have h1 : G.Γ A * G.w107538 X = G.w107538 (P * X * A) * G.Γ A := ((h3 n V G).2.2.2.1 A X (P * X * A) h0).1
  have h4 : G.Γ (P * A) = G.Γ A * G.Γ P := (h2 n V G).2.1 P A
  have h5 : G.Γ 1 = 1 := (h2 n V G).1
  rw [h1, mul_assoc, ← h4, hl, h5, mul_one]

theorem v779970 (h2 : w306521) (h3 : w451153) {A P A' P' X M : E n →L[ℝ] E n} (hl : P * A = 1) (hr : A * P = 1)
    (hl' : P' * A' = 1) (hr' : A' * P' = 1) (hX : v034485 X = v034485 M) (w : V) :
    (G.Γ A * G.N * G.Γ P) w - (G.Γ A' * G.N * G.Γ P') w -
      (2 : ℂ) • ((G.Γ A' * G.w076561 M * G.Γ P') w + (G.Γ A' * G.w128196 M * G.Γ P') w) =
      (-I) • G.w107538 (P * w473444 n * A - P' * w473444 n * A' - P' * (w473444 n * X - X * w473444 n) * A') w := by
  have hN : G.N = (-I) • G.w107538 (w473444 n) := (h3 n V G).2.2.2.2.1
  have hk : G.w076561 M = G.w076561 X := by unfold w451715.w076561; rw [hX]
  have hk' : G.w128196 M = G.w128196 X := by unfold w451715.w128196; rw [hX]
  have h5 : (-I) • G.w107538 (w473444 n * X - X * w473444 n) = (2 : ℂ) • (G.w076561 X + G.w128196 X) :=
    ((h3 n V G).2.2.2.2.2.2.2.2.2.2.2.2 X).2.2
  have w802905 : G.Γ A * G.N * G.Γ P = (-I) • G.w107538 (P * w473444 n * A) := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl hr]
  have w538570 : G.Γ A' * G.N * G.Γ P' = (-I) • G.w107538 (P' * w473444 n * A') := by
    rw [hN, mul_smul_comm, smul_mul_assoc, conj G h2 h3 hl' hr']
  have w179563 : (2 : ℂ) • (G.Γ A' * G.w076561 X * G.Γ P' + G.Γ A' * G.w128196 X * G.Γ P') =
      (-I) • G.w107538 (P' * (w473444 n * X - X * w473444 n) * A') := by
    rw [← conj G h2 h3 hl' hr', ← smul_mul_assoc (-I), ← mul_smul_comm (-I), h5, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul]
  have w413218 : (2 : ℂ) • ((G.Γ A' * G.w076561 X * G.Γ P') w + (G.Γ A' * G.w128196 X * G.Γ P') w) =
      (-I) • G.w107538 (P' * (w473444 n * X - X * w473444 n) * A') w := congrArg (fun T : V →L[ℂ] V => T w) w179563
  rw [hk, hk', w413218, w802905, w538570, w444036, w444036]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_sub]

variable {G}

theorem w094863 (h : w623878) {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] {O : Set B}
    {Z : B → w990568 n} {Z₀ : w990568 n} {Φ : ∀ t : O, Z₀.M ≃ₜ (Z t).M} {μ : ∀ t, B → (Z t).M → E n →L[ℝ] E n}
    {𝓢 : Set (∀ t, (Z t).M → ℂ)} {D : Set (E n × B)} {c₀ : w289150 n Z₀.M} {c : ∀ t : O, w289150 n (Z t).M}
    {φ : E n × B → E n} (hm : w111623 O Z Z₀ Φ μ 𝓢) (hl : v547350 O Z Z₀ Φ μ 𝓢 D c₀ c φ) {K₀ : v827334 G Z₀}
    {K : ∀ t, v827334 G (Z t)} {e : ∀ t, (K t).S →L[ℂ] K₀.S} {e' : ∀ t, K₀.S →L[ℂ] (K t).S}
    (hp : ∀ t : O, w714790 K₀ (K t) (Φ t) (e t) ∧ w714790 (K t) K₀ (Φ t).symm (e' t)) (t : B) (ht : t ∈ O) (y : E n)
    (hy : (y, t) ∈ D) : ∃ P : E n →L[ℝ] E n, P * fderiv ℝ (fun y' => φ (y', t)) y = 1 ∧
      fderiv ℝ (fun y' => φ (y', t)) y * P = 1 ∧ φ (y, t) ∈ (c ⟨t, ht⟩).target ∧
      ∀ X a, (K t).w140551 X a → ∀ u, G.rep (K₀.ι (v978183 (e t) (e' t) X u)) c₀ y =
        (G.Γ (fderiv ℝ (fun y' => φ (y', t)) y) * G.w745287 a (c ⟨t, ht⟩) (φ (y, t)) * G.Γ P) (G.rep (K₀.ι u) c₀ y) := by
  have w500833 : y ∈ c₀.target := (hl.sub hy).1
  have hx : c₀.symm y ∈ c₀.source := c₀.map_target w500833
  have hxy : c₀ (c₀.symm y) = y := c₀.right_inv w500833
  have hs : Φ ⟨t, ht⟩ (c₀.symm y) ∈ (c ⟨t, ht⟩).source := (hl.eq ⟨t, ht⟩ y hy).1
  have hφ : c ⟨t, ht⟩ (Φ ⟨t, ht⟩ (c₀.symm y)) = φ (y, t) := (hl.eq ⟨t, ht⟩ y hy).2
  have hd : w826695 (Φ ⟨t, ht⟩) := (h.w844658 n Z₀ B O Z Φ μ 𝓢 hm ⟨t, ht⟩).1
  have s0 : w091285 c₀ := ((h.D1 n Z₀).1 c₀ hl.w069869).1
  have st : w091285 (c ⟨t, ht⟩) := ((h.D1 n (Z t)).1 (c ⟨t, ht⟩) (hl.w499379 ⟨t, ht⟩)).1
  have w582664 : w091285 (v037707 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) := ((h.w047994 n Z₀ (Z t) (Φ ⟨t, ht⟩)).1 hd).2 _ st
  have hxb : c₀.symm y ∈ (v037707 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)).source := by
    unfold v037707
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, hs⟩
  have hb : v037707 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩) (c₀.symm y) = φ (y, t) := hφ
  have hA : v159054 c₀ (v037707 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) y = fderiv ℝ (fun y' => φ (y', t)) y := by
    unfold v159054
    apply Filter.EventuallyEq.fderiv_eq
    have h1 : ∀ᶠ y' in 𝓝 y, (y', t) ∈ D :=
      (Continuous.prodMk_left t).continuousAt.eventually (hl.isOpen.mem_nhds hy)
    filter_upwards [h1] with y' hy'
    exact (hl.eq ⟨t, ht⟩ y' hy').2
  have l1 := ((h.D1 n Z₀).2.2.2.1 c₀ _ s0 w582664 _ ⟨hx, hxb⟩).2.2.2.2.1
  have w079641 := ((h.D1 n Z₀).2.2.2.1 _ c₀ w582664 s0 _ ⟨hxb, hx⟩).2.2.2.2.1
  rw [hxy, hA, hb] at l1 w079641
  refine ⟨v159054 (v037707 (Φ ⟨t, ht⟩) (c ⟨t, ht⟩)) c₀ (φ (y, t)), l1, w079641, hφ ▸ (c ⟨t, ht⟩).map_source hs, fun X a ha u => ?_⟩
  have h1 := (h.w645496 n V G (Z (⟨t, ht⟩ : O)) (K (⟨t, ht⟩ : O)) Z₀ K₀ (Φ ⟨t, ht⟩) hd (e t) (e' t) (hp ⟨t, ht⟩).1
    (hp ⟨t, ht⟩).2).2 X a ha (c ⟨t, ht⟩) c₀ st s0 _ hx hs u
  rw [hxy, hA, hφ] at h1
  exact h1

end w108747

theorem w186981 : w623878 → w357411 := by
  intro h n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' hm hp s hs
  refine isLittleO_norm_right.1 ?_
  refine ((h.w119529 n V G Z₀ K₀).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) (fun _ => norm_nonneg _)).1 _ fun x => ?_
  obtain ⟨D, c₀, c, φ, hl, hx, hD⟩ := hm.loc x s hs
  refine ⟨c₀, ((h.D1 n Z₀).1 c₀ hl.w069869).1, hx, fun ε hε => ?_⟩
  obtain ⟨C, hC, w197245⟩ := w108747.w570667 G
  obtain ⟨hA, hA'⟩ := h.w105420 n B D φ hl.isOpen hl.smooth hl.holo
  have hu : ∀ q ∈ D, IsUnit ((fun q : E n × B => fderiv ℝ (fun y => φ (y, q.2)) q.1) q) := by
    intro q hq
    obtain ⟨P, h1, h2, -⟩ := w108747.w094863 h hm hl hp q.2 (hl.sub hq).2 q.1 hq
    exact ⟨⟨_, P, h2, h1⟩, rfl⟩
  filter_upwards [w273247.w515402 hl.isOpen hA hu (w473444 n) hD (div_pos hε hC)] with q hq u
  obtain ⟨y, t⟩ := q
  obtain ⟨w094685, w423175, hq3⟩ := hq
  have ht : t ∈ O := (hl.sub w094685).2
  obtain ⟨P, p1, p2, w462405, hP⟩ := w108747.w094863 h hm hl hp t ht y w094685
  obtain ⟨P', p1', p2', hPs, hP'⟩ := w108747.w094863 h hm hl hp s hs y w423175
  obtain ⟨X, hX1, hX2⟩ := hl.w219778 ⟨s, hs⟩ y (t - s) w423175
  have hb : ‖P * w473444 n * fderiv ℝ (fun y' => φ (y', t)) y - P' * w473444 n * fderiv ℝ (fun y' => φ (y', s)) y -
      P' * (w473444 n * X - X * w473444 n) * fderiv ℝ (fun y' => φ (y', s)) y‖ ≤ ε / C * ‖t - s‖ :=
    hq3 P P' X p1 p1' (hX2.trans ((hA' (y, s) w423175).2 (t - s)).2.symm)
  have w466947 : ∀ r, (K r).w140551 (K r).P.N fun _ => G.N := fun r =>
    (h.w655658 n V G (Z r) (K r)).1 _ ((h.w033410 n V G (Z r)).2.2.2.1 _ List.mem_cons_self)
  have w219224 := h.K1 n V G (Z s) (K s) (μ s (t - s)) ((h.w844658 n Z₀ B O Z Φ μ 𝓢 hm ⟨s, hs⟩).2.1 _)
  have d1 := (h.w033410 n V G (Z t)).2.2.1 _ (hl.w499379 ⟨t, ht⟩) _ w462405
  have d2 := (h.w033410 n V G (Z s)).2.2.1 _ (hl.w499379 ⟨s, hs⟩) _ hPs
  have e1 := hP _ _ (w466947 t) u
  have e2 := hP' _ _ (w466947 s) u
  have w694113 := hP' _ _ w219224.1 u
  have w033666 := hP' _ _ w219224.2.1 u
  rw [d1.2.2.1] at e1
  rw [d2.2.2.1] at e2
  rw [(d2.2.2.2.2.2.2.1 _).1] at w694113
  rw [(d2.2.2.2.2.2.2.1 _).2] at w033666
  have key := w108747.w722476 G K₀ (K s) (v978183 (e t) (e' t) (K t).P.N) (v978183 (e s) (e' s) (K s).P.N) (e s) (e' s)
    ((K s).w076561 (μ s (t - s))) ((K s).w128196 (μ s (t - s))) u c₀ y
  rw [e1, e2, w694113, w033666] at key
  have w415429 := key.trans (w108747.v779970 G h.G2 h.w792351 p1 p2 p1' p2' hX1 _)
  refine (congrArg norm w415429).le.trans ?_
  rw [norm_smul, norm_neg, norm_I, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ((w197245 _).trans ?_) (norm_nonneg _))
  calc C * _ ≤ C * (ε / C * ‖t - s‖) := mul_le_mul_of_nonneg_left hb hC.le
    _ = ε * ‖t - s‖ := by field_simp

end w675311.w776185
