import P.M57821

namespace w439130.E.w541061
open w357961
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

theorem w762568 (h1 : w746893) (h2 : w116612) (h3 : w319977) (h4 : w667266) (h5 : w814446)
    (w911673 : w708331) (h7 : w008461) (w376869 : w714845) : w439130.E.w248621 := by
  intro w406886 FP hD hP T hT hτ
  have hk : 1 ≤ T.k := hT.card.2.2
  have w963490 : T.k + 1 ≤ 20 * T.k ^ 4 := (h7 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, w211589, hsN, w515400, hs⟩ := hD T.dep T.n (20 * T.k ^ 4) hT.ne hT.dep (by have := hT.card.1; omega)
    (by have := hT.card.2.1; omega)
  obtain ⟨-, w815056, w106705, hmN⟩ := h7 T.k (w406886 (20 * T.k ^ 4)) (2 * T.k * w406886 (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN w515400
  intro J w513829 M hM w354958
  have hJ1 : ((FP (2 * T.k * w406886 (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := w513829
  have w632629 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have w426712 : w439130.v023688 M ≤ ((2 * T.k * w406886 (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w815056) w632629)
  obtain ⟨q, hq, w780477, w423175, hy⟩ := hP T s (2 * T.k * w406886 (20 * T.k ^ 4)) hT hτ w815056 w106705 w211589 hsN hmN J hJ1 M hM w426712
  have w281186 : 0 < J := h3 q J hq w632629 w423175
  refine ⟨q, hq, w780477, w423175, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, hR⟩ := hy y e hV
  obtain ⟨w844260, w360284, hkp, w749022⟩ :=
    w376869 T.k (w406886 (20 * T.k ^ 4)) (2 * T.k * w406886 (20 * T.k ^ 4)) p s.N σ hk rfl w515400 hsN w934649 w205544
  refine ⟨p, hp, s.N * σ, w062196, hkp, w844260, w360284, fun y' hy' => ?_⟩
  obtain ⟨w308160, w675730⟩ := hs p W ζ σ E y' w169809 hU w749022 w205544
  have w845738 := hR y' hy'
  have w350140 := h2 T _ J q y e hT w281186 hV
  intro r hr
  obtain ⟨hS, hK, w241465, w528902, w369475, hlen, w618899⟩ := h1 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w439130.v023688 (y r.z f.ϖ) / J * f.g ∧ w439130.v023688 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have w860464 := w350140 r hr f hf
    have h2' := w618899 f hf
    refine ⟨mul_nonneg w860464.1 h2'.1, ?_⟩
    have := mul_le_mul w860464.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨w819175, hC⟩ := h5 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have w032394 := w911673 T.k (w406886 (20 * T.k ^ 4)) (2 * T.k * w406886 (20 * T.k ^ 4)) _ r.γ _ hk rfl w308160 w819175 hC w528902 w369475
  have w418078 : 0 < G.w845683 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (w406886 (20 * T.k ^ 4) : ℝ) * G.w845683 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have w735657 : w756867 r.S = 1 := rfl
  have ht := h4 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g)
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' f.P))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w439130.w726233 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => w439130.w726233 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (r.K T.o)))
    (w439130.w726233 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.w845683 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * w406886 (20 * T.k ^ 4) : ℕ) : ℝ)) w418078 (by positivity) (fun f hf => (hc f hf).1)
    (w675730 _ _ hS hK (by rw [w735657]; omega))
    (fun f hf => ⟨w675730 _ _ hS (w618899 f hf).2.2.1 (by have := (w618899 f hf).2.2.2.1; rw [w735657]; omega),
      w675730 _ _ hS (w618899 f hf).2.2.2.2 (by rw [w735657]; show 1 + 1 ≤ _; omega)⟩)
    (w845738 r hr)
  exact ht.trans (add_le_add le_rfl w032394)

end w439130.E.w541061
