module

public import P.M83999

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w668215
variable {P : Type}

theorem w624310 (p q : v297605) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem w809846 (p q z : v297605) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [w624310, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem w455077 (s t : ℝ) : dist (!₂[s, 0] : v297605) !₂[t, 0] = |s - t| := by
  refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
  simp [w624310]

theorem v822868 (p q : v297605) {r : ℝ} (hr : 0 ≤ r) : dist p ((1 - r) • p + r • q) = r * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hr dist_nonneg) two_ne_zero).1 ?_
  rw [dist_comm, w809846, dist_self, dist_comm q p]
  ring

theorem v660279 (p q : v297605) {r : ℝ} (hr : r ≤ 1) : dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg (sub_nonneg.2 hr) dist_nonneg) two_ne_zero).1 ?_
  rw [w809846, dist_self]
  ring

def w514807 (F : v412880 P) (γ : ℝ → P) (x : P) (X : v297605) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem w176920 (F : v412880 P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : v297605}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ) (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    w514807 F γ x X := fun t => by
  refine (pow_left_inj₀ (F.w147118 ..) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  have w965006 : |t - (2 * s - t)| = 2 * |t - s| := by
    rw [show t - (2 * s - t) = 2 * (t - s) by ring, abs_mul, abs_two]
  have w621878 := F.v990159 (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2) (by norm_num)
    (by rw [hγ, hγ, w965006]; ring)
    (by rw [hγ, hγ, w965006, show s - (2 * s - t) = t - s by ring]; ring) x
  have w339905 := hle (2 * s - t)
  rw [F.v866139 (γ s), F.v866139 (γ t), F.v866139 (γ _) x, hs, hγ, sq_abs] at w621878
  simp only [w624310, Matrix.cons_val_zero, Matrix.cons_val_one] at w621878 w339905 ⊢
  linarith

variable (G : w615083 P) {γ : ℝ → P}

theorem w514807.w281695 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : v297605} (hq : w514807 G.tov412880 γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    w514807 G.tov412880 γ (G.w281695 (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine w176920 _ hγ (fun t => ?_) s ?_
  · have := w339728 G (γ s) q hl (γ t)
    rwa [hγ, hq, G.v866139 (γ s) q, hq, ← w455077, dist_comm Q !₂[s, 0], ← w809846] at this
  · rw [G.v866139, w087353 G _ _ hl, G.v866139, hq, dist_comm _ !₂[s, 0], dist_comm _ !₂[s, 0],
      v822868 _ _ hl.1]

theorem w514807.w826266 {F : v412880 P} {x y : P} {X Y : v297605} (hx : w514807 F γ x X) (hy : w514807 F γ y Y) (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  have hz : F.d x (γ (X 0)) = 0 := by rw [hx, ← hX, dist_self]
  rw [w583735 F hz, F.v866139, hy, ← hX, dist_comm]

theorem w514807.v591684 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : v297605} (hx : w514807 G.tov412880 γ x X)
    (hy : w514807 G.tov412880 γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with hX | hX
  · exact (hx.w826266 hy hX.symm).ge
  rcases hY.eq_or_lt with hY | hY
  · rw [dist_comm, G.v866139]; exact (hy.w826266 hx hY.symm).ge
  obtain ⟨σ, h0, h1, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, by rw [div_lt_one (by positivity)]; linarith, by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have w168253 : (1 - σ) • X + σ • !₂[u, 0] = (1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : v297605) := by
    ext i; fin_cases i <;> simp [hσ, hu]
  have hσ1 : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.le, h1.le⟩
  have hσ2 : 1 - σ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have c0 := w339728 G x (γ u) hσ1 (G.w281695 y (γ 0) (1 - σ))
  have c1 := mul_le_mul_of_nonneg_left (w339728 G y (γ 0) hσ2 x) hσ2.1
  have c2 := mul_le_mul_of_nonneg_left (w339728 G y (γ 0) hσ2 (γ u)) h0.le
  rw [G.v866139 x (G.w281695 ..), G.v866139 (γ u), hx] at c0
  rw [G.v866139 (γ 0), hx, hy, G.v866139 y x] at c1
  rw [hy, hy, hγ, ← w455077] at c2
  have e0 := w809846 X !₂[u, 0] ((1 - (1 - σ)) • Y + (1 - σ) • (!₂[0, 0] : v297605)) σ
  rw [w168253, dist_self, dist_comm X, dist_comm !₂[u, 0], w809846, w809846, dist_comm Y X, dist_comm _ X] at e0
  have w799057 : 0 ≤ (1 - σ) * σ * (G.d x y ^ 2 - dist X Y ^ 2) := by
    have := sq_nonneg (G.d (G.w281695 x (γ u) σ) (G.w281695 y (γ 0) (1 - σ)))
    linarith
  have hsq := sub_nonneg.1 (nonneg_of_mul_nonneg_right w799057 (mul_pos (sub_pos.2 h1) h0))
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.w147118 ..) two_ne_zero).1 hsq

theorem w321806 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : v297605} (hQ : 0 ≤ Q 1)
    (hq : w514807 G.tov412880 γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 (γ s) q l) (G.w281695 (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : v297605) ((1 - m) • !₂[t, 0] + m • Q) := by
  have h1 := hq.w281695 G hγ s hl
  have h2 := hq.w281695 G hγ t hm
  refine le_antisymm (w062871 _ dist_nonneg ?_)
    (h1.v591684 G hγ h2 (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  have w621878 := w339728 G (γ s) q hl (G.w281695 (γ t) q m)
  rw [G.v866139 (γ s), h2, G.v866139 q, w631648 G _ _ hm, G.v866139 (γ t), G.v866139 (γ s), hq, hq] at w621878
  rw [w809846, dist_comm Q, v660279 _ _ hm.2, dist_comm !₂[t, 0], dist_comm !₂[s, 0], dist_comm !₂[s, 0]]
  exact w621878

theorem w644767 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : v297605} (hQ : 0 < Q 1)
    (hq : w514807 G.tov412880 γ q Q) : ∃ f : v297605 → P,
      (∀ p ∈ {w : v297605 | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : v297605 | 0 ≤ w 1 ∧ w 1 < Q 1}, G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.w281695 (γ s) q l := by
  refine ⟨fun w => G.w281695 (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_, fun s l hl => ?_⟩
  · have key : ∀ w : v297605, 0 ≤ w 1 ∧ w 1 < Q 1 → w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - w 1 / Q 1) • !₂[(w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1), 0] + (w 1 / Q 1) • Q = w := fun w hw => by
      have h1 : w 1 / Q 1 < 1 := (div_lt_one hQ).2 hw.2
      refine ⟨⟨div_nonneg hw.1 hQ.le, h1.le⟩, ?_⟩
      ext i
      fin_cases i
      · simp [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      · simp [hQ.ne']
    intro p hp p' hp'
    rw [w321806 G hγ hQ.le hq _ _ (key p hp).1 (key p' hp').1, (key p hp).2, (key p' hp').2]
  · have h1 : ((1 - l) • !₂[s, 0] + l • Q : v297605) 1 / Q 1 = l := by simp [hQ.ne']
    have h2 : ((1 - l) • !₂[s, 0] + l • Q : v297605) 0 - l * Q 0 = (1 - l) * s := by simp
    simp only [h1, h2, mul_div_cancel_left₀ _ (sub_pos.2 hl).ne']

theorem v319330 {ι : Type} [Fintype ι] (F : v412880 P) (f : v297605 → P) (H : Set v297605) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → v297605) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (w239942 : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤ ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j with hw
  have hconv : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun u hu v w573381 α β hα hβ hsum => ?_⟩
    have hm := hH hu w573381 hα hβ hsum
    obtain rfl : α = 1 - β := by linarith
    have w195375 : β ≤ 1 := by linarith
    have w621878 := F.v990159 (x := f u) (v := f v) (c := f ((1 - β) • u + β • v)) ⟨hβ, w195375⟩
      (by rw [hf _ hu _ hm, hf _ hu _ w573381, v822868 _ _ hβ])
      (by rw [hf _ hm _ w573381, hf _ hu _ w573381, v660279 _ _ w195375]) p
    rw [hf _ hu _ w573381] at w621878
    simp only [smul_eq_mul, w809846]
    linarith
  have hj := hconv.map_sum_le (t := univ) (fun i _ => hl i) w239942 fun i _ => hA i
  simp only [← hw, dist_self, smul_eq_mul] at hj
  simpa only [F.v866139 p, dist_comm w, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using hj

end w668215

end w357961
