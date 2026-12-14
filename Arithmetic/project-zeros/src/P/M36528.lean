module

public import P.M83999

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w668215
variable {P : Type}

theorem w624310 (p q : v297605) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private theorem w833995 (X : v297605) (t : ℝ) : dist X !₂[t, 0] ^ 2 = (X 0 - t) ^ 2 + X 1 ^ 2 := by
  simp [w624310]

theorem w809846 (p q z : v297605) (r : ℝ) : dist ((1 - r) • p + r • q) z ^ 2 =
    (1 - r) * dist p z ^ 2 + r * dist q z ^ 2 - r * (1 - r) * dist p q ^ 2 := by
  simp only [w624310, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem w455077 (s t : ℝ) : dist (!₂[s, 0] : v297605) !₂[t, 0] = |s - t| := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem v822868 (p q : v297605) {r : ℝ} (hr : 0 ≤ r) :
    dist p ((1 - r) • p + r • q) = r * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_left_lineMap, Real.norm_of_nonneg hr]

theorem v660279 (p q : v297605) {r : ℝ} (hr : r ≤ 1) :
    dist ((1 - r) • p + r • q) q = (1 - r) * dist p q := by
  rw [← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 hr)]

def w514807 (F : v412880 P) (γ : ℝ → P) (x : P) (X : v297605) : Prop := ∀ t, F.d x (γ t) = dist X !₂[t, 0]

theorem w176920 (F : v412880 P) {γ : ℝ → P} (hγ : ∀ s t, F.d (γ s) (γ t) = |s - t|) {x : P} {X : v297605}
    (hle : ∀ t, F.d x (γ t) ^ 2 ≤ dist X !₂[t, 0] ^ 2) (s : ℝ)
    (hs : F.d x (γ s) = dist X !₂[s, 0]) :
    w514807 F γ x X := by
  intro t
  have e : t - (2 * s - t) = 2 * (t - s) := by ring
  have key := F.v990159 (x := γ t) (v := γ (2 * s - t)) (c := γ s) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
    (by rw [hγ, hγ, e, abs_mul, abs_two]; ring)
    (by rw [hγ, hγ, e, show s - (2 * s - t) = t - s by ring, abs_mul, abs_two]; ring) x
  rw [F.v866139 _ x, F.v866139 _ x, F.v866139 _ x, hs, hγ, sq_abs] at key
  have h2 := hle (2 * s - t)
  refine (pow_left_inj₀ (F.w147118 _ _) dist_nonneg two_ne_zero).1 (le_antisymm (hle t) ?_)
  rw [w833995] at *
  nlinarith

variable (G : w615083 P) {γ : ℝ → P}

theorem w514807.w281695 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : v297605}
    (hq : w514807 G.tov412880 γ q Q) (s : ℝ)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) :
    w514807 G.tov412880 γ (G.w281695 (γ s) q l) ((1 - l) • !₂[s, 0] + l • Q) := by
  refine w176920 G.tov412880 hγ (fun t => ?_) s ?_
  · have h := w339728 G (γ s) q hl (γ t)
    rw [hγ, G.v866139 (γ s) q, hq, hq] at h
    rw [w809846, w455077, dist_comm _ Q]; exact h
  · rw [G.v866139, w087353 G _ _ hl, dist_comm, v822868 _ _ hl.1, dist_comm, ← hq, G.v866139]

theorem w514807.w826266 {F : v412880 P} {x y : P} {X Y : v297605} (hx : w514807 F γ x X) (hy : w514807 F γ y Y)
    (h0 : X 1 = 0) :
    F.d x y = dist X Y := by
  have hX : X = !₂[X 0, 0] := by ext i; fin_cases i <;> simp [h0]
  rw [w583735 F (y := γ (X 0)) (by rw [hx, ← hX, dist_self]) y, F.v866139, hy, dist_comm, ← hX]

theorem w514807.v591684 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {x y : P} {X Y : v297605}
    (hx : w514807 G.tov412880 γ x X)
    (hy : w514807 G.tov412880 γ y Y) (hX : 0 ≤ X 1) (hY : 0 ≤ Y 1) : dist X Y ≤ G.d x y := by
  rcases hX.eq_or_lt with h0 | w966046
  · exact (w514807.w826266 hx hy h0.symm).ge
  rcases hY.eq_or_lt with h0 | w597482
  · rw [G.v866139, dist_comm]; exact (w514807.w826266 hy hx h0.symm).ge
  obtain ⟨σ, w732630, hσ1, hs⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ (1 - σ) * X 1 = σ * Y 1 :=
    ⟨X 1 / (X 1 + Y 1), by positivity, (div_lt_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩
  obtain ⟨u, hu⟩ : ∃ u, (1 - σ) * X 0 + σ * u = σ * Y 0 :=
    ⟨(σ * Y 0 - (1 - σ) * X 0) / σ, by field_simp; ring⟩
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 := ⟨w732630.le, hσ1.le⟩
  have hw := w514807.w281695 G hγ hy 0 hσ
  set w := G.w281695 (γ 0) y σ
  have hW : (1 - σ) • X + σ • !₂[u, 0] = (1 - σ) • !₂[0, 0] + σ • Y := by
    ext i; fin_cases i <;> simp <;> linarith
  have h1 := w339728 G x (γ u) hσ w
  have h2 := w339728 G (γ 0) y hσ x
  have e1 := w809846 X !₂[u, 0] ((1 - σ) • !₂[0, 0] + σ • Y) σ
  have e2 := w809846 !₂[0, 0] Y X σ
  rw [G.v866139 (γ u), hw, hx] at h1
  rw [G.v866139 w, G.v866139 (γ 0) x, hx, G.v866139 y, G.v866139 (γ 0), hy] at h2
  rw [hW, dist_self, dist_comm !₂[u, 0]] at e1
  rw [dist_comm _ X, dist_comm !₂[0, 0] X, dist_comm Y, dist_comm !₂[0, 0] Y] at e2
  have w456038 : 0 ≤ (1 - σ) * (G.d x w ^ 2 - dist X ((1 - σ) • !₂[0, 0] + σ • Y) ^ 2) := by
    nlinarith [sq_nonneg (G.d (G.w281695 x (γ u) σ) w)]
  have w303567 := (mul_nonneg_iff_of_pos_left (by linarith)).1 w456038
  have w824431 : 0 ≤ G.d x y ^ 2 - dist X Y ^ 2 := (mul_nonneg_iff_of_pos_left w732630).1 (by linarith)
  exact (pow_le_pow_iff_left₀ dist_nonneg (G.w147118 x y) two_ne_zero).1 (by linarith)

theorem w321806 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : v297605} (hQ : 0 ≤ Q 1)
    (hq : w514807 G.tov412880 γ q Q) (s t : ℝ) {l m : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 (γ s) q l) (G.w281695 (γ t) q m) =
      dist ((1 - l) • !₂[s, 0] + l • Q : v297605) ((1 - m) • !₂[t, 0] + m • Q) := by
  have ha := w514807.w281695 G hγ hq s hl
  refine le_antisymm ?_ (w514807.v591684 G hγ ha (w514807.w281695 G hγ hq t hm)
    (by simpa using mul_nonneg hl.1 hQ) (by simpa using mul_nonneg hm.1 hQ))
  rw [G.v866139]
  refine w062871 _ dist_nonneg ?_
  have h := w339728 G (γ t) q hm (G.w281695 (γ s) q l)
  rw [G.v866139 (γ t), ha, G.v866139 q, w631648 G _ _ hl, G.v866139 (γ s), hq, G.v866139 (γ t),
    hq] at h
  rw [dist_comm, w809846, dist_comm !₂[t, 0], dist_comm Q, v660279 _ _ hl.2,
    dist_comm !₂[s, 0], dist_comm !₂[t, 0]]
  exact h

theorem w644767 (hγ : ∀ s t, G.d (γ s) (γ t) = |s - t|) {q : P} {Q : v297605} (hQ : 0 < Q 1)
    (hq : w514807 G.tov412880 γ q Q) : ∃ f : v297605 → P,
      (∀ p ∈ {w : v297605 | 0 ≤ w 1 ∧ w 1 < Q 1}, ∀ p' ∈ {w : v297605 | 0 ≤ w 1 ∧ w 1 < Q 1},
        G.d (f p) (f p') = dist p p') ∧
      ∀ s l, l < 1 → f ((1 - l) • !₂[s, 0] + l • Q) = G.w281695 (γ s) q l := by
  have hl (w : v297605) (h0 : 0 ≤ w 1) (h1 : w 1 < Q 1) : w 1 / Q 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg h0 hQ.le, ((div_lt_one hQ).2 h1).le⟩
  have key (p : v297605) (h1 : p 1 < Q 1) :
      (1 - p 1 / Q 1) • !₂[(p 0 - p 1 / Q 1 * Q 0) / (1 - p 1 / Q 1), 0] + (p 1 / Q 1) • Q = p := by
    have : Q 1 - p 1 ≠ 0 := (sub_pos.2 h1).ne'
    ext i; fin_cases i <;> simp [hQ.ne'] <;> field_simp <;> ring
  refine ⟨fun w => G.w281695 (γ ((w 0 - w 1 / Q 1 * Q 0) / (1 - w 1 / Q 1))) q (w 1 / Q 1), ?_,
    fun s l h => ?_⟩
  · rintro p ⟨hp0, hp1⟩ p' ⟨w595742, w630198⟩
    dsimp only
    rw [w321806 G hγ hQ.le hq _ _ (hl p hp0 hp1) (hl p' w595742 w630198), key p hp1, key p' w630198]
  · have h1 : 1 - l ≠ 0 := by linarith
    have e1 : ((1 - l) • !₂[s, 0] + l • Q : v297605) 1 / Q 1 = l := by simp [hQ.ne']
    dsimp only
    rw [e1]
    congr
    simp [h1]

theorem v319330 {ι : Type} [Fintype ι] (F : v412880 P) (f : v297605 → P) (H : Set v297605) (hH : Convex ℝ H)
    (hf : ∀ p ∈ H, ∀ q ∈ H, F.d (f p) (f q) = dist p q) (A : ι → v297605) (hA : ∀ i, A i ∈ H) (l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (w239942 : ∑ i, l i = 1) (p : P) :
    F.d p (f (∑ j, l j • A j)) ^ 2 ≤
      ∑ i, l i * (F.d p (f (A i)) ^ 2 - dist (∑ j, l j • A j) (A i) ^ 2) := by
  set w := ∑ j, l j • A j
  have hc : ConvexOn ℝ H fun u => F.d (f u) p ^ 2 - dist u w ^ 2 := by
    refine ⟨hH, fun a ha b hb α β hα hβ hαβ => ?_⟩
    obtain rfl : α = 1 - β := by linarith
    have hm := hH ha hb hα hβ hαβ
    have h := F.v990159 (x := f a) (v := f b) (c := f ((1 - β) • a + β • b)) ⟨hβ, by linarith⟩
      (by rw [hf _ ha _ hm, hf _ ha _ hb, v822868 _ _ hβ])
      (by rw [hf _ hm _ hb, hf _ ha _ hb, v660279 _ _ (by linarith)]) p
    rw [hf _ ha _ hb] at h
    have e := w809846 a b w β
    simp only [smul_eq_mul]; linarith
  have : F.d (f w) p ^ 2 - dist w w ^ 2 ≤ _ := hc.map_sum_le (fun i _ => hl i) w239942 (fun i _ => hA i)
  simp only [dist_self, smul_eq_mul] at this
  simp only [F.v866139 p, dist_comm w]
  linarith

end w668215

end w357961
