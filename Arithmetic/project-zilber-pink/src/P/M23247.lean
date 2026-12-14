module
public import P.M95462
public import P.M48122
public import P.M59085

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (w886607 : w911996 D)

theorem w024038 {t lam e w508236 : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : w464998 t lam e w508236 k i₀ n om)
    {w651553 w479881 : w131897 → ZMod (p ^ n)} (w943045 : w369767 (v908891 w651553 w479881)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : w137023 w886607 n w651553 w479881 t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (L L' : OnePoint (ZMod p) → w131897 → ZMod (p ^ n))
    (hF : ∀ v ∈ N, w999350 w651553 w479881 v (L v) (L' v)) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, w406324 (y v))
    (B : OnePoint (ZMod p) → w036615) (z : OnePoint (ZMod p) → W.M.F) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hz : ∀ v ∈ N, dist (z v) (t.toNNReal • (((w255659 w886607 n (w551851 om n) (L v) ⊞₂ w255659 w886607 n om (L' v)) ⊞₂ y v) ⊞₂
      (w579144.w456816 e).toNNReal • (B v).v480196 W)) ≤ t * η)
    {M : ℝ} (hM : 1 ≤ M) (hMb : v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ε₁) :
    dist ((w784561 N z).v892529 (v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • w372404 w886607 n (w218785 t lam e om) (w356057 e om) w651553 w479881 ((0 : ZMod p) : OnePoint (ZMod p))) ^ 2 ≤
      2 * (w225675 (w784561 N z) ^ 2 - lam ^ 2 * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) +
        v376252 p n (w356057 e om) (w356057 e om))) + 40 * lam ^ 2 * M * (η + ε₁) := by
  classical
  set R := v343061 (K := w702044 p) p with hR
  set G := v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om) with hG
  set w841755 := v296260 p n (w218785 t lam e om) + v296260 p n (w356057 e om) with hmb
  set w456816 := w579144.w456816 e with w125360
  have ht : 0 < t := h.w162176
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have w605702 : 0 < lam := by rw [h.w193262]; positivity
  have w690632 : 0 ≤ w456816 := by rw [w125360, w579144.w456816]; linarith [h.w126749]
  have w018494 : w456816 ≤ 1 := by rw [w125360, w579144.w456816]; linarith [h.w174030]
  have hT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hL : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ w605702.le
  have w112154 : ((w456816.toNNReal : ℝ≥0) : ℝ) = w456816 := Real.coe_toNNReal _ w690632
  obtain ⟨w324854, hsY⟩ := w028869 h
  set x0 := w372404 w886607 n (w218785 t lam e om) (w356057 e om) w651553 w479881 ((0 : ZMod p) : OnePoint (ZMod p)) with hx0
  have hnb : w225675 x0 ^ 2 = G := Cone.w569116.w461574 w886607 w324854 hsY w943045 _
  have w736210 : 0 ≤ G := hnb ▸ sq_nonneg _
  set s := √G with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsG : s ^ 2 = G := Real.sq_sqrt w736210
  have hnx : w225675 x0 = s := by
    rw [hs, ← hnb, Real.sqrt_sq (w903466.w603083 _)]
  have w630804 : s ≤ M := by
    have h1 : s ≤ √M := Real.sqrt_le_sqrt hMb
    have h2 : √M ≤ M := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hinv : ∀ u, Function.invFun R (R u) = u := fun u => Function.leftInverse_invFun R.injective u
  have hcard : (N.map R).card = k := by rw [Finset.card_map, hN]
  have w925635 : ∀ u ∈ N, ∀ v : OnePoint (w702044 p),
      w628217.v748064 v (t.toNNReal • (w255659 w886607 n (w551851 om n) (L u) ⊞₂ w255659 w886607 n om (L' u))) T.b.η -
          t * w456816 * (w841755 + δ) ≤
        w628217.v748064 v (t.toNNReal • (((w255659 w886607 n (w551851 om n) (L u) ⊞₂ w255659 w886607 n om (L' u)) ⊞₂ y u) ⊞₂
          w456816.toNNReal • (B u).v480196 W)) T.b.η := by
    intro u hu v
    have hpos := T.b.pos (y u) (hy u hu)
    have hneg := T.b.neg (B u)
    rw [w903466.w658576 t.toNNReal ((w255659 w886607 n (w551851 om n) (L u) ⊞₂ w255659 w886607 n om (L' u)) ⊞₂ y u),
      w903466.w658576 t.toNNReal (w255659 w886607 n (w551851 om n) (L u) ⊞₂ w255659 w886607 n om (L' u)) (y u)]
    have e1 := w628217.w935685 T.b.η v
      (t.toNNReal • (w255659 w886607 n (w551851 om n) (L u) ⊞₂ w255659 w886607 n om (L' u)) ⊞₂ t.toNNReal • y u)
      (t.toNNReal • w456816.toNNReal • (B u).v480196 W)
    have e2 := w628217.w935685 T.b.η v
      (t.toNNReal • (w255659 w886607 n (w551851 om n) (L u) ⊞₂ w255659 w886607 n om (L' u))) (t.toNNReal • y u)
    rw [w628217.w591086, w903466.w126598, hT] at e2
    rw [w628217.w591086, w628217.w591086, w903466.w126598, w903466.w126598, hT, w112154] at e1
    have h1 : 0 ≤ t * w530770 (w628217.w220534 _ (y u)) T.b.η := mul_nonneg ht.le hpos
    have h2 : t * w456816 * (-v296260 p n (w218785 t lam e om) - v296260 p n (w356057 e om) - δ) ≤
        t * w456816 * w530770 (w628217.w220534 _ ((B u).v480196 W)) T.b.η :=
      mul_le_mul_of_nonneg_left hneg (mul_nonneg ht.le w690632)
    rw [hmb]
    linarith
  set w501155 : OnePoint (ZMod p) → W.M.F := fun u => t.toNNReal • (((w255659 w886607 n (w551851 om n) (L u) ⊞₂
    w255659 w886607 n om (L' u)) ⊞₂ y u) ⊞₂ w456816.toNNReal • (B u).v480196 W) with w833458
  have w536946 := T.w042554 N hNN hN L L' hF
  have hsum : ∑ v ∈ N.map R, w628217.v748064 v (t.toNNReal • (w255659 w886607 n (w551851 om n) (L (Function.invFun R v)) ⊞₂
        w255659 w886607 n om (L' (Function.invFun R v)))) T.b.η - ∑ _v ∈ N.map R, t * w456816 * (w841755 + δ) ≤
      ∑ v ∈ N.map R, w628217.v748064 v (w501155 (Function.invFun R v)) T.b.η := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v w573381 => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381
    rw [hinv]
    exact w925635 u hu _
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have w666504 : (k : ℝ) * (t * w456816 * (w841755 + δ)) = lam * w456816 * (w841755 + δ) := by rw [h.w193262]; ring
  have w795580 : lam * (G - ε₁ - w456816 * δ) ≤ w628217.w943908 (N.map R) (fun v => w501155 (Function.invFun R v)) T.b.η := by
    unfold w628217.w943908 at w536946 ⊢
    rw [← w125360, ← hmb] at w536946
    linarith
  set ξ := lam.toNNReal • T.b.η with w705032
  have hξ : ξ.w106031 := T.b.w361703.smul _
  have hfb : dist (T.b.η.v892529 (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 ≤ ε₁ := T.b.w390840 _
  have w548040 : w225675 T.b.η ≤ s + ε₁ := by
    rw [← w628217.w528274 T.b.η (R ((0 : ZMod p) : OnePoint (ZMod p))), ← hnx]
    simp only [w903466.w225675]
    linarith [dist_triangle (T.b.η.v892529 (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 0]
  have w303335 : w225675 ξ ≤ lam * (s + ε₁) := by
    rw [w705032, w903466.w889675, hL]
    exact mul_le_mul_of_nonneg_left w548040 w605702.le
  have hx : dist (ξ.v892529 (R ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • x0) ≤ lam * ε₁ := by
    rw [w705032, w628217.w407761, w903466.v039638, hL]
    exact mul_le_mul_of_nonneg_left hfb w605702.le
  have hD : lam ^ 2 * (G - ε₁ - w456816 * δ) ≤ w628217.w943908 (N.map R) (fun v => w501155 (Function.invFun R v)) ξ := by
    rw [w705032, w628217.w443476, hL]
    have := mul_le_mul_of_nonneg_left w795580 w605702.le
    calc lam ^ 2 * (G - ε₁ - w456816 * δ) = lam * (lam * (G - ε₁ - w456816 * δ)) := by ring
      _ ≤ _ := this
  have hn : w225675 ξ ^ 2 ≤ lam ^ 2 * (G - ε₁ - w456816 * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + w456816 * δ) := by
    have h1 : w225675 ξ ^ 2 ≤ (lam * (s + ε₁)) ^ 2 := pow_le_pow_left₀ (w903466.w603083 _) w303335 2
    have h2 : (lam * (s + ε₁)) ^ 2 = lam ^ 2 * (G - ε₁ - w456816 * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + w456816 * δ) := by
      rw [← hsG]; ring
    linarith
  have w808970 : ∀ v ∈ N.map R, dist (z (Function.invFun R v)) (w501155 (Function.invFun R v)) ≤ t * η := by
    intro v w573381
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381
    rw [hinv]
    exact hz u hu
  have key := w775435 p (N.map R) (fun v => z (Function.invFun R v)) (fun v => w501155 (Function.invFun R v)) hξ
    (R ((0 : ZMod p) : OnePoint (ZMod p))) (lam.toNNReal • x0) hD hn w808970 hx
  rw [Cone.w784561, ← hR, w865830]
  rw [hcard] at key
  have h4 : (k : ℝ) * (t * η) * w225675 ξ ≤ lam * η * (lam * (s + ε₁)) := by
    rw [show (k : ℝ) * (t * η) = lam * η by rw [h.w193262]; ring]
    exact mul_le_mul_of_nonneg_left w303335 (mul_nonneg w605702.le hη)
  have hb1 : w456816 * δ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right w018494 hδ₀
    linarith
  have hb2 : ε₁ * s ≤ ε₁ * M := mul_le_mul_of_nonneg_left w630804 hε₀
  have w924906 : ε₁ ^ 2 ≤ ε₁ := by rw [_root_.sq]; exact mul_le_of_le_one_left hε₀ hε₁
  have w604278 : η * s ≤ η * M := mul_le_mul_of_nonneg_left w630804 hη
  have w957859 : η * ε₁ ≤ η := mul_le_of_le_one_right hη hε₁
  have w535042 : ε₁ ≤ M * ε₁ := le_mul_of_one_le_left hε₀ hM
  have w616095 : η ≤ M * η := le_mul_of_one_le_left hη hM
  have w751357 : 4 * ε₁ + 4 * (w456816 * δ) + 4 * (ε₁ * s) + 4 * ε₁ ^ 2 + 4 * (η * s) + 4 * (η * ε₁) ≤
      40 * M * (η + ε₁) := by linarith
  have hfin := mul_le_mul_of_nonneg_left w751357 (sq_nonneg lam)
  linarith

end w883580
