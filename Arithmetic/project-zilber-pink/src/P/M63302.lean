module

public import P.M27767

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 v767560

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w674779 {y x u : w560912 𝔏} (hy : y.v463997 = 0) (hx : x.v463997 = 0) (hu : u.v463997 = 0) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) * v.b y (v.v885041 x) + w530770 y u - w225675 y * √(w225675 x ^ 2 * s + 2 * w316019 v u x) - w225675 y * (s * w225675 x) ≤
      v.b y (v.v885041 (x ⊞₂ u)) := by
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0, σ = s.toNNReal := ⟨_, rfl⟩
  have w619246 : (σ : ℝ) = s := by rw [hσ]; exact Real.coe_toNNReal s hs0.le
  have w732630 : σ ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at w619246
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = σ⁻¹ := ⟨_, rfl⟩
  have w082701 : (t : ℝ) * s = 1 := by
    rw [ht, NNReal.coe_inv, w619246]
    exact inv_mul_cancel₀ hs0.ne'
  have w846707 : (0 : ℝ) ≤ t := t.2
  have w952903 : (t • u).v463997 = 0 := by rw [w560912.w064075, hu, mul_zero]
  have hvx : v.w907786 (v.v885041 x) = 0 := (v.w453492 x x).2.1
  have hvt : v.w907786 (v.v885041 (t • u)) = 0 := (v.w453492 (t • u) (t • u)).2.1
  have hbt : v.b u (v.v885041 (t • u)) = t * w225675 u ^ 2 := by
    have h1 := w775584 v w952903
    have h2 := v.w110835 t 0 u (v.v885041 (t • u))
    rw [w560912.w352774] at h2
    rw [h2, w889675] at h1
    have h3 : (t : ℝ) * (v.b u (v.v885041 (t • u)) - t * w225675 u ^ 2) = 0 := by rw [mul_sub, h1]; ring
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h, zero_mul] at w082701; exact absurd w082701 zero_ne_one
    · linarith
  have he0 : 0 ≤ w316019 v u x := w992500 v hu hx
  have w750152 : dist x (t • u) ^ 2 = w225675 x ^ 2 + (t : ℝ) ^ 2 * w225675 u ^ 2 - 2 * t * w530770 x u := by
    rw [v758105, w889675, w659468]; ring
  have w784412 : (t : ℝ) * w225675 u ^ 2 - (w530770 u x + w316019 v u x) ≤
      w225675 u * dist (v.v885041 x) (v.v885041 (t • u)) := by
    have h1 : v.b u (v.v885041 x) = w530770 u x + w316019 v u x := by rw [w316019]; ring
    have h2 := (abs_le.mp (w091262 v hu hvx hvt)).1
    rw [← h1, ← hbt]
    linarith
  have w328243 : dist x (t • u) ^ 2 - dist (v.v885041 x) (v.v885041 (t • u)) ^ 2 ≤ w225675 x ^ 2 + 2 * t * w316019 v u x := by
    have hsq : 0 ≤ (dist (v.v885041 x) (v.v885041 (t • u)) - t * w225675 u) ^ 2 := sq_nonneg _
    have hm : (t : ℝ) * ((t : ℝ) * w225675 u ^ 2 - (w530770 u x + w316019 v u x)) ≤
        t * (w225675 u * dist (v.v885041 x) (v.v885041 (t • u))) := mul_le_mul_of_nonneg_left w784412 w846707
    rw [w750152, w044525 x u]
    nlinarith [hsq, hm]
  have w857340 := v.w144505 y (v.v885041 x) (v.v885041 (t • u)) s hs
  have w965006 : (t : ℝ) * w530770 y u ≤ v.b y (v.v885041 (t • u)) := by
    have h := (v.w429547 y (t • u)).1
    rw [w738729 hy, w738729 w952903, w659468] at h
    exact h
  obtain ⟨w, hw⟩ : ∃ w, w = w281695 x (t • u) s := ⟨_, rfl⟩
  have w933906 : w = (1 - s).toNNReal • x ⊞₂ u := by
    rw [hw, w918220 x (t • u) hs, smul_smul]
    congr 1
    rw [show s.toNNReal * t = 1 by rw [ht, ← hσ]; exact mul_inv_cancel₀ w732630, one_smul]
  have w554065 : w.v463997 = 0 := by rw [w933906, w560912.w115079, w560912.w064075, hx, hu]; ring
  have w140192 : (x ⊞₂ u).v463997 = 0 := by rw [w560912.w115079, hx, hu]; ring
  have hwx : dist x w ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := w773463 x (t • u) x hs
    rw [dist_self, ← hw] at h
    nlinarith [h]
  have hwt : dist (t • u) w ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := w773463 x (t • u) (t • u) hs
    rw [dist_self, dist_comm (t • u) x, ← hw] at h
    nlinarith [h]
  have w035228 : dist (v.v885041 w) (v.v885041 x) ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.w453492 w x).1
    rw [w738729 w554065, w738729 hx, dist_comm w x] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have w068953 : dist (v.v885041 w) (v.v885041 (t • u)) ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.w453492 w (t • u)).1
    rw [w738729 w554065, w738729 w952903, dist_comm w (t • u)] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hwp : dist (v.v885041 w) (w281695 (v.v885041 x) (v.v885041 (t • u)) s) ^ 2 ≤ w225675 x ^ 2 * s + 2 * w316019 v u x := by
    have h := w773463 (v.v885041 x) (v.v885041 (t • u)) (v.v885041 w) hs
    have h1s : 0 ≤ 1 - s := by linarith
    have w456038 := mul_le_mul_of_nonneg_left w035228 h1s
    have w475049 := mul_le_mul_of_nonneg_left w068953 hs0.le
    have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs0.le h1s
    have w303567 := mul_le_mul_of_nonneg_left w328243 h1
    have h3 : 0 ≤ w225675 x ^ 2 + 2 * t * w316019 v u x := by positivity
    have w824431 : 0 ≤ s * s * (w225675 x ^ 2 + 2 * t * w316019 v u x) := by positivity
    have w759487 : s * (w225675 x ^ 2 + 2 * t * w316019 v u x) = w225675 x ^ 2 * s + 2 * w316019 v u x := by
      have : s * (2 * t * w316019 v u x) = 2 * w316019 v u x * (t * s) := by ring
      rw [mul_add, this, w082701]; ring
    calc dist (v.v885041 w) (w281695 (v.v885041 x) (v.v885041 (t • u)) s) ^ 2
        ≤ (1 - s) * dist (v.v885041 w) (v.v885041 x) ^ 2 + s * dist (v.v885041 w) (v.v885041 (t • u)) ^ 2 -
            s * (1 - s) * dist (v.v885041 x) (v.v885041 (t • u)) ^ 2 := h
      _ ≤ (1 - s) * (s ^ 2 * dist x (t • u) ^ 2) + s * ((1 - s) ^ 2 * dist x (t • u) ^ 2) -
            s * (1 - s) * dist (v.v885041 x) (v.v885041 (t • u)) ^ 2 := by linarith
      _ = s * (1 - s) * (dist x (t • u) ^ 2 - dist (v.v885041 x) (v.v885041 (t • u)) ^ 2) := by ring
      _ ≤ s * (1 - s) * (w225675 x ^ 2 + 2 * t * w316019 v u x) := w303567
      _ = s * (w225675 x ^ 2 + 2 * t * w316019 v u x) - s * s * (w225675 x ^ 2 + 2 * t * w316019 v u x) := by ring
      _ ≤ s * (w225675 x ^ 2 + 2 * t * w316019 v u x) := by linarith
      _ = w225675 x ^ 2 * s + 2 * w316019 v u x := w759487
  have hvp : v.w907786 (w281695 (v.v885041 x) (v.v885041 (t • u)) s) = 0 :=
    (v.w456682.convex (v.v885041 x) ⟨v.w870149 x, hvx⟩ (v.v885041 (t • u)) ⟨v.w870149 (t • u), hvt⟩ s hs).2
  have hvw : v.w907786 (v.v885041 w) = 0 := (v.w453492 w w).2.1
  have w327339 : dist (v.v885041 w) (w281695 (v.v885041 x) (v.v885041 (t • u)) s) ≤ √(w225675 x ^ 2 * s + 2 * w316019 v u x) := by
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (v.v885041 w) (w281695 (v.v885041 x) (v.v885041 (t • u)) s))]
    exact Real.sqrt_le_sqrt hwp
  have hny : 0 ≤ w225675 y := w603083 y
  have hbw : v.b y (w281695 (v.v885041 x) (v.v885041 (t • u)) s) - w225675 y * √(w225675 x ^ 2 * s + 2 * w316019 v u x) ≤
      v.b y (v.v885041 w) := by
    have h := (abs_le.mp (w091262 v hy hvw hvp)).1
    have := mul_le_mul_of_nonneg_left w327339 hny
    linarith
  have hwu : dist w (x ⊞₂ u) ≤ s * w225675 x := by
    rw [w933906]
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    have h := w903466.w373261 (1 - s).toNNReal 1 x
    rw [one_smul] at h
    rw [h, Real.coe_toNNReal _ (by linarith), NNReal.coe_one,
      show (1 : ℝ) - s - 1 = -s by ring, abs_neg, abs_of_pos hs0]
    exact le_rfl
  have hlast : v.b y (v.v885041 w) - w225675 y * (s * w225675 x) ≤ v.b y (v.v885041 (x ⊞₂ u)) := by
    have w291978 : v.w907786 (v.v885041 (x ⊞₂ u)) = 0 := (v.w453492 (x ⊞₂ u) (x ⊞₂ u)).2.1
    have h := (abs_le.mp (w091262 v hy hvw w291978)).2
    have w800729 := (v.w453492 w (x ⊞₂ u)).1
    rw [w738729 w554065, w738729 w140192] at w800729
    have := mul_le_mul_of_nonneg_left (w800729.trans hwu) hny
    linarith
  have w964068 : w530770 y u ≤ s * v.b y (v.v885041 (t • u)) := by
    have h1 : w530770 y u = s * (t * w530770 y u) := by rw [← mul_assoc, mul_comm s, w082701, one_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left w965006 hs0.le
  linarith

theorem w639156 {y x u : w560912 𝔏} (hy : y.v463997 = 0) (hx : x.v463997 = 0) (hu : u.v463997 = 0) :
    v.b y (v.v885041 x) + w530770 y u - w225675 y * √(2 * w316019 v u x) ≤ v.b y (v.v885041 (x ⊞₂ u)) := by
  have hcont : Continuous fun s : ℝ => (1 - s) * v.b y (v.v885041 x) + w530770 y u -
      w225675 y * √(w225675 x ^ 2 * s + 2 * w316019 v u x) - w225675 y * (s * w225675 x) := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have w000881 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 - s) * v.b y (v.v885041 x) + w530770 y u -
      w225675 y * √(w225675 x ^ 2 * s + 2 * w316019 v u x) - w225675 y * (s * w225675 x) ≤ v.b y (v.v885041 (x ⊞₂ u)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact w674779 v hy hx hu hs.1 hs.2.le
  have h := le_of_tendsto hlim w000881
  have h0 : (1 - 0) * v.b y (v.v885041 x) + w530770 y u - w225675 y * √(w225675 x ^ 2 * 0 + 2 * w316019 v u x) -
      w225675 y * (0 * w225675 x) = v.b y (v.v885041 x) + w530770 y u - w225675 y * √(2 * w316019 v u x) := by
    rw [mul_zero, zero_add, zero_mul, mul_zero, sub_zero, sub_zero, one_mul]
  rw [h0] at h
  exact h

end w883580
