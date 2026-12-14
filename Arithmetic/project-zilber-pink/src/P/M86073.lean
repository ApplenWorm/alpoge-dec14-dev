module

public import P.M64211

@[expose] public section

noncomputable section
namespace w357961
namespace v767560
variable {X : Type*} [MetricSpace X] [v767560 X]

theorem w260941 (n : ℕ) : (1 / (n + 2) : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)⟩

theorem w562676 (x : ℕ → X) (n : ℕ) :
    w901257 x (n + 1) = w281695 (w901257 x n) (x (n + 1)) (1 / (n + 2)) := rfl

theorem w687953 {x y : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i = y i) :
    w901257 x n = w901257 y n := by
  induction n with
  | zero => simp [w901257, h 0 le_rfl]
  | succ n ih =>
    rw [w562676, w562676, ih (fun i hi => h i (by omega)), h (n + 1) le_rfl]

theorem w052058 (n : ℕ) {D D' R : ℝ} (hD : D ≤ R / (n + 1))
    (h : D' ≤ (1 - 1 / (n + 2)) ^ 2 * D + (1 / (n + 2)) ^ 2 * R) :
    D' ≤ R / ((n + 1 : ℕ) + 1) :=
  calc D' ≤ (1 - 1 / (n + 2)) ^ 2 * (R / (n + 1)) + (1 / (n + 2)) ^ 2 * R := h.trans (by gcongr)
    _ = R / ((n + 1 : ℕ) + 1) := by
      push_cast
      field_simp
      ring

theorem w860143 {s u p : X} {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1)
    (h : dist s p ^ 2 + dist p u ^ 2 ≤ dist s u ^ 2) :
    dist (w281695 s u α) p ^ 2 ≤ (1 - α) ^ 2 * dist s p ^ 2 + α ^ 2 * dist u p ^ 2 := by
  have w621878 := w773463 s u p hα
  rw [dist_comm p (w281695 s u α), dist_comm p s, dist_comm p u] at w621878
  rw [dist_comm p u] at h
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

section Orbit
variable {G : Type*} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X]

theorem w086645 (y : X) : w248633 (MulAction.fixedPoints G X) := by
  obtain ⟨p, hp, -⟩ := w928693 (G := G) y (∑ g : G, dist (g • y) y)
    (fun g => Finset.single_le_sum (f := fun g : G => dist (g • y) y)
      (fun _ _ => dist_nonneg) (Finset.mem_univ g))
  exact w642648 ⟨p, MulAction.mem_fixedPoints.2 hp⟩

theorem w636814 (y : X) (g : G) :
    dist (g • y) (proj (MulAction.fixedPoints G X) y) =
      dist y (proj (MulAction.fixedPoints G X) y) := by
  conv_lhs => rw [← MulAction.mem_fixedPoints.1 (w441289 (w086645 (G := G) y) y) g]
  exact _root_.dist_smul g _ _

theorem w313230 (y s : X) :
    Fintype.card G * (dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
      dist y (proj (MulAction.fixedPoints G X) y) ^ 2) ≤ ∑ g : G, dist s (g • y) ^ 2 := by
  have : Nonempty X := ⟨y⟩
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hb := w783880 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y)
    (fun _ _ => by positivity) (by simp [hc.ne']) s
  rw [w304316] at hb
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), w636814,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, one_div] at hb
  rwa [mul_inv_cancel_left₀ hc.ne', ← div_eq_inv_mul, le_div_iff₀' hc] at hb

theorem w852607 (y s : X) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ∑ g : G, dist (w281695 s (g • y) α) (proj (MulAction.fixedPoints G X) y) ^ 2 ≤
      Fintype.card G * ((1 - α) ^ 2 * dist s (proj (MulAction.fixedPoints G X) y) ^ 2 +
        α ^ 2 * dist y (proj (MulAction.fixedPoints G X) y) ^ 2) := by
  have hsum := Finset.sum_le_sum (s := .univ) fun (g : G) _ =>
    w773463 s (g • y) (proj (MulAction.fixedPoints G X) y) hα
  simp only [dist_comm (proj (MulAction.fixedPoints G X) y), w636814,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  nlinarith [mul_le_mul_of_nonneg_left (w313230 (G := G) y s)
    (mul_nonneg hα.1 (sub_nonneg.2 hα.2))]

def w547002 (y : X) {n : ℕ} (g : Fin (n + 1) → G) : X :=
  w901257 (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n

omit [Fintype G] [IsIsometricSMul G X] in
theorem w286519 (y : X) {n : ℕ} (g : Fin (n + 1) → G) (a : G) :
    w547002 y (Fin.snoc g a : Fin (n + 2) → G) = w281695 (w547002 y g) (a • y) (1 / (n + 2)) := by
  rw [w547002, w547002, w562676]
  congr 1
  · exact w687953 _ fun i hi => by
      simp [Fin.snoc, show i < n + 1 by omega, show i ≤ n + 1 by omega]
  · simp [Fin.snoc]

theorem w885225 (y : X) (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (w547002 y g) (proj (MulAction.fixedPoints G X) y) ^ 2) /
      (Fintype.card G : ℝ) ^ (n + 1) ≤
        dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) := by
  have hc : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  induction n with
  | zero => simp [w547002, w901257, w636814, hc.ne']
  | succ n ih =>
    refine w052058 n ih ?_
    have hS := Finset.sum_le_sum (s := .univ) fun (g : Fin (n + 1) → G) _ =>
      w852607 (G := G) y (w547002 y g) (w260941 n)
    simp only [← w286519] at hS
    rw [← (Fin.snocEquiv fun _ => G).sum_comp, Fintype.sum_prod_type_right,
      div_le_iff₀ (by positivity)]
    refine hS.trans (le_of_eq ?_)
    simp [← Finset.mul_sum, Finset.sum_add_distrib]
    field_simp
    ring

end Orbit
end v767560
end w357961
