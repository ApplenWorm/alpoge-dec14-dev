import P.M57821

namespace w439130.E.w541061
open w357961

theorem w019824 (x : ℤ) : 0 ≤ w439130.v023688 x := by
  unfold w439130.v023688
  exact Real.log_nonneg (le_max_left _ _)

theorem w077100 : w116612 := by
  intro T Q J q y e w143720 w513829 hV r hr f hf
  have h := (hV.w031609 r hr).1 f hf
  have ht := (w143720.tau f.ϖ).2
  have hk : (0:ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have h0 := w019824 (y r.z f.ϖ)
  refine ⟨div_nonneg h0 w513829.le, ?_⟩
  rw [div_le_one w513829]
  have h2 : ((T.τ f.ϖ : ℝ) - 1 / (T.k : ℝ)) * J ≤ 2 * J := by
    apply mul_le_mul_of_nonneg_right _ w513829.le
    linarith
  linarith [h.2.2]

theorem w433755 : w319977 := by
  intro q J hq w513829 hle
  by_contra w713276
  have h0 : J = 0 := le_antisymm (not_lt.mp w713276) w513829
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith

theorem w483629 : w814446 := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]

end w439130.E.w541061
