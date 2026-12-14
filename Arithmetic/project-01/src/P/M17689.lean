import P.M83515

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.w906888 w439130.v274497
open w351061 (ht)

namespace w982268

theorem w881895 : Monotone (w522146 0) := fun a b h => by
  unfold w522146
  exact Nat.pow_le_pow_left (by omega) _

theorem w705705 (b : ℕ) : b ≤ w522146 0 b := by
  unfold w522146
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem w496146 {i j : ℕ} (b : ℕ) (h : i ≤ j) : (w522146 0)^[i] b ≤ (w522146 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map w881895 (w705705 b) h

theorem w333499 (g : ℕ) : (g + 1) ^ 3 ≤ w522146 0 g := by
  unfold w522146
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem w625761 (g : ℕ) : v538031 0 1 ((g + 1) ^ 3) ≤ (w522146 0)^[10] g := by
  unfold v538031
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact w881895.iterate 9 (w333499 g)

theorem w729316 (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ w522146 0 X := by
  unfold w522146
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem w373045 {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (v538031 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ v538031 0 2 g := by
  set X := (w522146 0)^[10] g with hX
  have w711106 : g ≤ X := w496146 (i := 0) g (Nat.zero_le 10)
  have h₁ : v538031 0 1 ((g + 1) ^ 3) ≤ X := w625761 g
  calc k * (N * (v538031 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ w522146 0 X := w729316 X
    _ = (w522146 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ v538031 0 2 g := w496146 g (by norm_num)

theorem w109083 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem w868878 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (v896959.w168457 t) := by
  unfold v896959.w168457
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem w879351 {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold w351061.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem w083531 (F : Type) [Field F] [NumberField F] : 0 ≤ w697787 F := by
  unfold w697787
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ w836812 F := by
    unfold w836812
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem w552000 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold w351061.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end w982268

open w982268 in
theorem w469595 : w982268 := by
  intro _ w054748 w362630 F _ _ k s r g 𝓛 c x V A J hk hs w105152 hsr _ hV w513829 w740289
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply w740289
  have w967363 : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((v538031 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (v538031 0 2 g : ℕ) := by exact_mod_cast w373045 w105152 hsr
  have w914767 : 0 < ((v538031 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < w522146 0 g := by unfold w522146; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (w496146 (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((v538031 0 2 g : ℕ) : ℝ) with w281082
  set G₁ : ℝ := ((v538031 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with w930473
  set N : ℝ := ((s + r : ℕ) : ℝ) with w902749
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := w083531 F
  have w270960 : 1 ≤ v319926 c := by
    unfold v319926
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => w552000 (c k)]
  rw [mul_add] at w513829
  have w899572 : G * v319926 c ≤ J := by nlinarith
  have w050845 : G * w697787 F ≤ J := by nlinarith
  have w632629 : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [w902749]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (v319926 c + ∑ l, ht (x l)) := by
    intro l
    have h := w362630 ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← w930473] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (v319926 c + ∑ l, ht (x l)) := by unfold v319926; ring
  have w352298 : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := w879351 (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (v319926 c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * v319926 c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => w352298 l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [w902749]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * w697787 F) ≤ J := by
    have w297803 : G * (∑ l, ht (V i₀ l / x l) + 2 * w697787 F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * w697787 F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * w697787 F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ w914767
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * w697787 F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * w697787 F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have w421561 : ∑ l, ht (V i₀ l / x l) + 2 * w697787 F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := w054748 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have w721131 : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [w721131, zero_mul, sub_zero]
    exact w109083 w _
  · intro w l
    rw [w721131]
    exact le_trans (w868878 w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 w421561))

end w439130.w078010
