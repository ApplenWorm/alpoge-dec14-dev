module
public import P.M45441

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w693700
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {k : ℕ}

structure v940746 (d : v622112 A) (E : v746865.w494126 A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  w858857 : ∀ v, E.w858857 v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, w225675 (E.z v).w219048 = n₀

variable {E : v746865.w494126 A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}

private theorem w325587 (y z : A.M.F) : A.w464261 1 y z = 0 := by
  have h0 : ∀ ℓ : Nat.Primes, A.w087282 ℓ 1 y z = 0 := fun ℓ => by
    simp only [v746865.w087282, padicValInt.one, Nat.cast_zero, w903466.v720974, w877358.w016002, w877358.w206923,
      mul_zero]
  simp only [v746865.w464261, h0, finsum_zero]

namespace v940746

theorem v102015 (h : v940746 d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [v746865.w494126.u, h.w858857 v]

theorem v187697 (h : v940746 d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.w932892 (v385319 p) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : ((p.1 : ℤ) : ℚ) = 0 := congrArg Prod.fst h0
    exact h₁.ne' (by exact_mod_cast h1)
  · have pos : (0 : ℤ) < p.1 + (v : ℕ) * p.2 := by positivity
    have hq : (0 : ℚ) < p.1 + (v : ℕ) * p.2 := by exact_mod_cast pos
    simpa [w904492.v999155.v957874, E.cast v, h.w858857 v, v385319] using hq.ne'

theorem w470306 (h : v940746 d E ρ D₀ n₀) (hF : d.w801447 C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (w073250 : IsCoprime p.1 p.2) : ∑ v, A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) ≤
      A.w464261 p.1 (E.v892529 (v385319 p)) (E.z 0) +
        k * (ht p * n₀ * w225675 (E.v892529 (v385319 p)).w219048 + w023137 C (k + 1) ρ E.H) := by
  obtain ⟨-, w038678, -⟩ := hF E ρ p (.triv A) h.range w073250 (h.v187697 h₁ h₂) (by simp [v746865.v001272.triv])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h.v102015 0 p]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  gcongr
  refine (Finset.sum_le_sum fun v _ => (w038678 v).trans_eq (by rw [h.norm v])).trans_eq ?_
  simp [Finset.card_erase_of_mem, mul_add]

theorem w978114 (h : v940746 d E ρ D₀ n₀) : ∑ v, d.w664959 (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.w115126, h.height]
end v940746

theorem w734414 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by
  simp [ht, max_eq_left hu]
theorem w826565 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by
  simp [ht, max_eq_right hu]

theorem w060676 {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  have le : (u : ℝ) ≤ |(m : ℝ)| := (by exact_mod_cast hm : ((u : ℤ) : ℝ) ≤ m).trans (le_abs_self _)
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log pos le))

theorem v940746.fin (h : v940746 d E ρ D₀ n₀) (hF : d.w801447 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * w225675 (E.v892529 (v385319 (u, 1))).w219048 ^ 2 - k * (Real.log u * n₀ * w225675 (E.v892529 (v385319 (u, 1))).w219048) +
      d.D (E.v892529 (v385319 (u, 1))) - (k + 1) * D₀ - (k + 1) * w023137 C (k + 1) ρ E.H ≤
    A.w464261 u (E.v892529 (v385319 (u, 1))) (E.z 0) := by
  have hu1 : 1 ≤ u := by omega
  have h₁ : (0 : ℤ) < ((u : ℤ), (1 : ℤ)).1 := by
    simp only
    omega
  have w073250 : IsCoprime ((u : ℤ), (1 : ℤ)).1 ((u : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  obtain ⟨low, -, -⟩ := hF E ρ ((u : ℤ), 1) (.triv A) h.range w073250 (h.v187697 h₁ one_pos)
    (by simp [v746865.v001272.triv])
  have up := h.w470306 hF h₁ one_pos w073250
  have w514497 : ∑ v, max (ht ((u : ℤ), 1) - Real.log |((E.u v ((u : ℤ), 1) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [w734414 hu1, h.v102015]
      exact w060676 hu1 (by simp)
  rw [w514497, h.w978114, d.w115126, w734414 hu1] at low
  rw [w734414 hu1] at up
  linarith

theorem v940746.v467638 (h : v940746 d E ρ D₀ n₀) (hF : d.w801447 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * w225675 (E.v892529 (v385319 (1, u))).w219048 ^ 2 - k * (Real.log u * n₀ * w225675 (E.v892529 (v385319 (1, u))).w219048) +
      d.D (E.v892529 (v385319 (1, u))) - (k + 1) * D₀ - (k + 1) * w023137 C (k + 1) ρ E.H ≤
    d.w731718 (E.v892529 (v385319 (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have hu1 : 1 ≤ u := by omega
  have h₂ : (0 : ℤ) < ((1 : ℤ), (u : ℤ)).2 := by
    simp only
    omega
  have w073250 : IsCoprime ((1 : ℤ), (u : ℤ)).1 ((1 : ℤ), (u : ℤ)).2 := isCoprime_one_left
  have w586492 : E.w858857 0 = 1 := by rw [h.w858857, Matrix.one_fin_two]; simp
  obtain ⟨-, -, w636813⟩ := hF E ρ ((1 : ℤ), u) (.triv A) h.range w073250 (h.v187697 one_pos h₂)
    (by simp [v746865.v001272.triv])
  have low := w636813 0 w586492 (by simp only [Int.natAbs_one, Int.natAbs_natCast]; omega)
  have up := h.w470306 hF one_pos h₂ w073250
  have w514497 : ∑ v with v ≠ 0, max (ht ((1 : ℤ), (u : ℤ)) - Real.log |((E.u v ((1 : ℤ), u) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v w573381 => by
      have v1 : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 w573381).2 (Fin.ext (by simp [e]))
        omega
      rw [w826565 hu1, h.v102015]
      exact w060676 hu1 (by simp only; nlinarith)
  have x : ((((1 : ℤ), (u : ℤ)).2 : ℚ) / (((1 : ℤ), (u : ℤ)).1 : ℚ)) = (u : ℚ) := by simp
  rw [w514497, h.w978114, d.w115126, w826565 hu1, x] at low
  rw [w826565 hu1, w325587] at up
  linarith

end w357961.w075803.w693700
