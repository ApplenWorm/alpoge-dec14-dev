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

namespace v940746

theorem v102015 (h : v940746 d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [v746865.w494126.u, h.w858857]

theorem v187697 (h : v940746 d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.w932892 (v385319 p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.v957874 v (v385319 p) = p.1 + (v : ℕ) * p.2 := by simp [w904492.v999155.v957874, E.cast, h.w858857, w837720, v385319]
  rw [this]
  positivity

theorem w470306 (h : v940746 d E ρ D₀ n₀) (hF : d.w801447 C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (w073250 : IsCoprime p.1 p.2) : ∑ v, A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) ≤
      A.w464261 p.1 (E.v892529 (v385319 p)) (E.z 0) +
        k * (ht p * n₀ * w225675 (E.v892529 (v385319 p)).w219048 + w023137 C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range w073250 (h.v187697 h₁ h₂) (by simp [v746865.v001272.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.v102015 0]
  simpa [mul_add] using tail

theorem w978114 (h : v940746 d E ρ D₀ n₀) : ∑ v, d.w664959 (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.w115126, h.height]
end v940746

theorem w734414 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
theorem w826565 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]

theorem w060676 {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))

theorem v940746.fin (h : v940746 d E ρ D₀ n₀) (hF : d.w801447 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * w225675 (E.v892529 (v385319 (u, 1))).w219048 ^ 2 - k * (Real.log u * n₀ * w225675 (E.v892529 (v385319 (u, 1))).w219048) +
      d.D (E.v892529 (v385319 (u, 1))) - (k + 1) * D₀ - (k + 1) * w023137 C (k + 1) ρ E.H ≤
    A.w464261 u (E.v892529 (v385319 (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.v187697 h₁ one_pos)
    (by simp [v746865.v001272.triv])).1
  have w607123 := h.w470306 hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have w514497 : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [w734414 (by omega)]
      exact w060676 (by omega) (by rw [h.v102015]; simp)
  rw [w514497, h.w978114, d.w115126] at main
  rw [w734414 (by omega)] at main w607123
  linarith

theorem v940746.v467638 (h : v940746 d E ρ D₀ n₀) (hF : d.w801447 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * w225675 (E.v892529 (v385319 (1, u))).w219048 ^ 2 - k * (Real.log u * n₀ * w225675 (E.v892529 (v385319 (1, u))).w219048) +
      d.D (E.v892529 (v385319 (1, u))) - (k + 1) * D₀ - (k + 1) * w023137 C (k + 1) ρ E.H ≤
    d.w731718 (E.v892529 (v385319 (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.v187697 one_pos h₂)
    (by simp [v746865.v001272.triv])).2.2 0 (by rw [h.w858857, Matrix.one_fin_two]; simp) (by simp; omega)
  have w607123 := h.w470306 hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.w464261 1 (E.v892529 (v385319 (1, u))) (E.z 0) = 0 := by
    simpa using v746865.w884901 one_ne_zero (E.v892529 (v385319 (1, u))) (E.z 0)
  have w514497 : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v w573381 => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 w573381).2 (Fin.ext e)
        omega
      rw [w826565 (by omega)]
      exact w060676 (by omega) (by rw [h.v102015]; nlinarith)
  rw [w514497, h.w978114, d.w115126] at main
  rw [w826565 (by omega)] at main w607123
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main w607123
  linarith

end w357961.w075803.w693700
