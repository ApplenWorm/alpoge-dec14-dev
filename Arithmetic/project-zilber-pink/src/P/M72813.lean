import Mathlib

set_option autoImplicit false
namespace w581521.w964983.B
open Complex Filter Topology

theorem w857491 {ι : Type} (l : ι → ℂ) (k : ℕ) (s : Summable fun i => ‖l i‖ ^ k) {i₁ : ι} (h : l i₁ ≠ 0) :
    ∃ m, ∑' i, l i ^ (k + m) ≠ 0 := by
  classical
  obtain ⟨i₀, h₀, w382937⟩ : ∃ i₀, l i₀ ≠ 0 ∧ ∀ i, ‖l i‖ ≤ ‖l i₀‖ := by
    have fin : {i | ‖l i₁‖ ≤ ‖l i‖}.Finite :=
      (eventually_cofinite.1 (s.tendsto_cofinite_zero.eventually (gt_mem_nhds (pow_pos (norm_pos_iff.2 h) k)))).subset
        fun i hi => not_lt.2 (pow_le_pow_left₀ (norm_nonneg _) hi k)
    obtain ⟨i₀, a, b⟩ := Set.exists_max_image _ (fun i => ‖l i‖) fin ⟨i₁, le_refl ‖l i₁‖⟩
    exact ⟨i₀, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le a), fun i => (le_total ‖l i₁‖ ‖l i‖).elim (b i) (·.trans a)⟩
  by_contra! H
  have w942729 : ∀ m, Summable fun i => l i ^ (k + m) := fun m =>
    Summable.of_norm_bounded (s.mul_right (‖l i₀‖ ^ m)) fun i => by
      rw [norm_pow, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (w382937 i) m) (by positivity)
  have z : ∀ n m, HasSum (fun i => l i ^ (k + m) * ((1 + l i / l i₀) / 2) ^ n) 0 := by
    intro n
    induction n with
    | zero =>
      intro m
      have := (w942729 m).hasSum
      rw [H m] at this
      simpa only [pow_zero, mul_one] using this
    | succ n ih =>
      intro m
      have := ((ih m).mul_left (1 / 2)).add ((ih (m + 1)).mul_left (1 / 2 / l i₀))
      rw [mul_zero, mul_zero, add_zero] at this
      refine (congrArg (HasSum · 0) (funext fun i => ?_)).mp this
      rw [← add_assoc, pow_succ, pow_succ]
      generalize ((1 + l i / l i₀) / 2) ^ n = w
      ring
  have nb : ∀ i, ‖l i / l i₀‖ ≤ 1 := fun i => by
    rw [norm_div]; exact div_le_one_of_le₀ (w382937 i) (norm_nonneg _)
  have lt : ∀ i, l i ≠ l i₀ → ‖(1 + l i / l i₀) / 2‖ < 1 := fun i hi => by
    have := norm_combo_lt_of_ne (norm_one (α := ℂ)).le (nb i) (fun e => hi ((div_eq_one_iff_eq h₀).1 e.symm))
      one_half_pos one_half_pos (add_halves (1 : ℝ))
    refine (congrArg (‖·‖ < 1) ?_).mp this
    simp only [real_smul]
    push_cast
    ring
  have e1 : ∀ i, l i = l i₀ → (1 + l i / l i₀) / 2 = 1 := fun i hi => by rw [hi, div_self h₀]; norm_num
  have T := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (n : ℕ) i => l i ^ (k + 0) * ((1 + l i / l i₀) / 2) ^ n)
    (g := fun i => l i₀ ^ k * ((if l i = l i₀ then 1 else 0 : ℝ) : ℂ)) s (fun i => by
      by_cases hi : l i = l i₀
      · simp only [e1 i hi, one_pow, ite_eq_left hi, ofReal_one, add_zero]
        rw [hi]; exact tendsto_const_nhds
      · simpa only [ite_eq_right hi, ofReal_zero, mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt i hi)).const_mul (l i ^ (k + 0)))
    (Eventually.of_forall fun n i => by
      rw [norm_mul, norm_pow, norm_pow, add_zero]
      refine mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) ?_)
      by_cases hi : l i = l i₀
      · rw [e1 i hi, norm_one]
      · exact (lt i hi).le)
  simp only [fun n => (z n 0).tsum_eq] at T
  have w744651 := tendsto_nhds_unique T tendsto_const_nhds
  rw [tsum_mul_left, ← ofReal_tsum, mul_eq_zero, ofReal_eq_zero] at w744651
  have nn : ∀ i, (0 : ℝ) ≤ if l i = l i₀ then 1 else 0 := fun i => by split_ifs <;> norm_num
  refine w744651.elim (pow_ne_zero k h₀) (Summable.tsum_pos (Summable.of_nonneg_of_le nn (fun i => ?_)
    (s.div_const (‖l i₀‖ ^ k))) nn i₀ (by simp)).ne'
  split_ifs with hi
  · rw [hi, div_self (pow_ne_zero k (norm_ne_zero_iff.2 h₀))]
  · positivity

theorem v054060 (p : Polynomial ℂ) : ∃ l, Tendsto (fun t : ℝ => (p.eval (I * t))⁻¹) atTop (𝓝 l) := by
  by_cases h : 0 < p.degree
  · refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
    have := (p.tendsto_norm_atTop h (z := fun t : ℝ => I * t) (l := atTop)
      (by simpa using tendsto_abs_atTop_atTop)).inv_tendsto_atTop
    exact this.congr fun t => (norm_inv _).symm
  · rw [Polynomial.eq_C_of_degree_le_zero (not_lt.1 h)]
    simp only [Polynomial.eval_C]
    exact ⟨_, tendsto_const_nhds⟩

theorem w304660 {A ι : Type} (S : Set A) (G : Set ι) (s : ι → Set A)
    (h : ∀ 𝒰 : Ultrafilter A, S ∈ 𝒰 → ∃ a ∈ G, s a ∈ 𝒰) : ∃ 𝒞 ⊆ G, 𝒞.Finite ∧ ∀ y ∈ S, ∃ a ∈ 𝒞, y ∈ s a := by
  have : Sᶜ ∈ ⨅ a : G, 𝓟 (s a)ᶜ := mem_iff_ultrafilter.2 fun 𝒰 u => 𝒰.mem_or_compl_mem S |>.resolve_left fun hS => by
    obtain ⟨a, ha, m⟩ := h 𝒰 hS
    have : (s a)ᶜ ∈ (𝒰 : Filter A) := u (mem_iInf_of_mem ⟨a, ha⟩ (mem_principal_self _))
    obtain ⟨y, w223984, y2⟩ := 𝒰.neBot.nonempty_of_mem (inter_mem this m)
    exact w223984 y2
  obtain ⟨J, f, V, v, e⟩ := mem_iInf.1 this
  refine ⟨Subtype.val '' J, ?_, f.image _, fun y hy => by_contra fun c => ?_⟩
  · rintro _ ⟨a, -, rfl⟩
    exact a.2
  · exact (e.symm.subset (Set.mem_iInter.2 fun i => v i fun m => c ⟨_, ⟨_, i.2, rfl⟩, m⟩)) hy

end w581521.w964983.B
