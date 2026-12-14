module

public import P.M86723

@[expose] public section

noncomputable section

open scoped BigOperators

namespace w920300.w983446

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem w026347 (sh : G → ℕ → ℝ) (K₀ : ℕ) {η' l U Z : ℝ} {n : ℕ} (hη : 0 < η') (hl : 0 ≤ l)
    (w898940 : l ≤ U) (w512847 : Real.exp l ≤ Z) (F : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (w744766 : ∀ τ, w425501 η' (F τ)) :
    w438198 sh K₀ Z U F F = w417772 sh K₀ l F := by
  classical
  have hint : ∀ (s : ℝ) (τ σ : G),
      ∫ u in (0 : ℝ)..U, F τ (u - s) * F σ u * Real.exp (-u) =
        ∫ u in (0 : ℝ)..l, F τ (u - s) * F σ u * Real.exp (-u) := by
    intro s τ σ
    rw [intervalIntegral.integral_of_le (hl.trans w898940), intervalIntegral.integral_of_le hl]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Set.Ioc_subset_Ioc_right w898940) ?_
    intro x hx
    have w246520 : l < x := by
      by_contra h
      exact hx.2 ⟨hx.1.1, not_lt.mp h⟩
    rw [hFs σ x (Or.inr w246520.le)]
    ring
  have w307406 : ∀ (s : ℝ) (τ σ : G), l ≤ s →
      ∫ u in (0 : ℝ)..l, F τ (u - s) * F σ u * Real.exp (-u) = 0 := by
    intro s τ σ hs
    have hz : ∀ u : ℝ, F τ (u - s) * F σ u * Real.exp (-u) = 0 := by
      intro u
      rcases lt_or_ge u l with h | h
      · rw [hFs τ (u - s) (Or.inl (by linarith))]
        ring
      · rw [hFs σ u (Or.inr h)]
        ring
    simp [hz]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℝ, ∀ p j : ℕ, T p j = Real.log p * ∑ c : G, sh c p * ∑ τ : G,
      ∫ u in (0 : ℝ)..l, F τ (u - j * Real.log p) * F (c ^ j * τ) u * Real.exp (-u) :=
    ⟨_, fun _ _ => rfl⟩
  have w270907 : ∀ p j : ℕ, l ≤ j * Real.log p → T p j = 0 := by
    intro p j h
    have hz : ∀ c τ : G, ∫ u in (0 : ℝ)..l,
        F τ (u - j * Real.log p) * F (c ^ j * τ) u * Real.exp (-u) = 0 :=
      fun c τ => w307406 _ _ _ h
    rw [hT]
    simp [hz]
  have hL : w438198 sh K₀ Z U F F = ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p,
      ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z), T p j := by
    unfold w438198
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
    simp only [hint]
  have hR : w417772 sh K₀ l F = ∑ p ∈ Finset.Iic ⌊Real.exp l⌋₊ with p.Prime ∧ K₀ < p,
      ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j := by
    unfold w417772
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
  rw [hL, hR]
  have w463900 : ∀ p : ℕ, p.Prime → 0 < Real.log p := fun p hp =>
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have w372289 : (Finset.Iic ⌊Real.exp l⌋₊).filter (fun p => p.Prime ∧ K₀ < p) ⊆
      (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono w512847), hp.2⟩
  have w279884 : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      p ∉ (Finset.Iic ⌊Real.exp l⌋₊).filter (fun p => p.Prime ∧ K₀ < p) →
      ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j = 0 := by
    intro p hp hp'
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp hp'
    have hlt : ⌊Real.exp l⌋₊ < p := by
      by_contra h
      exact hp' ⟨not_lt.mp h, hp.2⟩
    have w354342 : Real.exp l < p := (Nat.floor_lt (Real.exp_pos l).le).mp hlt
    have w159769 : l < Real.log p := (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos l])).mpr w354342
    refine Finset.sum_eq_zero fun j hj => w270907 p j ?_
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    nlinarith [w463900 p hp.2.1]
  have w541748 : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      Finset.Icc 1 ⌊l / Real.log p⌋₊ ⊆ (Finset.Icc 1 ⌊Z⌋₊).filter (fun j => (p : ℝ) ^ j ≤ Z) := by
    intro p hp j hj
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    have hpr := hp.2.1
    have w159769 := w463900 p hpr
    rw [Finset.mem_Icc] at hj
    have hjl : (j : ℝ) ≤ l / Real.log p :=
      (Nat.cast_le.mpr hj.2).trans (Nat.floor_le (div_nonneg hl w159769.le))
    have w598857 : (j : ℝ) * Real.log p ≤ l := (le_div_iff₀ w159769).mp hjl
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have w462571 : (p : ℝ) ^ j = Real.exp (j * Real.log p) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hp0 j)]
    have w903077 : (p : ℝ) ^ j ≤ Z := by
      rw [w462571]
      exact (Real.exp_le_exp.mpr w598857).trans w512847
    have w070888 : j ≤ p ^ j := (Nat.lt_pow_self hpr.one_lt).le
    have w186698 : (j : ℝ) ≤ Z := by
      have : (j : ℝ) ≤ (p : ℝ) ^ j := by exact_mod_cast w070888
      linarith
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hj.1, Nat.le_floor w186698⟩, w903077⟩
  have w670538 : ∀ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
      ∀ j ∈ (Finset.Icc 1 ⌊Z⌋₊).filter (fun j => (p : ℝ) ^ j ≤ Z),
      j ∉ Finset.Icc 1 ⌊l / Real.log p⌋₊ → T p j = 0 := by
    intro p hp j hj hj'
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp
    have w159769 := w463900 p hp.2.1
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj hj'
    have hlt : ⌊l / Real.log p⌋₊ < j := by
      by_contra h
      exact hj' ⟨hj.1.1, not_lt.mp h⟩
    have h1 : l / Real.log p < j := (Nat.floor_lt (div_nonneg hl w159769.le)).mp hlt
    exact w270907 p j ((div_lt_iff₀ w159769).mp h1).le
  calc _ = ∑ p ∈ (Finset.Iic ⌊Z⌋₊).filter (fun p => p.Prime ∧ K₀ < p),
        ∑ j ∈ Finset.Icc 1 ⌊l / Real.log p⌋₊, T p j :=
        Finset.sum_congr rfl fun p hp => (Finset.sum_subset (w541748 p hp) (w670538 p hp)).symm
    _ = _ := (Finset.sum_subset w372289 w279884).symm

end w920300.w983446
