import P.M53518

open MvPolynomial w439130.V.w052580 Filter

namespace w439130.w772194.v795747

namespace w422566

variable {k K W : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup W] [Module K W]

theorem w916348 (Y : v827334 k K) (M : ∀ b, Submodule (Y.w667821 b) W) {b c : Fin (Y.M + 1)}
    {w : W} {e E : ℕ} (he : e ≤ E) (hw : (Y.x b / Y.x c) ^ e • w ∈ M c) :
    (Y.x c ^ E)⁻¹ • Y.x b ^ E • w ∈ M c := by
  let u : Y.w667821 c := ⟨Y.x b / Y.x c, Algebra.subset_adjoin ⟨b, rfl⟩⟩
  have h := (M c).smul_mem (u ^ (E - e)) hw
  have hu : ((u ^ (E - e) : Y.w667821 c) : K) = (Y.x b / Y.x c) ^ (E - e) := rfl
  have key : (Y.x c ^ E)⁻¹ • Y.x b ^ E • w = (u ^ (E - e)) • (Y.x b / Y.x c) ^ e • w := by
    rw [Subalgebra.smul_def, hu, smul_smul, smul_smul, ← pow_add, Nat.sub_add_cancel he, div_pow,
      div_eq_mul_inv, mul_comm]
  rw [key]
  exact h

theorem w827129 {N : ℕ} (i : Fin N) (m : ℕ) :
    (X i ^ m : MvPolynomial (Fin N) k).IsHomogeneous m := by
  simpa using (isHomogeneous_X k i).pow m

theorem w261796 (Y : v827334 k K) (b : Fin (Y.M + 1)) {c : K} (hc : c ∈ Y.w667821 b) :
    ∃ (N : ℕ) (P : MvPolynomial (Fin (Y.M + 1)) k),
      P.IsHomogeneous N ∧ aeval Y.x P = Y.x b ^ N * c := by
  induction hc using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine ⟨1, X i, isHomogeneous_X k i, ?_⟩
    rw [aeval_X, pow_one, mul_div_cancel₀ _ (Y.x_ne b)]
  | algebraMap a =>
    exact ⟨0, C a, isHomogeneous_C _ a, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨N₁, P₁, hP₁, e₁⟩ := hy
    obtain ⟨N₂, P₂, hP₂, e₂⟩ := hz
    refine ⟨N₁ + N₂, P₁ * X b ^ N₂ + P₂ * X b ^ N₁, ?_, ?_⟩
    · refine IsHomogeneous.add (hP₁.mul (w827129 b N₂)) ?_
      have := hP₂.mul (w827129 (k := k) b N₁)
      rwa [Nat.add_comm N₂ N₁] at this
    · simp only [map_add, map_mul, map_pow, aeval_X, e₁, e₂]
      ring
  | mul y z _ _ hy hz =>
    obtain ⟨N₁, P₁, hP₁, e₁⟩ := hy
    obtain ⟨N₂, P₂, hP₂, e₂⟩ := hz
    refine ⟨N₁ + N₂, P₁ * P₂, hP₁.mul hP₂, ?_⟩
    rw [map_mul, e₁, e₂]
    ring

end w422566

open w422566

theorem w500790 : w164355 := by
  intro k K W _ _ _ _ _ Y M hfg hM
  classical
  choose S hS using hfg
  let ι := Σ b : Fin (Y.M + 1), (S b : Set W)
  have hmem : ∀ i : ι, (i.2 : W) ∈ M i.1 := fun i => hS i.1 ▸ Submodule.subset_span i.2.2
  choose e he using fun (i : ι) c => hM i.1 c i.2 (hmem i)
  let E := Finset.univ.sup fun p : ι × Fin (Y.M + 1) => e p.1 p.2
  have hle : ∀ i c, e i c ≤ E := fun i c =>
    Finset.le_sup (f := fun p : ι × Fin (Y.M + 1) => e p.1 p.2) (Finset.mem_univ (i, c))
  let eqv := Fintype.equivFin ι
  refine ⟨Fintype.card ι, E, fun l => Y.x (eqv.symm l).1 ^ E • ((eqv.symm l).2 : W),
    fun c => le_antisymm ?_ ?_⟩
  · rw [← hS c, Submodule.span_le]
    intro w hw
    refine Submodule.subset_span ⟨eqv ⟨c, ⟨w, hw⟩⟩, ?_⟩
    simp only [Equiv.symm_apply_apply, smul_smul]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (Y.x_ne c)), one_smul, Equiv.symm_apply_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact w916348 Y M (hle _ c) (he _ c)

theorem w051142 : w343400 := by
  intro k K _ _ _ Y s d e g w hw
  classical
  have hb : ∀ b, ∃ N : ℕ, ∀ t, N ≤ t → ∃ A : Fin s → MvPolynomial (Fin (Y.M + 1)) k,
      (∀ l, (A l).IsHomogeneous (e + t)) ∧ Y.x b ^ t * w = ∑ l, aeval Y.x (A l) * g l := by
    intro b
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hw b)
    choose N P hP hPx using fun l => w261796 Y b (c l).2
    let N₀ := Finset.univ.sup N
    have hN : ∀ l, N l ≤ N₀ := fun l => Finset.le_sup (f := N) (Finset.mem_univ l)
    refine ⟨N₀, fun t ht => ⟨fun l => P l * X b ^ (e + t - N l), fun l => ?_, ?_⟩⟩
    · have := (hP l).mul (w827129 (k := k) b (e + t - N l))
      rwa [Nat.add_sub_cancel' (by have := hN l; omega)] at this
    · have hx := Y.x_ne b
      have hsum : ∑ l, (c l : K) * g l = w / Y.x b ^ e := by
        have h2 : ∑ l, (c l : K) * (g l / Y.x b ^ d) = w / Y.x b ^ (d + e) := by
          rw [← hc]; simp only [Subalgebra.smul_def, smul_eq_mul]
        rw [pow_add] at h2
        simp only [mul_div_assoc'] at h2
        rw [← Finset.sum_div, div_eq_div_iff (pow_ne_zero _ hx) (mul_ne_zero (pow_ne_zero _ hx)
          (pow_ne_zero _ hx))] at h2
        rw [eq_div_iff (pow_ne_zero _ hx)]
        apply mul_left_cancel₀ (pow_ne_zero d hx)
        linear_combination h2
      have w220495 : ∀ l, aeval Y.x (P l * X b ^ (e + t - N l)) * g l =
          Y.x b ^ (e + t) * ((c l : K) * g l) := by
        intro l
        have hp : Y.x b ^ (e + t) = Y.x b ^ N l * Y.x b ^ (e + t - N l) := by
          rw [← pow_add, Nat.add_sub_cancel' (by have := hN l; omega)]
        rw [map_mul, map_pow, aeval_X, hPx, hp]
        ring
      simp only [w220495, ← Finset.mul_sum, hsum]
      field_simp
      ring
  choose N hN using hb
  rw [eventually_all]
  intro b
  filter_upwards [eventually_ge_atTop (N b)] with t ht using hN b t ht

end w439130.w772194.v795747
