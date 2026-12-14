import P.M22210

open NumberField Height MvPolynomial

namespace w439130.w705092

def w976747 (δ : ℕ) (ε B : ℝ) : Prop := ∀ (G : MvPolynomial (Fin 3) ℤ) (L : ℝ) (x : Fin 3 → ℤ), G.IsHomogeneous δ →
  w209013 (map (Int.castRingHom ℚ) G) → (∀ m, |(G.coeff m : ℝ)| ≤ L) → Finset.univ.gcd x = 1 → eval x G = 0 →
    ∀ i, |(x i : ℝ)| ^ (δ - 3) ≤ B * L ^ (3 * (δ - 1) ^ 2 - 1 + ε : ℝ)

theorem w037845 {ι : Type} [Fintype ι] [Nonempty ι] (c : ι → ℤ) (L : ℝ) (hc : ∀ i, c i ≠ 0)
    (hL : ∀ i, |(c i : ℝ)| ≤ L) : logHeight (fun i => (c i : ℚ)) ≤ Real.log L := by
  obtain ⟨g, hg, one⟩ := Finset.extract_gcd c Finset.univ_nonempty
  generalize Finset.univ.gcd c = d at hg
  have hd : d ≠ 0 := fun h => hc (Classical.arbitrary ι) (by rw [hg _ (Finset.mem_univ _), h, zero_mul])
  have e : (fun i => (c i : ℚ)) = (d : ℚ) • (((↑) : ℤ → ℚ) ∘ g) := funext fun i => by simp [hg i (Finset.mem_univ _)]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |g i|)
  have gi : g i ≠ 0 := fun h => hc i (by rw [hg _ (Finset.mem_univ _), h, mul_zero])
  rw [e, logHeight_smul_eq_logHeight _ (Int.cast_ne_zero.2 hd), Rat.logHeight_eq_max_abs_of_gcd_eq_one one, ← hi]
  refine Real.log_le_log (by exact_mod_cast abs_pos.2 gi) (le_trans ?_ (hL i))
  have : |g i| ≤ |c i| := by
    rw [hg i (Finset.mem_univ _), abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hd)
  exact_mod_cast this

theorem w365747 {δ r : ℕ} {ε B : ℝ} (three : 3 ≤ δ) (hr : 1 ≤ r) (hε : 0 ≤ ε) (h : w348940 δ r ε B) :
    w976747 δ ε (Real.exp B) := by
  intro G L x hG smooth hL one hx i
  have ne : map (Int.castRingHom ℚ) G ≠ 0 := fun e => by
    have := congrFun (smooth ℚ (RingHom.id ℚ) (fun _ => 1) (by simp [e]) fun _ => by simp [e]) 0
    simp at this
  haveI : Nonempty (map (Int.castRingHom ℚ) G).support := (support_nonempty.2 ne).to_subtype
  have nz : ∀ m : (map (Int.castRingHom ℚ) G).support, G.coeff m ≠ 0 := fun m e =>
    mem_support_iff.1 m.2 (by rw [coeff_map, e, map_zero])
  have pos : 0 < L := by
    have m : (map (Int.castRingHom ℚ) G).support := Classical.arbitrary _
    exact lt_of_lt_of_le (abs_pos.2 (Int.cast_ne_zero.2 (nz m))) (hL m)
  have main := h ℚ (by simpa using hr) _ (Int.cast ∘ x) (hG.map _) smooth (by
    have := congrArg (Int.castRingHom ℚ) hx
    rwa [eval₂_comp, ← eval_map, map_zero] at this)
  have coeffs := w037845 (fun m : (map (Int.castRingHom ℚ) G).support => G.coeff m) L nz fun m => hL m
  simp only [coeff_map, eq_intCast, Rat.numberField_discr, Int.cast_one, abs_one, Real.log_one, mul_zero, add_zero,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one one] at main
  have d : (3 : ℝ) ≤ δ := by exact_mod_cast three
  have κ : (0 : ℝ) ≤ 3 * (δ - 1) ^ 2 - 1 + ε := by nlinarith
  have le : |x i| ≤ ⨆ j, |x j| := le_ciSup (f := fun j => |x j|) (Set.finite_range _).bddAbove i
  have sup : (0 : ℝ) < ((⨆ j, |x j| : ℤ) : ℝ) := by
    rw [← Rat.mulHeight_eq_max_abs_of_gcd_eq_one one]
    exact mulHeight_pos _
  calc |(x i : ℝ)| ^ (δ - 3) ≤ ((⨆ j, |x j| : ℤ) : ℝ) ^ (δ - 3) := by
        gcongr
        exact_mod_cast le
    _ = Real.exp ((δ - 3 : ℝ) * Real.log ((⨆ j, |x j| : ℤ) : ℝ)) := by
        rw [show (δ - 3 : ℝ) = (δ - 3 : ℕ) by simp [Nat.cast_sub three], Real.exp_nat_mul, Real.exp_log sup]
    _ ≤ Real.exp (B + Real.log L * (3 * (δ - 1) ^ 2 - 1 + ε)) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left coeffs κ]
    _ = _ := by rw [Real.exp_add, Real.rpow_def_of_pos pos]

theorem w494976 (n : ℕ) : w209013 (X 0 ^ (n + 2) + X 1 ^ (n + 2) - X 2 ^ (n + 2) : MvPolynomial _ ℚ) := by
  intro L _ ρ x _ h
  haveI := ρ.charZero_iff ρ.injective |>.1 inferInstance
  have c : (n + 2 : L) ≠ 0 := by exact_mod_cast n.succ.succ_ne_zero
  funext i
  have := h i
  fin_cases i <;> simpa [pderiv_X, ← coe_eval₂Hom, c] using this

end w439130.w705092
