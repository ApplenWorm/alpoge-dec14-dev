module
public import P.M91700
public import P.M53648

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module w439130.V.w618655

theorem w623602 (F : Type) [Field F] [NumberField F] : finrank ℚ F ≤ (discr F).natAbs := by
  rcases Nat.lt_or_ge 1 (finrank ℚ F) with h | h
  · have key : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ 4 / 9 * (9 / 4) ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ]
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        push_cast
        nlinarith
    have hπ : (9 / 4 : ℝ) ≤ 3 * Real.pi / 4 := by have := Real.pi_gt_three; linarith
    have h1 : (finrank ℚ F : ℝ) ≤ ((|discr F| : ℤ) : ℝ) :=
      calc (finrank ℚ F : ℝ) ≤ 4 / 9 * (9 / 4) ^ finrank ℚ F := key _ h
        _ ≤ 4 / 9 * (3 * Real.pi / 4) ^ finrank ℚ F := by gcongr
        _ ≤ ((|discr F| : ℤ) : ℝ) := abs_discr_ge (K := F) h
    rw [Int.abs_eq_natAbs] at h1
    exact_mod_cast h1
  · have : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)
    omega

theorem w040336 {K : Type} [Field K] [NumberField K] {n : ℕ} (y : Fin n → K) {x : ℝ}
    {M c w962158 : ℕ} (w547519 : 1 ≤ w962158) (hx : x ≤ M) (h : Height.logHeight y ≤ x + c * (1 + Real.log w962158)) :
    Height.mulHeight y ≤ ((3 ^ M * (3 * w962158) ^ c : ℕ) : ℝ) := by
  have hpos := Height.mulHeight_pos y
  have hD : (0 : ℝ) < w962158 := by exact_mod_cast w547519
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  rw [← Real.exp_log hpos, ← Height.logHeight_eq_log_mulHeight]
  calc Real.exp (Height.logHeight y) ≤ Real.exp (M * 1 + c * (1 + Real.log w962158)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 ^ M * (Real.exp 1 * w962158) ^ c := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_add, Real.exp_log hD]
    _ ≤ 3 ^ M * (3 * w962158) ^ c := by gcongr
    _ = _ := by push_cast; ring

theorem w288926 {Γ : ℕ → ℕ} (hΓ : w767388 Γ) {k : Type} [Field k] [CharZero k] {r : ℕ} {ι ι' : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} (G : ω.w606158) (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    {a : ℕ} (hr : r + 1 ≤ a) (F E : Type) [Field F] [Field E] [Algebra k E] [Algebra F E] (D B : ℕ) :
    ∃ s : Finset (G.v294081 E × AddSubgroup (G.v294081 E)), s.card ≤ Γ^[9] a * Γ^[9] (D + B) ^ (r + 1) ∧
      (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).w662836 σ) ∧
      ∀ (H : AddSubgroup (G.v294081 E)) (Q : G.v294081 E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.w635951 a H → Q.v753664 (fun l => (y l : E)) → (∀ b ∈ H, (Q + b).w662836 σ) →
        finrank ℚ F' ≤ D → Height.mulHeight y ≤ B → (Q, H) ∈ s := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨w357067, hHs, w568824⟩ := w225929 hΓ G hr E
  obtain ⟨S, hS, w609939⟩ := w553556 hΓ E D B
  let pt : (Fin (r + 1) → E) → G.v294081 E := fun v => if h : ∃ Q : G.v294081 E, Q.v753664 v then h.choose else 0
  let w703009 := (Fintype.piFinset fun _ : Fin (r + 1) => S).image pt
  refine ⟨(w703009 ×ˢ w357067).filter (fun c => ∀ b ∈ c.2, (c.1 + b).w662836 σ), ?_, fun c hc => (Finset.mem_filter.1 hc).2, ?_⟩
  · calc _ ≤ (w703009 ×ˢ w357067).card := Finset.card_filter_le _ _
      _ = w703009.card * w357067.card := Finset.card_product _ _
      _ ≤ S.card ^ (r + 1) * Γ^[9] a := by
          gcongr
          exact Finset.card_image_le.trans (by simp)
      _ ≤ Γ^[9] a * Γ^[9] (D + B) ^ (r + 1) := by
          rw [mul_comm]
          gcongr
  · intro H Q F' _ y hH hQ hon hD hB
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, w568824 H hH⟩, hon⟩
    obtain ⟨o, ho⟩ : ∃ o, y o ≠ 0 := by
      by_contra h
      push_neg at h
      exact hQ.v915263 (funext fun l => by simp [h l])
    let v : Fin (r + 1) → E := fun l => ((y l / y o : F') : E)
    have w573381 : Q.v753664 v := by
      have := hQ.smul (u := ((y o : F') : E)⁻¹) (inv_ne_zero (by exact_mod_cast ho))
      convert this using 1
      funext l
      simp [v, div_eq_mul_inv, mul_comm]
    refine Finset.mem_image.2 ⟨v, Fintype.mem_piFinset.2 fun l => ?_, ?_⟩
    · have hle : Height.mulHeight₁ (y l / y o) ≤ B := by
        rw [Height.mulHeight₁_div_eq_mulHeight]
        refine le_trans ?_ hB
        have := Height.mulHeight_comp_le ![l, o] y
        convert this using 2
        funext i
        fin_cases i <;> rfl
      simpa [v] using w609939 F' (y l / y o) hD hle
    · have h : ∃ Q' : G.v294081 E, Q'.v753664 v := ⟨Q, w573381⟩
      simp only [pt, dif_pos h]
      exact w473788.v294081.v753664.ext h.choose_spec w573381

end w387988.w430892
