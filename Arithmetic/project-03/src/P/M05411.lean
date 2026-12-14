import P.M99475

noncomputable section
namespace w439130.w611278.Dual

open w242173.K w217432 v790910 w239205.T w123946 w892023 w357067 Matrix w595962 w325476

theorem w646202 : w296189 := by
  intro _ g Ω c ε θ w457948
  refine ⟨w457948.sg, fun M q hM => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : w811617 (Fin g), Sum.elim a.1 a.2 = q :=
    ⟨(q ∘ Sum.inl, q ∘ Sum.inr), Sum.elim_comp_inl_inr q⟩
  obtain ⟨κ, -, hκ⟩ := w637125 (M := M) w457948.sg (v382633 a)
  have val (b) : v821038 M Ω (v382633 ((M : ℚ)⁻¹ • a)) b = c * algebraMap w687479 ℂ (w972854 M ε θ ((M : ℚ)⁻¹ • a) b) := by
    rw [← w407663.w689758, w123946.w972854, w123946.w972854, map_mul, w457948.ex, w457948.w456816, mul_left_comm]
  have sc : (M : ℝ) • v382633 ((M : ℚ)⁻¹ • a) = v382633 a := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [v382633] <;> field_simp
  choose r hr using fun b : w529675 (Fin g) M => w232829 b
  refine ⟨fun b => ε (r b) * w972854 M ε θ ((M : ℚ)⁻¹ • a) b, κ * c, funext fun b => ?_⟩
  have w165243 : v779970 M Ω (v382633 a) b = v821038 M Ω (v382633 ((M : ℚ)⁻¹ • a)) b := by
    rw [w791820 w457948.sg, ← sc]
    rfl
  rw [← w699486, hκ, w165243, val, hr, ← w457948.ex]
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

end w439130.w611278.Dual
