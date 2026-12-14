import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

variable {A : v746865} {d : v622112 A} {n : ℕ}

private theorem w564412 (hM : w267573) (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915}
    {p p' m : ℝ} (h : w889322 S Z p m) (hp : p ≤ p') : w889322 S Z p' m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP w982678 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP w982678
  exact ⟨E, hM _ Z E p p' hE hp⟩

private theorem w040605 (w975856 : w048154) (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → v936915}
    {p m : ℝ} (h : w889322 S Z p m) (hL : ∀ α, Loc (Z α)) (g : w354531) : w889322 S (w060389 g Z) p m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP w982678 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP w982678
  exact ⟨_, w975856 _ Z E p hE hL g⟩

private theorem w230693 (hO : w623570) (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z Z' : σ → v936915}
    {p m π : ℝ} (h : w889322 S Z p m) (w512847 : w932892 Z Z' π) : w889322 S Z' (p + π) m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP w982678 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP w982678
  exact ⟨E, hO _ Z Z' E p π hE w512847⟩

theorem w493073 : w317412 := by
  intro w763812 A d n K hK σ _ _ Z Z' z g hC hz hcard
  obtain ⟨w807590, -⟩ := w763812.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w479898, w975856, -, -, -, -, -, -, w546358, -, -, -, -⟩ := w763812.var
  have hsum : ∑ α, 2 * Real.exp (n * K.S.w794754 - z α) ≤ K.π := by
    calc ∑ α, 2 * Real.exp (n * K.S.w794754 - z α) ≤ ∑ _α : σ, 2 * Real.exp (n * K.S.w794754 - K.w922789) :=
          Finset.sum_le_sum fun α _ => by
            have := hz α
            gcongr
      _ = (Fintype.card σ : ℝ) * (2 * Real.exp (n * K.S.w794754 - K.w922789)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K.Q : ℝ) ^ 15 * (2 * Real.exp (n * K.S.w794754 - K.w922789)) := by
          have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
          have := Real.exp_pos (n * K.S.w794754 - K.w922789)
          gcongr
      _ = 2 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.S.w794754 - K.w922789) := by ring
      _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.w794754 - K.w922789) := by
          have h₁ := hK.w189020 (i := 15) (j := 60) (by norm_num)
          have h₂ := hK.w654653 15
          have h₃ := Real.exp_pos (n * K.S.w794754 - K.w922789)
          gcongr
          linarith
      _ ≤ K.π := hK.w987722.2.2
  have hπ := hK.w987722.1
  have h₀ := w807590 K.S Z z 0 hC
  have h₁ : w889322 K.S Z K.π 0 := w564412 w546358 K.S h₀ (by linarith)
  refine ⟨h₁, w564412 w546358 K.S h₁ (by linarith), fun hZ' => ?_⟩
  exact w564412 w546358 K.S (w230693 w479898 K.S (w040605 w975856 K.S h₁ hC.1 g) hZ') (by linarith)

end w439130.E.w816080
