import P.M77659
import P.M51034
import P.M89814

namespace w595962

open w242173.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem w967167 (T : v818345 ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z, w421579 Z → w421579 (f Z))
    (h₂ : ∀ Z, w421579 Z → ∃ Y, w421579 Y ∧ f Y = Z) (h₃ : ∀ Z, w421579 Z → ∃ κ, T.w643928 Z (f Z) κ) (h : w421579 Ω) :
    ∃ γ : w618230 ν, γ.v223920 ∧ γ.w891620 Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.w484661
  have k : ∀ Z, w421579 Z → γ.w891620 Z (f Z) := fun Z w512847 => (h₃ Z w512847).elim fun κ => hγ _ _ κ w512847 (h₁ Z w512847)
  refine ⟨γ, ⟨fun Z w512847 => ⟨_, h₁ Z w512847, k Z w512847⟩, fun Z w512847 => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z w512847
  exact ⟨Y, hY, k Y hY⟩

theorem v155653.w484661 (s : v155653 Ω W) (h : w421579 Ω) : ∃ γ : w618230 ν, γ.v223920 ∧ γ.w891620 Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := w866868 hS
    have := w967167 T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k => w368538 k hS)
      (fun _ k => w793610 k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := w756514 hU
    have := w967167 T (f := fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => w974912 k hU) (fun _ k => w272194 k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact w967167 _ (fun _ k => w711506 k i)
      (fun _ k => w684166 k i) (fun Z k => ⟨_, w432085 k i⟩) h

theorem w923339 (c : Relation.ReflTransGen v155653 Ω W) (h : w421579 Ω) : w421579 W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.w499241 ih

theorem w503005 : w038650 := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := w618230.w280352 (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.w484661 (w923339 c h)
    obtain ⟨ε, hε⟩ := γ.w904714 δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z w512847 => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, w512847, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, w512847, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z w512847
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem w814561 : w824741 := fun _ _ h a =>
  ⟨w722466 h.1 a, fun m j => by rw [w814401, add_comm]⟩

theorem w359012 : w775907 := by
  intro g Ω h q
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.w937067 (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + v749107 b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e => hb ?_⟩
  · ext i <;> simp [v749107, v422919, w502884, div_eq_inv_mul]
  · simp [w242173.K.v821038, v159054, smul_smul, e]

end w595962
