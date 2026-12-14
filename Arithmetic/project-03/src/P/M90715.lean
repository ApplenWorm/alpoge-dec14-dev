import P.M43381
import P.M66835
import P.M77659
import P.M64908

namespace w595962

open w242173.K Matrix Complex MeasureTheory Relation

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w516181 (h : w421579 Ω) {t : ℝ} (k : ∀ a, ‖w385834 Ω a‖ ≤ t) : 1 ≤ t := by
  have e := w047628.w971586 h 0
  have z : w047628.v722287 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [w047628.v722287]
  simp only [w047628.co, w047628.w279812, z, zero_dotProduct, mul_zero, add_zero, neg_zero, w047628.w287139, one_mul] at e
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := w047628.w778835 0) (f := fun x => w385834 Ω (0, x))
    (by simp [w047628.w907786]) fun x _ => k _
  rw [e] at this
  simpa [measureReal_def, w047628.w907786] using this

theorem w873937 (h : w421579 Ω) : ∃ t : ℝ, ∀ a, ‖w385834 Ω a‖ ≤ t := by
  obtain ⟨K, k⟩ := w965236 h.2
  simp only [← w722466 h.1, w498997]
  exact ⟨_, fun a => k.w570533 (w751397 none) a (m := 0) fun l => by
    simpa [w463381] using h.2.posSemidef.dotProduct_mulVec_nonneg _⟩

theorem w408342 (h : w421579 Ω) : ∃ W, ReflTransGen v155653 Ω W ∧ w421579 W ∧ (∀ i j, |(W i j).re| ≤ 1 / 2) ∧
    w938826 (W.map im) ∧ ∀ c, ∃ a, ‖w385834 W c‖ = ‖w385834 Ω a‖ := by
  obtain ⟨U, hU⟩ := w817220 h.2
  have u : IsUnit (U : Matrix (Fin g) (Fin g) ℤ).det := (isUnit_iff_isUnit_det _).1 U.isUnit
  have s₁ := v155653.rotate Ω _ u
  have n₁ := w683743 h _ u
  have e : w336057 U (Ω.map im) = ((((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω *
      (U : Matrix (Fin g) (Fin g) ℤ).map (↑) : Matrix _ _ ℂ)).map im := by
    ext i j
    simp [w336057, mul_apply]
  rw [e] at hU
  generalize (((U : Matrix (Fin g) (Fin g) ℤ).map (↑))ᵀ * Ω * (U : Matrix (Fin g) (Fin g) ℤ).map (↑) :
    Matrix _ _ ℂ) = W at s₁ n₁ hU
  have h₁ := s₁.w499241 h
  have hS : (of fun i j => -round (W i j).re).IsSymm := IsSymm.ext fun i j => by simp [h₁.1.apply]
  have s₂ := v155653.translate W _ hS
  refine ⟨_, (ReflTransGen.single s₁).tail s₂, s₂.w499241 h₁, fun i j => ?_, ?_, fun c => ?_⟩
  · simpa [← sub_eq_add_neg] using abs_sub_round (W i j).re
  · convert hU using 1
    ext i j
    simp
  · obtain ⟨a, ha⟩ := w921213 h₁ _ hS c
    exact (n₁ a).imp fun _ => ha.trans

theorem w453894 (h : w421579 Ω) : ∃ W, v354052 W ∧ ReflTransGen v155653 Ω W := by
  obtain ⟨t, ht⟩ := w873937 h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * t ^ 4) (one_lt_two (α := ℝ))
  replace hk : ∀ a, 2 * ‖w385834 Ω a‖ ^ 4 ≤ 2 ^ k := fun a => le_trans (by gcongr; exact ht a) hk.le
  clear ht
  induction k generalizing Ω with
  | zero =>
    have := w516181 h (t := 9 / 10) fun a =>
      le_of_pow_le_pow_left₀ four_ne_zero (by norm_num) (by linarith [hk a])
    norm_num at this
  | succ k ih =>
    obtain ⟨W, s, hW, re, w270717, n⟩ := w408342 h
    by_cases d : ∀ i, 1 / 2 ≤ (W i i).im
    · exact ⟨W, ⟨hW.1, re, d, w270717⟩, s⟩
    obtain ⟨i, d⟩ := not_forall.1 d
    obtain ⟨W', r, s'⟩ := ih ((v155653.invert W i).w499241 hW) fun c => by
      obtain ⟨a, ha⟩ := w385081 hW i c
      obtain ⟨b, hb⟩ := n a
      have small : ‖W i i‖ ^ 2 ≤ 1 / 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 (re i i), w198538 hW i]
      have := hk b
      rw [show ‖w385834 (w452761 i W) c‖ ^ 4 = ‖W i i‖ ^ 2 * ‖w385834 Ω b‖ ^ 4 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, ha, hb, mul_pow, ← pow_mul]]
      nlinarith [pow_nonneg (norm_nonneg (w385834 Ω b)) 4, pow_succ (2 : ℝ) k]
    exact ⟨W', r, (s.tail (v155653.invert W i)).trans s'⟩

end w595962
