import P.M96529
import P.M06476

namespace w595962

open w242173.K Matrix

open NumberField Height Module w277889

variable {g N M : ℕ}

theorem w343493 (hP : w824741) (hC : w775907) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ) l χ u w (α β : ℂ),
      w421579 Ω → w134742 χ → α ≠ 0 → v220501 N M (v422919 M l) χ (w324956 Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      v220501 N M (v422919 M l) χ (w324956 Ω) ∘ .inr ∘ .inr = β • (i ∘ w) → logHeight u ≤ logHeight w + c * finrank ℚ L) :
    w355689 g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, w269957, hy⟩ := z.w799957
  obtain ⟨χ, m, n⟩ := w501563 hP hC hM h₄ z.w499241
  have w456816 (b) : w385834 z.Ω (v749107 b) = κ * z.i (z.y b) := congrFun hy b
  have w636601 (b) : w324956 z.Ω (v749107 b) none = κ * z.i (z.y b) := (hP g _ z.w499241 _).1.trans (w456816 b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [w456816, o, map_zero, mul_zero])
  have w109557 : w183200 g ≠ 0 := by
    unfold w183200
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * w183200 g + 1)) (fun x => (w ^ w183200 g) x.1 * z.y x.2)
    ((∏ c, w385834 z.Ω (v749107 (χ c))) ^ 4 * κ ^ ((g + 2) * w183200 g + 1)) ((M ^ g * μ) ^ w183200 g * κ) z.w499241 m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ w269957))
    (funext fun b => by simp [v220501, w636601, w456816, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * v466447 N z.Ω (v422919 M l) I) ^ w183200 g * w324956 z.Ω (v749107 b) none = _
      simp only [hw, w636601, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply, map_pow, mul_pow]
      ring)
  have w253539 := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ w183200 g) x.1 * z.y x.2) ≤ w183200 g * logHeight w + logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ w183200 g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using w253539
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ w183200 g := Nat.one_le_cast.2 w109557.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem w549644 {α : Type} [Primcodable α] {g M R : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => w211005 (g x) (M x) (R x) := by
  unfold w211005 w310339 w982784 w345416 w561475 w183200
  fun_prop

end w595962
