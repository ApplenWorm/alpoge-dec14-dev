import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w570843 : w264740 := by
  intro hA L Ω _ _ _ t hb N N' b
  have w250711 := hA.mean L Ω t hb
  refine ⟨?_, fun e u ζ γ h k n c hc hn => ?_⟩
  · obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := w250711.w405995 N b
    obtain ⟨e, u, ζ, γ, h1, h2, h3, h4, h5, w911673, h7, w376869, -⟩ := w250711.w050328 N N' b w hw hwu
    have : e * w553964 (b.1 u) = b.v791575 N := by rw [← hwu, ← h2, map_pow, w814998]
    exact ⟨e, u, ζ, γ, h1, h3, ⟨pos_of_mul_pos_right (this ▸ hu) (Nat.cast_nonneg e), this⟩, h4, h5, w911673, h7, w376869⟩
  have hL : ∀ (g : Ω ≃ₐ[N.1] Ω) (x : L), g (algebraMap L Ω x) = algebraMap L Ω x := fun g x =>
    g.commutes ⟨_, N.1.algebraMap_mem (algebraMap L _ x)⟩
  have hk : ∀ k : ℕ, (∀ a, b.1 ((γ ^ k) a) = b.1 a) ∧ (γ ^ k) u = algebraMap L Ω (ζ ^ k) * u := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨fun a => by rw [pow_succ', AlgEquiv.mul_apply, ← h.w727026, ih.1], ?_⟩
      rw [pow_succ', AlgEquiv.mul_apply, ih.2, map_mul, hL, h.w991115, pow_succ, map_mul, mul_assoc]
  have hu : u ≠ 0 := by
    rintro rfl
    simpa [w553964] using h.size.1
  have w916552 := pow_ne_zero n hu
  have h0 := (Valuation.ne_zero_iff b.1).2 hc
  have w918091 := (Valuation.ne_zero_iff b.1).2 w916552
  rw [← w814998, ← map_pow] at hn
  have h1 : b.1 (c / u ^ n) = 1 := by
    rw [map_div₀, le_antisymm ((w240364 w918091 h0).1 hn.ge) ((w240364 h0 w918091).1 hn.le), div_self w918091]
  obtain ⟨a, rfl⟩ : ∃ a, c = a * u ^ n := ⟨c / u ^ n, by field_simp⟩
  rw [mul_div_cancel_right₀ _ w916552] at h1
  have ha : a ≠ 0 := left_ne_zero_of_mul hc
  obtain ⟨x, hx⟩ := w250711.residue b a h1.le
  have e1 : (γ ^ k) (a * u ^ n) / (a * u ^ n) - algebraMap L Ω (ζ ^ (k * n)) =
      algebraMap L Ω (ζ ^ (k * n)) * (((γ ^ k) (a - algebraMap L Ω x) - (a - algebraMap L Ω x)) / a) := by
    rw [map_mul, map_pow, (hk k).2, map_sub, hL, pow_mul, map_pow _ _ n, mul_pow]
    field_simp
    ring
  rw [e1, map_mul, map_div₀, h1, div_one]
  exact mul_lt_one_of_nonneg_of_lt_one_right (b.v179990 _) zero_le
    (b.1.map_sub_lt (((hk k).1 _).trans_lt hx) hx)

end w439130.w902588.w526801
