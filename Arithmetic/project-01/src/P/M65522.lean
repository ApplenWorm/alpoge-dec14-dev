import P.M55354
import P.M72690

set_option autoImplicit false
namespace w258468.w069090
open w803620 w955610 w740347.w196953.J Set

theorem w267368 (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w102785 : w803620.w866873) (w107538 : w803620.w951829) (w840570 : w803620.w931621) (w170514 : w258468.w786402) : w258468.w630782 := by
  rintro k K _ _ _ _ fg σ _ _ z D f ι _ x O b J π m c e g w ⟨a, x1⟩ ⟨w277002, w841755, u, i, d, hu⟩ w160708 un w113447 le
  obtain ⟨o, -, -, up, -⟩ := w102785 k K fg σ O u i d
  obtain ⟨w579066, w156992, -⟩ := w170514 k K fg σ z D f O _ o.2 w160708
  obtain ⟨g1, g2⟩ := w672876 w676138 w824676 w107538 w840570 f w277002 (y := fun a => x (J a) / x b) (fun j => ⟨J j, rfl⟩) hu w579066 w113447
  have vb : 0 < O.valuation (x b) := (Valuation.pos_iff _).2 w277002
  have l : ∀ j, O.valuation (x j) ≤ O.valuation (x b) := fun j => by
    have := (O.valuation_le_one_iff _).2 (w841755 j)
    rwa [map_div₀, div_le_one₀ vb] at this
  have n0 : x b ^ c * w ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ w277002) (pow_ne_zero _ w579066)
  have w687516 : 0 < O.valuation (x b ^ c * w ^ m) := (Valuation.pos_iff _).2 n0
  rcases lt_or_ge (O.valuation (g / (x b ^ c * w ^ m))) 1 with q | q
  · refine ⟨_, g2, ?_⟩
    have p : w369767 O (Function.update u i π i) := by rwa [Function.update_self]
    obtain ⟨-, D', f', ch, w374330⟩ := w537204 w676138 w107538 f (up π un) p
    have w726233 := drop o.2 (w374330 i) un (by simpa using f'.dual i i) (N := e) (by
      rw [map_div₀, le_div_iff₀ w687516, ← map_pow, ← map_mul, ← mul_assoc]
      exact le) q
    have wl : O.valuation w ≤ O.valuation (w707046 D (Function.update u i π)) := by
      simpa using ((w840570 k K fg σ z D f O o).2.1 _ i 1 w 1 (up π un) p).1 ⟨_, w160708.1, by simp [w]⟩
    rw [← Function.update_idem (a := i) π _ u, ch (Function.update _ _ _), w215508 f'.dual,
      show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 1) * (w * π ^ e) by ring, map_mul, map_mul _ (_ * _), map_mul _ w, map_mul _ (w707046 D _), map_pow _ π]
    exact mul_le_mul' le_rfl (mul_le_mul' wl w726233)
  · refine ⟨_, g1, ?_⟩
    rw [map_div₀, one_le_div₀ w687516] at q
    rw [show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = π ^ e * (x b ^ c * w ^ m) * (x b ^ (2 * Fintype.card σ) * w) ^ 2 by ring, map_mul, map_mul _ g, map_mul, map_pow]
    exact mul_le_mul' ((mul_le_of_le_one_left' (pow_le_one' un.2.1.le e)).trans q) le_rfl
end w258468.w069090
