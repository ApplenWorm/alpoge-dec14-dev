import P.M33989
import P.M75217
import P.M03145
set_option autoImplicit false
namespace w258468.w949994.W
open w258468.W w803620

theorem w359568 (w761743 : w803620.w942037) : w258468.W.w342995 := by
  refine ⟨fun s => (s + 1) * ((s * (s + 1)) ^ s + 1), fun s => w488775.mono (j := 5) (.mul (.v639272 .v570375) (.v639272 (.pow (.mul .v570375 (.v639272 .v570375)) .v570375))), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D w357546 ι _ x top hs l u ⟨_, u0, w113447, w907786⟩ t _ w hw dep
  obtain ⟨A, w160042, d, e⟩ := v537254 (n := Fintype.card σ) (s := s) x top (by rw [← w357546.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]) (fun b w277002 =>
    ⟨w392597 D (l * b), u ^ b, pow_ne_zero _ u0, (w761743 k K fg σ z D w357546 _).1, w907786 b w277002, fun τ _ y a hy ha => w106561.2 fun O hO => by
      have w747348 := (w258468.w949994.w161048 (b := x) (O := O)).1 le_rfl
      rw [mul_comm l, mul_comm (u ^ b)]
      refine ((w113447 O hO).pow b).smul ?_
      rw [inv_pow, mul_inv_le_iff₀ (pow_pos (zero_lt_one.trans_le w747348.1) _), one_mul, map_prod]
      refine (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left₀ zero_le (w258468.w949994.w433986 O hO.2 w747348.2 (hy i)) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ w747348.1 ha⟩) w hw dep
  refine ⟨A, w160042, d.trans (Nat.mul_le_mul (by omega) (Nat.succ_le_succ ?_)), e⟩
  rcases Nat.eq_zero_or_pos s with rfl | p
  · rw [Nat.le_zero.1 hs]
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _).trans (Nat.pow_le_pow_right (Nat.mul_pos p s.succ_pos) hs)

end w258468.w949994.W
