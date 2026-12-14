import P.M35075
import P.M15001
import P.M08198

namespace w595962

open w814108 NumberField Module w217432 w357067 w357067.w664428 w892023

theorem w004965 (h : w439130.w611278.w566884) : w152008 := fun g ε hε => by
  obtain ⟨M, hM, w376869, C, hC⟩ := w550484 h g hε
  obtain ⟨Φ, hΦ⟩ := w185782
  refine ⟨M, hM, w376869, fun d m hm => ⟨w032286 (g + M + d + m), (g + ε) * Φ (w032286 (g + M + d + m)) +
    ((Finset.range (w032286 (g + M + d + m) + 1)).sup C : ℕ), ?_⟩⟩
  rintro K _ A S σ U t u Ω N hK rfl good x w976298 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN hm ker exp
  obtain ⟨L, _, y, e, deg, le, w420516⟩ := w391618 (n := w807688.dim A + M + d + m)
    (hK.trans (by omega)) (by omega) hM (by omega) w376869 good (b.v482476 hm q) (by omega) hm (by omega) fun _ => b.w384715 hm q
  refine ⟨L, inferInstance, y, e, deg, ?_⟩
  rw [← mul_div_assoc, ← add_assoc, ← mul_add]
  refine (div_le_div_of_nonneg_right (hC L y) (Nat.cast_nonneg _)).trans ?_
  rw [add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hΦ K L _ S le deg w420516) (by positivity))
    ((div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range_succ_iff.2 deg))))

end w595962
