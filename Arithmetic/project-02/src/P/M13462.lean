import P.M17173

namespace w439130.v240138
open w563048.V IsLocalRing w150982 w814978 w650600

theorem w374453 (h : w706501) : w121913 := by
  intro K L _ _ _ _ _ _ W hW f hf U hU m x
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨φ, hφ, w516402, w145733, w382967, el⟩ := w759696 hU (h.closure K L W hW f hf).2.2.1 hf m
  simp only [v782116.v807956, w382967, el]
  intro hb hQ
  obtain ⟨fin, -, -, top, cl, -, -, fr, -⟩ := h.closure K L W hW φ w516402
  obtain ⟨-, -, w042049, w182631⟩ := h.w354023 K L W hW φ w516402 U hU w145733
  obtain ⟨s, w763186, hs⟩ := clear (W := W) (x := x) hφ top fun Q le => hQ Q (w182631 Q le)
  have hB : ∀ V ∈ w037300 W φ, w163803 W.toSubring φ ≤ V.V.toSubring := fun V w575652 => w528226 V.above w575652.1
  obtain ⟨t, w014643, ht⟩ := v927822 (den W U φ) fin.toFinset (fun V => V.V.toSubring) (fun _ => x)
    (fun V w575652 s hs => hB V (fin.mem_toFinset.1 w575652) hs.1) fun V w575652 => by
      have w575652 := fin.mem_toFinset.1 w575652
      obtain ⟨T, w377402, le, hT⟩ := w493493 h.w952221 hU hφ V w575652
        (w290733 V w575652.1 w516402 (hV V).2.1 fun p => (((hV V).2.2.2 φ w575652).2 p).1)
      obtain ⟨P, hP⟩ := w042049 T w377402 le
      obtain ⟨t, a, b, c⟩ := fr T w377402 x (hb ⟨T, P⟩ w377402 hP)
      obtain ⟨r, w810203, hr⟩ := hT t ⟨a, b⟩
      refine ⟨r, w810203, (V.V.valuation_le_one_iff _).1 (le_trans ?_ ((V.V.valuation_le_one_iff _).2 (hB V w575652 c)))⟩
      rw [map_mul, map_mul]
      exact mul_le_mul_left hr _
  refine (w918562 hφ).2 ⟨s * t, mul_mem w763186 w014643, (cl _).2 ⟨?_, fun V w575652 => ?_⟩⟩
  · rw [mul_right_comm]; exact mul_mem hs (w116410 le_top w014643.1)
  · rw [mul_assoc]; exact mul_mem (hB V w575652 w763186.1) (ht V (fin.mem_toFinset.2 w575652))

end w439130.v240138
