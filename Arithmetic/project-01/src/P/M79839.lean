import P.M58505
import P.M57288

namespace w595962

theorem w172393 {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) (bound : w265983) (kernel : w628571)
    (w129731 : w028547) (dense : w278816) (equations : w161533 k) (w691511 : v633830) : v918386 := by
  intro e C w290733
  obtain ⟨N, c, hN, hc, h⟩ := bound
  obtain ⟨m, r, hm, hd⟩ := w691511 e k
  have main : w528229 (fun g => N g * (m g (N g) + 1)) fun g d =>
      r g (N g) * (c g (N g * (m g (N g) + 1)) + 1) * d + ((List.range (r g (N g))).map fun n => C n d).sum := fun g =>
    have ⟨a, b, i, t⟩ := h g
    have z := mul_ne_zero a (m g (N g)).succ_ne_zero
    ⟨z, b.mul_right _, hd C w290733 kernel w129731 dense equations g _ _ a
      (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans b)) i (t _ z (dvd_mul_right _ _))⟩
  refine ⟨⟨_, _, main, fun hC g => ?_⟩, fun he hC => ?_⟩
  · exact w823596.w686899.add (by fun_prop) (w823596.w686899.w980339 (w823596.w686899.map (by fun_prop) (hC.comp .snd .fst)))
  · obtain ⟨cm, cr⟩ := hm he hk
    have w335936 : Computable fun g => N g * (m g (N g) + 1) := w823596.w686899.mul hN (w823596.w686899.add (cm.comp .id hN) (.const 1))
    have w229224 : Computable fun x : ℕ × ℕ => r x.1 (N x.1) := (cr.comp .id hN).comp .fst
    refine ⟨_, _, w335936, ?_, main⟩
    exact w823596.w686899.add (w823596.w686899.mul (w823596.w686899.mul w229224 (w823596.w686899.add ((hc.comp .id w335936).comp .fst) (.const 1))) .snd)
      (w823596.w686899.w980339 (w823596.w686899.map (w823596.w686899.v377363 w229224) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end w595962
