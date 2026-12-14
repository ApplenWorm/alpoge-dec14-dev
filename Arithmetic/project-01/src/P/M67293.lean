import P.M94713
import P.M23096

set_option autoImplicit false

open MvPolynomial Topology w341306

namespace w675311

theorem w460022 : w090445 → w289150 → w230632 := by
  intro w515110 w667821 N c G κ x f g y h0 h1 hy h2
  obtain ⟨σ, hσ, h3⟩ := w667821 N c G κ x h0 h1
  obtain ⟨w630743, w367541⟩ := w515110 N c ℂ G κ x h0 h1
  obtain ⟨h, n, m⟩ := w367541 (gen G ⊔ Ideal.span {g}) f fun r => by
    obtain ⟨p, hp⟩ := v511044.v393700 hy (r + 1)
    obtain ⟨q, hq, hm⟩ := w630743 (f - g * p) (r + 1)
    obtain rfl := v511044.w854533 hσ (h3.self_of_nhds.2.2 h0) (h3.mono fun _ u => ⟨u.1, u.2.1⟩) h2 hp hq hm
    rw [map_zero, sub_zero] at hm
    rw [← sub_add_cancel f (g * p)]
    exact add_mem (SetLike.le_def.1 (sup_le_sup le_sup_left (Ideal.pow_le_pow_right r.le_succ)) hm)
      (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g))))
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton'.1 hb
  exact ⟨h, f', n, by rwa [← e, add_sub_cancel_right]⟩

end w675311
