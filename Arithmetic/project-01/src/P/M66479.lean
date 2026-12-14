import P.M91512
import P.M83943
import P.M68655
set_option autoImplicit false

namespace w675311.F
open MvPolynomial
theorem w846737 : w345249 → v265048 := fun o N c k J _ _ _ G x hI w942729 hx => by
  obtain ⟨P, a, b, d, e, r, t, w⟩ := w447294.v044035 hI (fun y w253539 hy => by
    obtain ⟨ι, κ, h, h1, h2⟩ := w942729 k (RingHom.id k) y ⟨w253539, hy⟩
    rw [eval₂_mul] at h2
    obtain ⟨P, p, q⟩ := o.w631862 N c k (G ∘ ι) κ y (fun i => hy _ (Ideal.subset_span ⟨ι i, rfl⟩)) (right_ne_zero_of_mul h2)
    exact ⟨P, p, fun f => (q f).trans ⟨fun ⟨g, u, v⟩ => ⟨g, u, Ideal.span_mono (Set.range_comp_subset_range ι G) v⟩,
      fun ⟨g, u, v⟩ => ⟨h * g, (map_mul (eval y) h g).trans_ne (mul_ne_zero (left_ne_zero_of_mul h2) u), by rw [mul_assoc]; exact w456837.w121878 h1 v⟩⟩⟩) hx.1 hx.2
  exact ⟨P, a, b, d, e, r, t, fun l => ⟨(w l).1, (w l).2.1, fun f m _ => ⟨0, Ideal.mul_mem_left _ _ ((w l).2.2 f m)⟩⟩⟩
end w675311.F
