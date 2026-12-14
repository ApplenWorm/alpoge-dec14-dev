import P.M18148
import P.M52595

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace w675311

theorem w494840 : v119115 → w005902 → w164811 := by
  intro o _ N n d E R J _ _ _ _ _ G l S x D _ hp a b hm α hα
  obtain ⟨P, hP, w903072, -⟩ := hm.integral (AlgebraicClosure E) (algebraMap E _)
  obtain ⟨f1, f2, w207706⟩ := o.field N E (AlgebraicClosure E) (v609327 (gen G))
  have hP' : P = (v609327 (gen G)).map (map (algebraMap E (AlgebraicClosure E))) := by
    rw [(o.sat N E (gen G)).2.1] at f2
    rw [← f2]
    exact Ideal.ext w903072
  refine w590152.v537254 x l hp.one hp.top (v609327 (gen G)) hp.w630204.2 P (fun f => ?_) (fun u v β h => ?_) α hα
  · rw [hP', ← Ideal.mem_comap, f1]
  · obtain ⟨π, hπ⟩ := w590152.proj E (AlgebraicClosure E)
    obtain ⟨g, h1, h2⟩ := w207706 (Fin 2) Unit (fun _ => ![u, -v]) ![C 1, C β] π fun _ => by
      rw [← hP', Fin.sum_univ_two]
      simpa [sub_eq_add_neg] using h
    have h3 := h2 ()
    rw [Fin.sum_univ_two, w590152.const π 1 (g 0) (h1 0), w590152.const π β (g 1) (h1 1), hπ] at h3
    exact ⟨π β, by simpa [sub_eq_add_neg] using h3⟩

end w675311
