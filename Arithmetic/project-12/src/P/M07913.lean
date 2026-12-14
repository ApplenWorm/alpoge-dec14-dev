import P.M70719

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

namespace w265480
variable {κ : Type} [Field κ] {G : w265480 κ}

theorem w315924 {t s s' y y' u u' : κ} (ht : t ∉ G.C) (hs : G.H t 1 s) (hs' : G.H t 1 s')
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (w659517 : s ^ 2 + s = s' ^ 2 + s' * t)
    (e1 : (s + s' * t) ^ 4 * t = t ^ 7 * y + y')
    (e2 : (s ^ 2 + s) ^ 4 * t = t ^ 7 * u + u') :
    ∃ w488808 ∈ G.C, u = w488808 ^ 2 * t ^ 2 ∧ (s ^ 2 + s) ^ 4 = w488808 ^ 2 * (1 + t) ^ 8 := by
  have two := G.two
  obtain ⟨hy2, hy1, -⟩ := low ht (g := (s + s' * t) ^ 4) (by hh) hy hy' e1
  obtain ⟨hu2, hu1, -⟩ := low ht (g := (s ^ 2 + s) ^ 4) (by hh) hu hu' e2
  have hka : G.H t 0 (s' ^ 4 + t ^ 2 * y) := v193183 (w139014 4) (show G.H t 4 (s' ^ 4 + t ^ 2 * y) by hh)
    (show G.H t (4 + 0) (s ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by hh) (by c2 two, two)
  have w694113 : u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 = 0 := v665726 ht (w139014 6)
    (show G.H t 2 (u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2) by hh)
    (show G.H t 4 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + ((s + s' * t) ^ 4 + t ^ 6 * y) ^ 2 +
      (s' ^ 4 + t ^ 2 * y) * t ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by hh) (by c2 two, two) (by norm_num)
  have w955374 : u = (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 := by c2 two, w694113
  have w033666 := v665726 ht (w139014 4) (x := y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4)
    (show G.H t 8 (y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4) by hh)
    (show G.H t 2 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + (s' ^ 4 + t ^ 2 * y) ^ 2) by hh)
    (by c2 two, t ^ 6 * w955374 + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * w659517) (by norm_num)
  refine ⟨s' ^ 4 + t ^ 2 * y, H.toC hka, w955374, ?_⟩
  c2 two, t ^ 4 * w033666 + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * w659517
end w265480

end w439130.w208215
