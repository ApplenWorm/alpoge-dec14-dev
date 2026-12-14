import P.M68290
import P.M01178

noncomputable section

open MvPolynomial w341306 w675311.w124916

namespace w675311.G

open w844658 in
theorem w214702 : w369354 → w454377 := by
  intro _ N K R _ _ _ x O x0 o
  obtain ⟨l₀, n0, w382937⟩ := top O x0
  obtain ⟨B, h, d, k⟩ := ring (K := K) o n0 w382937
  refine ⟨B, Set.ext fun a => (h a).trans ⟨?_, ?_⟩, d, ⟨l₀, n0, fun j => (w269440 n0).2 (w382937 j)⟩, fun l n =>
    ⟨fun q => (k l (v620471 w382937 n q)).1, fun B' d' q => (k l (v620471 w382937 n fun j => (d' _ (q j)).1)).2 B' (fun a m => (d' a m).2) q⟩⟩
  · rintro ⟨f, g, m, a, b, e, r⟩
    exact ⟨f, g, m, l₀, a, b, n0, fun j => (w269440 n0).2 (w382937 j), (w824676 (pow_ne_zero _ n0)).2 e, r⟩
  · rintro ⟨f, g, m, l, a, b, n, q, e, r⟩
    exact ⟨f, g, m, a, b, ((w824676 (pow_ne_zero _ n)).1 e).trans (by rw [map_pow, map_pow, v620471 w382937 n q]), r⟩

end w675311.G
