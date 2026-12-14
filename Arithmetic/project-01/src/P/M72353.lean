import P.M45289
import P.M20332

open MvPolynomial

namespace w675311.E
open w502376

theorem w945107 : v119115 → w990209 → w838211 := by
  intro o _ N d k J _ _ _ _ G hG c
  refine ⟨fun s e x hx => ?_, fun h => v417229 fun x x0 hx => w815428 o.w515110 hx fun e => ?_⟩
  · obtain ⟨ι, κ, h, a, b⟩ := s k (RingHom.id k) x ⟨hx.1, fun f hf =>
      (show gen G ≤ RingHom.ker (eval x) from Ideal.span_le.2 (Set.range_subset_iff.2 hx.2)) hf⟩
    have b : eval x h * eval x (v015178 G ι κ) ≠ 0 := (map_mul (eval x) h _).symm.trans_ne b
    refine ⟨ι, κ, right_ne_zero_of_mul b, fun j => ?_⟩
    obtain ⟨q, p, z⟩ := v779970 e x (fun i => (hG (ι i)).totalDegree_le) (hG j).totalDegree_le (a j) (left_ne_zero_of_mul b)
    exact ⟨q, fun i => ⟨p i, fun _ => trivial⟩, z⟩
  · obtain ⟨ι, κ, a, b⟩ := h e x ⟨x0, hx⟩
    exact ⟨ι, κ, a, fun j => (b j).imp fun _ => And.right⟩

end w675311.E
