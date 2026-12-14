module

public import P.M12905

public import P.M90316

import P.M81457

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701

open w903466

variable {p : ℕ} [Fact p.Prime]

theorem w690612 {M : w322504.{0} (w702044 p)} {Ξ w264715 : M.F} (w943557 : w560912.w880964 Ξ w264715)
    (C : Finset (OnePoint (ZMod p))) {x y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ C, w560912.w746031 Ξ w264715 (y v)) (h : ∀ v ∈ C, w623087 Ξ (x v) (y v)) (s) :
    w225675 (v812354 p C x s) ≤ w225675 (v812354 p C y s) ∧
      (w225675 (v812354 p C y s) ≤ w225675 (v812354 p C x s) → 3 ≤ C.card → s ∉ C →
        w623087 Ξ (v812354 p C x s) (v812354 p C y s)) := by
  obtain ⟨N, d, _, hd, hcomm⟩ := w484135 Ξ
  have hgx : v812354 p C (fun v => d.w392085 (x v)) s = v812354 p C (fun v => d.w392085 (y v)) s :=
    w996528 (fun v w573381 => dist_eq_zero.mp ((w271828 hd _ _).symm.trans (h v w573381))) s
  have hfy := hcomm C y s (w494516 w943557 hy s).le
  have hny : w225675 (v812354 p C (fun v => d.w392085 (x v)) s) = w225675 (v812354 p C y s) := by
    rw [hgx, ← hfy, w322504.w976979.w785356]
  refine ⟨(w957143 p _ _ _ d _).trans hny.le, fun heq h3 hs => ?_⟩
  have hfx : d.w392085 (v812354 p C x s) = v812354 p C (fun v => d.w392085 (x v)) s :=
    w220537 p _ _ d (by rwa [Finset.card_map]) (by simpa using hs) (hny.le.trans heq)
  unfold w623087
  rw [w271828 hd, hfx, hgx, ← hfy, dist_self]

end w357961.w080701
