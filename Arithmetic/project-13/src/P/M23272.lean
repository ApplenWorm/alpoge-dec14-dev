import P.M80674

section

namespace w439130.V.w618655
variable {G G' : ℕ → ℕ}

namespace w767388

theorem v904578 (h : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x * y ≤
    G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy])
      (h.w738684 (i := i) (b := b) (y := 2) le_rfl (by omega))

end w767388

end w439130.V.w618655
