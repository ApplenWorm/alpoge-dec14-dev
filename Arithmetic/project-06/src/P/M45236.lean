module
public import P.M91096
public import P.M80534
public import P.M58271
public import P.M14001

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

theorem w487995 (hF : w286646) (w513829 : w871048) (hO : w828645) (hSt : w579688)
    (hI : w158472) (hL : w418246)
    (hH : w794603) (hD : w682677) (hS : w303052) : w915354 := by
  intro p _ t N₀ m₀ c F hp ht H
  obtain ⟨A, r, b, β, n, m, R, h⟩ := H.w934492 hF hp ht
  exact ⟨N₀ / 50000, A, r, b, β, n, m, R,
    { pos := h.pos
      pole := h.pole
      expansion := h.expansion
      w201653 := h.w201653
      level := h.level
      tensor := h.tensor
      twist := h.twist
      w635701 := h.w635701
      w013419 := h.w013419
      order := fun ψ τ₁ τ₂ s hψ hs => h.order ψ τ₁ τ₂ s hψ hs
      ne_zero := fun ψ τ₁ τ₂ hψ hX => h.v915263 hF w513829 hO hSt H ht ψ τ₁ τ₂ hψ hX
      size := fun ψ τ₁ τ₂ hψ => h.size w513829 hI hL hH hD hS H hp ht ψ τ₁ τ₂ hψ }⟩

end w387988
