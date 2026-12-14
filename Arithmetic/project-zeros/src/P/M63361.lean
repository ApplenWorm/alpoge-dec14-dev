module

public import P.M51174
import P.M18208

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w615083
variable {P : Type} (G : w615083 P)

theorem w517370 (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) (G.w281695 p q s) = |r - s| * G.d p q :=
  w668215.w517370 G p q hr hs
theorem w510065 (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.w281695 p q r) (G.w281695 p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' :=
  w668215.w510065 G p q p' q' hr
theorem w335284 (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.w281695 a b s) :=
  w668215.w335284 G a b q
theorem w973105 (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.w281695 a b s)) r :=
  w668215.w973105 G a b q h0 h h1

theorem w773758 (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.w281695 a b r))
    (hd : HasDerivAt (fun s => G.d q (G.w281695 a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : v297605) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.w281695 a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.w735106 ∧ (∀ O, G.v974137 O → F'.v974137 O) ∧
      ∀ (x : w048932 P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.w185712 N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N :=
  w668215.w773758 G a b q r θ hr hθ hab hq hd A B Q c hA hB hQ hc

end w615083

end w357961
