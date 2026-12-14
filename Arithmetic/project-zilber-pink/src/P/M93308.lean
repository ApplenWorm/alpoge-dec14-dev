import P.M78562

open Filter
noncomputable section
namespace w439130.w906888
open w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w630197 Core)

namespace w225357
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} (c : Core W) {n : ℕ}

theorem w662355 : w322504.w289513 c.φ := c.w553964

theorem w717931 (N : w816164 c.W'.M) (D : ℕ) (t : (w702044 p)ˣ) (x : c.W'.M.F) :
    c.v133105 (w287216 (N.tor p D t) • x) = w287216 ((N.map (w662355 c)).tor p D t) • c.v133105 x := by
  rw [← N.w383202 (w662355 c)]
  exact w166058 (w662355 c) _ x

theorem w830636 {x y : c.W'.M.F} {δ : ℝ} : w623087 (c.v133105 x) (c.v133105 y) δ ↔ w623087 x y δ := w088271 (w662355 c)

theorem w105165 (N : w816164 c.W'.M) {x : c.W'.M.F} (h : N.w746031 x) : (N.map (w662355 c)).w746031 (c.v133105 x) :=
  (w080701.w391645 c.φ ((w662355 c) Unit)).2 h

theorem w854577 {ζ : w745122 c.W' n} {ξ : w672285 c.W' n} {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → w131897 → ZMod (p ^ n)} {l : A} {N : w816164 c.W'.M} (h : w849707 ζ ξ Z l N) :
    w849707 (w843581 c ζ) (fun Z w a => c.v133105 (ξ Z w a)) Z l (N.map (w662355 c)) := by
  refine ⟨fun a => w105165 c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← w717931]
  exact (w830636 c).2 hD

variable [NeZero p]

theorem w839234 {ζ : w745122 c.W' n} {ξ : w672285 c.W' n} (h : w606012 ζ ξ) :
    w606012 (w843581 c ζ) fun Z w a => c.v133105 (ξ Z w a) where
  base E a hE := congrArg c.v133105 (h.base E a hE)
  pull Z L w a w512847 hL hw := congrArg c.v133105 (h.pull Z L w a w512847 hL hw)
  w163620 Z w a g w512847 hw := (c.w436187 g _).symm.trans (congrArg c.v133105 (h.w163620 Z w a g w512847 hw))
  congr Z w w' a w512847 hw hd := congrArg c.v133105 (h.congr Z w w' a w512847 hw hd)
  w208618 Z l w512847 := by
    obtain ⟨_, hN⟩ := h.w208618 Z l w512847
    exact ⟨_, w854577 c hN⟩
  w215328 := by
    intro _ B _ _ _ _ Z Z' w512847 hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.w215328 (B := B) Z Z' w512847 hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, w854577 c k, w854577 c k'⟩
  w381272 E a α γ i χ ne hE hl := congrArg c.v133105 (h.w381272 E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem w717616 {Ω : w322504.{0} (w702044 p)} {φ : Ω.tov747052.Hom c.W'.M.tov747052} (h : w322504.w289513 φ) (x : Ω.F) :
    w322504.w842033 (c.φ.comp φ) (h.comp (w662355 c) Unit) x = c.v133105 (w322504.w842033 φ (h Unit) x) := w560912.ext rfl

def w776442 {ζ : w745122 c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → w131897 → ZMod (p ^ n)}
    (b : v741353 ζ κ j E) : v741353 (w843581 c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  w553964 β := (b.w553964 β).comp (w662355 c)
  w775305 β β' N N' ne hN hN' := by
    rw [w717616 c (b.w553964 β), w717616 c (b.w553964 β'), (c.w870966 _ _).1, b.w775305 β β' N N' ne hN hN']
  w166783 β y i hi := by rw [w717616 c (b.w553964 β), b.w166783 β y i hi]; rfl
  w919275 β i hi := by rw [w717616 c (b.w553964 β), b.w919275 β i hi]; rfl

theorem w765752 {ζ : w745122 c.W' n} {ξ : w672285 c.W' n} {κ : ℝ} (h : w168363 ζ ξ κ) :
    w168363 (w843581 c ζ) (fun Z w a => c.v133105 (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨w776442 c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (w088271 (w662355 c)).2 (hD x hx)
  rw [w166058 (w662355 c), w698757 _ _ (w662355 c)] at key
  exact key

end w225357

theorem w130746 : w225357 := fun _ _ _ _ c _ _ _ _ =>
  ⟨w225357.w839234 c, w225357.w765752 c⟩

end w439130.w906888
