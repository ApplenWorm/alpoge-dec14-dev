module
public import P.M52273
public import P.M59638
public import P.M90161
public import P.M28661
public import P.M27058
public import P.M69642

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w456370
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

def w883594 (ν : h.v001272) (t : v921748 L → h.W.M.F) (γ : w328301) : h.v001272 where
  supp := ν.supp
  n p := (h.v485645 p).v885041 (γ • t p)
  w907786 p := ((h.v485645 p).w453492 (γ • t p) (γ • t p)).2.1

theorem w571548 (p : v921748 L) (γ : w328301) (u t : h.W.M.F) :
    (h.v485645 p).b (γ • u) ((h.v485645 p).v885041 (γ • t)) = (h.v485645 p).b u ((h.v485645 p).v885041 t) := by
  rw [w058570.v050755, w058570.v050755, h.w275783 p γ t, h.w115964 p γ u]

theorem w329731 (ν : h.v001272) (t : v921748 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.v485645 p).v885041 (t p))
    (γ : w328301) {y : h.W.M.F} (hy : h.w152852 y) : h.w664959 (w883594 h ν t γ) (γ • y) = h.w664959 ν y := by
  have hH : h.v319926 (γ • y) = h.v319926 y := by
    rw [w058570.v050755]
    exact h.w828727 γ hy
  have hs : ∑ p ∈ (w883594 h ν t γ).supp, h.w866283 p * (h.v485645 p).b (γ • y) ((w883594 h ν t γ).n p) =
      ∑ p ∈ ν.supp, h.w866283 p * (h.v485645 p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by
      rw [show (w883594 h ν t γ).n p = (h.v485645 p).v885041 (γ • t p) from rfl, ht p hp, w571548 h p γ y (t p)]
  rw [v166225.w664959, v166225.w664959, hH, hs]

theorem w180613 (ν : h.v001272) (t : v921748 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.v485645 p).v885041 (t p))
    (γ : w328301) : h.w606687 (w883594 h ν t γ) = h.w606687 ν := by
  rw [v166225.w606687, v166225.w606687]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e : dist ((h.w167406 p).w640331 γ ((h.v485645 p).v885041 (t p))) v887503.o = dist ((h.v485645 p).v885041 (t p)) v887503.o := by
    conv_lhs => rw [← (h.w167406 p).w823544 γ]
    exact ((h.w167406 p).w733720 γ).dist_eq _ _
  rw [show (w883594 h ν t γ).n p = (h.v485645 p).v885041 (γ • t p) from rfl, ht p hp, w058570.v050755,
    h.w275783 p γ (t p)]
  exact congrArg (fun r => h.w866283 p * r) e

end w883580.Field.v690086.w456370
