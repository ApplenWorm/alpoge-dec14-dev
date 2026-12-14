module
public import P.M42796
public import P.M59638
public import P.M17602
public import P.M25131
public import P.M17797
public import P.M56492
public import P.M53533
public import P.M94274

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) (p : v921748 L)

theorem w965826 {u u' y : h.W.M.F} (hu : w950391 h u) (hu' : w950391 h u')
    (w339905 : w560912.w880964 u u') (h0 : u ⊞₂ u' = 0) (hk : w560912.w746031 u u' y)
    (hr : w560912.w880964 (h.w420401 p u) (h.w420401 p u')) :
    w560912.w746031 (h.w420401 p u) (h.w420401 p u') (h.w420401 p y) ∧ w530770 (h.w420401 p y) (h.w420401 p u) = w530770 y u ∧
      h.w420401 p (y ⊞₂ u) = h.w420401 p y ⊞₂ h.w420401 p u :=
  w334622.w965826 h p hu hu' w339905 h0 hk hr

theorem w100164 {ι : Type} (s : Finset ι) (g : w328301) (I : ι → Finset v642603)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    w560912.w880964 (h.w420401 p (w381257 s fun i => c i • (w036615.mk g (I i)).top h.W))
      (h.w420401 p (w381257 s fun i => c i • (w036615.mk g (I i)).v480196 h.W)) :=
  w334622.w100164 h p s g I hI c

theorem w405871 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) : h.w420401 p (w851296 h.W Z) = w851296 (h.A.res p.1.P) Z := by
  unfold w851296
  exact v166225.w576876 h p _ (w437213 w512847)

theorem w459508 (B : w036615) : h.w420401 p (B.top h.W) = B.top (h.A.res p.1.P) := by
  rw [w036615.v385934 (W := h.W), w036615.v385934 (W := h.A.res p.1.P), w058570.v050755, w058570.v050755,
    v166225.w925127, w405871 h p (w063112.w977788 _)]

theorem w516407 (B : w036615) : h.w420401 p (B.v480196 h.W) = B.v480196 (h.A.res p.1.P) := by
  unfold w036615.v480196 w457746
  rw [w058570.v050755, w058570.v050755, v166225.w925127, v166225.w576876 h p _ (w497121 _)]

theorem w122012 (B : w036615) (c : ℝ≥0) :
    w560912.w880964 (h.w420401 p (c • B.top h.W)) (h.w420401 p (c • B.v480196 h.W)) := by
  rw [v166225.w420401, v166225.w420401, w507421.w817772, w507421.w817772, ← v166225.w420401, ← v166225.w420401, w459508, w516407]
  exact (w036615.w224517 (W := h.A.res p.1.P) B).smul c

end w883580.Field.v690086.w993584
