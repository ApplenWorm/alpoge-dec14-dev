module
public import P.M98724
public import P.M63302
public import P.M31661
public import P.M17602

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L}

theorem w995125 (p : v921748 L) {u x : h.W.M.F} (hu : w950391 h u) (hx : w950391 h x) :
    w316019 (h.v485645 p) u x = 0 := by
  have hu0 := hu.w745794
  have hx0 := hx.w745794
  have hiso := hu.v939934 (w448696 h) p hx
  have hb := ((h.v485645 p).w429547 u x).2 ((h.v485645 p).v885041 x) ((h.v485645 p).w453492 x x).2.1
  rw [(h.v485645 p).w128974, w738729 hu0, w738729 hx0, dist_comm, hiso, w903466.v758105] at hb
  have hnn := w992500 (h.v485645 p) hu0 hx0
  unfold w316019 at hnn ⊢
  linarith

theorem w065827 (p : v921748 L) {x x' T T' Λ : h.W.M.F} (hx : w950391 h x) (hx' : w950391 h x')
    (hT : w950391 h T) (hT' : w950391 h T') (w339905 : w560912.w880964 T T') (he : x ⊞₂ T = x' ⊞₂ T)
    (hkx : w560912.w746031 T T' x') (w449924 : w560912.w746031 T T' Λ) (hΛ : Λ.v463997 = 0) :
    (h.v485645 p).b Λ ((h.v485645 p).v885041 x) ≤ (h.v485645 p).b Λ ((h.v485645 p).v885041 x') := by
  have hx0 := hx.w745794
  have w235660 := hx'.w745794
  have w404670 := hT.w745794
  have w388132 := hT'.w745794
  have hd := w995125 p hT hx
  have h1 := w639156 (h.v485645 p) hΛ hx0 w404670
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero, he] at h1
  have hk : w560912.w746031 T T' (x' ⊞₂ T) := w339905.w867545 hkx w339905.w472739
  have hip : w530770 (x' ⊞₂ T) T' + w530770 (x' ⊞₂ T) T = 0 := by
    have := (w339905.w584887 (x' ⊞₂ T)).1 hk
    linarith
  have hm : (x' ⊞₂ T).v463997 = 0 := by rw [w560912.w115079, w235660, w404670, add_zero]
  have hsum : T' ⊞₂ T = 0 := w339905.symm
  have h2 := w345585 (h.v485645 p) hm w388132 w404670 hΛ hsum (hT'.w362735 (w448696 h) p hT) hip
  rw [w339905.w527326 hkx] at h2
  have w459685 := (w339905.w584887 Λ).1 w449924
  linarith

end w883580.Field.v690086
