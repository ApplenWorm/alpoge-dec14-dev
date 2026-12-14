module
public import P.M63302
public import P.M59638
public import P.M68071
public import P.M01210

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {Γ Δ : Type}

theorem w070629 (hI : w595660 h) (p : v921748 L) {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Indep Z Z')
    {a : w142571 v642603} (ha : a.v818032) (hu : v050344 Z (h.W.F a)) {x : h.W.M.F} (hx : v050344 Z' x) (hx0 : x.v463997 = 0) :
    w316019 (h.v485645 p) (h.W.F a) x = 0 := by
  have hu0 : (h.W.F a).v463997 = 0 := (h.W.w292090 ha).1
  haveI := h.w175832
  have hip : w530770 (h.W.F a) x = 0 := w145035 w512847 (w090610 ha) hu hx
  have hnn := w992500 (h.v485645 p) hu0 hx0
  have hb := w612642 hI p w512847 ha hu hx hx0
  unfold w316019 at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem w849867 (hI : w595660 h) (p : v921748 L) {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : Indep Z Z')
    {a : w142571 v642603} (ha : a.v818032) (hu : v050344 Z (h.W.F a)) {x : h.W.M.F} (hx : v050344 Z' x) (hx0 : x.v463997 = 0)
    {y : h.W.M.F} (hy : y.v463997 = 0) :
    (h.v485645 p).b y ((h.v485645 p).v885041 x) + w530770 y (h.W.F a) ≤ (h.v485645 p).b y ((h.v485645 p).v885041 (x ⊞₂ h.W.F a)) := by
  have hd := w070629 hI p w512847 ha hu hx hx0
  have h' := w639156 (h.v485645 p) hy hx0 (h.W.w292090 ha).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h'
  exact h'

end w883580.Field.v690086
