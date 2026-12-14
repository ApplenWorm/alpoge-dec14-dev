import P.M98519

set_option autoImplicit false
noncomputable section
namespace w399838.K
open Finset w060607 Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [v405338 K α] [v405338 K β] [v405338 K γ] [v405338 K δ] [v405338 K E]

namespace v921748
open Complex
variable {α : Type} [v405338 ℝ α] {f : α → ℂ} {g g' : α → ℝ} [h : v921748 ℝ s f i]
instance v382633 : v921748 ℝ s (fun a => (f a).re) i := ⟨h.c, co h.h (0 : Fin 2)⟩
instance v825352 : v921748 ℝ s (fun a => (f a).im) i := ⟨h.c, co h.h (1 : Fin 2)⟩
omit h in
theorem w924562 [h : v921748 ℝ s g i] [h' : v921748 ℝ s g' j] : v921748 ℝ s (fun a => (⟨g a, g' a⟩ : ℂ)) (max i j) :=
  ⟨h.up.c, w791413 (Fin.forall_fin_two.2 ⟨h.up.h, h'.up.h⟩)⟩
omit h in
instance w791197 [h : v921748 ℝ s g i] : v921748 ℝ s (fun a => (g a : ℂ)) i := have : w219439 s (v811181 ℝ α) i := ⟨h.c⟩; (w924562 (g' := fun _ => 0)).up
instance v383748 : v921748 ℝ s (fun a => star (f a)) (i + 1) := (w924562 (g := fun a => (f a).re) (g' := fun a => -(f a).im)).up
instance w391106 : v921748 ℝ s (fun a => starRingEnd ℂ (f a)) (i + 1) := v383748
instance w142498 : v921748 ℝ s (fun a => normSq (f a)) (i + 2) :=
  (add (h := mul (h := v382633) (h' := v382633)) (h' := mul (h := v825352) (h' := v825352))).up.v694194 fun _ => normSq_apply _
instance (priority := 1100) w225675 : v921748 ℝ s (fun a => ‖f a‖ ^ 2) (i + 2) := w142498.v694194 fun _ => (normSq_eq_norm_sq _).symm
omit h
instance w283692 : v921748 ℝ s Complex.re 0 := v382633 (h := id')
instance w818528 : v921748 ℝ s Complex.im 0 := v825352 (h := id')
instance w438533 : v921748 ℝ s ofReal 0 := w791197 (h := id')
instance w504808 : v921748 ℝ s (star : ℂ → ℂ) 1 := v383748 (h := id')
variable [Fintype σ] [Fintype τ]
instance w947052 {f : α → σ → ℂ} [h : w299855 ℝ s f i] : v921748 ℝ s (fun a => star (f a)) (i + 1) :=
  ⟨h.p.up.c, fun y => (v383748 (h := v987712 (h := h.p))).h y.2⟩
instance w130284 {f : α → Matrix σ τ ℂ} [h : v921748 ℝ s f i] : v921748 ℝ s (fun a => (f a)ᴴ) (i + 1) :=
  v152324 h.up.c fun x y => v383748 (h := h.w536605 y x)
instance : w179820 ℝ ℂ ℝ := ⟨fun h h' => (mul (h := w791197 (h := h)) (h' := h')).up.v694194 fun _ => real_smul⟩
theorem v054026 {β : Type} [v405338 ℂ α] [v405338 ℂ β] [v405338 ℝ β] [w954241 α] [w954241 β] {f : α → β} (h : v921748 ℂ s f i) [w219439 s (v811181 ℝ α) j] : v921748 ℝ s f (max i j + 1) :=
  w733626 (o097893 s _ _) (P.v054026 (s.w774495 _) h.up.c (o097893 s _ _) h.up.h)
end v921748

end w399838.K
