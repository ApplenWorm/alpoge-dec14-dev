module

public import P.M26387
public import P.M83263
public import P.M27881
public import P.M65867
public import P.M22305
public import P.M80787
public import P.M96269
public import P.M44585
public import P.M60767
public import P.M24690
public import P.M10674

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w829594

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

theorem w929520 {N : w943200 p m} (h : w858603 1 0 N) : w735106 (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using w354077.w272689 (N' := ⊥) le bot_le 1
  · have line : v657442 (v663444 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ v657442 (v663444 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (w354077.w818459 (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact w354077.w272689 inf_le_left le_rfl 1

theorem w607472 {x : Ω.F} (hx : X.Over {N | w858603 1 0 N} x) : (X.w110838 0).w746031 x := by
  have w990904 := hx Ω (v747052.Hom.v011996 Ω.tov747052) (w322504.w289513.v011996 Ω) (X.w110838 0) fun N hN =>
    X.w834862 hN.w207211 (w929520 hN)
  have w118672 : w169362 (w322504.w289513.v011996 Ω) x = x := w560912.ext rfl
  rwa [w118672] at w990904

theorem w645833 (k : ℕ) : (X.w110838 0).w746031 (X.ζ (v642264 (v663444 0) k)) := by
  have w475112 := w354077.w272689 (p := p) (m := m) (N := ⊥) bot_le (w354077.w803625 (v663444 0) k) 1
  rw [bot_sup_eq] at w475112
  exact X.w834862 (.inl (w616680 _ _)) w475112

end w829594

open w829594 in
theorem w294239 : w829594 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : w560912.w880964 (X.ζ (v657442 (v663444 0))) (X.w110838 0).w807418 := X.w778701 0 ▸ (X.w110838 0).w224517
  have w382700 := (X.w110838 0).w224517.w867545 (w607472 hx) (w645833 k)
  have w729782 := (X.w110838 0).w224517.w867545 (w607472 hy) (w645833 k)
  rw [X.w778701 0] at w382700 w729782
  have w305471 := h.v193183 hz w382700 w729782
  have sup : (⊥ : w943200 p m) ⊔ v642264 (w080701.v099498 1 0) k = v642264 (v663444 0) k := bot_sup_eq _
  rw [← sup] at w305471
  have w918237 := w248723.w172310 (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy w305471
  simpa [X.w727006.bot, w360789] using w918237

end w920300.w296662.w565755.v084879
