module

public import P.M56139

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961
namespace v887503
open w529494
variable {L : Type*} [Lattice L] [w529494 L]

private theorem w038985 (F H : v887503 L) :
    IntegrableOn (fun β => val (w529494.shift β F.pt) - val (H.pt ⊓ w529494.shift β F.pt))
      (Iic 0) := by
  have h0 : IntegrableOn (w282760 F H) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (w119537 F H)
  have h1 := h0.comp_neg
  rw [Set.neg_Ici, neg_zero] at h1
  refine h1.congr_fun (fun β _ => ?_) measurableSet_Iic
  have e : w529494.shift β (w529494.shift (-β) H.pt) = H.pt := by
    simpa using w581254 (-β) H.pt
  simp only [w282760]
  rw [← w413175 β F.pt, e, w919496.rel, inf_comm]

private theorem w548529 (F H : v887503 L) :
    IntegrableOn (fun β => val H.pt - val (H.pt ⊓ w529494.shift β F.pt)) (Ioi 0) :=
  w119537 H F

theorem w676761 (F H H' : v887503 L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ w529494.shift β F.pt) - val (H'.pt ⊓ w529494.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  set k : ℝ → ℝ := fun β =>
      val (H.pt ⊓ w529494.shift β F.pt) - val (H'.pt ⊓ w529494.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0 with hk
  have lo : EqOn k (fun β => (val (w529494.shift β F.pt) - val (H'.pt ⊓ w529494.shift β F.pt)) -
      (val (w529494.shift β F.pt) - val (H.pt ⊓ w529494.shift β F.pt))) (Iic 0) := by
    intro β hβ
    simp only [hk, ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have hi : EqOn k (fun β => (val H'.pt - val (H'.pt ⊓ w529494.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ w529494.shift β F.pt))) (Ioi 0) := by
    intro β hβ
    simp only [hk, ite_eq_left (mem_Ioi.1 hβ)]
    ring
  have iL := ((w038985 F H').sub (w038985 F H)).congr_fun lo.symm
    measurableSet_Iic
  have w487898 := ((w548529 F H').sub (w548529 F H)).congr_fun hi.symm
    measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi iL w487898, setIntegral_congr_fun measurableSet_Iic lo,
    setIntegral_congr_fun measurableSet_Ioi hi,
    integral_sub (w038985 F H') (w038985 F H),
    integral_sub (w548529 F H') (w548529 F H)]
  have e := w704993 F H
  have e' := w704993 F H'
  linarith

end v887503
end w357961
