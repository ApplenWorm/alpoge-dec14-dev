import P.M81703
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
def w662709 (w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ w075691 C₇ : ℕ → ℕ → ℕ → ℕ) (w694788 : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => w414760 (w235643 w939421 C₃ w075691) C₃ C₇ (fun _ _ _ => 0) w694788 n (n + 1) d t

theorem w898170 {w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ w075691 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w694788 : ℕ
    → ℕ}
    (hH : w065262 w939421) (hG : w968121) (hE : w768717)
    (h1 : w040129) (h3 : w750765 C₃) (he : w425427 w075691) (hcb :
        w641208) (hdm : w939032)
    (hdu : w589174) (hw : w284861) (h7 : w191038 C₇) (w062830 :
        w629605) (hn : w306568)
    (hs : w159629 Cₛ) (hp : w858582
        w694788) : w748405 (w543805 w939421 C₃ w075691 C₇ Cₛ w694788) w494386 :=
  hE _ C₃ C₇ Cₛ w694788 h1 h3 h7 w062830 hn hs hp (hG w939421 C₃ w075691 hH h3 he hcb hdm hdu hw)

theorem w234830 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (h : w748405 A B)
    (hF : w684879) : w790070 fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T w254510 w461042 w617340
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have w262360 : 0 ≤ w224273 L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have w934791 : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have w172686 : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + w224273 L ≤ w767044 L := by unfold w767044; linarith
  have w420040 : 0 ≤ w767044 L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 w310462 => hy y hy0 ?_) ?_ T w254510 w461042 w617340
  · calc v818239 y ≤ (B n : ℝ) * (1 + w224273 L) := w310462
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * w767044 L :=
        mul_le_mul w172686 hh (by linarith) (hB0.trans w172686)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right w934791 w420040) hA

theorem w660306 {w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ w075691 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {w694788 : ℕ → ℕ}
    (hH : w065262 w939421) (hG : w968121) (hE : w768717)
    (h1 : w040129) (h3 : w750765 C₃) (he : w425427 w075691) (hcb :
        w641208) (hdm : w939032)
    (hdu : w589174) (hw : w284861) (h7 : w191038 C₇) (w062830 :
        w629605) (hn : w306568)
    (hs : w159629 Cₛ) (hp : w858582 w694788) (hF : w684879) :
    w790070 fun n R d t => max (w543805 w939421 C₃ w075691 C₇ Cₛ w694788 n R d t) (w494386 n) :=
  w234830
    (w898170 hH hG hE h1 h3 he hcb hdm hdu hw h7 w062830 hn hs hp) hF

theorem w426400 {w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ w075691 C₇ : ℕ → ℕ → ℕ → ℕ} {w694788 : ℕ → ℕ}
    (hH : w065262 w939421) (hG : w968121) (hE : w329151)
    (h1 : w040129) (h3 : w750765 C₃) (he : w425427 w075691) (hcb :
        w641208) (hdm : w939032)
    (hdu : w589174) (hw : w284861) (h7 : w191038 C₇) (hp :
        w858582 w694788)
    (hsub : w926357) : w634511 (w662709 w939421 C₃ w075691 C₇ w694788) :=
  hE _ C₃ C₇ w694788 h1 h3 h7 hp (hG w939421 C₃ w075691 hH h3 he hcb hdm hdu hw) hsub

end w403962.w560503
