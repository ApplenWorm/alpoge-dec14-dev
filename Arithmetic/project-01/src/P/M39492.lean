module
public import P.M59133
public import P.M77109
public import P.M71145
public import P.M96693
public import P.M00647
public import P.M84854
public import P.M01041
public import P.M16993
public import P.M55272
public import P.M88975
public import P.M99798
public import P.M42282
public import P.M39145
public import P.M74489
public import P.M05911
public import P.M65959
public import P.M84061
public import P.M43981
public import P.M18299
public import P.M57550
public import P.M75465
public import P.M67788
public import P.M76754
public import P.M93133
public import P.M93637
public import P.M48458
public import P.M69036
public import P.M70467
public import P.M82077
public import P.M40348
public import P.M11399
public import P.M74230
public import P.M83649
public import P.M45112
public import P.M21940
public import P.M98089
public import P.M59013
public import P.M84667
public import P.M96813
public import P.M02682
public import P.M24937
public import P.M31095
public import P.M56842
public import P.M27641
public import P.M36338

@[expose] public section

namespace w439130.w611278.w141474

open v160468

theorem w652761 : w361255 := w545591 w657479

theorem w237402 : w775085 :=
  w381539 w413189 w652761 w239354
    w518497 w978359 w391814 w545264
    w190844

theorem w643236 : w843553 :=
  w005358 w954193 w764161 w250138
    (w821580 w955908 w583999 w609336)
    w663013 w498132 w848324 w429857

theorem w148282 : w148409 :=
  w370322 w633892

theorem w144705 : w220353 :=
  w292497 w413189 w237402
    (w412169 w413189 w652761) w643236
    (w052555 w952308 w097885 w709827
      w683441)
    w735508 (w301609 w148282)

theorem w553808 : w439130.w611278.w011440 :=
  w777648 w413189 w144705
    (w068778 w633892 w931597 w952308)
    (w125771 w633892)
    (w647183 w633892) w305570
    (w980852 w571105 w931597)
    (w130220 w571105) (w539873 w413189)
    (w589804 (w539873 w413189))
    (w699768 w633892)
    (w141658 w148282 w250138)
    (w931124 w382818 w601260 w952308) w571105

theorem w799356 : w322335 := w325276 v100749.w472055

theorem w377381 (k : Type) [Field k] :
    ∃ (F : w558219 ℤ (RatFunc ℚ) 0) (ρ : F.v760493 k),
      Nonempty (w970956 ρ 1 (FractionRing ρ.Red)) := by
  obtain ⟨F, i, E, h, hρ⟩ := w799356
  obtain ⟨ρ⟩ := hρ k
  exact ⟨F, ρ, w144705 _ _ _ F k ρ i E 1 _ (AlgHom.id _ _) Function.injective_id
    (h ▸ dvd_rfl) (by simp)⟩

end w439130.w611278.w141474
