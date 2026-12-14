module
public import P.M78378
public import P.M86339
public import P.M55672
public import P.M05238
public import P.M96922
public import P.M63567
public import P.M27185
public import P.M80478
public import P.M84937
public import P.M45637
public import P.M93092
public import P.M63425
public import P.M67807
public import P.M80941
public import P.M70212
public import P.M38217
public import P.M40859
public import P.M94641
public import P.M45239
public import P.M48812
public import P.M73924
public import P.M77976
public import P.M66674

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

open w439130.w611278

theorem w729588
    (hBD : w235184) (w280628 : w891226) (w409370 : w009592)
    (w357609 : w252866) (w951788 : w397741)
    {k : ℕ → ℕ} (hk : w980309 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : w755114 m) {w925012 : ℕ → ℕ}
    (w620509 : ∀ g, 0 < w925012 g ∧ ∀ M : ℕ, 0 < M → w925012 g ∣ M → w679792 g M)
    {c : ℕ → ℝ} (hc : w486979 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → w351830 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → w366504 g (c g) M) {w064963 : ℕ → ℕ}
    (w430520 : ∀ g, 0 < w064963 g ∧ w302767 g 2 (w064963 g)) {w881715 : ℕ → ℕ}
    (hKs : ∀ g, 0 < w881715 g ∧ w277538 g (w881715 g)) {w856118 : ℕ → ℕ}
    (w270582 : ∀ g, 0 < w856118 g ∧ ∀ M : ℕ, 0 < M → w856118 g ∣ M → w062723 g M)
    {w387013 : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (w162880 : w205661 w387013 D) :
    w408296 (w599278 k m w925012 B B' w064963 w881715 w856118 w387013) D :=
  w996943 w179858
    w707721 w092849
    w916341 w694783
    w157666 w241145 w893644
    w065854 w753499 w694348
    w973304 w421739 w417720
    w343730 w102719
    w305718 w139795
    w795328 w667096
    w818205
    hBD w280628 w409370 w357609 w951788 hk hm w620509 hc hB hB' w430520 hKs w270582 w162880

theorem w040138 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hθ : w316655 M₁ C₁)
    (hBD : w235184) (w280628 : w891226) (w409370 : w009592)
    (w357609 : w252866) (w951788 : w397741)
    {k : ℕ → ℕ} (hk : w980309 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : w755114 m) {w925012 : ℕ → ℕ}
    (w620509 : ∀ g, 0 < w925012 g ∧ ∀ M : ℕ, 0 < M → w925012 g ∣ M → w679792 g M)
    {c : ℕ → ℝ} (hc : w486979 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → w351830 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → w366504 g (c g) M) {w064963 : ℕ → ℕ}
    (w430520 : ∀ g, 0 < w064963 g ∧ w302767 g 2 (w064963 g)) {w881715 : ℕ → ℕ}
    (hKs : ∀ g, 0 < w881715 g ∧ w277538 g (w881715 g)) {w856118 : ℕ → ℕ}
    (w270582 : ∀ g, 0 < w856118 g ∧ ∀ M : ℕ, 0 < M → w856118 g ∣ M → w062723 g M)
    {w387013 : ℕ → ℕ} {w665140 : ℕ → ℕ → ℕ} (w162880 : w205661 w387013 w665140)
    {L₂ R : ℕ → ℕ} {δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hT : w366477 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → w073470 g M hM)
    {w673381 : ℕ → ℕ → ℕ → ℕ} (hD : w217057 w673381) (hb : w548258)
    (hgen : w799726) (w167755 : w605719) :
    w348852 (w283176
      (fun g n => M₁ g n * ((w599278 k m w925012 B B' w064963 w881715 w856118 w387013 g * L₂ g * R g) *
        (w599278 k m w925012 B B' w064963 w881715 w856118 w387013 g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈w573305 w665140 δ b g M d⌉₊) w673381 w945773) :=
  w001592 hθ
    (w729588 hBD w280628 w409370 w357609 w951788 hk hm w620509 hc hB hB' w430520 hKs w270582
      w162880)
    hT hR hC hD hb hgen w167755

end w439130.w611278.w960567
