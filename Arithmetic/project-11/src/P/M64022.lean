import P.M22802
import P.M90109
import P.M86113
import P.M73086
import P.M28260
import P.M05553
import P.M85618
import P.M41860
import P.M36048
import P.M93981

section

noncomputable section

namespace w403962.w525494

open NumberField Module

private theorem w277205 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    {X : F} (w966046 : X ≠ 0) (hX1 : X ≠ 1)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) :
    ∃ R : w703012 F r, R.v798222 X := by
  obtain ⟨a, c, hc, hac, w910061, w925231, w128421, hnc, hgcd⟩ :=
    w207176 X (3 * finrank ℚ F + 1) (by positivity) hX
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero w966046 hcF (by simpa using hac.symm)
  have hb : c - a ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hX1 (mul_right_cancel₀ hcF (by rw [← hac, one_mul]))
  have w062432 := w187067 a c ha hc hb
  rw [hac, mul_div_cancel_right₀ _ hcF] at w062432
  obtain ⟨w026888, w173738, a₂, hna, w730364, w986238, w043466, w445351⟩ := w528022 r hr a ha
  obtain ⟨ub, nb, b₂, hnb, w221847, w779527, w694919, w547202⟩ := w528022 r hr (c - a) hb
  obtain ⟨w916319, w597550, c₂, w235821, sc₁, w382967, sc₂, sc₃⟩ := w528022 r hr c hc
  obtain ⟨ζ, α, w537118, hsa, eα, w507729⟩ := w167599 r (by omega) a ha
  obtain ⟨ξ, β, w582664, w718680, eβ, w527512⟩ := w167599 r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, w717726, w859674, w163472⟩ := w632665 a c hc
  exact ⟨⟨a, c, w026888, ub, w916319, w173738, nb, w597550, a₂, b₂, c₂, ζ, α, ξ, β, w537118, w582664, s₀, t₀, M₀, w986238, w779527, w382967, eα,
      eβ, w717726, hc, hna, hnb, w235821, hsa, w718680, hM⟩,
    { hX := hac, ha, hb, w910061, w925231, w128421, w597550 := hnc, gcd := hgcd, w570589 := w062432.trans (by gcongr)
      w537118 := ⟨w730364, w043466, w445351⟩, w582664 := ⟨w221847, w694919, w547202⟩, sc := ⟨sc₁, sc₂, sc₃⟩, w507729, w527512, w859674, w163472 }⟩

private theorem w534003 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (δ : ℝ) (X : F) (R : w703012 F r) (hR : R.v798222 X)
    (w328243 : δ * w351061.ht X - (7 * finrank ℚ F + 5) ≤ w351061.ht X - w351061.w647290 X)
    (w619423 : (w316249 (finrank ℚ F) r : ℝ) * w439130.v896959.w627752 F ≤ w351061.ht X) :
    w439130.v896959.w406886 (finrank ℚ F) r δ (w351061.ht X) (w316249 (finrank ℚ F) r * w439130.v896959.w627752 F)
        (w153449 R) := by
  obtain ⟨w264725, w529567, hunit, w740289⟩ := w357535 r hr X R hR w619423
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := w413773 r hr δ X R hR w328243 w619423
  exact ⟨w443421 R, ⟨hc, hm⟩, w264725, w529567, hunit, w740289, hnc, hlo, hhi⟩

private theorem w116768 (d r : ℕ) : 5 ≤ w316249 d r := by
  have := Nat.one_le_pow 3 (d + 1) d.succ_pos
  unfold w316249 w859182
  linarith [Nat.zero_le ((d + 1) * r ^ 4)]

theorem w834118 : w439130.v896959.w797187 w316249 := by
  intro F _ _ d r hd hr δ x w522544 hδ1 _ _ w062432 w619423
  subst hd
  have h5 : (5 : ℝ) ≤ w316249 (finrank ℚ F) r * w439130.v896959.w627752 F :=
    (Nat.cast_le.2 (w116768 _ r)).trans
      (le_mul_of_one_le_right (by positivity) (w604207 F))
  obtain ⟨X, w966046, hX1, hX, w912682, w328243⟩ :=
    w945805 x δ w522544.le hδ1 w062432 (h5.trans w619423)
  obtain ⟨R, hR⟩ := w277205 r hr w966046 hX1 hX
  exact ⟨w351061.ht X, w153449 R, w912682, w534003 r hr _ X R hR w328243 (w619423.trans w912682)⟩

end w403962.w525494
