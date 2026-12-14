module
public import P.M66931
import P.M08817
import P.M83746
import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.v875870
open w439130.w056610.w637777 (w968506 w557432 v939105)

namespace w441190

theorem w909821 {F : Type} [Field F] [NumberField F] (w : w877358 F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (v038148 c) = 1) : w.bound (v038148 a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : v038148 c = v038148 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (w538559 F).2.1 w
  rw [he, (hl (v038148 a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (v038148 a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem v511997 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem]
  exact map_one z.φ

theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

theorem w416148 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h1 : O.valuation x ≤ 1) (h2 : O.valuation x⁻¹ < 1) : False := by
  have h := (mul_le_of_le_one_left' h1 : O.valuation x * O.valuation x⁻¹ ≤ O.valuation x⁻¹)
  rw [← map_mul, mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ (h.trans_lt h2)

end w441190

open w441190 in
theorem w765085 : w441190 := by
  classical
  intro G G' w922230 hL hC w790002 E g F _ _ z w hcard hz hw
  have hG := w922230.1
  set g₀ := G g
  have w242498 : g ≤ g₀ := hG.w016201 1 g
  have w510398 : g₀ ≤ G' g := w922230.le (i := 1) le_rfl (by norm_num)
  have hτ : Fintype.card E.τ ≤ g₀ := hcard.trans w242498
  obtain ⟨w430589, hSc⟩ := hC E g₀ hτ
  let S : Set E.K := {f | w854558 g₀ E.y f}
  have : Fintype S := w430589.fintype
  have w560680 : Fintype.card S ≤ G g₀ := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  set g₁ := G^[2] g
  have w761180 : G g₀ ≤ g₁ := le_rfl
  have w737535 : g₀ ≤ g₁ := hG.w016201 1 g₀
  have w873896 : g₁ ≤ G' g := w922230.le (i := 2) le_rfl (by norm_num)
  have w624352 : G g₁ ≤ G' g := w922230.le (i := 3) (Function.iterate_succ_apply' G 2 g).ge (by norm_num)
  let α := {f : S // w (z.val f) ≤ 1}
  let β := {f : S // w (z.val f) < 1}
  let a : α → E.K := fun f => f.1.1
  let b : β → E.K := fun f => f.1.1
  have hFa : E.w889322 g₁ a :=
    ⟨hτ.trans w737535, (Fintype.card_subtype_le _).trans (w560680.trans w761180), fun f => w968506 w737535 f.1.2⟩
  have w172889 : E.w889322 g₁ b :=
    ⟨hτ.trans w737535, (Fintype.card_subtype_le _).trans (w560680.trans w761180), fun f => w968506 w737535 f.1.2⟩
  have hgen : w845992 (G g₁) E.y z := fun f hf => hz f (w968506 w624352 hf)
  have hw₁ : w877358.bound (.inr w) (v038148 g₁) = 1 := w909821 _ w873896 hw
  have hw₂ : w877358.bound (.inr w) (v038148 (G g₁)) = 1 := w909821 _ w624352 hw
  obtain ⟨O, w665911, w867710⟩ : ∃ O : ValuationSubring E.K, w032380 O a ∧ ∀ j, O.valuation (b j) < 1 := by
    by_contra hno
    push_neg at hno
    obtain ⟨j, hj⟩ := w790002 E g₁ α β a b hFa w172889 hno F z (.inr w) hgen fun i => by
      rw [hw₁]
      exact i.2
    rw [hw₂, one_mul] at hj
    exact not_lt.mpr hj j.2
  refine ⟨O, w665911.1, fun x hx => ?_⟩
  have hx₀ : w854558 g₀ E.y x := w968506 w242498 hx
  have hxi : w854558 g₀ E.y x⁻¹ := (hL.1 E g x x hx hx).2.2.2.1
  have hxA : x ∈ z.A := hz x (w968506 w510398 hx₀)
  have w171864 : x⁻¹ ∈ z.A := hz _ (w968506 w510398 hxi)
  have hinv : x ≠ 0 → w (z.val x⁻¹) = (w (z.val x))⁻¹ := by
    intro h0
    have h1 : z.val x * z.val x⁻¹ = 1 := by rw [← v939105 z hxA w171864, mul_inv_cancel₀ h0, v511997]
    rw [eq_inv_of_mul_eq_one_right h1, map_inv₀]
  have w135205 : w (z.val 0) = 0 := by rw [v767216, map_zero]
  have w817848 : w (z.val x) ≤ 1 → x ∈ O := fun h => w665911.2 ⟨⟨x, hx₀⟩, h⟩
  have w108594 : w (z.val x) < 1 → O.valuation x < 1 := fun h => w867710 ⟨⟨x, hx₀⟩, h⟩
  have w032327 : w (z.val x⁻¹) ≤ 1 → x⁻¹ ∈ O := fun h => w665911.2 ⟨⟨x⁻¹, hxi⟩, h⟩
  have w290233 : w (z.val x⁻¹) < 1 → O.valuation x⁻¹ < 1 := fun h => w867710 ⟨⟨x⁻¹, hxi⟩, h⟩
  refine ⟨⟨fun w538510 => ?_, w817848⟩, ⟨fun w573381 => ?_, w108594⟩⟩
  · by_contra hgt
    push_neg at hgt
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [w135205] at hgt
      exact absurd hgt (by norm_num)
    have hlt : w (z.val x⁻¹) < 1 := by
      rw [hinv h0]
      exact inv_lt_one_of_one_lt₀ hgt
    exact w416148 O h0 ((O.valuation_le_one_iff x).mpr w538510) (w290233 hlt)
  · by_contra w112245
    push_neg at w112245
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [w135205] at w112245
      exact absurd w112245 (by norm_num)
    have hle : w (z.val x⁻¹) ≤ 1 := by
      rw [hinv h0]
      exact inv_le_one_of_one_le₀ w112245
    exact w416148 O (inv_ne_zero h0) ((O.valuation_le_one_iff _).mpr (w032327 hle)) (by rwa [inv_inv])

end w439130.w534333
