import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M53115

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

namespace w791741

theorem w968506 {g g' : ℕ} (h : g ≤ g') {ι L : Type} [CommRing L] {y : ι → L} {x : L}
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (w951798 _ Unit g g' H H).1 h hb, he⟩

theorem w363277 {L : Type} [Field L] [CharZero L] {n s s' : ℕ} {τ : Fin n → L}
    {O : ValuationSubring L} (h : s ≤ s') (hs : v452669 s τ O) : v452669 s' τ O := by
  obtain ⟨z, hz, w240261, hp⟩ := hs
  exact ⟨z, hz, fun i => w968506 h (w240261 i), hp⟩

theorem w816314 {L : Type} [Field L] (x a : L) (s : ℕ) :
    x / a ^ (2 * s + 2) = x / a ^ s * a⁻¹ ^ (s + 2) := by
  simp only [div_eq_mul_inv, inv_pow]
  rw [mul_assoc, ← mul_inv, ← pow_add]
  congr 3
  ring

theorem w014367 {G G' : ℕ → ℕ} (hL : Lift G G') (s : ℕ) : G (2 * s + 2) ≤ G' s := by
  have h1 : s + 1 ≤ G^[1] s := hL.1.w877084 1 s
  have h2 : (s + 1) + (s + 1) ≤ G^[1 + 1] s := hL.1.v707039 h1 h1
  have h3 : 2 * s + 2 ≤ G^[1 + 1] s := by
    have : 2 * s + 2 = (s + 1) + (s + 1) := by ring
    rw [this]; exact h2
  exact hL.le (hL.1.v073861 h3) (by norm_num)

end w791741

theorem w791741 : w214403 := by
  intro w877461 G G' hL w844436 w572634 w755951 w094007 s n X hs
  obtain ⟨-, hP⟩ := w877461 n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, w887369⟩ := hP s hs
  let C : w374723.w931289 d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hG : G (2 * s + 2) ≤ G' s := w791741.w014367 hL s
  have w298432 : C.w889322 (2 * s + 2) C.y := ⟨w887369.1, fun i => by
    show w854558 _ (y ∘ T) _
    rw [hyT]; exact w887369.2 i⟩
  have hτ : C.τ = X.τ := hyT
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨H, hH, hB, hO⟩ := w844436 (2 * s + 2) d C w298432
    rw [hτ] at hO
    exact ⟨H, hH, (w951798 _ Unit _ _ H H).1 hG hB,
      fun O hc w573381 x hx j => (hO O hc w573381).2 x hx j⟩
  · obtain ⟨N, e, he, w217862⟩ := w572634 (2 * s + 2) d C w298432
    rw [hτ] at w217862
    refine ⟨N, e, ⟨he.1.trans hG, fun i => ?_⟩, fun x hx hinf => w217862 x hx fun l O hO => ?_⟩
    · have h := w791741.w968506 hG (he.2 i)
      rw [hτ] at h
      exact h
    · have hinv : (X.τ l)⁻¹ ∈ O := by
        have h := (hO 0).1.2 l
        simpa using h
      rw [w791741.w816314]
      exact mul_mem (hinf l O hO) (pow_mem hinv _)
  · intro N w O hw
    have hw' : C.w889322 (2 * s + 2) w := ⟨hw.1.trans (by omega), fun i => by
      have h := w791741.w968506 (by omega : s ≤ 2 * s + 2) (hw.2 i)
      rw [← hτ] at h
      exact h⟩
    refine ⟨fun hgen hc φ hφ => ?_, fun w387345 hl => ?_⟩
    · rw [← hτ] at hgen
      obtain ⟨O', w860464, h2', w977972⟩ := w755951 (2 * s + 2) d N C w φ O w298432 hw' hgen hc hφ
      rw [hτ] at w860464
      exact ⟨O', w791741.w363277 hG w860464, h2', w977972⟩
    · have w480449 := w791741.w363277 (by omega : s ≤ 2 * s + 2) w387345
      rw [← hτ] at w480449
      obtain ⟨a, ha, hab, hc⟩ := w094007 (2 * s + 2) d N C w O w298432 hw' w480449 hl
      exact ⟨a, ha, fun i => (hab i).trans (Nat.pow_le_pow_right (by norm_num) hG), hc⟩

end w439130.w705092.Cone
