import P.M29294
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace w581521.w608183
open Matrix
section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] (v : Val K)
end
section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K]
variable [CharZero K]
end
section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K)
variable (c : ℕ) (V : Submodule K (w295602 n K)) (H : w295602 n K)
variable {c V H}
end
section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
section
variable {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
instance [w399838.T.Sc] {S : w399838.T.w632472} {i : ℕ} (c g k : ℕ) [w399838.T.w488775 S (w399838.T.w943200 ((3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k)) i] :
    w399838.T.w488775 S (w399838.T.w943200 (w029810 c g k)) i := w718927 (b := (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k) (by
  clear * -
  induction k with
  | zero => exact Nat.zero_le _
  | succ k h =>
    rw [w029810, Function.iterate_succ_apply', ← w029810, w586755, pow_succ]
    have : 1 ≤ (3 + (2 + g) * (2 * c + 1) + g + (2 * c + 3)) ^ k := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_right (2 * c + 3) h, Nat.mul_le_mul_right (3 + (2 + g) * (2 * c + 1) + g) this])
theorem w867511 [w399838.T.Sc] (hG : w581521.w608183.T.w681509) (hE : w581521.w608183.T.w643235) : w581521.w608183.T.w981869 := by
  intro c
  obtain ⟨w661683, w868705⟩ := hG c
  obtain ⟨w110973, hCE⟩ := hE c
  refine ⟨max (1 + w661683 + w029810 c w661683 c) ((2 * c + 3) * c), ?_⟩
  intro n L K _ _ v b w112801 V h r hz hh hV w223575 h0 hr
  have hb := w812994 L v w112801
  have hz' := w528068 L hz
  have w760078 : ∀ x ∈ V, ad L K (-h) *ᵥ x ∈ V := fun x hx => by
    rw [w581521.L.w846479, Matrix.neg_mulVec]; exact V.neg_mem (hV h w223575 x hx)
  have w471626 := w868705 n L K v b w112801 (-h) hz' (w484813 v hh)
  obtain ⟨w690464, -, -⟩ := hCE n L K v b w112801
  refine ⟨fun m hm w670618 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs1, w344415, w874173⟩ := w984325 L v w112801 hV hz' w760078 w471626 h0 hr hm w670618
    exact ⟨s.prod, ⟨s, hs1.le, rfl, w545986 L v w344415
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (le_max_left _ _)) h0)⟩, w874173⟩
  obtain ⟨s, hs1, rfl, w344415⟩ := hu
  have w088121 : w443422 L v V (-h) r s := w344415
  have hinv : w443422 L v V (-h) r (s.map (·⁻¹)).reverse := w190346 L v w088121
  have hpi : s.prod⁻¹ = ((s.map (·⁻¹)).reverse).prod := List.prod_inv_reverse s
  refine ⟨w565587 L v w088121, ?_, ⟨(s.map (·⁻¹)).reverse, by simpa using hs1, hpi, hinv⟩, ?_,
    fun i y hy => w903924 L v hz' w088121 hy, ?_⟩
  · refine w791647 v (w307012 L v hz' w112801 h0 hr w088121) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hb ((Nat.mul_le_mul_left _ hs1).trans (le_max_right _ _))) h0)
  · refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => w115965 L v hV hz' w088121 hx) fun x hx => ?_
    refine Submodule.mem_map.2 ⟨(s.prod⁻¹).1 *ᵥ x, ?_, ?_⟩
    · rw [hpi]; exact w115965 L v hV hz' hinv hx
    · rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro r' u' hu' he
    obtain ⟨s', -, rfl, hs'⟩ := hu'
    have hs'' : w443422 L v V (-h) r' s' := hs'
    have hw : s.prod⁻¹ * s'.prod = 1 := by
      have hmem : s.prod⁻¹ * s'.prod ∈ w896646 L K :=
        (w896646 L K).mul_mem ((w896646 L K).inv_mem (w565587 L v w088121)) (w565587 L v hs'')
      have hm : w581521.L.w954675 L (s.prod⁻¹ * s'.prod).1 := ((Submonoid.mem_units_iff _ _).1 (w690464 hmem).1).1
      refine w113938 L hz' hm ?_ ?_
      · rw [Matrix.mulVec_neg, Units.val_mul, ← mulVec_mulVec, ← he, mulVec_mulVec, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_mulVec]
      · intro i x hx
        have h1 := w903924 L v hz' hs'' hx
        have h2 : (s.prod⁻¹).1 *ᵥ x - x ∈ lo L (-h) (i - 1) := by rw [hpi]; exact w903924 L v hz' hinv hx
        have h3 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1) := by
          have h4 : (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) - (s'.prod.1 *ᵥ x - x) ∈ lo L (-h) (i - 1 - 1) := by
            rw [hpi]; exact w903924 L v hz' hinv h1
          have := (lo L (-h) (i - 1)).add_mem h1 (w759414 L (-h) (by omega) h4)
          simpa using this
        have e : (s.prod⁻¹ * s'.prod).1 *ᵥ x - x = (s.prod⁻¹).1 *ᵥ (s'.prod.1 *ᵥ x - x) + ((s.prod⁻¹).1 *ᵥ x - x) := by
          rw [Units.val_mul, ← mulVec_mulVec, mulVec_sub]; abel
        rw [e]
        exact (lo L (-h) (i - 1)).add_mem h3 h2
    exact (inv_mul_eq_one.1 hw)
end w581521.w608183
