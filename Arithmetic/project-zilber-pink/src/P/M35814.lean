import P.M43306
import P.M19245
import P.M53340

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix w107632
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w989614 (h1 : v804937) (h3 : w556393) (h5 : w311857) : w383857 := by
  intro g R₀ hR hκ
  refine ⟨(8 * Fintype.card (w613553 g × w613553 g) + 4) * Fintype.card (w613553 g × w613553 g), w299695.w938564 hR (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact w299695.Le.v570375 (by with_reducible assumption) | exact w299695.w090616.w156992 (by with_reducible assumption) (by positivity) | exact w299695.w090616.v261820 (by with_reducible assumption) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.v576702 | apply w299695.w090616.v508012 | apply w299695.w090616.add | apply w299695.w090616.mul | apply w299695.w090616.pow | apply w299695.w090616.v964276 | apply w299695.w090616.v121055 | apply w299695.w090616.v146156 | apply w299695.w090616.v222264 | apply w299695.w090616.v135646 | apply w299695.w090616.v045291 | apply w299695.w090616.v796567) | exact w299695.Le.v952775 | exact w299695.w090616.v952775), ?_⟩
  clear hκ hR
  intro 𝔥 𝔫 τ N w707706 w577662 hle w759487 w560020 hN
  obtain ⟨hcc, -, hQ, w557112, -⟩ := (h1 g).1 τ w707706.1
  obtain ⟨P, hP⟩ := v263823 _ hQ
  have w513159 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at w557112
    exact IsUnit.of_mul_eq_one_right _ w557112
  obtain ⟨st, b, I, hst⟩ := v290977 P P⁻¹ (Matrix.mul_nonsing_inv P w513159) (Matrix.nonsing_inv_mul P w513159)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, w496948 𝔩 τ → ∀ x ∈ w398963 𝔩, st x ∈ w398963 𝔩 := by
    intro 𝔩 w235144 x hx
    have w217862 : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (w275349 w235144.2.1 x hx)
    have e : w814766 τ * st x = w814766 τ * (w040329 τ * x * w040329 τ) := by
      rw [hst, w814766, Matrix.mul_neg, ← Matrix.mul_assoc, w217862, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (w040329 τ) x, Matrix.mul_assoc _ (w040329 τ), ← Matrix.mul_assoc (w040329 τ) (w040329 τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ w235144).1 x hx
  obtain ⟨-, -, -, w573381, -, hpr⟩ := h5 g 𝔥 τ w707706
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, w699956⟩ := h5 g 𝔫 τ w577662
  obtain ⟨v, w573381⟩ := (w573381 N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, w694113, -⟩ := hpr N v w573381
  obtain ⟨p1, p2, w042049, -⟩ := w699956 N₀ v₀ hv₀
  have he : w682678 (w398963 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, w694113⟩
  have hp₀ : w682678 (w398963 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, w042049⟩
  have w595136 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : w682678 (w398963 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [w084188]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [w084188, hp₀.id x hx, smul_smul, inv_mul_cancel₀ w595136]
    · rw [w084188, w084188, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, w348618, hB⟩ := I.den hN.1 he hp (hstab 𝔥 w707706) (hstab 𝔫 w577662)
    (w572909 _ fun A hA => w646576 (hle hA)) (w480038 w759487) (w862529 w560020)
  refine ⟨D, w348618.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, w347809⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [w510758]), fun Y hY => ?_⟩
  have h := w347809 _ (w646576 hY)
  rw [← w510758, ← w510758, ← Rat.cast_natCast, ← w310661, ← w461544, ← w229953, w378253] at h
  exact_mod_cast h

end w810138
