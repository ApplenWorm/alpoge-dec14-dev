import P.M63038
import P.M54753
import P.M76646
import P.M34353
import P.M94872
set_option autoImplicit false

noncomputable section
namespace w258468.w840271.S
open GT
open MvPolynomial (aeval)
theorem w471864 (w613083 : w258468.S.w665212) (w676138 : w803620.w846000) (w102785 : w803620.w866873) (eta : w803620.w584885) : w258468.S.w803537 := by
  rintro va k _ _ _ L _ _ N δ X ξ cut gp w504903 W _ _ gt ⟨j₀⟩
  obtain ⟨n, z, D, m₀, g₀, tb, w293545, -⟩ := gt.2
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ w803620.v021549 k W) ∧ ∃ d ≠ (0 : L), ∀ g, v703907 D (2 ^ 2 ^ (N + 12)) g →
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, w357546, w582664, w425015, h⟩ := w803620.w824401.pull w676138 (fun O o => w803620.w695254.w271831 O o _) ξ w504903 tb w293545
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (N + 12) := ⟨_, rfl⟩
    obtain ⟨d, d0, hd⟩ := w803620.w719281.w136743 w676138 w102785 w357546 eta (B := (N + 1) * (δ + 1 + 2) ^ N) (m := m) (a := 2 * N * m) rfl rfl ξ w582664 w504903 fun θ hθ => by
      obtain ⟨a, a1, e, w173738⟩ := v957874 w357546.tb w582664 hθ δ
      have := w613083 k L N δ X ξ cut gp w504903 (δ + 1) δ.le_succ ι a 1
      dsimp only at this
      rw [e] at this
      obtain ⟨R, r1, -, r2⟩ := this a1 (by simp) w357546.tb.1 w173738
      exact ⟨R, fun z => w173738 (algebraicIndependent_iff_ker_eq_bot.2 (r1.trans (Ideal.span_singleton_eq_bot.2 z))), r2, r1.ge (Ideal.mem_span_singleton_self R)⟩
    refine ⟨⟨nN, gt.1⟩, d * φ ^ m, mul_ne_zero d0 (pow_ne_zero _ w425015), fun g hg => ?_⟩
    rw [← hm] at hg
    obtain ⟨P, p, q⟩ := w803620.w824401.w877684 ξ _ _ (hd _ (h _ g hg))
    exact ⟨P, p.trans (v952775 rfl hm rfl rfl rfl), q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, -⟩ := key j₀
  obtain ⟨g, w586492, a, w, w247127, w187560, w850106⟩ := v343061 fg tb (va n k W z D fg w803620.w824401.w281695 tb w293545 gt (2 ^ 2 ^ (N + 12))
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right nN 12)))) fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  refine ⟨n, nN, w, w247127, w187560, fun j => ?_⟩
  obtain ⟨-, d, d0, h⟩ := key j
  obtain ⟨b, w747348, w583709⟩ := h g a
  choose P p1 p2 using fun o => w395834 (LinearMap.mulLeft k d ∘ₗ j.toLinearMap) ξ h (w850106 o)
  have n0 : d * j g ≠ 0 := mul_ne_zero d0 ((map_ne_zero j).2 w586492)
  refine ⟨P, b, p1, w747348, w583709.trans_ne n0, fun o => ?_⟩
  rw [w583709, eq_div_iff n0, show aeval ξ (P o) = d * j (g * w o) from p2 o, map_mul]
  ring
end w258468.w840271.S
