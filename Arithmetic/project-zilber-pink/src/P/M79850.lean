import P.M68241
import P.M42191
import P.M13423

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.Z.w601201
open Matrix Filter Topology Metric w581521.H
open w810138.F (v343061)
open w581521.w964983 (w379299)

theorem w694066 {D : w063846} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 M y} (b : D.Base M θ 𝒯) (h : y ∈ D.X) :
    0 < w987572 D θ 𝒯 y := by
  obtain ⟨T, m, n⟩ := b.model.w344779 y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 (b.model.ne y h))⟩
theorem w636601 (dep : w355539) (w467719 : w633148) : w718683 := fun D κ _ θ 𝒯 k b f c v₁ h i m => by
  obtain ⟨ε, e, ε0, w467719⟩ := w467719 D κ θ 𝒯 k b f c v₁ h
  obtain ⟨n, w555825⟩ := w709505 i c.N
  obtain ⟨q, a, q0, a0, dep⟩ := dep D κ θ 𝒯 b (e * (n * m))
  refine ⟨q, n * m, a⁻¹ * (2 * 3 / ε) ^ (n * m), q0, fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have w425014 : w379299 D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.w984431 d.1).1.1),
    L.w381899 d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, w042049, w182631, w682313⟩ := w467719 _ _ (w384949.w562004 w425014 ht) rfl
  have E := w694066 b (w425014.2 _ y)
  simp only [← mulVec_mulVec] at p1 p2 w042049 w182631 w682313
  refine ⟨α, i₀, d, p2, fun s A v w x hA w573381 e0 x1 hj => ?_⟩
  subst e0
  refine ⟨_, one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith)), (w555825 s A w v _ 3 x hA w573381 (by positivity) p1 (by norm_num)
    x1).2 _ w042049 (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => (w182631 u z).trans' (norm_le_pi_norm _ (I j))) w682313
      fun j => hj (I j), (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, v481252]
  congr 2
  field_simp

end w581521.Z.w601201
