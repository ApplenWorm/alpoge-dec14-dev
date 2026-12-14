import P.M49271
import P.M75530

noncomputable section
namespace w439130.w906888.w487073.w451509
open w351061 MvPolynomial w439130.V

theorem w518379 : w851057 := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := w439130.V.w618655.w798481.w368785.w875597 hD hE
    (w439130.V.w618655.w798481.w368785.v837297 P T hP)
  have hδ := w439130.V.w618655.w798481.w368785.v121621 P.w107538 b hbt
  set δ := (Matrix.of fun l j => P.w107538 j ((P.x ∘ T) l)).det
  let P' : Pair := { P with w107538 := b }
  have w083319 : ∀ u, P.w965591 u = P'.w965591 u * δ := fun u =>
    w439130.V.w618655.w798481.w368785.w784675 P.w107538 b hb u
  let 𝒞' : w874488.v748001 P' m k fun i => f i / δ ^ m :=
    { w497879 := 𝒞.w497879, w982453 := 𝒞.w982453, w667821 := 𝒞.w667821, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [w083319, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change w874488.w806722 P (𝒞.w667821 t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.w667821 t) ^ k) = _
        rw [show w874488.w806722 P (𝒞.w667821 t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.w667821 t) ^ k) =
          w874488.w806722 P (𝒞.w667821 t) (𝒞.s t) * (f i / P.x (𝒞.w667821 t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end w439130.w906888.w487073.w451509
