module
public import P.M03944
public import P.M02695

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961


namespace w346590

theorem w180158 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes} (ι : 𝓞 L →+* w637941 P) {κ κ' : Type} [Fintype κ]
    [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) :
    w264314 ω ι κ' * w837720 (w637941 P) (v675756 ω t) = t.map ι * w264314 ω ι κ := by
  ext k' ⟨i, c⟩
  have hsum : ∀ x : 𝓞 L, ∑ y : D, ι (ω y) * ((ω.repr x y : ℤ) : w637941 P) = ι x := by
    intro x
    conv_rhs => rw [← ω.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, w264314, w837720, Matrix.map_apply, v675756, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k']
  · simp only [if_true, hsum, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, map_mul]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

end w346590

namespace w493996
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* w637941 P)

theorem w913954 (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : w613781.W.M.Sub κ) :
    (w613781.w858548 ω ι S).map (t.map ι) ≤ w613781.w858548 ω ι (S.map (toF t)) := by
  have w418967 := (A.w738573 P (v675756 ω t) (w613781.e κ S)).1
  have hF : v675756 b (toF t) = w837720 ℚ (v675756 ω t) := w671212 ω b hb t
  unfold w493996.w858548
  rw [w613781.e_map, hF, v747052.Sub.v708928, ← w346590.w180158, ← v747052.Sub.v708928]
  exact v747052.Sub.v146988 _ w418967

end w493996

end w883580.Field
