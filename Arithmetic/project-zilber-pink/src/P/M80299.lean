import P.M31208

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem w527488 (l1 : v804937) (h1 : w819929) (h3 : w907858) (h5 : w008834) (hp : w116636) (sl : SL) : w296086 := by
  have key : ∀ g r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ 𝔭 T₀, T₀ ∈ w982834 g r ∧ v482476 g 𝔲 ≤ 𝔭 ∧ ∀ T ∈ w982834 g r, w668408 𝔭 T := by
    intro g r 𝔲 hs
    obtain ⟨𝔭, p1, p2⟩ := (h5 g r).2.1
    obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
    refine ⟨𝔭, _, ((h3 g r).2.1 τ hτ 0 0 isSymm_zero).1, fun A hA => (p1 A).2 ?_, fun T hT => (p2 T hT).1⟩
    obtain ⟨S, hS, e⟩ := ((h1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨x, y⟩ := ((h1 g r).2.1 ℚ A 0).2 ⟨0, 0, S, by simp [w238469], hs S hS, e⟩
    exact ⟨x, _, y⟩
  intro g r M 𝔲 V _ hs
  refine ⟨fun _ _ => trivial, ?_, fun 𝔮 w735951 𝔟 T a _ _ _ b c d => ?_, fun n w036708 hu => ?_⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g r 𝔲 hs
    exact ⟨𝔭, T, c T a, b, fun x hx => w884074 _ ((c T a).w784722.2 (c x hx.2)), trivial⟩
  · obtain ⟨w271382, w200115, -, s, -⟩ := sl g r w735951 𝔟 𝔲 T a b c d
    exact ⟨w271382, w200115, s, trivial⟩
  · obtain ⟨𝔭, T, a, b, c⟩ := key g (r + n) w036708 fun S' h => by
      obtain ⟨S, hS, rfl⟩ := (hu S').1 h
      have e : Sᵀ = S := hs S hS
      simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, e, Matrix.mul_assoc]
    refine ⟨𝔭, T, c T a, b, trivial, fun x hx => ⟨1, one_mem _, fun w => c _ ?_⟩⟩
    have m := ((hp g r (r + n) (v597811 r n)).1 x hx.2).1
    obtain ⟨-, w223984, -, y2⟩ := (h3 g (r + n)).1 _ m
    rw [v834731, v602423, y2]
    exact ((h3 g (r + n)).2.1 _ m.2 _ _ (w223984.add (isSymm_diagonal _))).1

end w228282
