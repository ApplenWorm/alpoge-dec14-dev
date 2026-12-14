import P.M58867

open scoped ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F}
namespace w145946

theorem w666613 (h : w145946 (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.w152852 y) :
    B.v776336 ℓ ((B.pl ℓ).v885041 y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have w215440 := v.w255624 y.w219048 (w560912.w083121 hy.1 _)
  change B.op ℓ t (v.w893878 y.w219048).pt.1 ≤ (v.w893878 y.w219048).pt.1
  set N := (v.w893878 y.w219048).pt.1
  have hS : ∀ S, B.op ℓ t (v.w199037 S) ≤ v.w199037 S := fun S => by
    rw [← B.w922226 ℓ S]
    refine (B.w432884 ℓ t S).trans (B.w199037 ℓ |>.monotone ?_)
    have ht : v341367 t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, v341367]
    rw [ht]
    exact (v747052.Sub.w605169 _ _ S).trans_eq (v747052.Sub.v117787 S)
  have hC : ∀ S, B.op ℓ t (v.w199037 S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.w944867 _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.w857491 (-β) (v.w199037 (y.w219048.step β))) ≤ N := fun β => by
    rw [h.w259108 ℓ t (-β) (v.pure _).1]
    exact ((v.T.w369498 (-β) (hC _) (v.pure _).1).2 (hS _)).trans (w215440.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 w215440
  have h2 := (v747052.Sub.v144200 (v110816 ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end w145946

end w439130.w906888
