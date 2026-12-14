import P.M85863
import P.M86607
import P.M98796
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix Complex w581521.w380013 w581521.w380013.w559729 w581521.w380013.K w581521.L Filter Topology
variable {D : w063846} {s : w681938} {E : w196953 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : w427199 s.s.N ℂ} {x y : w295602 D.n ℝ}
  {Z Z' a : w295602 s.s.N ℂ} {Λ : w476069.v574918 s.l} {U : w508236 D.n} {t : w295602 D.n ℤ}
variable {C : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D C p} {P : w300491 e}
theorem w385385 : w254765 := fun _ _ gt w130284 w648164 w408590 D C g w996693 => by
  obtain ⟨c₁, h, h₁⟩ := w130284 D C g w996693
  obtain ⟨c₂, -, h₂⟩ := w648164 D C g w996693
  obtain ⟨c₃, -, h₃⟩ := w408590 g.tow681938
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 w823203 w748634 => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (w618419 G.1.2.2 fun z m => by rw [w605519, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (w068341 B G A)
  refine h₃ p e.toLoc (congrArg w837581.tow681938 o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 w823203 w748634 r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))
end w581521.w438664.Q
