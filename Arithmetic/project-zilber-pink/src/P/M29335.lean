import P.M17472
import P.M20977

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w398112
open w581521 w581521.L Matrix w060607 IntermediateField Module
open w581521.Top.U hiding w943200
open w581521.W (w039537 v699051)
variable {F G : Sc} {R n m : ℕ} {D H : w063846}

theorem v481252 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin m) A) (x) : f ∘ (M *ᵥ x) = M.map f *ᵥ (f ∘ x) :=
  funext (f.map_mulVec M x)
theorem w145165 (li : w013658 F) (b : w524132 R) (l : m ≤ R) {M : Matrix (Fin n) (Fin m) ℚ} (i : Function.Injective M.mulVec) (s : w943200 R M) {x}
    (t : w734571 R (M *ᵥ x)) : w734571 (F R) x := by
  obtain ⟨y, e, q⟩ := (li R _ _ _ _ ⊥ b ((Fintype.card_fin m).trans_le l) (s.map (Rat.castHom ℂ))
    fun j => w174985 (Rat.castHom ℂ) (t j)).2 x (v481252 (Rat.castHom ℂ) M x).symm
  exact i ((Rat.castHom ℂ).injective.comp_left ((v481252 (Rat.castHom ℂ) M y).trans e)) ▸ q
theorem w990419 (g : w265480 F) {L : w148367 n} (s : w812906 R L) : w943200 (F (F R)) (w825663 L ℚ) := fun i j => by
  have c := (Finset.card_fin n).trans_le s.2.1
  have := w339864 g (w774495 g s.1) (c.trans (w389279 g R)) fun x _ => w229536 (K := ℚ) g s.1 c (fun y => w511838 (s.2.2 i x y) (w583709 s.1))
    fun y => w511838 (s.2.2 j y x) (w583709 s.1)
  simpa [w825663, trace, mul_apply] using this
theorem v857391 {ι : Matrix (Fin n) (Fin m) ℚ} (i : LinearMap.ker ι.mulVecLin = ⊥) : ι.rank = m := by
  have := ι.mulVecLin.finrank_range_add_finrank_ker
  rwa [i, finrank_bot, finrank_fin_fun] at this

end w399838.w424436.w398112
