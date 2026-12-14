import P.M78129

set_option autoImplicit false
namespace w957154.W
def w231710 : w954675 := fun _ K => K = ⊥
def w860337 : Prop := ∀ (A : w957154.A.w574571) (W : w689164) (O : W.V), v721114 (v605318 A) O → v192946 (⊥ : W.F) ⊤ → w069822 (⊥ : W.F) ⊤ → v795985 O ⊥ ⊤
theorem w945293 (w502884 : w836032) (w592866 : ∀ A, w001552 w231710 (v605318 A)) (w086941 : v896959) (e : w565871) (w609940 : w854589) (w042391 : w259598) (w136255 : w649498) : w860337 := by
  intro A W O w942729 m r
  by_contra n
  obtain ⟨j, q⟩ := ((w502884 W ⊥ ⊥ m.1 m.1).2 O w942729.1).1.exists
  refine v791119 (w592866 A) w086941 e w609940 w042391 w136255 W O ⊥ ⊥ ⊤ w942729 m ⟨m.1, le_rfl, rfl, fun _ h _ => h⟩ ⟨j, j, q, q, rfl⟩ (fun K k l s => ?_) r
  rcases (bot_le : ⊥ ≤ K).eq_or_lt with rfl | lt
  · exact n s
  · exact m.2.2.2 K k lt l
end w957154.W
