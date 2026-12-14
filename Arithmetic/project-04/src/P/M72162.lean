import P.M61470
import P.M79677
set_option autoImplicit false
namespace w258468.w863946.C
theorem mono {v : Prop} {n B B' : ℕ} (h : w258468.C.v413262 v n B) (l : B ≤ B') : w258468.C.v413262 v n B' := by
  repeat intro _
  refine Exists.imp (fun m a => ⟨a.1.trans l, a.2⟩) (?_ : ∃ m ≤ B, _)
  apply h <;> assumption
theorem all (w872102 : w258468.C.w922810) (w547041 : w258468.C.w491596) : w258468.C.w866334 := fun n => mono (v777704 (fun n b m z h => w547041 _ _ (w872102 n b m z h)) n) (w222813 n)
end w258468.w863946.C
