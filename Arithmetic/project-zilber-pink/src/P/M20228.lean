import P.M34315
import P.M44838
import P.M06266

set_option autoImplicit false
namespace w399838.w930260
variable {F : ℕ → ℕ} (g : w265480 F)
theorem w513152 {h i n R : ℕ} {P : ℕ → Prop} (x : @w213904 (v081207 g) _ ((w943200 n).v873474 .top) (v836415 h) w943200 P) (l : n ≤ R) (e : 7 * h ≤ i) :
    ∃ c ≤ w733626^[i] F R, P c := (@w213904.v651521 (v081207 g) _ _ R _ _ _ x ⟨l, trivial⟩).imp fun _ a => ⟨le_trans a.1 (w110858 g e R), a.2⟩
theorem w562521 (h : @w581521.w926680.w289018 (v081207 g)) : X.w786125 (w733626^[784] F) := fun n _ _ l => w513152 g (h n) l (by decide)
theorem v952775 (h : @w581521.w926680.w386569 (v081207 g)) : X.w181703 (w733626^[784] F) := fun n _ _ l => w513152 g (h n) l (by decide)
theorem v440542 (h : @w581521.w926680.w995911 (v081207 g)) : X.w484133 (w733626^[784] F) := fun n _ _ l => w513152 g (h n) l (by decide)
end w399838.w930260
