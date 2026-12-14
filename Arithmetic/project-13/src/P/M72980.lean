import P.M80674
import P.M19029
import P.M00680
import P.M06147

section

namespace w439130.V.w618655
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem w855058.at {i : ℕ} (h : w855058 G^[99 ^ i] P) (hG : w767388 G) (j : ℕ) (hij : i ≤ j := by norm_num) :
    P G^[99 ^ j] :=
  h _ (hG.w991492 hij)

theorem w855058.next {i : ℕ} (h : w855058 G^[99 ^ i] P) (hG : w767388 G) (hi : i ≤ 99 := by norm_num) :
    w855058 (w126701 G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.w111181 hi b).trans (h' b)

end w439130.V.w618655
