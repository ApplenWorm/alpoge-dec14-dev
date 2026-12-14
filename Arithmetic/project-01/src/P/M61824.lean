import P.M98472

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w075859
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem w575224 (ok : v364617 p (w868153 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) k) = S.G (w868153 U) (m + 1) k (w357546 ι (v663444 i : w617383 p m)) := by
  rw [S.w530185 (w616680 _ k), S.w930692 ok.pf w884232 hk]

theorem w931057 (ok : v364617 p (w868153 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    w080701.w964890 {w573943 p m ι i} (S.w966821 (w868153 U) lam ι (v642264 (v663444 i : w617383 p m) k)) := by
  rw [w575224 S ok ι i hk]
  exact ((S.w907751 ok.pf hk).eqv.v062926 w575947).w658189 (w108994 (Finset.mem_singleton_self _))

end w075859

theorem w926814 : w075859 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨w075859.w931057 S ok ι i hk, ?_⟩
  rw [v657442, ← w103036]
  exact w075859.w931057 S ok ι i le_rfl

end w439130.w906888.w565755.v084879
